import LeapsInBounds.Proofs.RamseyPointsWide

/-!
# The code of a reordered coloring as one coefficient of a product

The code of a coloring in a given order is linear in its colors. With the colors packed in reverse
and the coefficients of the order packed in base `2 ^ 32`, it is the middle digit of their product.
-/

namespace LeapsInBounds.Proofs.RamseyPoints

open Finset LeapsInBounds.Proofs.RamseyCounting

/-- The coefficient of the color of pair `e` in the code of the order `l`. -/
def coef (r : ℕ) (l : List ℕ) (e : ℕ) : ℕ := root r (fun i j => if eno i j = e then 1 else 0) l

lemma root_part {r : ℕ} (m : ℕ) (l : List ℕ) : ∀ n,
    root r (fun i j => if eno i j < n then digit r m (eno i j) else 0) l =
      ∑ e ∈ range n, digit r m e * coef r l e
  | 0 => by
    have h := root_lin (r := r) (c := 1) (fun _ _ => 0) (fun _ _ => 0) l
    simp only [Nat.not_lt_zero, ite_false, range_zero, sum_empty]
    change root r (fun _ _ => 0) l = 1 * root r (fun _ _ => 0) l + root r (fun _ _ => 0) l at h
    omega
  | n + 1 => by
    rw [sum_range_succ, ← root_part m l n, add_comm (root r _ l), coef, ← root_lin]
    refine congrArg (root r · l) ?_
    funext i j
    rcases lt_trichotomy (eno i j) n with h | h | h
    · simp [h, h.ne, Nat.lt_succ_of_lt h]
    · simp [h]
    · simp [h.ne', not_lt.2 h.le, not_lt.2 (Nat.succ_le_of_lt h)]

lemma root_sum {r N : ℕ} (m : ℕ) {l : List ℕ} (hl : ∀ i ∈ l, i < N) :
    root r (colOf r m) l = ∑ e ∈ range (tri N + 1), digit r m e * coef r l e := by
  rw [← root_part]
  refine root_congr' (P := fun i => i < N) (fun i j hi hj => ?_) hl
  rw [colOf_eno, ite_eq_left_iff.2 fun h => absurd (eno_lt hi hj) h]

/-- The coefficient of `X ^ 15` of the product. -/
lemma conv {d u : ℕ → ℕ} {X : ℕ} (hX : 2 ^ 32 ≤ X) (hd : ∀ e, d e ≤ 2) (hu : ∀ e < 16, u e < 2 ^ 23) :
    ((∑ e ∈ range 16, d e * X ^ (15 - e)) * ∑ f ∈ range 16, u f * X ^ f) / X ^ 15 % X =
      ∑ e ∈ range 16, d e * u e := by
  have hX0 : 0 < X := by omega
  have low : ∀ e ≤ 16, X * ∑ f ∈ range e, u f * X ^ f ≤ 2 ^ 24 * X ^ e := by
    intro e
    induction e with
    | zero => intro _; simp
    | succ e ih =>
      intro he
      have h1 := ih (by omega)
      have h4 : X * (u e * X ^ e) ≤ 2 ^ 23 * X ^ (e + 1) := by
        rw [pow_succ, show X * (u e * X ^ e) = u e * (X ^ e * X) by ring]
        exact Nat.mul_le_mul_right _ (hu e (by omega)).le
      have h5 : 2 ^ 24 * X ^ e ≤ 2 ^ 23 * X ^ (e + 1) := by
        rw [pow_succ]
        calc 2 ^ 24 * X ^ e = 2 ^ 23 * (X ^ e * 2) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      rw [sum_range_succ, mul_add]
      calc _ ≤ 2 ^ 23 * X ^ (e + 1) + 2 ^ 23 * X ^ (e + 1) := Nat.add_le_add (h1.trans h5) h4
        _ = _ := by ring
  have split : ∀ e < 16, d e * X ^ (15 - e) * ∑ f ∈ range 16, u f * X ^ f =
      d e * X ^ (15 - e) * ∑ f ∈ range e, u f * X ^ f + X ^ 15 * (d e * u e) +
        X ^ 16 * (d e * ∑ f ∈ range (15 - e), u (e + 1 + f) * X ^ f) := by
    intro e he
    have h : ∑ f ∈ range 16, u f * X ^ f = ∑ f ∈ range e, u f * X ^ f + u e * X ^ e +
        X ^ (e + 1) * ∑ f ∈ range (15 - e), u (e + 1 + f) * X ^ f := by
      rw [show 16 = (e + 1) + (15 - e) by omega, sum_range_add, sum_range_succ, mul_sum]
      refine congrArg _ (sum_congr rfl fun f _ => ?_)
      rw [pow_add]
      ring
    have h15 : X ^ 15 = X ^ (15 - e) * X ^ e := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    have h16 : X ^ 16 = X ^ (15 - e) * X ^ (e + 1) := by
      rw [← pow_add, show 15 - e + (e + 1) = 16 by omega]
    rw [h, h15, h16]
    ring
  rw [sum_mul, sum_congr rfl fun e he => split e (mem_range.1 he), sum_add_distrib, sum_add_distrib,
    ← mul_sum, ← mul_sum]
  have hlo : X * ∑ e ∈ range 16, d e * X ^ (15 - e) * ∑ f ∈ range e, u f * X ^ f ≤
      ∑ _e ∈ range 16, 2 ^ 25 * X ^ 15 := by
    rw [mul_sum]
    refine sum_le_sum fun e he => ?_
    have he' := mem_range.1 he
    calc X * (d e * X ^ (15 - e) * ∑ f ∈ range e, u f * X ^ f) =
        d e * (X ^ (15 - e) * (X * ∑ f ∈ range e, u f * X ^ f)) := by ring
      _ ≤ 2 * (X ^ (15 - e) * (2 ^ 24 * X ^ e)) :=
        Nat.mul_le_mul (hd e) (Nat.mul_le_mul_left _ (low e he'.le))
      _ = 2 ^ 25 * (X ^ (15 - e) * X ^ e) := by ring
      _ = 2 ^ 25 * X ^ 15 := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have hmid : ∑ e ∈ range 16, d e * u e < X := by
    calc _ ≤ ∑ _e ∈ range 16, 2 * 2 ^ 23 := sum_le_sum fun e he =>
          Nat.mul_le_mul (hd e) (hu e (mem_range.1 he)).le
      _ < 2 ^ 32 := by rw [sum_const, card_range]; norm_num
      _ ≤ X := hX
  have hlo' : ∑ e ∈ range 16, d e * X ^ (15 - e) * ∑ f ∈ range e, u f * X ^ f < X ^ 15 := by
    rw [sum_const, card_range, smul_eq_mul, ← mul_assoc] at hlo
    have h0 : 0 < X ^ 15 := by positivity
    refine lt_of_mul_lt_mul_left (hlo.trans_lt ?_) (Nat.zero_le X)
    exact Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le (by norm_num) hX) h0
  generalize ∑ e ∈ range 16, d e * X ^ (15 - e) * ∑ f ∈ range e, u f * X ^ f = A at *
  generalize ∑ e ∈ range 16, d e * u e = M at *
  generalize ∑ e ∈ range 16, d e * ∑ f ∈ range (15 - e), u (e + 1 + f) * X ^ f = H
  have h0 : 0 < X ^ 15 := by positivity
  rw [show A + X ^ 15 * M + X ^ 16 * H = A + X ^ 15 * (M + X * H) by ring,
    Nat.add_mul_div_left _ _ h0, Nat.div_eq_of_lt hlo', zero_add, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hmid]

end LeapsInBounds.Proofs.RamseyPoints
