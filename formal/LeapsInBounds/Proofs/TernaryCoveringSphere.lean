module

public import LeapsInBounds.Statements.CoveringCode
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

/-!
# The sphere-covering bound for ternary covering codes

A ternary code of length `n` and covering radius `R` has at least
`3ⁿ / V(n, R)` words, where `V(n, R) = ∑_{i ≤ R} C(n, i) 2^i` is the number of
words in a Hamming ball of radius `R`: the balls around the codewords cover all
`3ⁿ` words. When a perfect code exists, this is exact:

- `K₃(4, 1) ≥ 9` and `K₃(13, 1) ≥ 59049`, met by the ternary Hamming codes;
- `K₃(11, 2) ≥ 729`, met by the ternary Golay code.

The ball volume and the bound follow the proofs in A. Florath's
CoveringCodes library (https://github.com/florath/covering-codes-lean,
`CoveringCodes/Bounds/Balls.lean` and
`CoveringCodes/Bounds/SphereCoveringBound.lean`), specialized to the ternary
alphabet. That library is Copyright (c) 2026, Andreas Florath, under the BSD
3-Clause License.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.TernaryCoveringSphere

open LeapsInBounds.CoveringCode Finset

/-- The number of ternary words within distance `R` of a given word of length
`n`: `∑_{i ≤ R} C(n, i) 2^i`. -/
def volume (n R : ℕ) : ℕ :=
  ∑ i ∈ range (R + 1), n.choose i * 2 ^ i

/-- The Hamming ball of radius `R` around `c`. -/
def ball {n : ℕ} (c : Fin n → Fin 3) (R : ℕ) : Finset (Fin n → Fin 3) :=
  univ.filter fun x => hammingDist x c ≤ R

lemma mem_ball {n : ℕ} (x c : Fin n → Fin 3) (R : ℕ) :
    x ∈ ball c R ↔ hammingDist x c ≤ R := by
  simp [ball]

lemma hammingDist_eq_tail {n : ℕ} (x c : Fin (n + 1) → Fin 3) :
    hammingDist x c = (if x 0 = c 0 then 0 else 1) + hammingDist (Fin.tail x) (Fin.tail c) := by
  conv_lhs => rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail c]
  unfold hammingDist
  rw [Fin.card_filter_univ_succ']
  simp only [Fin.cons_zero, Fin.cons_succ, ne_eq]
  split_ifs <;> simp

lemma volume_zero_left (R : ℕ) : volume 0 R = 1 := by
  simp [volume, Finset.sum_range_succ', Nat.choose_zero_succ]

lemma volume_zero_right (n : ℕ) : volume n 0 = 1 := by
  simp [volume]

private lemma sum_choose_succ (n m : ℕ) :
    ∑ i ∈ range (m + 2), (n + 1).choose i * 2 ^ i =
      ∑ i ∈ range (m + 2), n.choose i * 2 ^ i +
        2 * ∑ i ∈ range (m + 1), n.choose i * 2 ^ i := by
  induction m with
  | zero => simp [Finset.sum_range_succ, Nat.choose_succ_succ']; ring
  | succ m ih =>
    rw [show m + 1 + 2 = (m + 2) + 1 by omega, Finset.sum_range_succ, ih,
      Finset.sum_range_succ (fun i => n.choose i * 2 ^ i) (m + 2),
      Finset.sum_range_succ (fun i => n.choose i * 2 ^ i) (m + 1),
      Nat.choose_succ_succ' n (m + 1)]
    ring

lemma volume_succ_succ (n R : ℕ) :
    volume (n + 1) (R + 1) = volume n (R + 1) + 2 * volume n R :=
  sum_choose_succ n R

lemma card_ball_zero_left (c : Fin 0 → Fin 3) (R : ℕ) : (ball c R).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨c, ?_⟩
  ext x
  simp only [mem_ball, Finset.mem_singleton]
  constructor
  · intro _; exact Subsingleton.elim _ _
  · intro h; subst h; simp

lemma card_ball_zero_right {n : ℕ} (c : Fin n → Fin 3) : (ball c 0).card = 1 := by
  have : ball c 0 = {c} := by ext x; simp [mem_ball, hammingDist_eq_zero]
  rw [this, Finset.card_singleton]

private lemma card_ne (a : Fin 3) : (univ.filter fun v : Fin 3 => v ≠ a).card = 2 := by
  rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin]

/-- Splitting the ball by the first coordinate: the words agreeing with the
center there form a ball of the same radius in the tail, and for each of the
two other values, a ball of radius one less. -/
lemma card_ball_succ_succ {n : ℕ} (c : Fin (n + 1) → Fin 3) (R : ℕ) :
    (ball c (R + 1)).card =
      (ball (Fin.tail c) (R + 1)).card + 2 * (ball (Fin.tail c) R).card := by
  set M := (ball c (R + 1)).filter fun x => x 0 = c 0
  set D := (ball c (R + 1)).filter fun x => x 0 ≠ c 0
  rw [← Finset.card_filter_add_card_filter_not (fun x => x 0 = c 0)]
  congr 1
  · apply Finset.card_bij (fun x _ => Fin.tail x)
    · intro x hx
      simp only [Finset.mem_filter, mem_ball] at hx ⊢
      have h := hx.1
      rw [hammingDist_eq_tail, ite_eq_left hx.2, zero_add] at h
      exact h
    · intro x₁ hx₁ x₂ hx₂ h
      simp only [Finset.mem_filter] at hx₁ hx₂
      rw [← Fin.cons_self_tail x₁, ← Fin.cons_self_tail x₂, hx₁.2, hx₂.2, h]
    · intro y hy
      refine ⟨Fin.cons (c 0) y, ?_, Fin.tail_cons _ _⟩
      simp only [Finset.mem_filter, mem_ball, Fin.cons_zero, and_true]
      rw [hammingDist_eq_tail, Fin.cons_zero, ite_eq_left rfl, zero_add, Fin.tail_cons]
      simpa [mem_ball] using hy
  · have : ((ball c (R + 1)).filter fun x => ¬x 0 = c 0).card =
        ((univ.filter fun v : Fin 3 => v ≠ c 0) ×ˢ ball (Fin.tail c) R).card := by
      apply Finset.card_bij (fun x _ => (x 0, Fin.tail x))
      · intro x hx
        simp only [Finset.mem_filter, mem_ball] at hx
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, mem_ball]
        refine ⟨hx.2, ?_⟩
        have h := hx.1
        rw [hammingDist_eq_tail, ite_eq_right hx.2] at h
        omega
      · intro x₁ _ x₂ _ h
        simp only [Prod.mk.injEq] at h
        rw [← Fin.cons_self_tail x₁, ← Fin.cons_self_tail x₂, h.1, h.2]
      · rintro ⟨v, y⟩ hvy
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
          mem_ball] at hvy
        refine ⟨Fin.cons v y, ?_, by simp⟩
        simp only [Finset.mem_filter, Fin.cons_zero, mem_ball]
        refine ⟨?_, hvy.1⟩
        rw [hammingDist_eq_tail, Fin.cons_zero, ite_eq_right hvy.1, Fin.tail_cons]
        omega
    rw [this, Finset.card_product, card_ne]

/-- Every Hamming ball of radius `R` in `{0, 1, 2}ⁿ` has `volume n R` words. -/
theorem card_ball {n : ℕ} (c : Fin n → Fin 3) (R : ℕ) : (ball c R).card = volume n R := by
  induction n generalizing R with
  | zero => rw [card_ball_zero_left, volume_zero_left]
  | succ n ih =>
    cases R with
    | zero => rw [card_ball_zero_right, volume_zero_right]
    | succ R => rw [card_ball_succ_succ, volume_succ_succ, ih, ih]

/-- The sphere-covering bound: `3ⁿ ≤ |C| · V(n, R)` for every ternary code `C`
of length `n` and covering radius `R`. -/
theorem sphere_covering {n R : ℕ} (C : Finset (Fin n → Fin 3)) (hC : IsCovering R C) :
    3 ^ n ≤ C.card * volume n R := by
  have hcover : (univ : Finset (Fin n → Fin 3)) ⊆ C.biUnion fun c => ball c R := by
    intro x _
    obtain ⟨c, hc, hd⟩ := hC x
    exact Finset.mem_biUnion.mpr ⟨c, hc, (mem_ball x c R).mpr hd⟩
  calc 3 ^ n = (univ : Finset (Fin n → Fin 3)).card := by simp
    _ ≤ (C.biUnion fun c => ball c R).card := Finset.card_le_card hcover
    _ ≤ ∑ c ∈ C, (ball c R).card := Finset.card_biUnion_le
    _ = C.card * volume n R := by simp [card_ball]

/-- `K₃(n, R) ≥ k` whenever `(k - 1) · V(n, R) < 3ⁿ`. -/
theorem lowerBound_of_volume {n R k : ℕ} (h : (k - 1) * volume n R < 3 ^ n) :
    LowerBound 3 n R k := by
  intro C hC
  have := sphere_covering C hC
  by_contra hk
  have : C.card * volume n R ≤ (k - 1) * volume n R := Nat.mul_le_mul_right _ (by omega)
  omega

/-- `K₃(4, 1) ≥ 9`. -/
theorem lower_4_1 : LowerBound 3 4 1 9 := lowerBound_of_volume (by decide)

/-- `K₃(13, 1) ≥ 59049`. -/
theorem lower_13_1 : LowerBound 3 13 1 59049 := lowerBound_of_volume (by decide)

/-- `K₃(11, 2) ≥ 729`. -/
theorem lower_11_2 : LowerBound 3 11 2 729 := lowerBound_of_volume (by decide)

end LeapsInBounds.Proofs.TernaryCoveringSphere
