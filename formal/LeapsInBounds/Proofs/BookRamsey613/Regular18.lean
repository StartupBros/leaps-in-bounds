module

public import LeapsInBounds.Proofs.BookRamsey613.Rows

@[expose] public section

/-!
In the regular case every red triangle dominates and has three full edges.
Inside a red neighbourhood the induced graph is 5-regular. The common
neighbours of a blue pair cover every edge of this graph, so there are at
least nine of them. Thus each entry of the deficit matrix is at most two,
giving a squared norm bound of 312. The cubic signature estimate suffices
with this bound.
-/

open Matrix Finset LeapsInBounds.BookRamsey
namespace LeapsInBounds.Proofs.BookRamsey613
open Flags
noncomputable section
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable (hr : ¬ HasBook G 6) (hb : ¬ HasBook Gᶜ 13) (reg : ∀ i, G.degree i = 18)

include reg in
private theorem deg (i : V) : ∑ j, A G i j = 18 := by
  rw [A_sum]
  norm_num [t, reg]

include reg in
private theorem four (i : V) : ∑ j, E G i j = 4 := by
  rw [row]
  simp only [t, reg, ← sum_mul, deg G reg, sum_const, card_univ,
    show Fintype.card V = 39 by simp [V], nsmul_eq_mul]
  norm_num

include hr reg in
private theorem triangle {i j k : V} (ij : G.Adj i j) (ik : G.Adj i k) (jk : G.Adj j k) :
    pages G i j = 5 ∧ ∀ x, G.Adj i x ∨ G.Adj j x ∨ G.Adj k x := by
  let f := fun x => 1 + A G i x * A G j x + A G i x * A G k x + A G j x * A G k x
      - A G i x - A G j x - A G k x
  have pos (x : V) : 0 ≤ f x := by
    by_cases a : G.Adj i x <;> by_cases b : G.Adj j x <;> by_cases c : G.Adj k x <;>
      norm_num [f, A, a, b, c]
  have sum : ∑ x, f x = (pages G i j : ℝ) + pages G i k + pages G j k - 15 := by
    simp only [f, sum_sub_distrib, sum_add_distrib, AA_sum, deg G reg, sum_const,
      card_univ, show Fintype.card V = 39 by simp [V], nsmul_eq_mul]
    push_cast
    ring
  have cap (u v : V) (a : G.Adj u v) : (pages G u v : ℝ) ≤ 5 := by
    exact_mod_cast (show pages G u v ≤ 5 from Nat.le_of_lt_succ (pages_lt G hr a))
  have a := cap _ _ ij
  have b := cap _ _ ik
  have c := cap _ _ jk
  have nn := sum_nonneg (s := univ) (fun x _ => pos x)
  constructor
  · exact_mod_cast (show (pages G i j : ℝ) = 5 by linarith)
  · intro x
    have e : f x ≤ ∑ y, f y := single_le_sum (f := f) (fun y _ => pos y) (mem_univ x)
    by_contra! h
    have : f x = 1 := by simp [f, A, h.1, h.2.1, h.2.2]
    linarith

include hr hb reg in
private theorem full_edge {i j : V} (a : G.Adj i j) : pages G i j = 5 := by
  have h : E G i j ≤ 4 := by
    rw [← four G reg i]
    exact single_le_sum (f := E G i) (fun k _ => E_nonneg G hr hb i k) (mem_univ j)
  rw [red_E G a] at h
  have p : 0 < pages G i j := by
    exact_mod_cast (show (0 : ℝ) < pages G i j by linarith)
  obtain ⟨k, hk⟩ := card_pos.mp p
  obtain ⟨ik, jk⟩ := (mem_filter.mp hk).2
  exact (triangle G hr reg a ik jk).1

include hr hb reg in
private theorem deficit_cap (i j : V) : E G i j ≤ 2 := by
  by_cases e : j = i
  · simp [e]
  by_cases a : G.Adj i j
  · rw [red_E G a, full_edge G hr hb reg a]
    norm_num
  let w := fun u v => A G i u * (A G i v * A G u v)
  have ws (u v : V) : w u v = w v u := by
    unfold w
    rw [A_symm G u v]
    ring
  have deg5 (u : V) : ∑ v, w u v = 5 * A G i u := by
    unfold w
    rw [← mul_sum, AA_sum]
    by_cases adj : G.Adj i u
    · rw [full_edge G hr hb reg adj]
      push_cast
      ring
    simp [A, adj]
  have cover (u v : V) : w u v ≤ A G j u * w u v + A G j v * w u v := by
    by_cases iu : G.Adj i u
    · by_cases iv : G.Adj i v
      · by_cases uv : G.Adj u v
        · rcases (triangle G hr reg iu iv uv).2 j with h | h | h
          · exact (a h).elim
          · simp [w, A, iu, iv, uv, h.symm]
            split <;> norm_num
          · simp [w, A, iu, iv, uv, h.symm]
            split <;> norm_num
        · simp [w, A, uv]
      · simp [w, A, iv]
    · simp [w, A, iu]
  have edge : ∑ u, ∑ v, w u v = 90 := by
    simp_rw [deg5, ← mul_sum, deg G reg]
    norm_num
  have hit : ∑ u, ∑ v, A G j u * w u v = 5 * pages G i j := by
    simp_rw [← mul_sum, deg5, mul_left_comm (A G j _) 5, mul_comm (A G j _) (A G i _),
      ← mul_sum, AA_sum]
  have both := sum_le_sum (s := univ) fun u _ => sum_le_sum (s := univ) fun v _ => cover u v
  simp only [sum_add_distrib, edge, hit] at both
  have other : ∑ u, ∑ v, A G j v * w u v = 5 * pages G i j := by
    rw [sum_comm]
    convert hit using 1
    exact sum_congr rfl fun v _ => sum_congr rfl fun u _ => by rw [ws u v]
  rw [other] at both
  rw [E, A, ite_eq_right a, ite_eq_right e]
  norm_num [t, reg]
  linarith

/- The principal eigenvalue of A + 3I is 21. Replace it by 4, leaving
every eigenvalue on the orthogonal complement unchanged. -/
private def H : Mat := Matrix.of fun i j =>
  A G i j - 17/39 + if j = i then 3 else 0

private def D : Mat := Matrix.of fun i j => E G i j - 4/39

private theorem hsym (i j : V) : H G i j = H G j i := by
  by_cases e : j = i
  · rw [e]
  simp [H, e, Ne.symm e, A_symm G i j]

include reg in
private theorem hsq : D G = (16 : ℝ) • (1 : Mat) - H G * H G := by
  ext i j
  have prod : ∑ k, (A G i k - 17/39) * (A G j k - 17/39) =
      (pages G i j : ℝ) - 323/39 := by
    have eq (k : V) : (A G i k - 17/39) * (A G j k - 17/39) =
        A G i k * A G j k - (17/39)*A G i k - (17/39)*A G j k + (17/39)^2 := by ring
    simp_rw [eq, sum_add_distrib, sum_sub_distrib, ← mul_sum, AA_sum, deg G reg]
    norm_num [V]
    ring
  rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Matrix.mul_apply]
  simp_rw [fun k => hsym G k j]
  simp only [H, of_apply, add_mul, mul_add, ite_mul, mul_ite, mul_zero, zero_mul,
    sum_add_distrib, prod, sum_ite_eq', mem_univ, ite_true]
  simp only [D, of_apply, E, t, reg, A_symm G j i]
  by_cases e : j = i
  · subst j
    norm_num
    ring
  · norm_num [e, Ne.symm e]
    ring

include hr hb reg in
theorem regular18 : False := by
  have sym : (H G).IsHermitian := by
    ext i j
    rw [conjTranspose_apply, star_trivial, hsym]
  have bd (i : V) : ∑ j, |D G i j| ≤ 8 := by
    have entry (j : V) : |D G i j| ≤ E G i j + 4/39 := by
      rw [D, of_apply, abs_le]
      constructor <;> linarith [E_nonneg G hr hb i j]
    refine (sum_le_sum (s := univ) (fun j _ => entry j)).trans ?_
    rw [sum_add_distrib, four G reg]
    norm_num [V]
  have tr : (H G).trace = 100 := by norm_num [H, trace, V]
  have ae (i j : V) : A G i j * E G i j = 0 := by
    by_cases a : G.Adj i j
    · rw [red_E G a, full_edge G hr hb reg a]
      norm_num
    · simp [A, a]
  have hd : (H G * D G).trace = -84 := by
    have e (i j : V) : H G i j * D G j i =
        -(17/39) * E G i j - (4/39)*A G i j + 68/1521 -
          if j = i then 12/39 else 0 := by
      simp only [D, H, of_apply, E_symm G j i]
      by_cases a : j = i
      · subst j
        norm_num
      rw [ite_eq_right a, ite_eq_right a]
      linear_combination ae i j
    simp only [trace, diag_apply, Matrix.mul_apply, e, sum_sub_distrib,
      sum_add_distrib, ← mul_sum, deg G reg, four G reg, sum_ite_eq', mem_univ, ite_true]
    norm_num [V]
  have err : (D G * D G).trace ≤ 296 := by
    have e (i j : V) : D G i j * D G j i ≤ (2 - 8/39)*E G i j + 16/1521 := by
      simp only [D, of_apply, E_symm G j i]
      nlinarith [E_nonneg G hr hb i j, deficit_cap G hr hb reg i j]
    simp only [trace, diag_apply, Matrix.mul_apply]
    refine (sum_le_sum (s := univ) (fun i _ =>
      sum_le_sum (s := univ) (fun j _ => e i j))).trans ?_
    simp only [sum_add_distrib, ← mul_sum, four G reg]
    norm_num [V]
  have scale (a : ℝ) (ha : 0 ≤ a) (ha' : 16-8 ≤ a^2) :
      4*(a+2*4) ≤ (a+4)^2 := by nlinarith
  obtain ⟨n, est⟩ := signatureEstimate (H G) (D G) sym 16 8 4 4 (hsq G reg)
    bd (by norm_num) (by norm_num) (by norm_num) scale
  rw [tr, hd] at est
  have bounds := abs_le.mp (est.trans err)
  rcases le_or_gt n 31 with a | a
  · linarith [show (n : ℝ) ≤ 31 by exact_mod_cast a]
  · linarith [show (32 : ℝ) ≤ n by exact_mod_cast (show 32 ≤ n by omega)]

end
end LeapsInBounds.Proofs.BookRamsey613
