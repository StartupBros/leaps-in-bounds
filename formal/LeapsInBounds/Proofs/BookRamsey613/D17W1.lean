module

public import LeapsInBounds.Proofs.BookRamsey613.Rows

@[expose] public section

/-!
One vertex u has degree 16 and all the others have degree 17. Centering
5(A + 2I - diag t) by subtracting 2J puts the principal eigenvalue on
the same scale as the others. This permits a signature estimate on the
full space, without having to diagonalize an equitable quotient.
-/

open Matrix Finset LeapsInBounds.BookRamsey
namespace LeapsInBounds.Proofs.BookRamsey613

noncomputable section
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private def K : Mat := Matrix.of fun i j =>
  5*A G i j - 2 + if j = i then 10 - 5*t G i else 0

private def Z : Mat := Matrix.of fun i j =>
  -1 + 5*t G i + 5*t G j + 25*E G i j + if j = i then 50*t G i else 0

private theorem ksym (i j : V) : K G i j = K G j i := by
  by_cases e : j = i
  · rw [e]
  simp [K, e, Ne.symm e, A_symm G i j]

private theorem zsym (i j : V) : Z G i j = Z G j i := by
  by_cases e : j = i
  · rw [e]
  simp [Z, e, Ne.symm e, E_symm G i j]
  ring

private theorem kdiag (i : V) : K G i i = 8 - 5*t G i := by
  simp [K]
  ring

private theorem krow (i : V) : ∑ j, K G i j = 17 - 10*t G i := by
  simp only [K, of_apply, sum_add_distrib, sum_sub_distrib, ← mul_sum,
    A_sum, sum_const, card_univ, nsmul_eq_mul, sum_ite_eq', mem_univ, ite_true]
  norm_num [V]
  ring

private theorem square (bit : ∀ i, t G i = 0 ∨ t G i = 1) :
    Z G = (300 : ℝ) • (1 : Mat) - K G * K G := by
  ext i j
  have prod : ∑ k, (5*A G i k - 2) * (5*A G j k - 2) =
      25*pages G i j - 10*(17-t G i) - 10*(17-t G j) + 156 := by
    have e (k : V) : (5*A G i k - 2) * (5*A G j k - 2) =
        25*(A G i k * A G j k) - 10*A G i k - 10*A G j k + 4 := by ring
    simp_rw [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, AA_sum, A_sum]
    norm_num [V]
  rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Matrix.mul_apply]
  simp_rw [fun k => ksym G k j]
  simp only [K, of_apply, add_mul, mul_add, ite_mul, mul_ite, mul_zero, zero_mul,
    sum_add_distrib, prod, sum_ite_eq', mem_univ, ite_true]
  simp only [Z, of_apply, E, A_symm G j i]
  by_cases e : j = i
  · subst j
    rcases bit i with h | h <;> simp [h] <;> ring
  · simp only [ite_eq_right e, ite_eq_right (Ne.symm e)]
    ring

private theorem kz (bit : ∀ i, t G i = 0 ∨ t G i = 1) (tot : ∑ i, t G i = 1)
    (mass : ∑ i, ∑ j, E G i j = 70) :
    (K G * Z G).trace = 125 * (∑ i, ∑ j, A G i j * E G i j) - 3933 := by
  have ke (i j : V) : K G i j * E G i j = 5*(A G i j * E G i j) - 2*E G i j := by
    by_cases h : j = i
    · simp [h]
    · simp [K, h]
      ring
  have kt : ∑ i, ∑ j, K G i j * t G j = 7 := by
    rw [sum_comm]
    have eq (j : V) : ∑ i, K G i j * t G j = 7 * t G j := by
      rw [← sum_mul]
      simp_rw [fun i => ksym G i j, krow]
      rcases bit j with h | h <;> norm_num [h]
    simp_rw [eq, ← mul_sum, tot, mul_one]
  have entry (i j : V) : K G i j * Z G j i =
      (-1 + 5*t G i) * K G i j + 5*(K G i j*t G j) +
      (125*(A G i j * E G i j) - 50*E G i j) +
      if j = i then 50 * K G i i * t G i else 0 := by
    rw [zsym G j i, Z, of_apply]
    by_cases e : j = i
    · subst j
      simp
      ring
    · rw [ite_eq_right e, ite_eq_right e]
      linear_combination 25 * ke i j
  have left (i : V) : (-1 + 5*t G i) * (17-10*t G i) = -17 + 45*t G i := by
    rcases bit i with e | e <;> norm_num [e]
  have diag (i : V) : 50 * K G i i * t G i = 150*t G i := by
    rw [kdiag]
    rcases bit i with e | e <;> norm_num [e]
  simp only [trace, diag_apply, Matrix.mul_apply, entry, sum_add_distrib, sum_sub_distrib,
    ← mul_sum, krow, left, sum_ite_eq', mem_univ, ite_true, diag, tot, kt, mass]
  norm_num [V]
  ring

private theorem control (u : V) (low : ∀ i, t G i = if i = u then 1 else 0)
    (nn : ∀ i j, 0 ≤ E G i j)
    (rows : ∀ i, ∑ j, E G i j = 1 - t G i + 2*A G i u) :
    (∀ i, ∑ j, |Z G i j| ≤ 211) ∧ (Z G * Z G).trace ≤ 110000 := by
  have tot : ∑ i, t G i = 1 := by simp [low]
  have atMost (i j : V) : E G i j ≤ 1 - t G i + 2*A G i u := by
    rw [← rows]
    exact single_le_sum (f := E G i) (fun k _ => nn i k) (mem_univ j)
  have zero (j : V) : E G u j = 0 := by
    have := atMost u j
    simp [low] at this
    exact le_antisymm this (nn u j)
  have absEntry (i j : V) :
      |Z G i j| ≤ 1 + 3*t G i + 3*t G j + 25*E G i j +
        if j = i then 52*t G i else 0 := by
    rw [abs_le]
    by_cases ei : i = u
    · subst i
      by_cases ej : j = u <;> norm_num [Z, low, ej, zero]
    by_cases ej : j = u
    · subst j
      norm_num [Z, low, ei, Ne.symm ei, E_symm G i u, zero]
    simp only [Z, of_apply, low, ite_eq_right ei, ite_eq_right ej, mul_zero, ite_self]
    constructor <;> linarith [nn i j]
  have sqEntry (i j : V) :
      Z G i j * Z G i j ≤ 1 + 15*t G i + 15*t G j + 625*(E G i j)^2 +
        if j = i then 3450*t G i else 0 := by
    by_cases ei : i = u
    · subst i
      by_cases ej : j = u <;> norm_num [Z, low, ej, zero]
    by_cases ej : j = u
    · subst j
      norm_num [Z, low, ei, Ne.symm ei, E_symm G i u, zero]
    simp only [Z, of_apply, low, ite_eq_right ei, ite_eq_right ej, mul_zero, ite_self]
    nlinarith [nn i j]
  constructor
  · intro i
    refine (sum_le_sum (s := univ) (fun j _ => absEntry i j)).trans ?_
    simp only [sum_add_distrib, ← mul_sum, tot, rows, sum_ite_eq', mem_univ, ite_true,
      sum_const, card_univ, nsmul_eq_mul]
    by_cases ei : i = u
    · subst i
      norm_num [low, V]
    · unfold A
      split <;> norm_num [low, ei, V]
  have q (i : V) : ∑ j, (E G i j)^2 ≤ 1 - t G i + 8*A G i u := by
    calc
      _ ≤ ∑ j, E G i j * (1 - t G i + 2*A G i u) := by
        refine sum_le_sum fun j _ => ?_
        rw [sq]
        exact mul_le_mul_of_nonneg_left (atMost i j) (nn i j)
      _ = _ := by
        rw [← sum_mul, rows]
        by_cases ei : i = u
        · subst i
          norm_num [low]
        · unfold A
          split <;> norm_num [low, ei]
  have allq : ∑ i, ∑ j, (E G i j)^2 ≤ 166 := by
    refine (sum_le_sum fun i _ => q i).trans ?_
    simp_rw [fun i => A_symm G i u, sum_add_distrib, sum_sub_distrib,
      ← mul_sum, A_sum, tot]
    norm_num [V, low]
  simp only [trace, diag_apply, Matrix.mul_apply]
  have pair (i j : V) : Z G i j * Z G j i = Z G i j * Z G i j := by rw [zsym G j i]
  simp_rw [pair]
  refine (sum_le_sum (s := univ) (fun i _ => sum_le_sum (s := univ)
    (fun j _ => sqEntry i j))).trans ?_
  simp only [sum_add_distrib, ← mul_sum, tot, sum_ite_eq', mem_univ, ite_true,
    sum_const, card_univ, nsmul_eq_mul, show Fintype.card V = 39 by simp [V]]
  push_cast
  linarith

theorem d17_w1 (hr : ¬ HasBook G 6) (hb : ¬ HasBook Gᶜ 13)
    (hmin : ∀ i, 16 ≤ G.degree i) (hmax : ∀ i, G.degree i ≤ 17)
    (hw : #{i | G.degree i < 17} = 1) : False := by
  obtain ⟨u, hu⟩ := card_eq_one.mp hw
  have low (i : V) : t G i = if i = u then 1 else 0 := by
    have eq : G.degree i < 17 ↔ i = u := by
      simpa using (show i ∈ univ.filter (fun j => G.degree j < 17) ↔ i ∈ ({u} : Finset V)
        by rw [hu])
    by_cases e : i = u
    · have a : G.degree i = 16 := le_antisymm (Nat.le_of_lt_succ (eq.mpr e)) (hmin i)
      rw [t, a, ite_eq_left e]
      norm_num
    · have a : G.degree i = 17 := le_antisymm (hmax i) (le_of_not_gt (mt eq.mp e))
      rw [t, a, ite_eq_right e]
      norm_num
  have bit (i : V) : t G i = 0 ∨ t G i = 1 := by rw [low]; split <;> simp
  have tot : ∑ i, t G i = 1 := by simp [low]
  have rows (i : V) : ∑ j, E G i j = 1 - t G i + 2*A G i u := by
    have hit : ∑ j, A G i j * t G j = A G i u := by simp [low]
    rw [row, tot, hit]
    rcases bit i with e | e <;> rw [e] <;> ring
  have mass : ∑ i, ∑ j, E G i j = 70 := by
    simp_rw [rows, fun i => A_symm G i u, sum_add_distrib, sum_sub_distrib,
      ← mul_sum, A_sum, tot]
    norm_num [V, low]
  have rlo := sum_le_sum (s := univ) fun i _ => (budgets G hr hb hmax i).1
  rw [sum_sub_distrib, tot, show ∑ _ : V, (1 : ℝ) = 39 by simp [V]] at rlo
  have rhi := sum_le_sum (s := univ) fun i _ => (budgets G hr hb hmax i).2
  rw [mass] at rhi
  obtain ⟨bd, q⟩ := control G u low (E_nonneg G hr hb) rows
  have h : (K G).IsHermitian := by
    ext i j
    rw [conjTranspose_apply, star_trivial, ksym]
  refine signature (K G) (Z G) h (square G bit) bd ?_ ?_ ?_ q
  · simp only [trace, diag_apply, kdiag, sum_sub_distrib, ← mul_sum, tot]
    norm_num [V]
  · rw [kz G bit tot mass]
    linarith
  · rw [kz G bit tot mass]
    linarith

end
end LeapsInBounds.Proofs.BookRamsey613
