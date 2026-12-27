module

public import LeapsInBounds.Proofs.RegularDefectOne
public import LeapsInBounds.Proofs.DefectTwoCycle
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic

/-!
# The spectrum of a graph of diameter 2 and defect 2

`A` is the adjacency matrix, `J` the all-ones matrix and `B` the defect matrix, so
`A² + A + 1 = d + J + B`. The matrix `2A + 1 - ((2d+1)/N) J` has trace `N - (2d+1)`, and each of its
nonzero eigenvalues `l` satisfies `l² = 4d - 3 + 4(z + 1/z)` for a root of unity `z` of order at
most `N` (the idea of Conde and Gimbert, 2008).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace LeapsInBounds.Proofs.DefectTwoTrace

open SimpleGraph Finset Matrix Polynomial LeapsInBounds.Proofs.CubicWalks
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.RegularGirth
  LeapsInBounds.Proofs.RegularDefectTwo LeapsInBounds.Proofs.RegularDefectOne

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

theorem aeval_sum_wp {D : ℕ} (h : Def2 G d D) (R : Type*) [CommRing R] :
    aeval (G.adjMatrix R) (∑ i ∈ range (D + 1), wp R d i) = ones R + defectMatrix G R D := by
  rw [map_sum]
  simp only [aeval_wp h.regular R]
  ext x y
  simp only [Matrix.sum_apply, walkMat, Matrix.of_apply, Matrix.add_apply, ones, defectMatrix]
  rw [← Nat.cast_sum, ← mult_eq_sum_walkNum, h.mult_eq_defect_add_one]
  push_cast
  ring

theorem adj_sq (h : Def2 G d 2) (R : Type*) [CommRing R] :
    G.adjMatrix R * G.adjMatrix R + G.adjMatrix R + 1 =
      (d : R) • (1 : Matrix V V R) + ones R + defectMatrix G R 2 := by
  have := aeval_sum_wp h R
  simp only [sum_range_succ, sum_range_zero, wp, map_add, map_sub, map_mul, map_one, aeval_X,
    aeval_C, zero_add, ite_true, mul_one, Algebra.algebraMap_eq_smul_one] at this
  rw [add_assoc ((d : R) • (1 : Matrix V V R)), ← this]
  abel

variable (G) in
/-- `2A + 1` without its eigenvalue `2d + 1` on the constant vectors. -/
noncomputable def mat (K : Type*) [Field K] (d : ℕ) : Matrix V V K :=
  (2 : K) • G.adjMatrix K + 1 - ((2 * d + 1 : K) / Fintype.card V) • ones K

theorem card_ne {K : Type*} [Field K] [CharZero K] (h : Def2 G d 2) :
    (Fintype.card V : K) ≠ 0 := by
  have := h.conn.nonempty
  exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero

theorem trace_mat {K : Type*} [Field K] [CharZero K] (h : Def2 G d 2) :
    (mat G K d).trace = Fintype.card V - (2 * d + 1) := by
  have o : (ones K : Matrix V V K).trace = Fintype.card V := by
    simp [ones, Matrix.trace, Matrix.diag]
  rw [mat, trace_sub, trace_add, trace_smul, trace_smul, trace_adjMatrix, trace_one, o,
    smul_zero, zero_add, smul_eq_mul, div_mul_cancel₀ _ (card_ne h)]

theorem map_mat (K : Type*) [Field K] [CharZero K] [Algebra ℚ K] :
    (mat G ℚ d).map (algebraMap ℚ K) = mat G K d := by
  ext x y
  simp only [mat, ones, Matrix.map_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.of_apply, adjMatrix_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

theorem sum_adj (h : Def2 G d 2) {K : Type*} [Field K] (v : V → K) :
    ∑ u, (G.adjMatrix K *ᵥ v) u = d * ∑ u, v u := by
  simp only [mulVec, dotProduct]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_mul]
  congr 1
  simp only [adjMatrix_apply]
  rw [sum_boole]
  have : univ.filter (fun u => G.Adj u x) = G.neighborFinset x := by
    ext u; simp [G.adj_comm]
  rw [this, card_neighborFinset_eq_degree, h.regular.degree_eq]

theorem eigen (h : Def2 G d 2) {K : Type*} [Field K] [CharZero K] {l : K} (hl : l ≠ 0) {v : V → K}
    (e : mat G K d *ᵥ v = l • v) (u : V) :
    ∑ x, (defect G 2 u x : K) * v x = (l ^ 2 - (4 * d - 3)) / 4 * v u := by
  have N0 := card_ne (K := K) h
  have one : ∀ u, ((ones K : Matrix V V K) *ᵥ v) u = ∑ x, v x := fun u => by
    simp [ones, mulVec, dotProduct]
  have pt : ∀ u, 2 * (G.adjMatrix K *ᵥ v) u + v u - (2 * d + 1) / Fintype.card V * ∑ x, v x
      = l * v u := fun u => by
    have := congrFun e u
    simpa only [mat, sub_mulVec, add_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, one] using this
  have s0 : ∑ x, v x = 0 := by
    have := sum_congr rfl fun u (_ : u ∈ univ) => pt u
    rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_adj h, sum_const, card_univ,
      nsmul_eq_mul] at this
    have z : l * ∑ x, v x = 0 := by
      rw [mul_sum, ← this]
      field_simp
      ring
    exact (mul_eq_zero.mp z).resolve_left hl
  have av : G.adjMatrix K *ᵥ v = ((l - 1) / 2) • v := by
    funext u
    have := pt u
    rw [s0, mul_zero, sub_zero] at this
    rw [Pi.smul_apply, smul_eq_mul]
    linear_combination this / 2
  have key := congrFun (congrArg (· *ᵥ v) (adj_sq h K)) u
  simp only [add_mulVec, ← mulVec_mulVec, av, mulVec_smul, one_mulVec, smul_mulVec, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, one, s0] at key
  have b : (defectMatrix G K 2 *ᵥ v) u = ∑ x, (defect G 2 u x : K) * v x := rfl
  rw [b] at key
  linear_combination -key

theorem two (h : Def2 G d 2) : DefectTwoCycle.Two (defect G 2) :=
  ⟨defect_symm 2, h.defect_self, h.sum_defect⟩

theorem root_form (h : Def2 G d 2) {l : AlgebraicClosure ℚ} (hl : l ≠ 0)
    (r : l ∈ (mat G ℚ d).charpoly.aroots (AlgebraicClosure ℚ)) :
    ∃ (L : ℕ) (z : AlgebraicClosure ℚ), 1 ≤ L ∧ L ≤ Fintype.card V ∧ IsPrimitiveRoot z L ∧
      l ^ 2 * z = (4 * d - 3) * z + 4 * (z ^ 2 + 1) := by
  have r' : (mat G (AlgebraicClosure ℚ) d).charpoly.eval l = 0 := by
    rw [← map_mat (AlgebraicClosure ℚ), charpoly_map]
    exact (mem_roots'.mp r).2
  rw [eval_charpoly] at r'
  obtain ⟨v, v0, hv⟩ := exists_mulVec_eq_zero_iff.mpr r'
  have e : mat G (AlgebraicClosure ℚ) d *ᵥ v = l • v := by
    rw [sub_mulVec, sub_eq_zero] at hv
    rw [← hv]
    ext u
    simp [Matrix.scalar_apply, mulVec_diagonal]
  obtain ⟨u, hu⟩ := Function.ne_iff.mp v0
  set t : AlgebraicClosure ℚ := (l ^ 2 - (4 * d - 3)) / 4 with ht
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (discrim 1 (-t) 1) (n := 2) two_pos
  obtain ⟨z, hz⟩ := exists_quadratic_eq_zero (one_ne_zero) ⟨s, by rw [← hs, sq]⟩
  have hz' : t * z = z ^ 2 + 1 := by linear_combination -hz
  obtain ⟨n, n1, n2, n3⟩ := DefectTwoCycle.pow_eq_one_of_eigen (two h) (eigen h hl e) hz' hu
  refine ⟨orderOf z, z, orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, n1, n3⟩),
    (orderOf_le_of_pow_eq_one n1 n3).trans n2, IsPrimitiveRoot.orderOf z, ?_⟩
  rw [ht] at hz'
  linear_combination 4 * hz'

theorem sum_roots (h : Def2 G d 2) :
    ((mat G ℚ d).charpoly.aroots (AlgebraicClosure ℚ)).sum = Fintype.card V - (2 * d + 1) := by
  rw [aroots, ← charpoly_map, ← trace_eq_sum_roots_charpoly, map_mat, trace_mat h]

end LeapsInBounds.Proofs.DefectTwoTrace
