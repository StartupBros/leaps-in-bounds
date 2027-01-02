import LeapsInBounds.Proofs.Reach.Base
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.Reach
open Finset LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks
set_option maxRecDepth 30000
set_option maxHeartbeats 750000

open SimpleGraph LeapsInBounds.Proofs.CubicWalks LeapsInBounds.Proofs.RegularDefectTwo
  LeapsInBounds.Proofs.RegularDefectOne
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {d m : ℕ} {x y z a b c v w : V}

open Matrix
variable {e : ℕ}

namespace Transport
local notation "A" => G.adjMatrix ℝ
local notation "B" => defectMatrix G ℝ (m+3)
local notation "L" => (G.adjMatrix ℝ * defectMatrix G ℝ (m+3))

variable (h : DefE G d (m+3) e)
include h

lemma commute : A * B = B * A := by
  ext x a
  rw [adjMatrix_mul_apply, mul_adjMatrix_apply]
  have key := mult_commute (G := G) h.regular (m+3) x a
  simp only [h.toReg.mult_eq_defect_add_one, sum_add_distrib, sum_const, smul_eq_mul, mul_one,
    card_neighborFinset_eq_degree, h.regular.degree_eq] at key
  simp only [defectMatrix, Matrix.of_apply]
  rw [← Nat.cast_sum, ← Nat.cast_sum]
  exact congrArg Nat.cast (by omega)

lemma symL (x a : V) : L x a = L a x := by
  calc
    _ = ∑ u ∈ G.neighborFinset x, B u a := by rw [adjMatrix_mul_apply]
    _ = ∑ u ∈ G.neighborFinset x, B a u := sum_congr rfl fun u _ => def_symm u a
    _ = L a x := by rw [commute h, mul_adjMatrix_apply]

/-- Endpoints of an edge have disjoint neighbourhoods. -/
lemma disj (hab : G.Adj a b) :
    Disjoint (G.neighborFinset a) (G.neighborFinset b) := by
  refine disjoint_left.mpr fun z ha hb => ?_
  have az := (G.mem_neighborFinset _ _).mp ha
  have bz := (G.mem_neighborFinset _ _).mp hb
  have := h.unique a (mem_nbwLE (line1 hab) (by omega))
    (mem_nbwLE (line2 az bz.symm hab.ne) (by omega)) rfl
  simp at this

lemma cost (hab : G.Adj a b) (u : V) :
    ∑ x ∈ G.neighborFinset u, (B x a + B x b) ≤ e := by
  rw [sum_add_distrib, ← adjMatrix_mul_apply, ← adjMatrix_mul_apply, commute h,
    mul_adjMatrix_apply, mul_adjMatrix_apply, ← sum_union (disj h hab)]
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => def_nonneg u x).trans_eq
    (def_row h.toReg u)

lemma neighbour_weight (hab : G.Adj a b) (x : V) : B x b ≤ L x a := by
  rw [commute h, mul_adjMatrix_apply]
  exact single_le_sum (fun y _ => def_nonneg x y) ((G.mem_neighborFinset _ _).mpr hab)

variable (G m) in
def meet (x a b : V) : ℝ :=
  ∑ u ∈ G.neighborFinset x, B u a * B u b

omit h in
lemma meet_nonneg (x a b : V) : 0 ≤ meet G m x a b :=
  sum_nonneg fun u _ => mul_nonneg (def_nonneg u a) (def_nonneg u b)

/-- A charged pair is paid for by the integer mass on the two endpoints.
When neither endpoint is charged we bound the sum of products by the product of sums. -/
lemma local_estimate (hab : G.Adj a b) (x : V) :
    meet G m x a b ≤ (L x a - B x b) * (L x b - B x a) +
      (B x a + B x b) * meet G m x a b := by
  have n := mul_nonneg (sub_nonneg.mpr (neighbour_weight h hab x))
    (sub_nonneg.mpr (neighbour_weight h hab.symm x))
  by_cases zero : defect G (m+3) x a + defect G (m+3) x b = 0
  · have za : B x a = 0 := by
      simp only [defectMatrix, Matrix.of_apply, Nat.cast_eq_zero]; omega
    have zb : B x b = 0 := by
      simp only [defectMatrix, Matrix.of_apply, Nat.cast_eq_zero]; omega
    rw [za, zb, zero_add, zero_mul, add_zero, sub_zero, sub_zero,
      adjMatrix_mul_apply, adjMatrix_mul_apply, sum_mul]
    exact sum_le_sum fun u hu => mul_le_mul_of_nonneg_left
      (single_le_sum (f := fun v => B v b) (fun v _ => def_nonneg v b) hu) (def_nonneg u a)
  · have one : 1 ≤ B x a + B x b := by
      simp only [defectMatrix, Matrix.of_apply]
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr zero
    exact le_add_of_nonneg_of_le n (le_mul_of_one_le_left (meet_nonneg (G := G) (m := m) x a b) one)

end Transport
end
end LeapsInBounds.Proofs.Reach
