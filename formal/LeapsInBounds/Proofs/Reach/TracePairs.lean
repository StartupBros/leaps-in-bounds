import LeapsInBounds.Proofs.Reach.Packing
import LeapsInBounds.Proofs.Reach.Wedges
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.Reach
open Finset LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

open SimpleGraph LeapsInBounds.Proofs.CubicWalks LeapsInBounds.Proofs.RegularDefectTwo
  LeapsInBounds.Proofs.RegularDefectOne
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {d m : ℕ} {x y z a b c v w : V}

namespace Pairs
variable {e : ℕ} {u : V}

open Matrix Polynomial
local notation "A" => G.adjMatrix ℝ
local notation "B" => defectMatrix G ℝ (m+3)
local notation "L" => (G.adjMatrix ℝ * defectMatrix G ℝ (m+3))

variable (h : DefE G (d+1) (m+3) e)
include h

omit h in
lemma mass : (B * B).trace = ((∑ x, ∑ y, defect G (m+3) x y * defect G (m+3) x y : ℕ) : ℝ) := by
  rw [tr_mul_eq, Nat.cast_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [Nat.cast_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [def_symm y x, Nat.cast_mul]
  rfl

lemma repeats : t2 G (m+3) e 0 = ((∑ x, ∑ y, defect G (m+3) x y * (defect G (m+3) x y - 1) : ℕ) : ℝ) := by
  have iden : ∑ x, ∑ y, defect G (m+3) x y * defect G (m+3) x y =
      (∑ x, ∑ y, defect G (m+3) x y * (defect G (m+3) x y - 1)) + e * Fintype.card V := by
    have k : e * Fintype.card V = ∑ x, ∑ y, defect G (m+3) x y := by
      simp [h.toReg.sum_defect,mul_comm]
    rw [k, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    by_cases z : defect G (m+3) x y = 0
    · simp [z]
    nth_rw 1 [show defect G (m+3) x y * defect G (m+3) x y =
        defect G (m+3) x y * (defect G (m+3) x y - 1 + 1) by rw [Nat.sub_add_cancel (by omega)]]
    rw [mul_add, mul_one]
  have zero : walkMat G ℝ 0 = 1 := by rw [← aeval_wp h.regular, wp, map_one]
  rw [t2, zero, Matrix.one_mul, Tm, trace_sub, trace_smul, trace_one, smul_eq_mul,
    mass, iden, Nat.cast_add, Nat.cast_mul, add_sub_cancel_right]

lemma squares :
    (L * L).trace = ((∑ x, ∑ v, (∑ y ∈ G.neighborFinset v, defect G (m+3) x y) *
      ∑ y ∈ G.neighborFinset v, defect G (m+3) x y : ℕ) : ℝ) := by
  rw [tr_mul_eq, Nat.cast_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [Nat.cast_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [Transport.symL h v x, Transport.commute h, mul_adjMatrix_apply, Nat.cast_mul, Nat.cast_sum]
  rfl

lemma second : walkMat G ℝ 2 = A * A - ((d+1 : ℕ) : ℝ) • 1 := by
  rw [← aeval_wp h.regular]
  simp only [wp, aeval_X, map_sub, map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, mul_one, ite_true]

lemma trace_pairs : t2 G (m+3) e 2 = ((∑ x, ∑ v, partner_sum G m x v : ℕ) : ℝ) := by
  have z : (walkMat G ℝ 2).trace = 0 := (trace_walk h (show 2 ≤ m+3 by omega)).trans (by simp)
  have mulBB : A * A * (B * B) = L * L := by
    symm
    rw [← Matrix.mul_assoc, Matrix.mul_assoc A B A, ← Transport.commute h]
    simp only [Matrix.mul_assoc]
  rw [t2, Tm, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, trace_sub, trace_smul, z,
    smul_zero, sub_zero, second h, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, trace_sub,
    trace_smul, smul_eq_mul, mass, mulBB, squares h, ← complete_pairs h, Nat.cast_add, Nat.cast_mul,
    add_sub_cancel_right]

/-- Every ordered pair of repeats at the same endpoint requires at least
three ordered pairs of repeats at distance two, counted with multiplicity. -/
theorem inequality : 3 * t2 G (m+3) e 0 ≤ t2 G (m+3) e 2 := by
  rw [repeats h, trace_pairs h]
  exact_mod_cast all_packed h

end Pairs
end
end LeapsInBounds.Proofs.Reach
