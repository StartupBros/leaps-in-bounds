import LeapsInBounds.Proofs.ThreeSteps.Wedges
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.ThreeSteps
open Finset LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

open SimpleGraph LeapsInBounds.Proofs.CubicWalks LeapsInBounds.Proofs.RegularDefectTwo
  LeapsInBounds.Proofs.RegularDefectOne
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {d : ℕ} {x y z a b c v w : V}

open Matrix
variable {e : ℕ}

namespace Transport
local notation "A" => G.adjMatrix ℝ
local notation "B" => defectMatrix G ℝ 3
local notation "L" => (G.adjMatrix ℝ * defectMatrix G ℝ 3)

open Polynomial
variable (h : DefE G d 3 e)
include h

lemma four : ∑ i ∈ range 4, walkMat G ℝ i = ones ℝ + B := by
  have eq := aeval_Gpoly h.toReg
  rw [Gpoly, map_sum] at eq
  simp only [aeval_wp h.regular ℝ] at eq
  exact eq

lemma plain : (B * Tm G 3 e).trace = t3 G 3 e 0 := by
  have zero : walkMat G ℝ 0 = 1 := by rw [← aeval_wp h.regular, wp, map_one]
  have diag : (B).trace = 0 := by
    have := trace_walk_defect h (show 0 + 2 ≤ 3 by decide)
    rw [t1, zero, Matrix.one_mul] at this
    exact this
  rw [t3, zero, Matrix.one_mul, Rm, Tm, Matrix.mul_sub, Matrix.mul_smul,
    Matrix.mul_one, trace_sub, trace_sub, trace_smul, trace_smul, diag,
    smul_zero, smul_zero, Matrix.mul_assoc]

lemma complete : (ones ℝ * Tm G 3 e).trace =
    ((e : ℝ)^2 - e) * Fintype.card V := by
  rw [trace_mul_comm, tr_mul_eq]
  simp only [ones, Matrix.of_apply, mul_one, T_row h.toReg, sum_const, card_univ,
    nsmul_eq_mul]
  ring

lemma full : t2 G 3 e 0 + t2 G 3 e 1 + t2 G 3 e 2 + t2 G 3 e 3 =
    ((e : ℝ)^2 - e) * Fintype.card V + t3 G 3 e 0 := by
  have eq : ∑ i ∈ range 4, t2 G 3 e i =
      ((e : ℝ)^2 - e) * Fintype.card V + t3 G 3 e 0 := by
    unfold t2
    rw [← trace_sum, ← Finset.sum_mul, four h, Matrix.add_mul, trace_add, complete h, plain h]
  simpa only [sum_range_succ, sum_range_zero, zero_add] using eq

/-- An additional linear restriction on the joint spectrum. -/
theorem inequality (hd : 1 ≤ d) :
    t2 G 3 e 0 + ((d : ℝ) + 1 - e) * t2 G 3 e 1 + t2 G 3 e 2 - t3 G 3 e 0 ≤
    ((e : ℝ)^2 - e) * Fintype.card V := by
  linarith only [full h, count h hd]

end Transport
end
end LeapsInBounds.Proofs.ThreeSteps
