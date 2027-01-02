import LeapsInBounds.Proofs.Reach.Edge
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

open Matrix
variable {e : ℕ}

namespace Transport
local notation "A" => G.adjMatrix ℝ
local notation "B" => defectMatrix G ℝ (m+3)
local notation "L" => (G.adjMatrix ℝ * defectMatrix G ℝ (m+3))

open Polynomial
variable (h : DefE G d (m+3) e)
include h

omit h [DecidableEq V] in
lemma trace_adj (G : SimpleGraph V) [DecidableRel G.Adj] (X : Matrix V V ℝ) :
    (G.adjMatrix ℝ * X).trace = ∑ a, ∑ b ∈ G.neighborFinset a, X b a := by
  simp only [Matrix.trace, Matrix.diag, adjMatrix_mul_apply]

lemma total :
    (3 * (d : ℝ) - e - 1) * (A * (B * B)).trace ≤ (A * (L * L)).trace := by
  have all : ∑ a, ∑ b ∈ G.neighborFinset a,
      (((d : ℝ) - e - 1) * (B * B) b a + (L * B) b b + (L * B) a a)
      ≤ ∑ a, ∑ b ∈ G.neighborFinset a, (L * L) b a := by
    exact sum_le_sum fun a _ => sum_le_sum fun b hb =>
      edge h ((G.mem_neighborFinset _ _).mp hb).symm
  simp only [sum_add_distrib, ← mul_sum] at all
  rw [← trace_adj, ← trace_adj, col_adj h (fun b => (L * B) b b),
    row_adj h (fun a => (L * B) a a)] at all
  change ((d : ℝ) - e - 1) * (A * (B * B)).trace +
    d * (L * B).trace + d * (L * B).trace ≤ _ at all
  have eq : L * B = A * (B * B) := Matrix.mul_assoc _ _ _
  rw [eq] at all
  linarith only [all]

lemma triple : A * (L * L) = A * A * A * (B * B) := by
  have eq : A * B * (A * B) = A * A * (B * B) := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc A B A, ← commute h]
    simp only [Matrix.mul_assoc]
  rw [eq]
  simp only [Matrix.mul_assoc]

lemma first : walkMat G ℝ 1 = A := by rw [← aeval_wp h.regular, wp, aeval_X]

lemma third (hd : 1 ≤ d) : walkMat G ℝ 3 =
    A * A * A - (d : ℝ) • A - ((d : ℝ) - 1) • A := by
  rw [← aeval_wp h.regular]
  simp only [wp, aeval_X, map_sub, map_mul, aeval_C,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, mul_one, one_mul, Matrix.mul_sub,
    Matrix.mul_smul, ← Matrix.mul_assoc]
  norm_num [Nat.cast_sub hd]

/-- Compare adjacent repeat pairs to non-returning routes of length three.
This works throughout the defect range in which short walks are unique. -/
theorem count (hd : 1 ≤ d) :
    ((d : ℝ) - e) * t2 G (m+3) e 1 ≤ t2 G (m+3) e 3 := by
  have identify (i : ℕ) (pos : i ≠ 0) (lim : i ≤ 3) :
      t2 G (m+3) e i = (walkMat G ℝ i * (B * B)).trace := by
    have z : (walkMat G ℝ i).trace = 0 := (trace_walk h (by omega : i ≤ m+3)).trans (by simp [pos])
    rw [t2, Tm, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, trace_sub,
      trace_smul, z, smul_zero, sub_zero]
  rw [identify 1 (by decide) (by decide), identify 3 (by decide) (by decide),
    first h, third h hd, Matrix.sub_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul,
    trace_sub, trace_sub, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul]
  have est := total h
  rw [triple h] at est
  linarith only [est]

end Transport
end
end LeapsInBounds.Proofs.Reach
