import LeapsInBounds.Proofs.Reach.Local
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

/- Interchange the two ends of ordered edges. -/
omit [DecidableEq V] in
lemma flip (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → V → ℝ) :
    ∑ x, ∑ u ∈ G.neighborFinset x, f x u =
    ∑ u, ∑ x ∈ G.neighborFinset u, f x u := by
  have eq (x : V) : G.neighborFinset x = univ.filter (G.Adj x) := by ext; simp
  simp only [eq, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun u _ => ?_
  simp only [@adj_comm V G u x]

variable (h : DefE G d (m+3) e)
include h

omit [DecidableEq V] in
lemma row_adj (f : V → ℝ) :
    ∑ x, ∑ _u ∈ G.neighborFinset x, f x = d * ∑ x, f x := by
  simp [h.regular.degree_eq, mul_sum]

omit [DecidableEq V] in
lemma col_adj (f : V → ℝ) :
    ∑ x, ∑ u ∈ G.neighborFinset x, f u = d * ∑ u, f u := by
  rw [flip G (fun _ u => f u)]
  exact row_adj h f

lemma meeting (a b : V) : ∑ x, meet G m x a b = d * (B * B) a b := by
  unfold meet
  rw [col_adj h (fun u => B u a * B u b), Matrix.mul_apply]
  exact congrArg ((d : ℝ) * ·) (sum_congr rfl fun u _ => by rw [def_symm u a])

lemma paid (hab : G.Adj a b) :
    ∑ x, (B x a + B x b) * meet G m x a b ≤ e * (B * B) a b := by
  unfold meet
  simp only [mul_sum]
  rw [flip G (fun x u => (B x a + B x b) * (B u a * B u b)), Matrix.mul_apply, mul_sum]
  refine sum_le_sum fun u _ => ?_
  rw [← sum_mul, def_symm u a]
  exact mul_le_mul_of_nonneg_right (cost h hab u) (mul_nonneg (def_nonneg a u) (def_nonneg u b))

lemma leading (a b : V) :
    ∑ x, (L x a - B x b) * (L x b - B x a) =
    (L * L) a b - (L * B) a a - (L * B) b b + (B * B) a b := by
  have split (x : V) : (L x a - B x b) * (L x b - B x a) =
      L a x * L x b - L a x * B x a - L b x * B x b + B a x * B x b := by
    rw [symL h a x, symL h b x, def_symm a x]
    ring
  simp only [split, sum_add_distrib, sum_sub_distrib]
  rfl

/-- The key inequality holds for each edge separately. -/
lemma edge (hab : G.Adj a b) :
    ((d : ℝ) - e - 1) * (B * B) a b + (L * B) a a + (L * B) b b ≤ (L * L) a b := by
  have est := sum_le_sum (s := univ) fun x _ => local_estimate h hab x
  rw [meeting h, sum_add_distrib, leading h] at est
  linarith only [est, paid h hab]

end Transport
end
end LeapsInBounds.Proofs.Reach
