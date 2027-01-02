import LeapsInBounds.Proofs.Reach.Allocate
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

omit [DecidableEq V] in
lemma flip (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → V → ℕ) :
    ∑ x, ∑ u ∈ G.neighborFinset x, f x u =
    ∑ u, ∑ x ∈ G.neighborFinset u, f x u := by
  have eq (x : V) : G.neighborFinset x = univ.filter (G.Adj x) := by ext; simp
  simp only [eq, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun u _ => ?_
  simp only [@adj_comm V G u x]

variable (h : DefE G (d+1) (m+3) e)
include h

lemma packed (v : V) :
    ∑ u, (defect G (m+3) u v + 1) * (defect G (m+3) u v * (defect G (m+3) u v - 1)) ≤
      ∑ x, partner_sum G m x v := by
  let f := fun u => defect G (m+3) u v * (defect G (m+3) u v - 1)
  calc
    _ = ∑ u, ∑ x ∈ G.neighborFinset u, (if Near G m x v then f u else 0) := by
      refine sum_congr rfl fun u _ => ?_
      rw [← sum_filter, sum_const, smul_eq_mul]
      by_cases k : defect G (m+3) u v = 0
      · simp [f,k]
      change _ = #(via G m u v) * f u
      rw [via_size h (off h k)]
    _ = ∑ x, ∑ u ∈ G.neighborFinset x, (if Near G m x v then f u else 0) :=
      flip G (fun u x => if Near G m x v then f u else 0)
    _ ≤ _ := by
      refine sum_le_sum fun x _ => ?_
      by_cases p : Near G m x v
      · simpa [p,f] using partners h p
      · simp [p]

theorem all_packed :
    3 * ∑ u, ∑ v, defect G (m+3) u v * (defect G (m+3) u v - 1) ≤
      ∑ x, ∑ v, partner_sum G m x v := by
  have est := sum_le_sum (s := univ) fun v _ => packed h v
  rw [sum_comm] at est
  rw [sum_comm (f := fun v x => partner_sum G m x v)] at est
  simp only [mul_sum]
  refine le_trans (sum_le_sum fun u _ => sum_le_sum fun v _ => ?_) est
  by_cases ge : 2 ≤ defect G (m+3) u v
  · exact Nat.mul_le_mul_right _ (by omega)
  rw [Nat.sub_eq_zero_of_le (by omega : defect G (m+3) u v ≤ 1)]
  simp

omit h in
lemma pair_total (x v : V) :
    partner_sum G m x v + ∑ y ∈ G.neighborFinset v, defect G (m+3) x y * defect G (m+3) x y =
    (∑ y ∈ G.neighborFinset v, defect G (m+3) x y) * ∑ y ∈ G.neighborFinset v, defect G (m+3) x y := by
  rw [partner_sum, ← sum_add_distrib, sum_mul]
  refine sum_congr rfl fun y hy => ?_
  rw [← mul_add, others, sum_erase_add _ _ hy]

lemma complete_pairs :
    (∑ x, ∑ v, partner_sum G m x v) + (d+1) * ∑ x, ∑ y, defect G (m+3) x y * defect G (m+3) x y =
    ∑ x, ∑ v, (∑ y ∈ G.neighborFinset v, defect G (m+3) x y) * ∑ y ∈ G.neighborFinset v, defect G (m+3) x y := by
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  have scale :
      ∑ v, ∑ y ∈ G.neighborFinset v, defect G (m+3) x y * defect G (m+3) x y =
      (d+1) * ∑ y, defect G (m+3) x y * defect G (m+3) x y := by
    rw [flip G (fun _ y => defect G (m+3) x y * defect G (m+3) x y)]
    simp [h.regular.degree_eq,mul_sum]
  rw [← scale, ← sum_add_distrib]
  exact sum_congr rfl fun v _ => pair_total (m := m) x v

end Pairs
end
end LeapsInBounds.Proofs.Reach
