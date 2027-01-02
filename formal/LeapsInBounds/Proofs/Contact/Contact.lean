import LeapsInBounds.Proofs.Contact.Outer
import LeapsInBounds.Proofs.Contact.Ends

/-! A global bound for demands of occupied fourth corners at outside vertices. -/

open Finset
open LeapsInBounds.Proofs.HypercubeShell
open LeapsInBounds.Proofs.CubeFace
local notation "fl" => LeapsInBounds.Proofs.HypercubeShell.flip
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
noncomputable section
namespace LeapsInBounds.Proofs.CubeContact

variable {n : ℕ} (G : CubeSubgraph n) {x : Fin n → Bool} {i j p q : Fin n}
local notation "V" => Fin n → Bool

lemma all_touches (hx : x ∈ G.Y) :
    2*((G.yDeg x : ℤ)*((G.yDeg x : ℤ)-1) - phiSum G x) =
      endPairs G x + insideTotal G x + outsideTotal G x := by
  have ct (p q : Fin n) :
      2*a G (fl (fl x p) q) = ep G (fl (fl x p) q) + ∑ i : Fin n, touch G x i p q := by
    unfold touch
    rw [← mul_sum,degree_num]
    by_cases h : fl (fl x p) q ∈ G.S
    · rw [show a G (fl (fl x p) q)=1 from ite_eq_left h]
      linarith only [card_two G h]
    · rw [zero_Y G (G.mem_Y.mpr h),ep_zero G (G.mem_Y.mpr h)]
      ring
  rw [← count_inside_pairs G hx,add_assoc]
  unfold endPairs insideTotal outsideTotal
  rw [partition G x (fun i => ∑ p ∈ dirs G x, ∑ q ∈ dirs G x, touch G x i p q)]
  rw [sum_comm (s:=univ),mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_comm (s:=univ),mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun q _ => ct p q

/-- Twice the number of required contacts left after the elementary
per-vertex deductions. The truncation at zero matters for sparse shells. -/
def need (k s r e f : ℤ) : ℤ :=
  if k < 2 then 0 else max 0
    (2*k*(k-1)-2*(k-1)*f-(k-2)*(k-3)*s-2*(k-2)*(r+e))

def demand (x : V) : ℤ :=
  need (G.yDeg x) (G.sDeg x) (G.twoR x) (G.eps1 x) (phiSum G x)

lemma demand_bound (hx : x ∈ G.Y) :
    demand G x + 2*sent G x ≤ 2*(G.twoR x : ℤ) + endPairs G x + 2*received G x := by
  have z : 0 + 2*sent G x ≤ 2*(G.twoR x : ℤ) + endPairs G x + 2*received G x := by
    linarith only [sent_le G hx,end_nonneg G x,received_pos G x]
  unfold demand need
  split
  · exact z
  rw [← max_add_add_right]
  refine max_le z ?_
  have h := inside_bound G hx
  unfold cost at h
  linarith only [h,all_touches G hx,outside_bound G hx]

lemma demand_total (hn : 2 ≤ n) (h4 : 4 < G.S.card) :
    ∑ x ∈ G.Y, demand G x ≤ 4*(G.S.card : ℤ) +
      (if G.isSnake then 2*((n-1 : ℕ) : ℤ)*((n-2 : ℕ) : ℤ) - 8 else 0) := by
  have h := sum_le_sum (s := G.Y) fun _ hx => demand_bound G hx
  simp only [sum_add_distrib,← mul_sum,conserve] at h
  have z : (∑ x ∈ G.Y, (G.twoR x : ℤ)) = 2*(G.S.card : ℤ) -
      (if G.isSnake then 4 else 0) := by
    rw [← Nat.cast_sum,G.sum_twoR_Y h4]
    split <;> omega
  have e := end_budget G hn
  split_ifs at z e ⊢ <;> linarith only [z,h,e]

end LeapsInBounds.Proofs.CubeContact
