import LeapsInBounds.Proofs.Contact.Basic

/-! Transfer ordered three-edge segments between adjacent outside vertices. -/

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

def give (x : V) (p : Fin n) : ℤ :=
  ∑ i ∈ inside G x, a G (fl (fl x i) p) * base G x i

def sent (x : V) : ℤ := ∑ i ∈ inside G x, side G x i * base G x i
def received (x : V) : ℤ := ∑ p ∈ dirs G x, give G (fl x p) p

lemma received_pos (x : V) : 0 ≤ received G x :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (a_pos G _) (base_pos G _ _)

lemma sent_le (hx : x ∈ G.Y) : sent G x ≤ (G.twoR x : ℤ) := by
  rw [← base_sum G hx]
  refine sum_le_sum fun i hi => ?_
  have h := row G hi
  have a1 := base_pos G x i
  have a2 := ep_pos G (fl x i)
  by_cases hb : base G x i = 0
  · simp [hb]
  exact mul_le_of_le_one_left a1 (by omega)

lemma conserve :
    ∑ x ∈ G.Y, received G x = ∑ x ∈ G.Y, sent G x := by
  unfold received
  rw [← rev G (give G)]
  refine sum_congr rfl fun x _ => ?_
  unfold give sent side
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_mul]

/-- x and x+p are outside. At x+p the two neighbors in directions i,q
and the corner between them are occupied. The next step in direction p
reaches x+i. -/
def linkCount (x : V) (i p q : Fin n) : ℤ :=
  a G (fl (fl x p) i) * (a G (fl (fl x p) q) * a G (fl (fl (fl x p) i) q))

lemma link_pos (x : V) (i p q : Fin n) : 0 ≤ linkCount G x i p q :=
  mul_nonneg (a_pos G _) (mul_nonneg (a_pos G _) (a_pos G _))

lemma link_row (x : V) (i p : Fin n) :
    ∑ q ∈ dirs G x, linkCount G x i p q ≤
      a G (fl (fl x p) i) * base G (fl x p) i := by
  apply le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ (dirs G x))
    (fun q _ _ => link_pos G x i p q))
  apply le_of_eq
  unfold linkCount base inside
  rw [← mul_sum,sum_filter]
  congr 1
  refine sum_congr rfl fun q _ => ?_
  by_cases h : fl (fl x p) q ∈ G.S <;> simp [a,h]

lemma per_edge (x : V) (p : Fin n) :
    (∑ i ∈ inside G x, ∑ q ∈ dirs G x, linkCount G x i p q) ≤ give G (fl x p) p := by
  refine (sum_le_sum fun i _ => link_row G x i p).trans (le_of_eq ?_)
  unfold give inside
  rw [sum_filter,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  rw [flip_comm (fl x p) i p,flip_self]
  by_cases h : fl x i ∈ G.S <;> by_cases j : fl (fl x p) i ∈ G.S <;> simp [a,h,j]

lemma link_bound (x : V) :
    (∑ i ∈ inside G x, ∑ p ∈ dirs G x, ∑ q ∈ dirs G x, linkCount G x i p q)
      ≤ received G x := by
  rw [sum_comm]
  exact sum_le_sum fun p _ => per_edge G x p

end LeapsInBounds.Proofs.CubeContact
