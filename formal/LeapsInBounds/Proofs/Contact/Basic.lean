import LeapsInBounds.Proofs.Shell.Count

/-! Incidences from an outside vertex into the path or cycle. -/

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

abbrev inside (x : V) := univ.filter fun i : Fin n => fl x i ∈ G.S

lemma mem_in : i ∈ inside G x ↔ fl x i ∈ G.S := by simp [inside]

lemma mem_out : i ∈ dirs G x ↔ fl x i ∈ G.Y := by simp [dirs]

lemma partition (x : V) (f : Fin n → ℤ) :
    (∑ i ∈ inside G x, f i) + ∑ i ∈ dirs G x, f i = ∑ i, f i := by
  rw [← sum_union, show inside G x ∪ dirs G x = univ by
      ext i; by_cases h : fl x i ∈ G.S <;> simp [G.mem_Y,h]]
  exact disjoint_left.mpr fun i hi ho => G.mem_Y.mp ((mem_out G).mp ho) ((mem_in G).mp hi)

/-- All incidence and cost functions in this argument are integer-valued. -/
def a (x : V) : ℤ := if x ∈ G.S then 1 else 0
def ep (x : V) : ℤ := if x ∈ G.E0 then 1 else 0

lemma a_pos (x : V) : 0 ≤ a G x := by unfold a;split <;> omega
lemma a_max (x : V) : a G x ≤ 1 := by unfold a;split <;> omega
lemma ep_pos (x : V) : 0 ≤ ep G x := by unfold ep;split <;> omega
lemma ep_max (x : V) : ep G x ≤ 1 := by unfold ep;split <;> omega
lemma zero_Y (hx : x ∈ G.Y) : a G x = 0 := ite_eq_right (G.mem_Y.mp hx)
lemma ep_zero (hx : x ∈ G.Y) : ep G x = 0 :=
  ite_eq_right fun he => G.mem_Y.mp hx (G.E0_sub he)

lemma degree_num (x : V) : ∑ i, a G (fl x i) = (G.sDeg x : ℤ) := by
  simp only [a,CubeSubgraph.sDeg,card_filter]
  push_cast
  rfl

lemma card_two (hx : x ∈ G.S) : (G.sDeg x : ℤ) + ep G x = 2 := by
  rw [G.sDeg_eq_adj,G.deg_eq _ hx]
  unfold ep
  split <;> simp

/-- At x+i in S, split the occupied directions by which side they come
from at x. The first term counts ordered squares through x with three
occupied vertices. -/
def base (x : V) (i : Fin n) : ℤ := ∑ j ∈ inside G x, a G (fl (fl x i) j)
def side (x : V) (i : Fin n) : ℤ := ∑ j ∈ dirs G x, a G (fl (fl x i) j)

lemma base_pos (x : V) (i : Fin n) : 0 ≤ base G x i :=
  sum_nonneg fun _ _ => a_pos G _
lemma side_pos (x : V) (i : Fin n) : 0 ≤ side G x i :=
  sum_nonneg fun _ _ => a_pos G _

lemma row (hi : i ∈ inside G x) :
    base G x i + side G x i + ep G (fl x i) = 2 := by
  unfold base side
  rw [partition G x (fun j => a G (fl (fl x i) j)),degree_num]
  exact card_two G ((mem_in G).mp hi)

lemma eps_sum (x : V) : ∑ i ∈ inside G x, ep G (fl x i) = (G.eps1 x : ℤ) := by
  have t := partition G x (fun i => ep G (fl x i))
  have z : ∑ i ∈ dirs G x, ep G (fl x i) = 0 :=
    sum_eq_zero fun i hi => ep_zero G ((mem_out G).mp hi)
  rw [z,add_zero] at t
  rw [t]
  simp only [ep,CubeSubgraph.eps1,card_filter]
  push_cast
  rfl

lemma base_sum (hx : x ∈ G.Y) :
    ∑ i ∈ inside G x, base G x i = (G.twoR x : ℤ) := by
  unfold CubeSubgraph.twoR
  rw [card_filter,Fintype.sum_prod_type]
  push_cast
  rw [show inside G x = univ.filter (fun i => fl x i ∈ G.S) from rfl, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  split_ifs with hi
  · unfold base inside
    rw [sum_filter]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : i = j
    · subst j
      simp [a,flip_self,G.mem_Y.mp hx]
    by_cases hj : fl x j ∈ G.S <;> simp [a,hi,hj,h]
  · simp [hi]

def phiSum (x : V) : ℤ := ∑ i ∈ dirs G x, (G.phi x i : ℤ)
def blank (x : V) (p q : Fin n) : ℤ :=
  if q ≠ p ∧ fl (fl x p) q ∈ G.Y then 1 else 0

lemma blank_pos (x : V) (p q : Fin n) : 0 ≤ blank G x p q := by unfold blank;split <;> omega

lemma phi_row (x : V) (i : Fin n) :
    ∑ j ∈ dirs G x, blank G x i j = (G.phi x i : ℤ) := by
  unfold CubeSubgraph.phi dirs
  rw [card_filter,sum_filter]
  push_cast
  apply sum_congr rfl
  intro j _
  by_cases h : fl x j ∈ G.Y <;> simp [blank,h]

lemma count_inside_pairs (hx : x ∈ G.Y) :
    (∑ p ∈ dirs G x, ∑ q ∈ dirs G x, a G (fl (fl x p) q)) =
      (G.yDeg x : ℤ)*((G.yDeg x : ℤ)-1) - phiSum G x := by
  have row' (p : Fin n) (hp : p ∈ dirs G x) :
      (∑ q ∈ dirs G x, a G (fl (fl x p) q)) =
        ((G.yDeg x : ℤ)-1) - (G.phi x p : ℤ) := by
    have h : ∀ q : Fin n, a G (fl (fl x p) q) + blank G x p q =
        1 - (if q = p then (1 : ℤ) else 0) := by
      intro q
      by_cases v : q = p
      · subst q; simp [flip_self,blank,zero_Y G hx]
      by_cases s : fl (fl x p) q ∈ G.S <;> simp [a,blank,G.mem_Y,v,s]
    have hz := sum_congr (s₁:=dirs G x) rfl fun q _ => h q
    rw [sum_add_distrib,phi_row,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,
        sum_ite_eq',ite_eq_left hp] at hz
    change _ + _ = (G.yDeg x : ℤ)-1 at hz
    omega
  rw [sum_congr rfl row',sum_sub_distrib,sum_const,nsmul_eq_mul]
  rfl

end LeapsInBounds.Proofs.CubeContact
