import LeapsInBounds.Proofs.Contact.Reversal

/-! Count contacts with next direction in the occupied part of the neighborhood. -/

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

/-- An occupied corner in directions p,q and its occupied neighbor in
direction i. -/
def touch (x : V) (i p q : Fin n) : ℤ :=
  a G (fl (fl x p) q) * a G (fl (fl (fl x p) q) i)

def miss (x : V) (i p : Fin n) : ℤ := 1 - a G (fl (fl x i) p)
def both (x : V) (i p q : Fin n) : ℤ :=
  if q = p then 0 else miss G x i p * miss G x i q

lemma touch_le (hx : x ∈ G.Y) (i p q : Fin n) :
    touch G x i p q ≤ both G x i p q + linkCount G x i p q + linkCount G x i q p := by
  by_cases h : q = p
  · subst q
    simp only [touch,both,flip_self,zero_Y G hx,zero_mul,ite_true,zero_add]
    exact add_nonneg (link_pos G _ _ _ _) (link_pos G _ _ _ _)
  unfold touch both miss linkCount
  rw [ite_eq_right h,flip_comm x i p,flip_comm x i q,flip_comm x q p,
      flip_comm (fl x p) i q,flip_comm (fl x q) i p,flip_comm x q p]
  have h1 := a_pos G (fl (fl x p) i)
  have h2 := a_max G (fl (fl x p) i)
  have h3 := a_pos G (fl (fl x q) i)
  have h4 := a_max G (fl (fl x q) i)
  have h5 := a_max G (fl (fl x p) q)
  have h6 := a_max G (fl (fl (fl x p) q) i)
  have h7 := a_pos G (fl (fl x p) q)
  have h8 := a_pos G (fl (fl (fl x p) q) i)
  have r := mul_nonneg h7 h8
  have t := (mul_le_of_le_one_left h8 h5).trans h6
  rcases (show a G (fl (fl x p) i) = 0 ∨ a G (fl (fl x p) i) = 1 by omega) with v|v <;>
    rcases (show a G (fl (fl x q) i) = 0 ∨ a G (fl (fl x q) i) = 1 by omega) with w|w <;>
    simp only [v,w,zero_mul,one_mul,mul_zero,sub_zero,sub_self,add_zero,zero_add] <;> omega

lemma miss_sum (x : V) (i : Fin n) :
    ∑ p ∈ dirs G x, miss G x i p = (G.yDeg x : ℤ) - side G x i := by
  unfold miss side
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
  rfl

lemma both_sum (x : V) (i : Fin n) :
    (∑ p ∈ dirs G x, ∑ q ∈ dirs G x, both G x i p q) =
      ((G.yDeg x : ℤ)-side G x i)*((G.yDeg x : ℤ)-side G x i-1) := by
  have one (p : Fin n) (hp : p ∈ dirs G x) :
      ∑ q ∈ dirs G x, both G x i p q =
        miss G x i p * ((G.yDeg x : ℤ)-side G x i-1) := by
    have aux (q : Fin n) : both G x i p q =
        miss G x i p * (miss G x i q - if q = p then 1 else 0) := by
      by_cases h : q = p
      · subst q
        by_cases a : fl (fl x i) p ∈ G.S <;> simp [both,miss,CubeContact.a,a]
      · simp [both,h]
    rw [sum_congr rfl (fun q _ => aux q),← mul_sum,sum_sub_distrib,miss_sum,
        sum_ite_eq',ite_eq_left hp]
  rw [sum_congr rfl one,← sum_mul,miss_sum]

lemma row_algebra (k b m e : ℤ) (hb : 0 ≤ b) (hm : 0 ≤ m)
    (he : 0 ≤ e) (h1 : e ≤ 1) (h : b+m+e=2) :
    (k-m)*(k-m-1)+2*(m*b) ≤ (k-2)*(k-3)+2*(k-2)*(b+e)+2*b := by
  rw [show b+e=2-m by omega]
  rcases (show m=0 ∨ m=1 ∨ m=2 by omega) with v|v|v <;> subst m <;> linarith

def cost (x : V) : ℤ :=
  ((G.yDeg x : ℤ)-2)*((G.yDeg x : ℤ)-3)*G.sDeg x +
    2*((G.yDeg x : ℤ)-2)*((G.twoR x : ℤ)+G.eps1 x)

lemma both_budget (hx : x ∈ G.Y) :
    (∑ i ∈ inside G x, ∑ p ∈ dirs G x, ∑ q ∈ dirs G x, both G x i p q)
       + 2*sent G x ≤ cost G x + 2*(G.twoR x : ℤ) := by
  let k : ℤ := G.yDeg x
  have h := sum_le_sum (s := inside G x) (fun i hi =>
    row_algebra k (base G x i) (side G x i) (ep G (fl x i)) (base_pos G _ _)
      (side_pos G _ _) (ep_pos G _) (ep_max G _) (row G hi))
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,base_sum G hx,eps_sum] at h
  simp only [both_sum,sent,cost]
  rw [show (inside G x).card = G.sDeg x from rfl] at h
  dsimp only [k] at h
  linarith only [h]

def insideTotal (x : V) : ℤ :=
  ∑ i ∈ inside G x, ∑ p ∈ dirs G x, ∑ q ∈ dirs G x, touch G x i p q

lemma inside_bound (hx : x ∈ G.Y) :
    insideTotal G x + 2*sent G x ≤ cost G x + 2*(G.twoR x : ℤ) + 2*received G x := by
  have one (i : Fin n) :
      (∑ p ∈ dirs G x, ∑ q ∈ dirs G x, touch G x i p q) ≤
        (∑ p ∈ dirs G x, ∑ q ∈ dirs G x, both G x i p q) +
        2*(∑ p ∈ dirs G x, ∑ q ∈ dirs G x, linkCount G x i p q) := by
    have h := sum_le_sum (s := dirs G x) fun p _ =>
      sum_le_sum (s := dirs G x) fun q _ => touch_le G hx i p q
    simp only [sum_add_distrib] at h
    rw [sum_comm (f := fun p q => linkCount G x i q p)] at h
    linarith only [h]
  have t := sum_le_sum (s := inside G x) fun i _ => one i
  rw [sum_add_distrib,← mul_sum] at t
  unfold insideTotal
  linarith only [t,both_budget G hx,link_bound G x]

end LeapsInBounds.Proofs.CubeContact
