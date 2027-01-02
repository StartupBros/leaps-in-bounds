import LeapsInBounds.Proofs.Contact.Basic

/-! Recover the exceptional outside vertex from the first three directions of an endpoint. This proves the endpoint budget used by pinetail-a and weiwenlan. -/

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

def Trail (c x : V) : Prop :=
  ∃ r p q : Fin n, r ≠ p ∧ p ≠ q ∧ fl c r ∈ G.S ∧ fl (fl c r) p ∈ G.S ∧
    fl (fl (fl c r) p) q ∈ G.S ∧ x = fl (fl c p) q

lemma trail_unique {c y : V} (hc : c ∈ G.E0) (h : Trail G c x)
    (g : Trail G c y) : x = y := by
  obtain ⟨r,p,q,rp,pq,hr,hp,hq,rfl⟩ := h
  obtain ⟨i,j,k,ij,jk,hi,hj,hk,rfl⟩ := g
  have he : (inside G c).card = 1 := by
    change G.sDeg c = 1
    rw [G.sDeg_eq_adj,G.deg_eq c (G.E0_sub hc),ite_eq_left hc]
  obtain ⟨u,hu⟩ := card_eq_one.mp he
  have rr : r = u := mem_singleton.mp (hu ▸ (mem_in G).mpr hr : r ∈ ({u} : Finset (Fin n)))
  have ii : i = u := mem_singleton.mp (hu ▸ (mem_in G).mpr hi : i ∈ ({u} : Finset (Fin n)))
  subst i
  subst r
  have eq : p = j := by
    by_contra pj
    exact triple_conflict G hr rp ij pj (by rw [flip_self];exact G.E0_sub hc) hp hj
  subst j
  have eq : q = k := by
    by_contra qk
    exact triple_conflict G hp pq jk qk (by rwa [flip_self]) hq hk
  rw [eq]

def guess (c : V) : V := if h : ∃ x, Trail G c x then Classical.choose h else c

def ticket (x : V) : ℤ := if x ∈ G.E0.image (guess G) then 1 else 0

lemma ticket_pos (x : V) : 0 ≤ ticket G x := by unfold ticket;split <;> omega

lemma ticket_ok {c : V} (hc : c ∈ G.E0) (t : Trail G c x) : ticket G x = 1 := by
  apply ite_eq_left
  apply mem_image.mpr
  refine ⟨c,hc,?_⟩
  have hw : ∃ y, Trail G c y := ⟨x,t⟩
  unfold guess
  rw [dite_eq_left hw]
  exact trail_unique G hc (Classical.choose_spec hw) t

lemma ticket_budget :
    ∑ x ∈ G.Y, ticket G x ≤ if G.isSnake then 2 else 0 := by
  unfold ticket
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have h : (G.Y.filter fun x => x ∈ G.E0.image (guess G)) ⊆ G.E0.image (guess G) :=
    fun _ hx => (mem_filter.mp hx).2
  have hh := (card_le_card h).trans card_image_le
  rw [G.E0_card] at hh
  split at hh <;> simp_all only [ite_true,Bool.false_eq_true,ite_false] <;> omega

lemma base_le (hx : x ∈ G.Y) (hi : i ∈ inside G x) :
    2*base G x i ≤ (G.twoR x : ℤ) := by
  have aux (j : Fin n) (hj : j ∈ (inside G x).erase i) :
      a G (fl (fl x i) j) ≤ base G x j := by
    rw [flip_comm]
    exact single_le_sum (f:=fun l => a G (fl (fl x j) l)) (fun _ _ => a_pos G _) hi
  have h := sum_le_sum aux
  have s := base_sum G hx
  rw [← add_sum_erase _ _ hi] at s
  have e : base G x i = ∑ j ∈ (inside G x).erase i, a G (fl (fl x i) j) := by
    unfold base
    rw [← add_sum_erase _ _ hi,flip_self,zero_Y G hx,zero_add]
  linarith only [h,s,e]

lemma corner_trail {r : Fin n} (hr : fl x r ∈ G.S) (hp : fl x p ∈ G.Y)
    (pq : p ≠ q) (hcr : fl (fl (fl x p) q) r ∈ G.S) (hw : fl (fl x r) p ∈ G.S) :
    Trail G (fl (fl x p) q) x := by
  have rq : r ≠ q := by
    rintro rfl
    rw [flip_self] at hcr
    exact G.mem_Y.mp hp hcr
  refine ⟨r,q,p,rq,pq.symm,hcr,?_,?_,?_⟩
  · rw [flip_comm _ r q,flip_self,flip_comm x p r]
    exact hw
  · rw [flip_comm _ r q,flip_self,flip_comm _ r p,flip_self]
    exact hr
  · rw [flip_self,flip_self]

lemma ticket_corner (hx : x ∈ G.Y) (hpq : p ≠ q) (hk : dirs G x = {p,q})
    (hr : G.twoR x = 2) (he : G.eps1 x = 0) (hc : fl (fl x p) q ∈ G.E0) :
    ticket G x = 1 := by
  have hdeg : (inside G (fl (fl x p) q)).card = 1 := by
    change G.sDeg (fl (fl x p) q) = 1
    rw [G.sDeg_eq_adj,G.deg_eq _ (G.E0_sub hc),ite_eq_left hc]
  obtain ⟨r,hs⟩ := card_eq_one.mp hdeg
  have ht : fl (fl (fl x p) q) r ∈ G.S := (mem_in G).mp (by simp [hs])
  have hp : fl x p ∈ G.Y := (mem_out G).mp (by simp [hk])
  have hq : fl x q ∈ G.Y := (mem_out G).mp (by simp [hk])
  have hri : r ∈ inside G x := by
    rw [mem_in]
    by_contra h
    have t := (mem_out G).mpr (G.mem_Y.mpr h)
    rw [hk,mem_insert,mem_singleton] at t
    rcases t with rfl|rfl
    · rw [flip_comm x r q,flip_self] at ht
      exact G.mem_Y.mp hq ht
    · rw [flip_self] at ht
      exact G.mem_Y.mp hp ht
  have hrS := (mem_in G).mp hri
  have hpos : 0 < side G x r := by
    have ee := single_le_sum (f := fun i => ep G (fl x i)) (fun _ _ => ep_pos G _) hri
    rw [eps_sum,he] at ee
    have h1 := base_le G hx hri
    have h2 := row G hri
    omega
  apply ticket_ok G hc
  unfold side at hpos
  rw [hk,sum_pair hpq] at hpos
  by_cases a1 : fl (fl x r) p ∈ G.S
  · exact corner_trail G hrS hp hpq ht a1
  have a2 : fl (fl x r) q ∈ G.S := by
    by_contra nope
    simp [a,a1,nope] at hpos
  rw [flip_comm x p q] at ht ⊢
  exact corner_trail G hrS hq hpq.symm ht a2

end LeapsInBounds.Proofs.CubeContact
