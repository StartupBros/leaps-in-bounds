import LeapsInBounds.Proofs.ThreeSteps.Pentagons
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

/-- The edge out of x does not start a short route to either of its two links. -/
def Away (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :=
    ∀ t ∈ links G x, ¬ G.Adj y t

variable (h : DefE G d 3 3)
include h

lemma away_link (hxy : G.Adj x y) (out : Away G x y)
    (hv : v ∈ links G y) : ¬ G.Adj x v := by
  intro hxv
  obtain ⟨h0, h1⟩ := linked.mp hv
  obtain ⟨cn, rest⟩ := predecessors h (x := y) (y := v) h0
  obtain ⟨w, hw⟩ := card_ne_zero.mp (cn.trans_ne h1)
  obtain ⟨wv, ww, _, -⟩ := rest w hw
  obtain ⟨_, b, yb, bw⟩ := hasMid ww
  have xw : x ≠ w := by rintro rfl; exact dist2 h ww hxy.symm
  have xb : x ≠ b := by rintro rfl; exact triangle h hxv wv.symm bw
  have vb : v ≠ b := by rintro rfl; exact dist2 h h0 yb
  have eb := twice h (road2 hxy yb xb) (road3 hxv wv.symm bw.symm xw vb) (by simp)
  exact out b (linked.mpr ⟨walk2 hxy yb xb, eb⟩) yb

/-- The commutation of the repeat matrix with adjacency gives an edge between links.
If both transfers land on the single spare unit of x, they make a triangle. -/
lemma cross (hx : x ∈ cyc G) (hy : y ∈ cyc G) (hxy : G.Adj x y) :
    ∃ v t, v ∈ links G y ∧ t ∈ links G x ∧ G.Adj v t := by
  obtain ⟨r, _, _, only⟩ := spare h hx
  obtain ⟨v, w, hv, hw, vw, ev, ew, _⟩ := pair_link h hy
  obtain ⟨a, va, ea⟩ := transfer h hxy (ev.trans_ne one_ne_zero)
  obtain ⟨b, wb, eb⟩ := transfer h hxy (ew.trans_ne one_ne_zero)
  rcases only a ea with la | rfl
  · exact ⟨v, a, hv, la, va⟩
  rcases only b eb with lb | rfl
  · exact ⟨w, b, hw, lb, wb⟩
  exact False.elim (triangle h vw wb va)

/-- Each external neighbour on a pentagon forces both three-step routes to the spare.
One starts at this neighbour, the other starts towards a link. -/
lemma external_paths (hx : x ∈ cyc G) (hy : y ∈ cyc G) (hxy : G.Adj x y)
    (out : Away G x y) {r : V}
    (only : ∀ z, defect G 3 x z ≠ 0 → z ∈ links G x ∨ z = r) :
    ∃ a q t, [r,a,y,x] ∈ roads G x r ∧ [r,t,q,x] ∈ roads G x r ∧
      t ∈ links G x ∧ G.Adj q t := by
  obtain ⟨v, t, hv, ht, vt⟩ := cross h hx hy hxy
  obtain ⟨yv, a, ya, av⟩ := hasMid (linked.mp hv).1
  obtain ⟨xt, q, xq, qt⟩ := hasMid (linked.mp ht).1
  have xa : x ≠ a := by rintro rfl; exact away_link h hxy out hv av
  have qv : q ≠ v := by rintro rfl; exact away_link h hxy out hv xq
  have yq : y ≠ q := by rintro rfl; exact out t ht qt
  have p := road3 hxy ya av xa yv
  have s := road3 xq qt vt.symm xt qv
  have neq : [v,a,y,x] ≠ [v,t,q,x] := by simp [yq]
  rcases only v (twice h p s neq) with lv | rfl
  · obtain ⟨xv, b, xb, bv⟩ := hasMid (linked.mp lv).1
    have := two_only h (weight_one h hx lv) p s neq (road2 xb bv xv)
    simp at this
  · exact ⟨a, q, t, p, s, ht, qt⟩

lemma external_unique (hx : x ∈ cyc G)
    (hy : y ∈ cyc G) (hxy : G.Adj x y) (out : Away G x y)
    (hz : z ∈ cyc G) (hxz : G.Adj x z) (out' : Away G x z) : y = z := by
  obtain ⟨r, _, er, only⟩ := spare h hx
  obtain ⟨a, q, t, p, s, ht, qt⟩ := external_paths h hx hy hxy out only
  obtain ⟨b, _, _, p', _⟩ := external_paths h hx hz hxz out' only
  have yq : y ≠ q := by rintro rfl; exact out t ht qt
  have zq : z ≠ q := by rintro rfl; exact out' t ht qt
  have := two_only h er p s (by simp [yq]) p'
  simp [zq] at this
  exact this.2.symm

def inside (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :=
  (G.neighborFinset x) ∩ cyc G

lemma vertex_bound (hx : x ∈ cyc G) : #(inside G x) ≤ 3 := by
  classical
  obtain ⟨a, b, la, lb, _, _, _, rest⟩ := pair_link h hx
  obtain ⟨xa, u, xu, ua⟩ := hasMid (linked.mp la).1
  obtain ⟨xb, v, xv, vb⟩ := hasMid (linked.mp lb).1
  let S := (inside G x).filter (Away G x)
  have one : #S ≤ 1 := by
    refine card_le_one.mpr fun y hy z hz => ?_
    obtain ⟨hy, oy⟩ := mem_filter.mp hy
    obtain ⟨hz, oz⟩ := mem_filter.mp hz
    obtain ⟨hxy, hy⟩ := mem_inter.mp hy
    obtain ⟨hxz, hz⟩ := mem_inter.mp hz
    exact external_unique h hx hy ((G.mem_neighborFinset _ _).mp hxy) oy
      hz ((G.mem_neighborFinset _ _).mp hxz) oz
  have sub : inside G x ⊆ insert u (insert v S) := by
    intro y hy
    by_cases oy : Away G x y
    · exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨hy, oy⟩))
    unfold Away at oy
    push Not at oy
    obtain ⟨t, lt, yt⟩ := oy
    have xy := (G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1
    rcases rest _ lt with rfl | rfl
    · exact mem_insert.mpr (.inl (mid_unique h xy yt xu ua xa))
    · exact mem_insert_of_mem (mem_insert.mpr (.inl (mid_unique h xy yt xv vb xb)))
  have := card_le_card sub
  have := card_insert_le u (insert v S)
  have := card_insert_le v S
  omega

end
end LeapsInBounds.Proofs.ThreeSteps
