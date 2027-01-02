import LeapsInBounds.Proofs.ThreeSteps.Window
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

/- Short non-returning walks, written with their endpoint first. -/
def roads (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :=
  (nbwLE G x 3).filter fun l => l.headD x = y

lemma line1 (hxy : G.Adj x y) : [y,x] ∈ nbw G x 1 := by
  exact mem_nbw_succ.mpr ⟨y, [x], rfl, mem_nbw_zero.mpr rfl, hxy, by simp⟩

lemma line2 (hxy : G.Adj x y) (hyz : G.Adj y z) (hxz : x ≠ z) :
    [z,y,x] ∈ nbw G x 2 :=
  mem_nbw_succ.mpr ⟨z, [y,x], rfl, line1 hxy, hyz, by simp [Ne.symm hxz]⟩

lemma road2 (hxy : G.Adj x y) (hyz : G.Adj y z) (hxz : x ≠ z) :
    [z,y,x] ∈ roads G x z :=
  mem_filter.mpr ⟨mem_nbwLE (line2 hxy hyz hxz) (by decide), rfl⟩

lemma road3 (hxy : G.Adj x y) (hyz : G.Adj y z) (hzw : G.Adj z w)
    (hxz : x ≠ z) (hyw : y ≠ w) :
    [w,z,y,x] ∈ roads G x w := by
  have p : [w,z,y,x] ∈ nbw G x 3 :=
    mem_nbw_succ.mpr ⟨w, [z,y,x], rfl, line2 hxy hyz hxz, hzw, by simp [Ne.symm hyw]⟩
  exact mem_filter.mpr ⟨mem_nbwLE p (by decide), rfl⟩

lemma hasMid (p : walkNum G 2 x z ≠ 0) :
    x ≠ z ∧ ∃ y, G.Adj x y ∧ G.Adj y z := by
  obtain ⟨l, hl⟩ := card_ne_zero.mp p
  obtain ⟨hl, e⟩ := mem_filter.mp hl
  obtain ⟨u, t, rfl, ht, h1, h2⟩ := mem_nbw_succ.mp hl
  obtain ⟨y, k, rfl, hk, h3, -⟩ := mem_nbw_succ.mp ht
  obtain rfl := mem_nbw_zero.mp hk
  change u = z at e
  subst u
  exact ⟨by simpa [ne_comm] using h2, y, h3, h1⟩

lemma walk2 (hxy : G.Adj x y) (hyz : G.Adj y z) (hxz : x ≠ z) :
    walkNum G 2 x z ≠ 0 :=
  card_ne_zero.mpr ⟨_, mem_filter.mpr ⟨line2 hxy hyz hxz, rfl⟩⟩

variable {e : ℕ} (h : DefE G d 3 e)
include h

lemma triangle (hxy : G.Adj x y) (hyz : G.Adj y z) : ¬ G.Adj x z := by
  intro hxz
  have := h.unique x (mem_nbwLE (line1 hxz) (by decide))
    (mem_nbwLE (line2 hxy hyz hxz.ne) (by decide)) rfl
  simp at this

lemma dist2 (p : walkNum G 2 x z ≠ 0) : ¬ G.Adj x z := by
  obtain ⟨_, y, a, b⟩ := hasMid p
  exact triangle h a b

lemma mid_unique (hxy : G.Adj x y) (hyz : G.Adj y z) (hxa : G.Adj x a)
    (haz : G.Adj a z) (hxz : x ≠ z) : y = a := by
  have := h.unique x (mem_nbwLE (line2 hxy hyz hxz) (by decide))
    (mem_nbwLE (line2 hxa haz hxz) (by decide)) rfl
  simpa using this

lemma nroads (x z : V) : #(roads G x z) = defect G 3 x z + 1 :=
  h.toReg.mult_eq_defect_add_one x z

lemma twice {l m : List V} (hl : l ∈ roads G x z) (hm : m ∈ roads G x z)
    (hne : l ≠ m) : defect G 3 x z ≠ 0 := by
  have sub : ({l,m} : Finset (List V)) ⊆ roads G x z := by
    intro w hw
    rcases mem_insert.mp hw with rfl | hw
    · exact hl
    · rwa [mem_singleton.mp hw]
  have := card_le_card sub
  rw [card_pair hne, nroads h] at this
  omega

lemma two_only {l m k : List V} (hz : defect G 3 x z = 1)
    (hl : l ∈ roads G x z) (hm : m ∈ roads G x z)
    (hne : l ≠ m) (hk : k ∈ roads G x z) : k = l ∨ k = m := by
  have sub : ({l,m} : Finset (List V)) ⊆ roads G x z := by
    intro w hw
    rcases mem_insert.mp hw with rfl | hw
    · exact hl
    · rwa [mem_singleton.mp hw]
  have eq := eq_of_subset_of_card_le sub (by rw [card_pair hne, nroads h, hz])
  rw [← eq] at hk
  simpa using hk

lemma transfer (hxy : G.Adj x y) (hyz : defect G 3 y z ≠ 0) :
    ∃ t, G.Adj z t ∧ defect G 3 x t ≠ 0 := by
  have com : ∑ v ∈ G.neighborFinset x, defect G 3 v z =
      ∑ w ∈ G.neighborFinset z, defect G 3 x w := by
    have key := mult_commute (G := G) h.regular 3 x z
    simp only [h.toReg.mult_eq_defect_add_one, sum_add_distrib, sum_const, smul_eq_mul, mul_one,
      card_neighborFinset_eq_degree, h.regular.degree_eq] at key
    omega
  by_contra! bad
  have eq : ∑ w ∈ G.neighborFinset z, defect G 3 x w = 0 :=
    sum_eq_zero fun w hw => bad w ((G.mem_neighborFinset _ _).mp hw)
  have := single_le_sum (f := fun v => defect G 3 v z) (fun _ _ => Nat.zero_le _)
    ((G.mem_neighborFinset _ _).mpr hxy)
  rw [com, eq] at this
  omega

end
end LeapsInBounds.Proofs.ThreeSteps
