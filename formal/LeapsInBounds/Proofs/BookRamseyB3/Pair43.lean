module

public import LeapsInBounds.Proofs.BookRamseyB3.Star43

@[expose] public section

/-! In a tile, two opposite pages share exactly the corner on their
common side of the picture and five of the seven outside points.
In particular their two omissions are different. -/
namespace LeapsInBounds.Proofs.BookRamseyB3.At43
open Finset
open LeapsInBounds.Proofs.BookRamseyWeighted

variable {A : Mat} {x i j k p q u v z : V}
set_option maxHeartbeats 2000000

def Out (A : Mat) (x i j z : V) : Prop := A x z = 0 ∧ A i z = 0 ∧ A j z = 0

instance (A : Mat) (x i j z : V) : Decidable (Out A x i j z) := by unfold Out; infer_instance

def exterior (A : Mat) (x i j : V) := univ.filter fun z => Out A x i j z

theorem Out.rot (t : Out A x i j z) : Out A i j x z := ⟨t.2.1,t.2.2,t.1⟩
theorem Out.flip (t : Out A x i j z) : Out A x j i z := ⟨t.1,t.2.2,t.2.1⟩

structure Joined (A : Mat) (x i j p q : V) : Prop where
  full : Full A p q
  seen : ∀ z, x ≠ z → A p z = 1 → A q z = 1 → Out A x i j z
  cover : ∀ z, Out A x i j z → A p z = 1 ∨ A q z = 1

namespace Tile

theorem count (f : Tile A x i j) (h : Avoiding 2 19 A) :
    (exterior A x i j).card = 7 := by
  have eq : exterior A x i j = Series.outside A x i j := by
    apply Finset.ext
    intro z
    unfold exterior
    rw [mem_filter, and_iff_right (mem_univ z)]
    simp only [Out,Series.outside,mem_inter,mem_blueNeighbors,mem_blueCommon]
    constructor
    · rintro ⟨a,b,c⟩
      exact ⟨⟨fun e => by subst z; rw [h.symm,f.face.ki] at a; contradiction,c⟩,
        ⟨fun e => by subst z; rw [h.symm,f.face.ij] at b; contradiction,a⟩,
        ⟨fun e => by subst z; rw [f.face.ij] at a; contradiction,b⟩⟩
    rintro ⟨⟨_,c⟩,⟨_,a⟩,⟨_,b⟩⟩
    exact ⟨a,b,c⟩
  rw [eq]
  have t := f.face.out h
  rw [f.x,f.y,f.z,f.a,f.b,f.c] at t
  norm_num [V] at t
  omega

theorem unique_miss (f : Tile A x i j) (h : Avoiding 2 19 A) (o : Other A x i j p) :
    ∃! z, Out A x i j z ∧ A p z = 0 := by
  have m := (f.cross h o).2.2
  unfold Series.missed Diamond.miss at m
  rw [sum_boole] at m
  obtain ⟨y,e⟩ := card_eq_one.mp (show
      (univ.filter fun z => A x z = 0 ∧ A i z = 0 ∧ A j z = 0 ∧ A p z = 0).card = 1 by omega)
  have iff (z : V) : Out A x i j z ∧ A p z = 0 ↔ z = y := by
    have eq : z = y ↔ z ∈ ({y} : Finset V) := mem_singleton.symm
    rw [eq,← e]
    simp [Out,and_assoc]
  exact ⟨y,(iff y).mpr rfl,fun z hz => (iff z).mp hz⟩

theorem pair (f : Tile A x i j) (h : Avoiding 2 19 A)
    (o : Other A x i j p) (v : Other A x j i q) : Joined A x i j p q := by
  obtain ⟨t,_,m⟩ := f.cross h o
  obtain ⟨s,_,n⟩ := (f.flip h).cross h v
  have ne : p ≠ q := by
    rintro rfl
    exact f.face.empty p o.xp o.ip v.ip
  let d := fun z => (if z=x then (1:ℤ) else 0) + (if Out A x i j z then 1 else 0)
  let g := fun z => A p z * A q z + Diamond.miss A x i j p z + Diamond.miss A x j i q z
  have le (z : V) : d z ≤ g z := by
    unfold d g
    by_cases e : z=x
    · subst z
      have no : ¬ Out A x i j x := by
        intro l; have := l.2.1; rw [h.symm,f.face.ij] at this; contradiction
      rw [ite_eq_left rfl,ite_eq_right no,h.symm p x,h.symm q x,o.xp,v.xp]
      have := Diamond.miss_nn A x i j p x
      have := Diamond.miss_nn A x j i q x
      omega
    rw [ite_eq_right e,zero_add]
    by_cases r : Out A x i j z
    · rcases h.binary p z with a|a <;> rcases h.binary q z with b|b <;>
        norm_num [r,Diamond.miss,r.1,r.2.1,r.2.2,a,b]
    rw [ite_eq_right r]
    have := Diamond.miss_nn A x i j p z
    have := Diamond.miss_nn A x j i q z
    rcases h.binary p z with a|a <;> rcases h.binary q z with b|b <;> rw [a,b] <;> omega
  have ct : (∑ z, d z) = 8 := by
    have d7 := f.count h
    unfold exterior at d7
    unfold d
    rw [sum_add_distrib,sum_ite_eq',sum_boole]
    simp [d7]
  have cg : (∑ z, g z) = common A p q + 1 + 1 := by
    unfold g
    rw [sum_add_distrib,sum_add_distrib,← Diamond.cross h]
    unfold Series.missed at m n
    rw [m,n]
  have tot := sum_le_sum (s:=univ) fun z _ => le z
  rw [ct,cg] at tot
  have mx := cap h t.z s.z ne
  have eq (z : V) : g z = d z := by
    by_contra! bad
    have lt : d z < g z := lt_of_le_of_ne (le z) (Ne.symm bad)
    have := sum_lt_sum (s:=univ) (fun y _ => le y) ⟨z,mem_univ _,lt⟩
    rw [ct,cg] at this
    omega
  refine ⟨⟨(h.binary p q).resolve_right (fun e => by have := h.red_cap p q e; omega),
    by omega⟩,?_,?_⟩
  · intro z nz a b
    by_contra bad
    have hz := eq z
    unfold g d at hz
    rw [a,b,ite_eq_right nz.symm,ite_eq_right bad] at hz
    have := Diamond.miss_nn A x i j p z
    have := Diamond.miss_nn A x j i q z
    omega
  · intro z r
    by_contra! bad
    have a := (h.binary p z).resolve_right bad.1
    have b := (h.binary q z).resolve_right bad.2
    have nz : z ≠ x := by
      intro e; subst z; rw [h.symm,o.xp] at a; contradiction
    have hz := eq z
    simp [d,g,nz,r,a,b,Diamond.miss,r.1,r.2.1,r.2.2] at hz

end Tile
end LeapsInBounds.Proofs.BookRamseyB3.At43
