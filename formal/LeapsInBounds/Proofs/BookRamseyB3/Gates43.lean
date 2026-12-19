module

public import LeapsInBounds.Proofs.BookRamseyB3.SeriesTriangles
public import LeapsInBounds.Proofs.BookRamseyB3.MiddleCharges

@[expose] public section

/-! The label on a side with two pages is the degree of the opposite
vertex plus the page counts on the other two sides. At a corner with
two doubled sides, the two opposite faces have a lower bound on the
sum of their labels. -/
namespace LeapsInBounds.Proofs.BookRamseyB3.At43
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyB3.Series (Face Page missed)

abbrev V := Fin 43
abbrev Mat := Cubic.Mat 43

variable {A : Mat} {i j k p : V}
set_option maxHeartbeats 2000000

def label (A : Mat) (i j k : V) :=
  deg A k + common A j k + common A k i

theorem exchange (h : Avoiding 2 19 A) (i j k : V) : label A i j k = label A j i k := by
  unfold label
  rw [Diamond.comm h j k,Diamond.comm h k i]
  ring

theorem other_corner (f : Face A i j k) (h : Avoiding 2 19 A)
    (a : common A i j = 2) (c : common A k i = 2)
    (hi : 6 + common A j k + 2 < deg A i) :
    ∃ p q, Page 19 A i j k p ∧ Page 19 A i k j q ∧
      deg A i + 24 - common A j k ≤ label A i j p + label A i k q := by
  obtain ⟨p,q,u,v,bound⟩ := f.corner h a c
  refine ⟨p,q,u,v,?_⟩
  have x := u.bound
  have y := v.bound
  have := u.adj.rot.side h
  have := u.adj.rot.rot.side h
  have := v.adj.rot.side h
  have := v.adj.rot.rot.side h
  rw [Diamond.comm h k j,Diamond.comm h j i,a] at y
  rw [a,c] at bound
  unfold label
  norm_num [V] at bound
  omega

theorem near (u : Page 19 A i j k p) (h : Avoiding 2 19 A)
    (a : common A i j = 2) :
    24 ≤ deg A p + deg A k ∧
    (common A j p = 2 → deg A j+deg A p ≤ 27+common A p i) ∧
    (common A p i = 2 → deg A i+deg A p ≤ 27+common A j p) ∧
    (common A j p = 1 ∨ common A j p = 2) ∧
    (common A p i = 1 ∨ common A p i = 2) ∧
    deg A i + deg A j ≤ 21 + common A j k + common A k i + common A j p + common A p i := by
  have := u.lower
  have := u.bound
  have := u.nn
  have := u.adj.rot.side h
  have := u.adj.rot.rot.side h
  norm_num [V] at *
  omega

theorem cap18 (u : Page 19 A i j k p) (h : Avoiding 2 19 A)
    (a : common A i j = 2) (b : common A j k = 2) (c : common A k i = 2)
    (x : 15 ≤ deg A i) (y : 13 ≤ deg A j) :
    label A i j p ≤ 18 := by
  have := near u h a
  unfold label
  omega

theorem no1513 (f : Face A i j k) (h : Avoiding 2 19 A)
    (a : common A i j = 2) (b : common A j k = 2) (c : common A k i = 2)
    (x : 15 ≤ deg A i) (y : 13 ≤ deg A j) (z : 13 ≤ deg A k) : False := by
  obtain ⟨p,q,u,v,l⟩ := other_corner f h a c (by omega)
  have := cap18 u h a b c x y
  have := cap18 v h ((Diamond.comm h i k).trans c) ((Diamond.comm h k j).trans b)
    ((Diamond.comm h j i).trans a) x z
  omega

theorem maxfork (f : Face A i j k) (h : Avoiding 2 19 A)
    (a : common A i j = 2) (b : common A j k = 1) (c : common A k i = 2)
    (xy : deg A i + deg A j = 28) (xz : deg A i + deg A k = 28) :
    deg A i ≤ 9 := by
  by_contra! high
  obtain ⟨p,q,u,v,l⟩ := other_corner f h a c (by omega)
  have := near u h a
  have := near v h ((Diamond.comm h i k).trans c)
  have := (Diamond.comm h k j).trans b
  have := (Diamond.comm h j i).trans a
  unfold label at l
  have near1 : common A j p = 2 ∧ common A p i = 2 := by omega
  have near2 : common A k q = 2 ∧ common A q i = 2 := by omega
  by_cases hh : 15 ≤ deg A i
  · exact no1513 u.adj h a near1.1 near1.2 hh (by omega) (by omega)
  by_cases ht : 15 ≤ deg A j
  · exact no1513 u.adj.rot h near1.1 near1.2 a ht (by omega) (by omega)
  by_cases t : 15 ≤ deg A p
  · exact no1513 u.adj.rot.rot h near1.2 a near1.1 t (by omega) (by omega)
  exact no1513 v.adj.rot.rot h near2.2 ((Diamond.comm h i k).trans c) near2.1
      (by omega) (by omega) (by omega)

theorem cap16 (u : Page 19 A i j k p) (h : Avoiding 2 19 A)
    (a : common A i j = 2) (b : common A j k = 2) (c : common A k i = 2)
    (x : 16 ≤ deg A i) (y : 12 ≤ deg A j) :
    label A i j p ≤ 18 := by
  have := near u h a
  unfold label
  by_contra! high
  have := maxfork u.adj.rot h (by omega) (by omega) a (by omega) (by omega)
  omega

theorem no1612 (f : Face A i j k) (h : Avoiding 2 19 A)
    (a : common A i j = 2) (b : common A j k = 2) (c : common A k i = 2)
    (x : 16 ≤ deg A i) (y : 12 ≤ deg A j) (z : 12 ≤ deg A k) : False := by
  obtain ⟨p,q,u,v,l⟩ := other_corner f h a c (by omega)
  have := cap16 u h a b c x y
  have := cap16 v h ((Diamond.comm h i k).trans c) ((Diamond.comm h k j).trans b)
    ((Diamond.comm h j i).trans a) x z
  omega

structure Tile (A : Mat) (i j k : V) : Prop where
  face : Face A i j k
  x : deg A i = 14
  y : deg A j = 14
  z : deg A k = 14
  a : common A i j = 2
  b : common A j k = 2
  c : common A k i = 2

def NoTile (A : Mat) : Prop := ∀ i j k, ¬ Tile A i j k

theorem Tile.rot (t : Tile A i j k) : Tile A j k i :=
  ⟨t.face.rot,t.y,t.z,t.x,t.b,t.c,t.a⟩

theorem Tile.flip (t : Tile A i j k) (h : Avoiding 2 19 A) : Tile A i k j :=
  ⟨t.face.flip h,t.x,t.z,t.y,(Diamond.comm h i k).trans t.c,
    (Diamond.comm h k j).trans t.b,(Diamond.comm h j i).trans t.a⟩

theorem cap14 (u : Page 19 A i j k p) (h : Avoiding 2 19 A)
    (a : common A i j = 2) (b : common A j k = 2) (c : common A k i = 2)
    (x : deg A i = 14) (y : deg A j = 14) :
    label A i j p ≤ 18 ∧ (18 ≤ label A i j p → Tile A i j p) := by
  have := near u h a
  unfold label
  have hh : common A j p = 2 → common A p i = 2 → deg A p ≤ 14 := by
    intro d e
    by_contra! high
    exact no1513 u.adj.rot.rot h e a d high (by omega) (by omega)
  constructor
  · omega
  intro ge
  exact ⟨u.adj,x,y,by omega,a,by omega,by omega⟩

theorem propagate (t : Tile A i j k) (h : Avoiding 2 19 A) :
    ∃ p, Page 19 A i j k p ∧ Tile A i j p ∧ missed A i j k p = 1 := by
  obtain ⟨p,q,u,v,l⟩ := t.face.corner h t.a t.c
  have a := t.a
  have b := t.b
  have c := t.c
  have x := t.x
  have y := t.y
  have z := t.z
  have := u.bound
  have := v.bound
  have b' := (Diamond.comm h k j).trans b
  have a' := (Diamond.comm h i k).trans c
  have c' := (Diamond.comm h j i).trans a
  have := u.adj.rot.side h
  have := u.adj.rot.rot.side h
  have := v.adj.rot.side h
  have := v.adj.rot.rot.side h
  obtain ⟨hp,eq⟩ := cap14 u h a b c x y
  have hq := (cap14 v h a' b' c' x z).1
  unfold label at hp eq hq
  norm_num [V] at l
  have := u.nn
  have := v.nn
  rw [max_def] at l
  split_ifs at l
  · have dp := eq (by omega)
    have := dp.z
    exact ⟨p,u,dp,by omega⟩
  · omega

theorem cap13 (u : Page 19 A i j k p) (h : Avoiding 2 19 A)
    (a : common A i j = 2) (b : common A j k = 1) (c : common A k i = 2)
    (x : deg A i = 13) (y : deg A j = 15) :
    label A i j p ≤ 16 := by
  have := near u h a
  unfold label
  by_contra! high
  exact no1513 u.adj.rot h (by omega) (by omega) a (by omega) (by omega) (by omega)

theorem cap12 (u : Page 19 A i j k p) (h : Avoiding 2 19 A)
    (a : common A i j = 2) (b : common A j k = 1) (c : common A k i = 2)
    (x : deg A i = 12) (y : deg A j = 16) :
    label A i j p ≤ 15 := by
  have := near u h a
  unfold label
  by_contra! high
  exact no1612 u.adj.rot h (by omega) (by omega) a (by omega) (by omega) (by omega)

def topRule (x y z : ℤ) : Prop :=
  (15 ≤ x → 13 ≤ y → 13 ≤ z → False) ∧
  (16 ≤ x → 12 ≤ y → 12 ≤ z → False) ∧
  (x = 14 → y = 14 → z ≠ 14)

def forkRule (x y z a b c : ℤ) : Prop :=
  a = 2 → b = 1 → c = 2 →
    (x+y=28 → x+z=28 → x≤9) ∧ (x=13 → y=15 → z≠14) ∧ (x=12 → y=16 → z≠15)

theorem top_proof (t : NoTile A) (f : Face A i j k) (h : Avoiding 2 19 A)
    (a : common A i j = 2) (b : common A j k = 2) (c : common A k i = 2) :
    topRule (deg A i) (deg A j) (deg A k) :=
  ⟨no1513 f h a b c,no1612 f h a b c,fun x y z => t i j k ⟨f,x,y,z,a,b,c⟩⟩

theorem fork_proof (f : Face A i j k) (h : Avoiding 2 19 A) :
    forkRule (deg A i) (deg A j) (deg A k) (common A i j) (common A j k) (common A k i) := by
  intro a b c
  have a' := (Diamond.comm h i k).trans c
  have c' := (Diamond.comm h j i).trans a
  have b' := (Diamond.comm h k j).trans b
  refine ⟨maxfork f h a b c,?_,?_⟩
  · intro x y z
    obtain ⟨p,q,u,v,l⟩ := other_corner f h a c (by omega)
    have := cap13 u h a b c x y
    have := near v h a'
    unfold label at *
    omega
  · intro x y z
    obtain ⟨p,q,u,v,l⟩ := other_corner f h a c (by omega)
    have := cap12 u h a b c x y
    have := near v h a'
    unfold label at *
    omega

end LeapsInBounds.Proofs.BookRamseyB3.At43
