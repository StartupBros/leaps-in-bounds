module

public import LeapsInBounds.Proofs.BookRamseyB3.Transfer43

@[expose] public section

/-! At a degree-14 vertex x, the blue neighbours with six common
red neighbours with x form a triangle-free set. -/
namespace LeapsInBounds.Proofs.BookRamseyB3.At43
open Finset
open LeapsInBounds.Proofs.BookRamseyWeighted

variable {A : Mat} {x i j k p q u v z : V}
set_option maxHeartbeats 2000000

theorem two_only (h : Avoiding 2 19 A) {a b c d z : V}
    (ab : A a b = 1) (ac : A a c = 1) (bc : A b c = 1)
    (ad : A a d = 1) (bd : A b d = 1) (ne : c ≠ d)
    (az : A a z = 1) (bz : A b z = 1) : z = c ∨ z = d := by
  have m : z ∈ redCommon A a b := mem_redCommon.mpr ⟨az,bz⟩
  rwa [pair_set h ab ac bc ad bd ne,mem_insert,mem_singleton] at m

def Full (A : Mat) (x y : V) : Prop := A x y = 0 ∧ common A x y = 6

theorem cap (h : Avoiding 2 19 A) (dp : deg A p = 14) (dq : deg A q = 14)
    (ne : p ≠ q) : common A p q ≤ 6 := by
  rcases h.binary p q with e | e
  · have := deficit_nonnegative h p q
    rw [blue_pair_red_common 2 19 p q ne e]
    norm_num [dp,dq]
    omega
  exact le_trans (h.red_cap p q e) (by decide)

theorem sparse (h : Avoiding 2 19 A) (dx : deg A x = 14)
    (a : Full A x i) (b : Full A x j) (c : Full A x k)
    (ij : A i j = 1) (jk : A j k = 1) (ki : A k i = 1) : False := by
  have ni := red_ne h ij
  have nj := red_ne h jk
  have nk := red_ne h ki
  have ji := (h.symm j i).trans ij
  have kj := (h.symm k j).trans jk
  have ik := (h.symm i k).trans ki
  have pt (z : V) : A x z * A i z + A x z * A j z + A x z * A k z +
      (if z=i then 1 else 0) + (if z=j then 1 else 0) + (if z=k then 1 else 0) ≤
      A x z + A i z * A j z + A j z * A k z + A k z * A i z := by
    by_cases e : z=i
    · subst z; simp [ni,nk.symm,a.1,ji,ki,h.loopless]
    by_cases f : z=j
    · subst z; simp [ni.symm,nj,b.1,ij,kj,h.loopless]
    by_cases g : z=k
    · subst z; simp [nk,nj.symm,c.1,ik,jk,h.loopless]
    rcases h.binary x z with t|t <;> rcases h.binary i z with d|d <;>
      rcases h.binary j z with l|l <;> rcases h.binary k z with r|r <;>
        norm_num [e,f,g,t,d,l,r]
  have s := sum_le_sum (s:=univ) fun z _ => pt z
  have d : (∑ z, A x z) = deg A x := rfl
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true,← Diamond.cross h,d,
    a.2,b.2,c.2,dx] at s
  have := h.red_cap i j ij
  have := h.red_cap j k jk
  have := h.red_cap k i ki
  omega

structure Other (A : Mat) (x i j p : V) : Prop where
  xp : A x p = 1
  ip : A i p = 1
  ne : j ≠ p

noncomputable def op (A : Mat) (x i j : V) : V := by
  classical
  exact if e : ∃ p, Other A x i j p then Classical.choose e else j

theorem Other.swap (o : Other A x i j p) : Other A i x j p := ⟨o.ip,o.xp,o.ne⟩

theorem Other.unique (o : Other A x i j p) (h : Avoiding 2 19 A) (f : Tile A x i j)
    (v : Other A x i j q) : p=q :=
  (two_only h f.face.ij ((h.symm x j).trans f.face.ki) f.face.jk v.xp v.ip v.ne
    o.xp o.ip).resolve_left o.ne.symm

namespace Tile

theorem other (f : Tile A x i j) (h : Avoiding 2 19 A) : Other A x i j (op A x i j) := by
  obtain ⟨p,u,_,_⟩ := propagate f h
  have e : ∃ p, Other A x i j p :=
    ⟨p,(h.symm x p).trans u.adj.ki,u.adj.jk,other_ne h f.face u f.a f.c (by have := f.x; omega)⟩
  unfold op
  rw [dite_eq_left e]
  exact Classical.choose_spec e

theorem cross (f : Tile A x i j) (h : Avoiding 2 19 A) (o : Other A x i j p) :
    Tile A x i p ∧ Full A j p ∧ LeapsInBounds.Proofs.BookRamseyB3.Series.missed A x i j p = 1 := by
  obtain ⟨r,u,t,m⟩ := propagate f h
  have o' : Other A x i j r :=
    ⟨(h.symm x r).trans u.adj.ki,u.adj.jk,other_ne h f.face u f.a f.c (by have := f.x; omega)⟩
  rw [o.unique h f o']
  refine ⟨t,⟨u.blue,?_⟩,m⟩
  have ik := (h.symm x j).trans f.face.ki
  have q := Diamond.refined h f.face.ij ik f.face.jk o'.xp o'.ip o'.ne u.blue
  rw [f.x,f.y,f.a,Diamond.comm h x j,f.c,f.b,Diamond.comm h x r,t.c,t.b] at q
  change LeapsInBounds.Proofs.BookRamseyB3.Series.missed A x i j r = _ at m
  unfold Series.missed at m
  have bp := blue_pair_red_common 2 19 j r o'.ne u.blue
  rw [f.z,t.z] at bp
  norm_num [V] at bp
  have := deficit_nonnegative h j r
  omega

theorem across (f : Tile A x i j) (h : Avoiding 2 19 A) (o : Other A x i j p) :
    Tile A x i p := (f.cross h o).1

theorem opposite (f : Tile A x i j) (h : Avoiding 2 19 A) (o : Other A x i j p) :
    Full A j p := (f.cross h o).2.1

end Tile
end LeapsInBounds.Proofs.BookRamseyB3.At43
