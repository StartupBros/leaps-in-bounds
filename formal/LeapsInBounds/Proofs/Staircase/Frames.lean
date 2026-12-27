module
public import LeapsInBounds.Proofs.RootedGaps.Arithmetic
public import LeapsInBounds.Proofs.MapFoldingCatalan
public import LeapsInBounds.Proofs.StampFoldingSmall
public import LeapsInBounds.Proofs.StampFoldingCount
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import all LeapsInBounds.Proofs.MapFoldingCatalan
/-! Collapse paired rows to the openings of the vertical matching. Each horizontal layer commutes with that matching. -/
set_option maxHeartbeats 1000000
@[expose] public section
noncomputable section
namespace Gaps.Squares
open Finset LeapsInBounds.Proofs.MapFoldingCatalan
variable {r k:ℕ} {M:PM r} {f g:Fin r→Fin r} {x:Fin r}
structure Layer (M:PM r) (f:Fin r→Fin r):Prop where
  mat:Matching f
  comm:∀ x, f (M.val x) = M.val (f x)
  apart:∀ x, f x ≠ M.val x
def rep (M:PM r) (x:Fin r):= min x (M.val x)
lemma rep_flip (M:PM r) (x):rep M (M.val x) = rep M x:= by
  rw [rep,rep,M.property.1.inv,min_comm]
lemma rep_open (M:PM r) (x):rep M x < M.val (rep M x):= by
  rcases lt_or_gt_of_ne (M.property.2 x) with a|a
  · rw [rep,min_eq_right a.le,M.property.1.inv]
    exact a
  · rw [rep,min_eq_left a.le]
    exact a
def down (M:PM r) (f:Fin r→Fin r) (x:Fin r):=
  if x<M.val x then rep M (f x) else x
lemma Layer.inv (h:Layer M f):Function.Involutive (down M f):= by
  intro x
  by_cases a:x<M.val x
  · simp only [down,ite_eq_left a,ite_eq_left (rep_open M (f x))]
    rcases min_choice (f x) (M.val (f x)) with b|b
    · change rep M (f x) = _ at b
      rw [b,h.mat.inv,rep,min_eq_left a.le]
    · change rep M (f x) = _ at b
      rw [b,h.comm,h.mat.inv,rep_flip,rep,min_eq_left a.le]
  · simp only [down,ite_eq_right a]
lemma Layer.moves (h:Layer M f) (a:x<M.val x) :
    down M f x ≠ x ↔ f x ≠ x:= by
  rw [down,ite_eq_left a]
  constructor
  · intro u e
    exact u (by rw [e,rep,min_eq_left a.le])
  · intro u e
    rcases min_choice (f x) (M.val (f x)) with b|b
    · exact u (b.symm.trans e)
    have t:= congrArg M.val (b.symm.trans e)
    rw [M.property.1.inv] at t
    exact h.apart x t
lemma Layer.opens (h:Layer M f) (a:x<M.val x) :
    x<down M f x ↔ x<f x:= by
  rw [down,ite_eq_left a,rep,lt_min_iff]
  refine and_iff_left_of_imp ?_
  intro b
  rcases lt_trichotomy (M.val (f x)) x with c|c|c
  · rcases lt_trichotomy (M.val x) (f x) with d|d|d
    · exact (h.mat.nest (M.val x) x (by rwa [h.comm]) a d).elim
    · exact (h.apart x d.symm).elim
    · exact (M.property.1.nest (f x) x c b d).elim
  · have t:= congrArg M.val c
    rw [M.property.1.inv] at t
    exact (h.apart x t).elim
  exact c
lemma Layer.forced (h:Layer M f) (a:M.val x < x) (b:f x < x) :
    f (M.val x) < x:= by
  rw [h.comm]
  rcases lt_trichotomy (M.val (f x)) x with c|c|c
  · exact c
  · have t:= congrArg M.val c
    rw [M.property.1.inv] at t
    exact (h.apart x t).elim
  rcases lt_trichotomy (f x) (M.val x) with d|d|d
  · exact (h.mat.nest x (M.val x) d a (by rwa [h.comm])).elim
  · exact (h.apart x d).elim
  · exact (M.property.1.nest x (f x) d b c).elim
private lemma earlier_link (hf:Matching f) (hg:Matching g)
    (lt:f x < g x) (b:g x < x) (agree:∀ y, y<x→f y<x→f y=g y):False:= by
  have c:f (g x) < x:= by
    rcases lt_trichotomy (f (g x)) x with h|h|h
    · exact h
    · have e:= congrArg f h
      rw [hf.inv] at e
      exact (lt.ne e.symm).elim
    exact (hf.nest x (g x) lt b h).elim
  have d:= agree _ b c
  rw [hg.inv] at d
  exact c.ne d
theorem unique (hf:Layer M f) (hg:Layer M g)
    (fix:∀ x, x<M.val x→(f x = x ↔ g x = x))
    (op:∀ x, x<M.val x→(x<f x ↔ x<g x)):f = g:= by
  have fixed (x:Fin r):f x=x ↔ g x=x:= by
    rcases lt_or_gt_of_ne (M.property.2 x) with a|a
    · have t:= fix _ (show M.val x < M.val (M.val x) by rwa [M.property.1.inv])
      rwa [hf.comm,hg.comm,M.property.1.inv.injective.eq_iff,M.property.1.inv.injective.eq_iff] at t
    exact fix x a
  have small (x:Fin r):f x<x ∨ g x<x→f x = g x:= by
    induction x using WellFoundedLT.induction with
    | ind x ih =>
      intro h
      have sf (y) (a:y<x) (b:f y<x):f y=g y:= by
        rcases lt_trichotomy (f y) y with v|v|v
        · exact ih y a (.inl v)
        · exact v.trans ((fixed _).mp v).symm
        · have d:= ih (f y) b (.inl (by rw [hf.mat.inv];exact v))
          rw [hf.mat.inv] at d
          exact ((congrArg g d).trans (hg.mat.inv _)).symm
      have sg (y) (a:y<x) (b:g y<x):g y=f y:= by
        rcases lt_trichotomy (g y) y with v|v|v
        · exact (ih y a (.inr v)).symm
        · exact v.trans ((fixed _).mpr v).symm
        · have d:= ih (g y) b (.inr (by rw [hg.mat.inv];exact v))
          rw [hg.mat.inv] at d
          exact (hf.mat.inv _).symm.trans (congrArg f d)
      rcases lt_or_gt_of_ne (M.property.2 x) with a|a
      · have w:f (M.val x) = g (M.val x):= by
          rcases h with t|t
          · exact sf _ a (hf.forced a t)
          · exact (sg _ a (hg.forced a t)).symm
        rw [hf.comm,hg.comm] at w
        exact M.property.1.inv.injective w
      · have v:= fix x a
        have u:= op x a
        rcases lt_trichotomy (f x) (g x) with t|t|t
        · exact (earlier_link hf.mat hg.mat t (by omega) sf).elim
        · exact t
        exact (earlier_link hg.mat hf.mat t (by omega) sg).elim
  funext x
  rcases lt_trichotomy (f x) x with t|t|t
  · exact small x (.inl t)
  · exact t.trans ((fixed _).mp t).symm
  have d:= small (f x) (.inl (by rw [hf.mat.inv];exact t))
  rw [hf.mat.inv] at d
  exact ((congrArg g d).trans (hg.mat.inv _)).symm
end Gaps.Squares
end
end
noncomputable section
namespace Gaps.Squares
open Finset LeapsInBounds.Proofs.MapFoldingCatalan
variable {r k a b i j:ℕ} {M:PM r} {f g:Fin r→Fin r}
@[expose] public def skip (M:PM r) (f:Fin r→Fin r):= (openings M.val).filter fun x => f x=x
@[expose] public def lives (M:PM r) (f:Fin r→Fin r):= openings M.val \ skip M f
public lemma skip_in (M:PM r) (f:Fin r→Fin r):skip M f ⊆ openings M.val:=
  filter_subset _ _
public lemma Layer.skip_count (h:Layer M f) :
    2*(skip M f).card = (univ.filter fun x => f x=x).card:= by
  have q:skip M f ∪ (skip M f).image M.val = univ.filter fun x => f x=x:= by
    ext x
    simp only [skip,mem_union,mem_image,mem_filter,mem_univ,true_and,Gaps.opens]
    constructor
    · rintro (⟨_,e⟩|⟨y,⟨_,e⟩,rfl⟩)
      · exact e
      · rw [h.comm,e]
    · intro hx
      rcases lt_or_gt_of_ne (M.property.2 x) with a|a
      · exact .inr ⟨M.val x,⟨by rwa [M.property.1.inv],by rw [h.comm,hx]⟩,M.property.1.inv _⟩
      · exact .inl ⟨a,hx⟩
  have d:Disjoint (skip M f) ((skip M f).image M.val):= by
    apply disjoint_left.mpr
    intro x a b
    obtain ⟨y,v,rfl⟩:= mem_image.mp b
    have w:= Gaps.opens.mp (skip_in _ _ a)
    rw [M.property.1.inv] at w
    exact w.asymm (Gaps.opens.mp (skip_in _ _ v))
  rw [← q,card_union_of_disjoint d,card_image_of_injective _ M.property.1.inv.injective,two_mul]
private lemma Layer.domain (h:Layer M f) (x) :
    x ∈ lives M f ↔ down M f x ≠ x:= by
  simp only [lives,skip,mem_sdiff,mem_filter,Gaps.opens]
  by_cases a:x<M.val x
  · simp only [a,true_and,h.moves a,ne_eq]
  simp [down,a]
public abbrev Tickets (M:PM r) (a b:ℕ):=
  Σ S:Pick (openings M.val) a, Pick (openings M.val \ S.val) b
public structure Pairing (M:PM r) (f g:Fin r→Fin r) (a b i j:ℕ):Prop where
  fst:Layer M f
  snd:Layer M g
  sizeF:(skip M f).card=a
  sizeG:(skip M g).card=b
  sep:∀ x, f x=x→g x≠x
  lenF:(lives M f).card/2=i
  lenG:(lives M g).card/2=j
end Gaps.Squares
end
