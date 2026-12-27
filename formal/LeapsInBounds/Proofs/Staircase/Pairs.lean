module
public import LeapsInBounds.Proofs.Staircase.Diagrams
import all LeapsInBounds.Proofs.MapFoldingCatalan
import all LeapsInBounds.Proofs.Staircase.Frames
/-! Count intervals on the active levels and combine the two projected layers. -/
set_option maxHeartbeats 2000000
@[expose] public section
noncomputable section
namespace Gaps.Squares
variable {r:ℕ} {M:PM r} {f g:Fin r→Fin r} {I:Set (Fin r)}
def Stable (f:Fin r→Fin r) (I:Set (Fin r)):= ∀ x ∈ I, f x ∈ I
def Segment (I:Set (Fin r)):=
  ∀ ⦃x y z⦄, x ∈ I→z ∈ I→x < y→y < z→y ∈ I
def Clear (f:Fin r→Fin r) (I:Set (Fin r)):=
  ∀ x ∈ I, f x ∉ I→f x < x→∀ y ∈ I, y < x→y < f y→f y < x
theorem clear_transfer (seg:Segment I)
    (hf:Function.Involutive f) (hg:Function.Involutive g)
    (close:∀ x, f x < x ↔ g x < x) (op:∀ x, x < f x ↔ x < g x)
    (ok:Clear g I) (cl:Stable f I):Stable g I:= by
  have left (x) (hx:x ∈ I) (h:g x < x):g x ∈ I:= by
    by_contra ex
    let C:= {y:Fin r // y ∈ I ∧ y ≤ x ∧ g y < y}
    have pf (y:C):f y.val ∈ I ∧ f y.val < x ∧ f y.val < g (f y.val):= by
      have b:= (close y.val).mpr y.property.2.2
      exact ⟨cl _ y.property.1,lt_of_lt_of_le b y.property.2.1,
        (op _).mp (by rwa [hf])⟩
    have step (y:C):g (f y.val) < x:= ok _ hx ex h _ (pf y).1 (pf y).2.1 (pf y).2.2
    have here (y:C):g (f y.val) ∈ I:= seg (pf y).1 hx (pf y).2.2 (step y)
    let F:C→C:= fun y => ⟨g (f y.val),here y,(step y).le,by rw [hg];exact (pf y).2.2⟩
    have hi:Function.Injective F:= fun a b e => Subtype.ext (hf.injective
      (hg.injective (congrArg Subtype.val e)))
    obtain ⟨y,he⟩:= Finite.surjective_of_injective hi ⟨x,hx,le_rfl,h⟩
    exact (step y).ne (congrArg Subtype.val he)
  intro x hx
  rcases lt_trichotomy (g x) x with a|a|a
  · exact left _ hx a
  · rwa [a]
  let U:= {z:Fin r // z ∈ I ∧ z < g z}
  have aux (y:U):f y.val ∈ I ∧ g (f y.val) < f y.val:=
    ⟨cl _ y.property.1,(close _).mp (by rw [hf];exact (op _).mpr y.property.2)⟩
  let F:U→U:= fun y => ⟨g (f y.val),left _ (aux y).1 (aux y).2,by rw [hg];exact (aux y).2⟩
  have hi:Function.Injective F:= fun a b e => Subtype.ext (hf.injective
    (hg.injective (congrArg Subtype.val e)))
  obtain ⟨y,he⟩:= Finite.surjective_of_injective hi ⟨x,hx,a⟩
  have w:g (f y.val) = x:= congrArg Subtype.val he
  rw [← w,hg]
  exact (aux y).1
lemma nc_clear (h:Matching f) (s:Segment I):Clear f I:= by
  intro x hx out lt y hy b _
  have v:f x < y:= by
    rcases lt_trichotomy (f x) y with a|a|a
    · exact a
    · exact (out (a.symm ▸ hy)).elim
    exact (out (s hy hx a lt)).elim
  rcases lt_trichotomy (f y) x with a|a|a
  · exact a
  · rw [← a,h.inv] at v
    exact (lt_irrefl _ v).elim
  exact (h.nest x y v b a).elim
end Gaps.Squares
namespace Gaps.Squares
open Finset LeapsInBounds.Proofs.MapFoldingCatalan
variable {r:ℕ} {M:PM r} {f g:Fin r→Fin r} {x y:Fin r}
private lemma rearrange {a b c d:ℕ} (hab:a<b) (hcd:c<d) :
    a*d+b*c < a*c+b*d:= by
  obtain ⟨s,e⟩:= Nat.exists_eq_add_of_le hab.le
  have k:= Nat.mul_lt_mul_of_pos_left hcd (show 0<s by omega)
  rw [e,Nat.add_mul,Nat.add_mul]
  omega
def Signs (f g:Fin r→Fin r):Prop:=
  (∀ x, f x < x ↔ g x < x) ∧ (∀ x, x < f x ↔ x < g x)
private def cost (S:Finset (Fin r)) (g:Fin r→Fin r):=
  ∑ x ∈ S, x.val * (g x).val
private lemma split_cost {S:Finset (Fin r)} (hx:x ∈ S) (hy:y ∈ S)
    (h:x < y) (g:Fin r→Fin r) :
    cost S g = cost ((S.erase x).erase y) g + x.val * (g x).val + y.val * (g y).val:= by
  have c:= sum_erase_add S (fun x => x.val*(g x).val) hx
  have d:= sum_erase_add (S.erase x) (fun x => x.val*(g x).val)
    (mem_erase.mpr ⟨h.ne',hy⟩:y ∈ S.erase x)
  unfold cost
  rw [← c,← d,add_right_comm]
private lemma improve (hf:Function.Involutive f) (u:f x < y) (v:y < x) (w:x < f y) :
    ∃ g, Function.Involutive g ∧ Signs f g ∧ cost (openings f) g < cost (openings f) f:= by
  let p:= Equiv.swap (f x) y
  let g:= fun z => p (f (p z))
  have pp (z):p (p z) = z:= Equiv.swap_apply_self _ _ _
  have px:p x=x:= Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have py:p (f y)=f y:= Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have x1:p (f x) = y:= Equiv.swap_apply_left _ _
  have y1:p y = f x:= Equiv.swap_apply_right _ _
  have ga:g (f x) = f y:= by unfold g;rw [x1,py]
  have gb:g y = x:= by unfold g;rw [y1,hf,px]
  have gc:g x = y:= by unfold g;rw [px,x1]
  have gd:g (f y) = f x:= by unfold g;rw [py,hf,y1]
  have fixed (z) (za:z ≠ f x) (zb:z ≠ y) (zc:z ≠ x) (zd:z ≠ f y):g z = f z:= by
    have a:p z = z:= Equiv.swap_apply_of_ne_of_ne za zb
    have b:f z ≠ y:= fun h => zd (by rw [← h,hf])
    have c:p (f z) = f z:= Equiv.swap_apply_of_ne_of_ne (hf.injective.ne zc) b
    unfold g;rw [a,c]
  refine ⟨g,fun z => by unfold g;rw [pp,hf,pp],?_,?_⟩
  · have both (z):(f z < z ↔ g z < z) ∧ (z < f z ↔ z < g z):= by
      by_cases a:z = f x
      · rw [a,ga,hf];omega
      by_cases b:z = y
      · rw [b,gb];omega
      by_cases c:z = x
      · rw [c,gc];omega
      by_cases d:z = f y
      · rw [d,gd,hf];omega
      rw [fixed z a b c d];simp
    exact ⟨fun z => (both z).1,fun z => (both z).2⟩
  · have ax:f x ∈ openings f:= by rw [opens,hf];omega
    have by':y ∈ openings f:= opens.mpr (v.trans w)
    have rest:cost (((openings f).erase (f x)).erase y) g =
        cost (((openings f).erase (f x)).erase y) f:= by
      apply sum_congr rfl
      intro z hz
      rw [mem_erase,mem_erase,opens] at hz
      have c:z ≠ x:= by rintro rfl;omega
      have d:z ≠ f y:= by
        have e:= hz.2.2
        intro h;rw [h,hf] at e;omega
      rw [fixed z hz.2.1 hz.1 c d]
    rw [split_cost ax by' u g,split_cost ax by' u f,rest,ga,gb,hf,add_assoc,add_assoc]
    exact Nat.add_lt_add_left (rearrange u w) _
theorem uncross_exists (hf:Function.Involutive f) :
    ∃ g, Matching g ∧ Signs f g:= by
  classical
  let S:= univ.filter (fun g => Function.Involutive g ∧ Signs f g)
  have mem (g):g ∈ S ↔ Function.Involutive g ∧ Signs f g:= by simp [S]
  obtain ⟨g,hg,low⟩:= exists_min_image S (cost (openings f)) ⟨f,(mem _).mpr ⟨hf,
    fun _ => Iff.rfl,fun _ => Iff.rfl⟩⟩
  obtain ⟨gi,c,o⟩:= (mem _).mp hg
  refine ⟨g,⟨gi,?_⟩,c,o⟩
  intro x y a b d
  obtain ⟨w,wi,⟨u,v⟩,e⟩:= improve gi a b d
  have z:= low w ((mem _).mpr ⟨wi,fun j => (c j).trans (u j),fun j => (o j).trans (v j)⟩)
  have oo:openings f = openings g:= by ext i; simp only [opens];exact o i
  rw [oo] at z
  exact (not_le.mpr e) z
def planar (f:Fin r→Fin r) (hf:Function.Involutive f):= (uncross_exists hf).choose
theorem planar_spec (hf:Function.Involutive f) :
    Matching (planar f hf) ∧ Signs f (planar f hf):= (uncross_exists hf).choose_spec
abbrev Layer.project (h:Layer M f):= planar (down M f) h.inv
end Gaps.Squares
namespace Gaps.Squares
open Finset Classical
variable {r:ℕ} {M:PM r} {S D:Levels r} {f g:Fin r→Fin r}
lemma Layer.mem_lives (h:Layer M f) (x):x ∈ lives M f ↔ down M f x ≠ x:= h.domain x
abbrev Layers (M:PM r) (S:Levels r):= {f // Layer M f ∧ lives M f = S}
end Gaps.Squares
namespace Gaps.Islands
open Finset Classical
def sumF {α:Type} [Finite α] (f:α→ℕ):=
  let _:= Fintype.ofFinite α
  ∑ x, f x
lemma sumF_eq {α:Type} [Finite α] [Fintype α] (f:α→ℕ) :
    sumF f = ∑ x, f x:= by
  have e:Fintype.ofFinite α = (inferInstance:Fintype α):= Subsingleton.elim _ _
  unfold sumF; rw [e]
end Gaps.Islands
namespace Gaps.Squares
open Finset Gaps.Islands Classical
variable {r k a b i j:ℕ} {M:PM r}
abbrev DoubleIndex (r a b:ℕ):= Σ M:PM r, Tickets M a b
def fstSet (z:DoubleIndex r a b):= openings z.1.val \ z.2.1.val
def sndSet (z:DoubleIndex r a b):= openings z.1.val \ z.2.2.val
def opposite (z:DoubleIndex r a b):DoubleIndex r b a:= by
  refine ⟨z.1,⟨z.2.2.val,mem_powersetCard.mpr ⟨?_,Pick.size _⟩⟩,
    ⟨z.2.1.val,mem_powersetCard.mpr ⟨?_,Pick.size _⟩⟩⟩
  · exact (Pick.sub z.2.2).trans sdiff_subset
  · intro x hx
    exact mem_sdiff.mpr ⟨Pick.sub z.2.1 hx,fun t => (mem_sdiff.mp (Pick.sub z.2.2 t)).2 hx⟩
abbrev Triple (r a b:ℕ):=
  Σ z:DoubleIndex r a b, Layers z.1 (fstSet z) × Layers z.1 (sndSet z)
def Pairing.triple {f g:Fin r→Fin r} (t:Pairing M f g a b i j):Triple r a b:=
  ⟨⟨M,⟨⟨skip M f,mem_powersetCard.mpr ⟨skip_in _ _,t.sizeF⟩⟩,
    ⟨skip M g,mem_powersetCard.mpr ⟨fun x hx => mem_sdiff.mpr
      ⟨skip_in _ _ hx,fun h => t.sep x (mem_filter.mp h).2 (mem_filter.mp hx).2⟩,t.sizeG⟩⟩⟩⟩,
    ⟨f,t.fst,rfl⟩,⟨g,t.snd,rfl⟩⟩
theorem Pairing.readTriple {M':PM r} {f g f' g':Fin r→Fin r}
    {t:Pairing M f g a b i j} {u:Pairing M' f' g' a b i j}
    (e:t.triple = u.triple):M=M' ∧ f=f' ∧ g=g':=
  ⟨congrArg (fun q => q.1.1) e,congrArg (fun q => q.2.1.val) e,
    congrArg (fun q => q.2.2.val) e⟩
end Gaps.Squares
namespace Gaps.Squares
open Finset Classical
variable {r a b:ℕ} {M:PM r} {S:Levels r} {d:Fin r→Fin r}
def avoids (d:Fin r→Fin r) (V:Levels r):= ∀ x ∈ V, d x ∉ V
lemma half (hd:Function.Involutive d) (ha:∀ x, x ∈ S ↔ d x ≠ x) :
    (openings d).card = S.card/2:= by
  have h:S = openings d ∪ (openings d).image d:= by
    ext x
    simp only [ha,mem_union,mem_image,opens]
    constructor
    · intro e
      rcases lt_or_gt_of_ne e with z|z
      · exact .inr ⟨d x,by rwa [hd],hd _⟩
      exact .inl z
    rintro (z|⟨y,h,rfl⟩)
    · exact z.ne'
    rw [hd]
    exact h.ne
  have j:Disjoint (openings d) ((openings d).image d):= by
    apply disjoint_left.mpr
    intro x h g
    obtain ⟨y,t,rfl⟩:= mem_image.mp g
    have z:= opens.mp h
    rw [hd] at z
    exact z.asymm (opens.mp t)
  rw [h,card_union_of_disjoint j,card_image_of_injective _ hd.injective];omega
end Gaps.Squares
namespace Gaps.Squares
open Finset Classical Islands
variable {r k a b:ℕ}
local instance finG {α:Type} [Finite α] {β:α→Type} [h:∀ i, Finite (β i)] :
    Finite (Σ i, β i):= finSigma h
abbrev Good (M:PM r) (S:Levels r) (V:Pick S b):=
  {f:Layers M S // avoids (down M f.val) V.val}
abbrev Test (z:DoubleIndex r a b):= Good z.1 (fstSet z) z.2.2
abbrev Restricted (r a b:ℕ):=
  Σ z:DoubleIndex r a b, Test z × Test (opposite z)
instance finiteR (r a b):Finite (Restricted r a b):= by unfold Restricted;infer_instance
abbrev Pass (z:Triple r a b):=
  avoids (down z.1.1 z.2.1.val) z.1.2.2.val ∧ avoids (down z.1.1 z.2.2.val) z.1.2.1.val
def narrow (z:Triple r a b) (hz:Pass z):Restricted r a b:=
  ⟨z.1,⟨z.2.1,hz.1⟩,⟨z.2.2,hz.2⟩⟩
def widen (z:Restricted r a b):Triple r a b:= ⟨z.1,z.2.1.val,z.2.2.val⟩
end Gaps.Squares
namespace Gaps.Patches
open Squares Finset
variable {r k a b:ℕ}
def inspect (x:Restricted r a b):Diagram r:= ⟨x.1.1,x.2.1.val.val,x.2.1.val.property.1⟩
lemma complement {D S T:Levels r} (s:S ⊆ D) (t:T ⊆ D)
    (e:D \ S = D \ T):S=T:= by
  ext x
  have i:x∈D \ S ↔ x∈D \ T:= by rw [e]
  simp only [mem_sdiff] at i
  by_cases z:x∈D
  · exact not_iff_not.mp (by simpa only [z,true_and] using i)
  exact iff_of_false (mt (@s x) z) (mt (@t x) z)
lemma first_skips (x:Restricted r a b) :
    (inspect x).singles = x.1.2.1.val:= by
  rw [Diagram.singles_eq_skip]
  exact complement (skip_in _ _) (Pick.sub _) x.2.1.val.property.2
lemma second_skips (x:Restricted r a b) :
    skip x.1.1 x.2.2.val.val = x.1.2.2.val:=
  complement (skip_in _ _) ((Pick.sub _).trans sdiff_subset) x.2.2.val.property.2
end Gaps.Patches
end
end
