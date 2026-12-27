module
public import LeapsInBounds.Proofs.Staircase.Pairs
/-! A short projected edge can force a repeated horizontal edge. Charge these obstructions by inclusion and exclusion. -/
set_option maxHeartbeats 2400000
@[expose] public section
noncomputable section
namespace Gaps.Column
open Finset Classical
variable {r p:ℕ} {D S:Levels r} {A:On D} {x y z:Fin r}
def rem (D:Levels r) (x y:Fin r):= D \ {x,y}
lemma mem_rem:z ∈ rem D x y ↔ z ∈ D ∧ z ≠ x ∧ z ≠ y:= by simp [rem,not_or]
lemma rem_card (hx:x∈D) (hy:y∈D) (n:x ≠ y) :
    (rem D x y).card = D.card - 2:= by
  have h:({x,y}:Levels r) ⊆ D:= by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl <;> assumption
  simp [rem,card_sdiff_of_subset h,n]
def drop (f:On S) (x:Fin r):On (rem S x (f.val x)):= by
  let g:= fun z => if z=x ∨ z=f.val x then z else f.val z
  have v:= f.property.1.inv
  refine ⟨g,⟨?_,?_⟩,?_⟩
  · intro u
    by_cases h:u=x ∨ u=f.val x
    · simp [g,h]
    have k:¬ (f.val u=x ∨ f.val u=f.val x):= by
      rintro (e|e)
      · apply h;right;rw [← e,v]
      exact h (.inl (v.injective e))
    simp only [g,ite_eq_right h,ite_eq_right k]; exact v u
  · intro a b l m h
    unfold g at l h
    split at l
    · exact l.asymm m
    split at h
    · exact m.asymm h
    exact f.property.1.nest a b l m h
  · intro u
    rw [mem_rem]
    by_cases h:u=x ∨ u=f.val x
    · rcases h with rfl|rfl <;> simp [g]
    rw [show g u=f.val u from ite_eq_right h,f.property.2]
    tauto
lemma drop_val (f:On S) (x z) :
    (drop f x).val z = if z=x ∨ z=f.val x then z else f.val z:= rfl
end Gaps.Column
namespace Gaps.Patches
open Squares Finset
variable {N k r q a b h:ℕ} {D S H:Levels N} {F:Fin N→Fin N} {x y:Fin N}
def NextOn (S:Levels N) (x y:Fin N):= x<y ∧ ∀ j∈S, x<j→j<y→False
lemma nextOn_of_succ (u:y.val=x.val+1):NextOn S x y:=
  ⟨by omega,fun _ _ _ _ => by omega⟩
structure Short (S H:Levels N) (F:Fin N→Fin N):Prop where
  left:H ⊆ S
  right:∀ i∈H, F i∈S
  gap:∀ i∈H, NextOn S i (F i)
  away:∀ i∈H, F i∉H
abbrev Avoid (S H:Levels N) (F:Fin N→Fin N):=
  {f:On S // ∀ x∈H, f.val x≠F x}
def excluding (r:ℕ):ℕ→ℕ
  | 0 => catalan r
  | t+1 => excluding r t - excluding (r-1) t
lemma Short.inj (u:Short S H F):Set.InjOn F ↑H:= by
  intro i hi j hj e
  rcases lt_trichotomy i j with l|l|l
  · exact ((u.gap i hi).2 _ (u.left hj) l (e.symm ▸ (u.gap j hj).1:j < F i)).elim
  · exact l
  exact ((u.gap j hj).2 _ (u.left hi) l (e ▸ (u.gap i hi).1:i < F j)).elim
lemma Short.remove (u:Short S H F) (v:x∈H) :
    Short S (H.erase x) F ∧ Short (Column.rem S x (F x)) (H.erase x) F:= by
  have small:= show H.erase x ⊆ H from erase_subset _ _
  have s:Short S (H.erase x) F:=
    ⟨small.trans u.left,fun _ e => u.right _ (small e),fun _ e => u.gap _ (small e),
      fun _ e z => u.away _ (small e) (small z)⟩
  refine ⟨s,⟨?_,?_,fun i hi => ⟨(s.gap _ hi).1,fun j hj =>
    (s.gap _ hi).2 _ (Column.mem_rem.mp hj).1⟩,s.away⟩⟩
  · intro i hi
    exact Column.mem_rem.mpr ⟨s.left hi,(mem_erase.mp hi).1,fun e => u.away _ v (e ▸ small hi)⟩
  intro i hi
  have ne:= (mem_erase.mp hi).1
  exact Column.mem_rem.mpr ⟨s.right _ hi,fun e => u.away i (small hi) (by rwa [e]),fun e => ne (u.inj (small hi) v e)⟩
def attach (p:x∈S) (q:y∈S) (a:NextOn S x y)
    (g:On (Column.rem S x y)):On S:= by
  have lt:= a.1
  let f:= fun z => if z=x then y else if z=y then x else g.val z
  have px:f x=y:= by simp [f]
  have py:f y=x:= by simp [f,show y≠x by omega]
  have untouched (i) (r:i≠x) (t:i≠y):f i=g.val i:= by simp [f,r,t]
  have m:g.val x=x:= (g.property.2 _).mpr (by simp [Column.mem_rem])
  have n:g.val y=y:= (g.property.2 _).mpr (by simp [Column.mem_rem])
  refine ⟨f,⟨?_,?_⟩,?_⟩
  · intro i
    by_cases r:i=x
    · rw [r,px,py]
    by_cases t:i=y
    · rw [t,py,px]
    rw [untouched i r t,untouched _ (fun e => r (g.property.1.inv.injective (e.trans m.symm)))
      (fun e => t (g.property.1.inv.injective (e.trans n.symm))),g.property.1.inv]
  · intro i j v w z
    by_cases u:i=x
    · rw [u,px] at v
      omega
    have mem (l:Fin N) (v:f l≠l):l∈S:= by
      by_cases k:l=x
      · rwa [k]
      by_cases t:l=y
      · rwa [t]
      exact (Column.mem_rem.mp ((On.active g).mpr (by rwa [← untouched l k t]))).1
    by_cases b:i=y
    · have e:= mem j (by omega)
      rw [b,py] at v
      exact a.2 _ e v (by omega)
    by_cases c:j=x
    · have e:= mem i (by omega)
      rw [c,px] at z
      exact a.2 _ e (by omega) z
    by_cases d:j=y
    · rw [d,py] at z
      omega
    rw [untouched i u b] at v
    rw [untouched j c d] at z
    exact g.property.1.nest i j v w z
  intro i
  by_cases u:i=x
  · rw [u,px]
    exact iff_of_false (by omega) (not_not.mpr p)
  by_cases v:i=y
  · rw [v,py]
    exact iff_of_false (by omega) (not_not.mpr q)
  rw [untouched _ u v,g.property.2,Column.mem_rem,and_iff_left (And.intro u v)]
lemma attached (p:x∈S) (q:y∈S) (a:NextOn S x y)
    (g:On (Column.rem S x y)) (i):(attach p q a g).val i =
    if i=x then y else if i=y then x else g.val i:= rfl
lemma undo (f:On S) (e:f.val x=y):∃ g:On (Column.rem S x y),
    ∀ i, i≠x→i≠y→g.val i=f.val i:= by
  subst y
  exact ⟨Column.drop f x,fun i u v => by simp [Column.drop_val,u,v]⟩
theorem Short.include (u:Short S H F) (v:x∈H) :
    Nat.card (Avoid S (H.erase x) F) = Nat.card (Avoid S H F) +
      Nat.card (Avoid (Column.rem S x (F x)) (H.erase x) F):= by
  classical
  let P:= fun f:Avoid S (H.erase x) F => f.val.val x ≠ F x
  have a:Nat.card {f // P f} = Nat.card (Avoid S H F):= by
    exact Nat.card_congr {
      toFun:= fun f => ⟨f.val.val,fun i hi => by
        by_cases w:i=x
        · subst i; exact f.property
        exact f.val.property _ (mem_erase.mpr ⟨w,hi⟩)⟩
      invFun:= fun f => ⟨⟨f.val,fun i hi => f.property _ (mem_of_mem_erase hi)⟩,f.property x v⟩
      left_inv:= fun _ => rfl
      right_inv:= fun _ => rfl }
  let R:= Column.rem S x (F x)
  have z:= u.gap x v
  have q:= u.right x v
  have p:= u.left v
  let plus:Avoid R (H.erase x) F→{f // ¬P f}:= fun g =>
    ⟨⟨attach p q z g.val,fun i hi => by
      have d:= (Column.mem_rem.mp ((u.remove v).2.left hi)).2
      rw [attached,ite_eq_right d.1,ite_eq_right d.2]
      exact g.property i hi⟩,not_not.mpr (by simp [attached])⟩
  have bij:Function.Bijective plus:= by
    constructor
    · intro g g' e
      apply Subtype.ext
      apply Subtype.ext
      funext i
      by_cases b:i∈R
      · have t:= congrArg (fun w => w.val.val.val i) e
        have d:= (Column.mem_rem.mp b).2
        simpa only [plus,attached,ite_eq_right d.1,ite_eq_right d.2] using t
      exact ((g.val.property.2 _).mpr b).trans ((g'.val.property.2 _).mpr b).symm
    intro f
    have e:f.val.val.val x=F x:= not_not.mp f.property
    obtain ⟨g,old⟩:= undo f.val.val e
    refine ⟨⟨g,?_⟩,?_⟩
    · intro i hi
      have d:= (Column.mem_rem.mp ((u.remove v).2.left hi)).2
      rw [old _ d.1 d.2]
      exact f.val.property _ hi
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    funext i
    change (attach p q z g).val i=f.val.val.val i
    rw [attached]
    split
    · rename_i t
      rwa [t,eq_comm]
    split
    · rename_i t
      rw [t,← e,f.val.val.property.1.inv]
    exact old _ (by assumption) (by assumption)
  rw [← a, Nat.card_congr (Equiv.ofBijective plus bij),← Nat.card_sum,Nat.card_congr (Equiv.sumCompl P)]
lemma Short.count (u:Short S H F) (w:S.card=2*r) :
    Nat.card (Avoid S H F)=excluding r H.card:= by
  induction H using Finset.strongInductionOn generalizing S r with
  | _ H ih =>
    by_cases b:H.Nonempty
    · obtain ⟨x,v⟩:= b
      have e:= u.include v
      obtain ⟨m,n⟩:= u.remove v
      have j:= (u.gap _ v).1
      have l:(Column.rem S x (F x)).card=2*(r-1):= by
        rw [Column.rem_card (u.left v) (u.right _ v) (by omega),w]
        omega
      rw [ih _ (erase_ssubset v) m w,ih _ (erase_ssubset v) n l] at e
      rw [← card_erase_add_one v,excluding]
      omega
    have e:= not_nonempty_iff_eq_empty.mp b
    subst H
    rw [card_empty,excluding,← On.card S w]
    exact Nat.card_congr {
      toFun:= Subtype.val
      invFun:= fun f => ⟨f, by simp⟩
      left_inv:= fun _ => rfl
      right_inv:= fun _ => rfl }
section
def hits (F:Fin N→Fin N) (V:Levels N):= V.image (fun i => min i (F i))
structure Legal (L:Levels N) (F:Fin N→Fin N) (b:ℕ) (V:Levels N):Prop where
  support:∀ i∈V, F i ≠ i
  size:V.card=b
  apart:avoids F V
  opens:L=openings F
variable {L V T:Levels N}
lemma Legal.selected (t:Legal L F b V) (v:Function.Involutive F) :
    hits F V ⊆ L ∧ (hits F V).card=b:= by
  let l:= fun i => min i (F i)
  have inj:Set.InjOn l ↑V:= by
    intro i hi j hj e
    rcases (min_choice i (F i)) with u|u <;> rcases (min_choice j (F j)) with w|w <;>
      dsimp only [l] at e <;> rw [u,w] at e
    · exact e
    · exact (t.apart j hj (e ▸ hi)).elim
    · exact (t.apart i hi (e.symm ▸ hj)).elim
    exact v.injective e
  refine ⟨?_,(card_image_iff.mpr inj).trans t.size⟩
  intro i hi
  obtain ⟨j,hj,rfl⟩:= mem_image.mp hi
  rw [t.opens,Gaps.opens]
  rcases lt_or_gt_of_ne (t.support j hj) with u|u
  · rw [min_eq_right u.le,v];exact u
  rw [min_eq_left u.le];exact u
def expand (F:Fin N→Fin N) (T W:Levels N):=
  T.image fun i => if i∈W then F i else i
lemma Legal.flags (t:Legal L F b V) (v:Function.Involutive F) (e:hits F V=T) :
    ∃ W:↥T.powerset, V=expand F T W.val:= by
  have c:= (t.selected v).2
  rw [e] at c
  refine ⟨⟨T \ V,mem_powerset.mpr sdiff_subset⟩,eq_of_subset_of_card_le ?_
    (card_image_le.trans_eq (c.trans t.size.symm))⟩
  intro i hi
  let j:= min i (F i)
  have hj:j ∈ T:= by rw [← e];exact mem_image_of_mem _ hi
  refine mem_image.mpr ⟨j,hj,?_⟩
  change (if j∈T \ V then F j else j)=i
  rcases (show j=i ∨ j=F i from min_choice _ _) with w|w
  · simp [w,hi]
  rw [ite_eq_left (mem_sdiff.mpr ⟨hj,by rw [w];exact t.apart i hi⟩),w,v]
lemma Short.unhit (u:Short D H F) (v:Function.Involutive F) :
    Short (D \ V) (H \ hits F V) F:= by
  have val (i) (hi:i∈H):i<F i:= (u.gap i hi).1
  constructor
  · intro i hi
    obtain ⟨p,a⟩:= mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨u.left p,fun w => a
      (mem_image.mpr ⟨i,w,min_eq_left (val _ p).le⟩)⟩
  · intro i hi
    obtain ⟨p,a⟩:= mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨u.right _ p,fun w => a (mem_image.mpr
      ⟨F i,w,by rw [v,min_eq_right (val _ p).le]⟩)⟩
  · exact fun i hi => ⟨(u.gap i (mem_sdiff.mp hi).1).1,fun _ e =>
      (u.gap _ (mem_sdiff.mp hi).1).2 _ (mem_sdiff.mp e).1⟩
  exact fun i hi e => u.away i (mem_sdiff.mp hi).1 (mem_sdiff.mp e).1
lemma divide_pick (sub:T⊆L) (n:T.card=b) (e:(T ∩ H).card=h) :
    ∃ z:Pick H h × Pick (L \ H) (b-h), T=z.1.val ∪ z.2.val:= by
  have a:T\H ⊆ L\H:= sdiff_subset_sdiff sub (Subset.refl H)
  have c:(T\H).card=b-h:= by
    have:= card_sdiff_add_card_inter T H
    omega
  refine ⟨(⟨_,mem_powersetCard.mpr ⟨inter_subset_right,e⟩⟩,⟨_,mem_powersetCard.mpr ⟨a,c⟩⟩),?_⟩
  change T=(T ∩ H) ∪ (T \ H)
  ext i
  simp only [mem_union,mem_inter,mem_sdiff]
  by_cases u:i∈H <;> simp [u]
def toll (q r b h:ℕ):ℕ:=
  ∑ e∈range (b+1), (h.choose e * (q-h).choose (b-e)) * (2^b * excluding r (h-e))
theorem omissions {α:Type} (v:Function.Involutive F) (c:H⊆openings F) (z:(openings F).card=q)
    (A:Finset α) (om:α→Levels N) (leg:∀ x∈A, Legal (openings F) F b (om x))
    (price:∀ (B:Finset α), B⊆A→∀ V, (∀ x∈B, om x=V) →
      B.card ≤ excluding r (H\hits F V).card):A.card ≤ toll q r b H.card:= by
  unfold toll
  let sel:= fun x => hits F (om x)
  refine Diagram.cases_sum _ _ (fun x => (sel x ∩ H).card) _ ?_ ?_
  · intro x hx
    have t:(sel x).card=b:= ((leg _ hx).selected v).2
    exact mem_range.mpr (Nat.lt_succ_of_le ((card_le_card inter_subset_left).trans_eq t))
  intro e _ B sub eq
  let β:= Pick H e × Pick (openings F \ H) (b-e)
  have w:Nat.card β=H.card.choose e * (q-H.card).choose (b-e):= by
    rw [Nat.card_prod,pick_card,pick_card,card_sdiff_of_subset c,z]
  rw [← w]
  refine Diagram.cases_code B sel (fun u:β => u.1.val ∪ u.2.val) _ ?_ ?_
  · intro x hx
    have j:= (leg _ (sub hx)).selected v
    exact divide_pick j.1 j.2 (eq _ hx)
  intro C su same
  by_cases y:C.Nonempty
  · obtain ⟨x,hx⟩:= y
    let T:= sel x
    have n:T.card=b:= ((leg _ (sub (su hx))).selected v).2
    have t:Nat.card ↥T.powerset=2^b:= by rw [Nat.card_eq_finsetCard,card_powerset,n]
    rw [← t]
    refine Diagram.cases_code C om (fun W:↥T.powerset => expand F T W.val) _ ?_ ?_
    · exact fun i hi => (leg _ (sub (su hi))).flags v (same _ hi x hx)
    intro U u hom
    by_cases l:U.Nonempty
    · obtain ⟨j,hj⟩:= l
      have g:= price U (u.trans (su.trans sub)) (om j) fun i hi => hom i hi _ hj
      have d:= eq _ (su (u hj))
      have i:= card_sdiff_add_card_inter H (sel j)
      rw [inter_comm,d] at i
      have w':(H \ hits F (om j)).card=H.card-e:= by
        change (H \ sel j).card=_
        omega
      rwa [w'] at g
    rw [not_nonempty_iff_eq_empty.mp l,card_empty];exact Nat.zero_le _
  rw [not_nonempty_iff_eq_empty.mp y,card_empty];exact Nat.zero_le _
end
end Gaps.Patches
namespace Gaps.Squares
variable {r:ℕ} {M:PM r} {f g:Fin r→Fin r} {I:Set (Fin r)} {x y z:Fin r}
def Protect (M:PM r) (x y:Fin r):= ∀ i, x ≤ i→i≤y→x≤M.val i
def rangeOf (x y:Fin r):= {i | x ≤ i ∧ i≤y}
lemma inside:z∈rangeOf x y ↔ x≤z ∧ z≤y:= Iff.rfl
lemma seg_range (x y:Fin r):Segment (rangeOf x y):= by
  intro a b c u v ab bc
  exact ⟨u.1.trans ab.le,bc.le.trans v.2⟩
lemma enclosed (h:Matching f) (u:x≤y) (t:f x=y):Stable f (rangeOf x y):= by
  subst y
  intro z i
  obtain ⟨p,q⟩:= inside.mp i
  rw [inside]
  by_cases b:z=x
  · rw [b];exact ⟨u,le_rfl⟩
  by_cases c:z=f x
  · rw [c,h.inv];exact ⟨le_rfl,u⟩
  exact ⟨le_of_not_gt (fun w => h.nest z x w (p.lt_of_ne (Ne.symm b)) (q.lt_of_ne c)),
    le_of_not_gt (fun w => h.nest (f x) z (by rw [h.inv];omega) (q.lt_of_ne c) w)⟩
lemma Protect.rep (h:Protect M x y) {z} (a:z∈rangeOf x y) :
    Squares.rep M z∈rangeOf x y:= by
  rw [inside,Squares.rep]
  exact ⟨le_min a.1 (h _ a.1 a.2),(min_le_left _ _).trans a.2⟩
lemma Protect.shorter (h:Protect M x y) (e:z≤y):Protect M x z:=
  fun i u v => h i u (v.trans e)
lemma Protect.clear (t:Protect M x y) (h:Layer M f):Clear (down M f) (rangeOf x y):= by
  intro i a out lt j b v c
  have w:i<M.val i:= by
    by_contra k
    rw [down,ite_eq_right k] at lt
    exact lt.false
  have u:j<M.val j:= by
    by_contra k
    rw [down,ite_eq_right k] at c
    exact c.false
  have s:f i∉rangeOf x y:= by
    intro e
    exact out (by rw [down,ite_eq_left w]; exact t.rep e)
  have l:f i < i:= by
    rcases lt_trichotomy (f i) i with b|b|b
    · exact b
    · exact (s (b.symm ▸ a)).elim
    exact (lt.asymm ((h.opens w).mpr b)).elim
  have e:= nc_clear h.mat (seg_range _ _) i a s l j b v ((h.opens u).mp c)
  rw [down,ite_eq_left u,Squares.rep]
  exact (min_le_left _ _).trans_lt e
lemma Layer.protected (h:Layer M f) (t:Protect M x y) :
    Stable (down M f) (rangeOf x y) ↔ Stable h.project (rangeOf x y):= by
  obtain ⟨g,a,b⟩:= planar_spec h.inv
  exact ⟨clear_transfer (seg_range _ _) h.inv g.inv a b (nc_clear g (seg_range _ _)),
    clear_transfer (seg_range _ _) g.inv h.inv (fun i => (a i).symm)
      (fun i => (b i).symm) (t.clear h)⟩
lemma Layer.protected_bound (h:Layer M f) (a:x≤f x) (t:Protect M x (f x)) :
    h.project x ≤ f x:= by
  have h1:= enclosed h.mat a rfl
  have h2:Stable (down M f) (rangeOf x (f x)):= by
    intro z i
    by_cases b:z<M.val z
    · rw [down,ite_eq_left b]
      exact t.rep (h1 _ i)
    rwa [down,ite_eq_right b]
  exact ((h.protected t).mp h2 x ⟨le_rfl,a⟩).2
lemma Layer.between (h:Layer M f) (z:x < M.val x)
    (a:x≤h.project x) (t:Protect M x (h.project x)) :
    down M f x ≤ h.project x ∧ h.project x ≤ f x:= by
  have p:= (h.protected t).mpr (enclosed (planar_spec h.inv).1 a rfl)
  constructor
  · exact (p _ ⟨le_rfl,a⟩).2
  apply le_of_not_gt
  intro w
  have v:= (planar_spec h.inv).2.1 x
  have e:x≤down M f x:= le_of_not_gt (fun d => a.not_gt (v.mp d))
  rw [down,ite_eq_left z,rep] at e
  exact w.not_ge (h.protected_bound (e.trans (min_le_left _ _)) (t.shorter w.le))
def Siblings (M:PM r) (x y:Fin r):=
  x<M.val x ∧ M.val x<y ∧ y<M.val y ∧
    ∀ i, M.val x < i→i<y→M.val x < M.val i ∧ M.val i<y
lemma Siblings.protect (s:Siblings M x y):Protect M x y:= by
  obtain ⟨a,b,c,e⟩:= s
  intro i h u
  rcases h.eq_or_lt with i'|g
  · rw [← i'];exact a.le
  rcases lt_trichotomy i (M.val x) with p|p|p
  · exact le_of_not_gt (fun t => M.property.1.nest i x t g p)
  · rw [p,M.property.1.inv]
  rcases u.eq_or_lt with t|t
  · rw [t];omega
  exact (a.trans (e _ p t).1).le
lemma Layer.inside_sibling (h:Layer M f) (s:Siblings M x y) (e:h.project x=y) :
    down M f x=y:= by
  have t:= s.protect
  obtain ⟨a,b,c,m⟩:= s
  subst y
  obtain ⟨d,v⟩:= h.between a (a.trans b).le t
  have w:= (h.opens a).mpr ((a.trans b).trans_le v)
  have p:M.val (f x) < f x:= by
    rcases lt_or_gt_of_ne (M.property.2 (f x)) with q|q
    · exact q
    exact (h.mat.nest (f x) (M.val x) (by rw [h.mat.inv];exact a)
      (b.trans_le v) (by rw [h.comm];exact q)).elim
  rw [down,ite_eq_left a,rep,min_eq_right p.le] at d w ⊢
  refine d.eq_or_lt.elim id fun u => ?_
  have i:M.val x < M.val (f x):= by
    rcases lt_trichotomy (M.val (f x)) (M.val x) with z|z|z
    · exact (M.property.1.nest (M.val x) (M.val (f x)) (by rw [M.property.1.inv];exact w)
        z (by rw [M.property.1.inv];omega)).elim
    · exact ((M.property.1.inv.injective z).not_gt (by omega)).elim
    exact z
  have l:= (m _ i u).2
  rw [M.property.1.inv] at l
  omega
theorem Layer.sibling (h:Layer M f) (s:Siblings M x y) (e:h.project x=y) :
    f x=M.val y:= by
  have d:= h.inside_sibling s e
  have a:= s.1
  have i:= s.2.1
  rw [down,ite_eq_left a,rep] at d
  rcases min_choice (f x) (M.val (f x)) with z|z <;> rw [z] at d
  · have v:= s.2.2.1
    rw [← d] at i v
    exact (h.mat.nest (f x) (M.val x) (by rw [h.mat.inv];exact a) i
      (by rw [h.comm];exact v)).elim
  rw [← d,M.property.1.inv]
end Gaps.Squares
namespace Gaps.Patches.Diagram
open Finset
variable {N:ℕ} (d:Diagram N) {a b x y:Fin N}
open Squares
def jump:= down d.M d.f
lemma jump_active (x):x∈lives d.M d.f ↔ d.jump x≠x:= d.h.mem_lives x
lemma jump_inv:Function.Involutive d.jump:= d.h.inv
lemma warm_first (h:x∈d.first) (u:d.red x=true) :
    x∈openings d.M.val ∧ d.slot x∈openings d.M.val ∧ d.slot x=d.f x ∧ d.jump x=d.slot x:= by
  have v:= (d.mem_first _).mp h
  have b:= d.order x v.1.le
  have e:d.slot x=d.f x:= by rw [slot,u];rfl
  have m:d.M.val x=d.bridge x:= by rw [bridge,u];rfl
  have n:d.M.val (d.slot x)=d.across x:= by rw [e];rfl
  have t:x<d.M.val x:= by omega
  have w:d.slot x<d.M.val (d.slot x):= by omega
  exact ⟨Gaps.opens.mpr t,Gaps.opens.mpr w,e,by rw [jump,down,ite_eq_left t,rep,← e,min_eq_left w.le]⟩
lemma cool_first (h:x∈d.first) (u:d.red x=false) (v:(d.slot x).val=x.val+1)
    (w:(d.across x).val=x.val+2) :
    Siblings d.M x (d.across x) ∧ d.f x=d.M.val (d.across x) ∧ d.jump x=d.across x:= by
  have r:= (d.mem_first _).mp h
  have a:d.slot x=d.M.val x:= by rw [slot,u];rfl
  have b:d.bridge x=d.f x:= by rw [bridge,u];rfl
  have c:d.f x=d.M.val (d.across x):= (d.M.property.1.inv _).symm
  have i:= d.order x r.1.le
  have n:d.across x≠d.f x:= d.M.property.2 _
  have j:d.across x<d.f x:= by omega
  refine ⟨⟨by omega,by omega,by omega,fun t _ _ => by omega⟩,c,?_⟩
  rw [jump,down,ite_eq_left (show x<d.M.val x by omega),rep]
  exact min_eq_right j.le
def Ready (H:Levels N):= ∀ i∈H, i∈d.first ∧ (d.slot i).val=i.val+1 ∧
    (d.red i=true ∨ (d.across i).val=i.val+2)
variable {d} {H:Levels N}
lemma Ready.locate (t:d.Ready H) (v:x∈H):x∈openings d.M.val ∧
    d.jump x ∈ openings d.M.val ∧ NextOn (openings d.M.val) x (d.jump x):= by
  obtain ⟨f,s,a⟩:= t _ v
  cases z:d.red x
  · obtain ⟨g,_,u⟩:= d.cool_first f z s (a.resolve_left (by simp [z]))
    rw [u,Gaps.opens,Gaps.opens]
    have h:(d.across x).val=x.val+2:= a.resolve_left (by simp [z])
    have o:d.slot x=d.M.val x:= by rw [slot,z];rfl
    refine ⟨g.1,g.2.2.1,g.1.trans g.2.1,?_⟩
    intro j hj l r
    have m:j=d.M.val x:= by omega
    rw [Gaps.opens,m,d.M.property.1.inv] at hj
    omega
  obtain ⟨h,p,_,u⟩:= d.warm_first f z
  rw [u]
  exact ⟨h,p,nextOn_of_succ s⟩
lemma Ready.sub (t:d.Ready H):H⊆openings d.jump:= fun _ hi =>
  Gaps.opens.mpr (t.locate hi).2.2.1
lemma Ready.short (t:d.Ready H):Short (openings d.M.val) H d.jump:= by
  refine ⟨fun _ e => (t.locate e).1,fun _ e => (t.locate e).2.1,
    fun _ e => (t.locate e).2.2,?_⟩
  intro i hi z
  have v:= Gaps.opens.mp (t.sub z)
  rw [d.jump_inv] at v
  exact (Gaps.opens.mp (t.sub hi)).not_gt v
variable (d)
def projected:On (lives d.M d.f):= by
  have v:= planar_spec d.h.inv
  refine ⟨d.h.project,v.1,?_⟩
  intro i
  have s:= v.2.1 i
  have t:= v.2.2 i
  rw [d.h.mem_lives]
  unfold Layer.project
  omega
lemma project_open (x):x<d.projected.val x ↔ x<d.M.val x ∧ x<d.f x:= by
  have v:= (planar_spec d.h.inv).2.2 x
  change x<d.h.project x ↔ _
  rw [← v]
  by_cases h:x<d.M.val x
  · rw [and_iff_right h,d.h.opens h]
  simp [down,h]
lemma project_unique {e:Diagram N} (h:d.M=e.M)
    (w:lives d.M d.f = lives e.M e.f) (p:d.projected.val=e.projected.val) :
    d=e:= by
  have u (i) (l:i<d.M.val i):d.f i=i ↔ e.f i=i:= by
    have m:i<e.M.val i:= by rwa [← h]
    have z:i∈lives d.M d.f ↔ i∈lives e.M e.f:= by rw [w]
    apply not_iff_not.mp
    simpa [lives,skip,l,m] using z
  have v (i) (l:i<d.M.val i):i<d.f i ↔ i<e.f i:= by
    have m:i<e.M.val i:= by rwa [← h]
    rw [← and_iff_right l (b:=i<d.f i),← and_iff_right m (b:=i<e.f i),
      ← project_open,← project_open,p]
  obtain ⟨M,f,t⟩:= d
  obtain ⟨M',f',t'⟩:= e
  change M=M' at h
  subst M'
  have a:f=f':= Squares.unique t t' u v
  subst f'
  rfl
lemma forced (z:x<y) (w:y.val=x.val+1) (h:d.projected.val x=y) :
    d.f x=y:= by
  have a:= ((d.project_open x).mp (by rwa [h])).2
  have b:= (planar_spec d.h.inv).2.1 y
  have v:d.h.project y<y:= by
    change d.projected.val y<y
    rw [← h,d.projected.property.1.inv]
    rwa [h]
  have c:= b.mpr v
  have m:y<d.M.val y:= by
    by_contra j
    rw [down,ite_eq_right j] at c
    exact c.false
  have j:d.f y≤y:= le_of_not_gt fun i => c.not_gt ((d.h.opens m).mpr i)
  have n:d.f y≠y:= by
    intro e
    rw [down,ite_eq_left m,e,rep,min_eq_left m.le] at c
    exact c.false
  rcases lt_trichotomy (d.f y) x with s|s|s
  · by_contra j
    exact d.h.mat.nest y x s z (by omega)
  · exact (congrArg d.f s.symm).trans (d.h.mat.inv y)
  omega
variable {d} {e:Diagram N}
lemma Ready.avoids (t:d.Ready H) (m:d.M=e.M) (w:∀ i, d.f i≠e.f i) (i) (hi:i∈H) :
    e.projected.val i ≠ d.jump i:= by
  obtain ⟨f,s,b⟩:= t _ hi
  cases z:d.red i
  · obtain ⟨g,a,u⟩:= d.cool_first f z s (b.resolve_left (by simp [z]))
    rw [u]
    rw [m] at g a
    exact fun p => w i (a.trans (e.h.sibling g p).symm)
  obtain ⟨_,_,a,u⟩:= d.warm_first f z
  rw [u]
  exact fun p => w i (a.symm.trans (e.forced ((d.mem_first _).mp f).1 s p).symm)
end Gaps.Patches.Diagram
namespace Gaps.Patches
open Squares Finset
variable {N k r q a b h:ℕ} {D S H:Levels N} {F:Fin N→Fin N} {x y:Fin N}
abbrev Survive (N a b:ℕ):=
  {z:Restricted N a b // ∀ i, z.2.1.val.val i≠z.2.2.val.val i}
def front (x:Survive N a b):Diagram N:= inspect x.val
def back (x:Survive N a b):Diagram N:= ⟨x.val.1.1,x.val.2.2.val.val,x.val.2.2.val.property.1⟩
def lost (x:Survive N a b):Levels N:= x.val.1.2.2.val
lemma lost_size (x:Survive N a b):(lost x).card=b:= Pick.size _
lemma lost_sub (x:Survive N a b):lost x⊆openings (front x).M.val:=
  (Pick.sub x.val.1.2.2).trans sdiff_subset
lemma back_set (x:Survive N a b) :
    lives (back x).M (back x).f = openings (front x).M.val \ lost x:= x.val.2.2.val.property.2
lemma legal_front (x:Survive N a b) :
    Legal (openings (front x).jump) (front x).jump b (lost x):= by
  refine ⟨?_,lost_size x,x.val.2.1.property,rfl⟩
  intro i hi
  refine ((front x).jump_active i).mp ?_
  have e:lives (front x).M (front x).f=fstSet x.val.1:= x.val.2.1.val.property.2
  rw [e]
  exact Pick.sub x.val.1.2.2 hi
lemma both_read {u v:Survive N a b} (e:front u = front v) (h:back u = back v):u=v:= by
  have c:u.val.1.2.1.val=v.val.1.2.1.val:=
    (first_skips u.val).symm.trans ((congrArg Diagram.singles e).trans (first_skips v.val))
  have s:u.val.1.2.2.val=v.val.1.2.2.val:= (second_skips u.val).symm.trans
    ((congrArg (fun d => skip d.M d.f) h).trans (second_skips v.val))
  have t:u.val.1.1=v.val.1.1:= congrArg Diagram.M e
  have a1:u.val.2.1.val.val=v.val.2.1.val.val:= congrArg Diagram.f e
  have a2:u.val.2.2.val.val=v.val.2.2.val.val:= congrArg Diagram.f h
  apply Subtype.ext
  obtain ⟨⟨⟨M,A,B⟩,i,j⟩,_⟩:= u
  obtain ⟨⟨⟨M',A',B'⟩,i',j'⟩,_⟩:= v
  change M=M' at t
  subst M'
  have u1:A=A':= Subtype.ext c
  subst A'
  have u2:B=B':= Subtype.ext s
  subst B'
  have u3:i=i':= Subtype.ext (Subtype.ext a1)
  have u4:j=j':= Subtype.ext (Subtype.ext a2)
  subst i'
  subst j'
  rfl
lemma first_totals (e:N=2*k) (x:Survive N a b) :
    (front x).first.card=(k-a)/2 ∧ (front x).singles.card=a ∧
      (openings (front x).jump).card=(k-a)/2:= by
  have t:= (front x).length
  have g:(front x).singles.card=a:= by rw [front,first_skips,Pick.size]
  have u:= half (front x).jump_inv (front x).jump_active
  have l:= twice (front x).M
  rw [lives,card_sdiff_of_subset (skip_in _ _),← Diagram.singles_eq_skip] at u
  omega
lemma slice (e:N=2*k) (ev:k-b=2*r) (d:Diagram N) (u:d.Ready H)
    (A:Finset (Survive N a b)) (v:∀ z∈A, front z=d) :
    A.card ≤ toll ((k-a)/2) r b H.card:= by
  by_cases w:A.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp w,card_empty];exact Nat.zero_le _
  obtain ⟨z,hz⟩:= w
  have q:= (first_totals e z).2.2
  rw [v z hz] at q
  refine omissions d.jump_inv u.sub q A lost ?_ ?_
  · intro i hi
    simpa only [v i hi] using legal_front i
  intro B sub V same
  by_cases t:B.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp t,card_empty];exact Nat.zero_le _
  obtain ⟨y,hy⟩:= t
  let S:= openings d.M.val \ V
  have s:V ⊆ openings d.M.val:= by rw [← same y hy,← v y (sub hy)];exact lost_sub y
  have g:S.card=2*r:= by
    have l:= twice d.M
    have m:= lost_size y
    rw [same y hy] at m
    rw [card_sdiff_of_subset s]
    omega
  have short:= u.short.unhit (V:=V) d.jump_inv
  rw [← short.count g]
  have bad (x) (hx:x∈B):lives (back x).M (back x).f=S:= by
    rw [back_set,v x (sub hx),same x hx]
  let word:= fun i:Survive N a b => (back i).projected.val
  refine le_trans (Diagram.cases_code B word (fun f:Avoid S (H \ hits d.jump V) d.jump =>
    f.val.val) 1 ?_ ?_) (Nat.mul_one _).le
  · intro i hi
    refine ⟨⟨⟨word i,(back i).projected.property.1,?_⟩,?_⟩,rfl⟩
    · intro j
      exact ((back i).projected.property.2 j).trans (by rw [bad i hi])
    intro j hj
    have good:∀ l, d.f l≠(back i).f l:= by rw [← v i (sub hi)];exact i.property
    have eq:d.M=(back i).M:= by rw [← v i (sub hi)];rfl
    exact u.avoids eq good j (mem_sdiff.mp hj).1
  intro T tz agree
  apply card_le_one.mpr
  intro i hi j hj
  have l:= (v i (sub (tz hi))).trans (v j (sub (tz hj))).symm
  have eq:(front i).M=(front j).M:= congrArg Diagram.M l
  exact both_read l ((back i).project_unique (e:=back j) eq
    ((bad i (tz hi)).trans (bad j (tz hj)).symm) (agree i hi j hj))
def outside (hx:x.val=0) (hy:y.val+1=N) (w:x<y)
    (p:x∈S) (q:y∈S) (g:On (Column.rem S x y)):On S:= by
  let f:= fun z => if z=x then y else if z=y then x else g.val z
  have px:f x=y:= by simp [f]
  have py:f y=x:= by simp [f,w.ne']
  have untouched (i) (r:i≠x) (t:i≠y):f i=g.val i:= by simp [f,r,t]
  have m:g.val x=x:= (g.property.2 _).mpr (by simp [Column.mem_rem])
  have n:g.val y=y:= (g.property.2 _).mpr (by simp [Column.mem_rem])
  refine ⟨f,⟨?_,?_⟩,?_⟩
  · intro i
    by_cases r:i=x
    · rw [r,px,py]
    by_cases t:i=y
    · rw [t,py,px]
    rw [untouched i r t,untouched _ (fun e => r (g.property.1.inv.injective (e.trans m.symm)))
      (fun e => t (g.property.1.inv.injective (e.trans n.symm))),g.property.1.inv]
  · intro i j v w z
    have u:i≠x:= by omega
    have b:i≠y:= by omega
    have c:j≠x:= by omega
    have d:j≠y:= by omega
    rw [untouched i u b] at v
    rw [untouched j c d] at z
    exact g.property.1.nest _ _ v w z
  intro i
  by_cases u:i=x
  · rw [u,px]
    exact iff_of_false w.ne' (not_not.mpr p)
  by_cases v:i=y
  · rw [v,py]
    exact iff_of_false w.ne (not_not.mpr q)
  rw [untouched _ u v,g.property.2,Column.mem_rem,and_iff_left (And.intro u v)]
lemma outside_at (hx:x.val=0) (hy:y.val+1=N) (w:x<y)
    (p:x∈S) (q:y∈S) (g:On (Column.rem S x y)) (i) :
    (outside hx hy w p q g).val i=if i=x then y else if i=y then x else g.val i:= rfl
end Gaps.Patches
namespace Gaps.Patches.Diagram
open Finset
variable {N:ℕ} (d:Diagram N) {a b x y:Fin N}
section
def startsClosed (w:Report):Bool:= (w 0).map Sign.token == some false
abbrev cold:Hue:= some false
section
variable {α β γ:Type}
lemma partition_sum (A:Finset α) (S:Finset β) (g:α→β) (w:β→ℕ) (m:ℕ)
    (h:∀ x∈A, g x∈S)
    (f:∀ i∈S, ∀ B ⊆ A, (∀ x∈B, g x=i)→B.card*m ≤ w i) :
    A.card*m ≤ ∑ i∈S, w i:= by
  classical
  have t:= sum_fiberwise_of_maps_to (s:=A) (t:=S) (g:=g) h (fun _ => m)
  simp only [sum_const,smul_eq_mul] at t
  rw [← t]
  exact sum_le_sum fun i hi => f i hi _ (filter_subset _ _) fun _ u => (mem_filter.mp u).2
lemma partition_code (A:Finset α) [Fintype β] (g:α→γ) (read:β→γ) (w:β→ℕ) (m:ℕ)
    (h:∀ x∈A, ∃ y, g x=read y)
    (f:∀ i, ∀ B ⊆ A, (∀ x∈B, g x=read i)→B.card*m ≤ w i) :
    A.card*m ≤ ∑ i, w i:= by
  classical
  let U:= fun i => A.filter fun x => g x=read i
  have a:A⊆univ.biUnion U:= by
    intro x hx
    obtain ⟨y,hy⟩:= h x hx
    exact mem_biUnion.mpr ⟨y,mem_univ _,mem_filter.mpr ⟨hx,hy⟩⟩
  have v:= Nat.mul_le_mul_right m ((card_le_card a).trans card_biUnion_le)
  rw [sum_mul] at v
  exact v.trans (sum_le_sum fun i _ => f i _ (filter_subset _ _) fun _ hx => (mem_filter.mp hx).2)
end
end
lemma reached (t:x∈d.first) (z:y.val=x.val+1):d.tag y=d.number x:= by
  have a:= ((d.mem_first _).mp t).1
  have u:x∈d.active y:= by rw [pending];omega
  have w:d.label x=d.number x:= by rw [label,d.starts_key t]
  refine le_antisymm (Finset.sup_le ?_) (w.symm.trans_le (d.holds u))
  intro i hi
  have c:= ((d.pending _ _).mp hi).1
  rcases (show i≤x by omega).eq_or_lt with k|k
  · rw [k,w]
  exact (d.older hi u k).le.trans_eq w
lemma not_started (t:x∈d.first) (k:y≤x):d.tag y<d.number x:= by
  by_cases v:0<d.tag y
  · obtain ⟨i,hi,eq⟩:= d.owner v
    have g:d.key i < x:=
      (min_le_left _ _).trans_lt ((((d.pending _ _).mp hi).1).trans_le k)
    exact eq.symm.trans_lt (d.number_lt g t)
  have:= d.number_pos t
  omega
lemma forced_short (t:x∈d.first)
    (h:startsClosed (d.record (d.number x))=true) :
    (d.slot x).val=x.val+1:= by
  have a:= ((d.mem_first _).mp t).1
  let i:Fin N:= ⟨x.val+1,by omega⟩
  have j:i.val=x.val+1:= rfl
  have w:= d.reached t j
  have e:((d.chunk (d.number x)).filter fun z => z < i).card=0:= by
    refine card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr ?_)
    intro z hz
    obtain ⟨b,c⟩:= mem_filter.mp hz
    exact (d.not_started t (show z≤x by omega)).ne ((d.chunk_mem _ _).mp b)
  have r:= d.read_record i
  rw [w,e] at r
  rw [startsClosed,r,beq_iff_eq,Option.map_some,Option.some.injEq,tick] at h
  have s:d.slot i < i:= lt_of_not_ge (of_decide_eq_false h)
  by_contra d0
  have v:d.interior x i:= ⟨by omega,by omega⟩
  have u:= (d.slots v).1
  omega
def written (k:ℕ) (S:Finset (Fin N)):= (S.filter fun i => d.number i<k).card
lemma before_one (S:Finset (Fin N)) (u:S⊆d.first):d.written 1 S=0:= by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro i
  simp only [mem_filter,not_and]
  exact fun hi => (d.number_pos (u hi)).not_gt
lemma all_written (S:Finset (Fin N)):d.written (d.first.card+1) S=S.card:= by
  rw [written,filter_true_of_mem (fun i _ => Nat.lt_succ_of_le (d.number_le i))]
lemma written_step (S:Finset (Fin N)) (u:S⊆d.first) (t:x∈d.first) :
    d.written (d.number x+1) S=d.written (d.number x) S + if x∈S then 1 else 0:= by
  unfold written
  have z:= card_filter_add_card_filter_not (s:=S.filter fun i => d.number i<d.number x+1)
    (fun i => d.number i<d.number x)
  have w:(S.filter fun i => d.number i<d.number x+1).filter (fun i => d.number i<d.number x) =
      S.filter (fun i => d.number i<d.number x):= by
    ext i
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,by omega⟩,h.2⟩⟩
  have a:(S.filter fun i => d.number i<d.number x+1).filter (fun i => ¬d.number i<d.number x) =
      S.filter (fun i => i=x):= by
    ext i
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨hi,b⟩,c⟩
      exact ⟨hi,d.number_inj (u hi) t (by omega)⟩
    rintro ⟨hi,rfl⟩
    exact ⟨⟨hi,by omega⟩,by omega⟩
  rw [w,a] at z
  have b:S.filter (fun i => i=x) = if x∈S then {x} else ∅:= by
    ext i
    by_cases h:x∈S <;> by_cases g:i=x <;> simp [g,h]
  rw [b] at z
  by_cases v:x∈S <;> simpa only [v,ite_true,ite_false,card_singleton,card_empty] using z.symm
end Gaps.Patches.Diagram
end
end
