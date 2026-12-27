module
public import LeapsInBounds.Proofs.Staircase.Column
public import LeapsInBounds.Proofs.Staircase.Reserve
import all LeapsInBounds.Proofs.MapFoldingCatalan
import all LeapsInBounds.Proofs.RootedGaps.Bridge
import all LeapsInBounds.Proofs.Staircase.Projection
import all LeapsInBounds.Proofs.Staircase.Column
import all LeapsInBounds.Proofs.Staircase.Parity
set_option maxHeartbeats 2500000
@[expose] public section
noncomputable section
namespace Gaps.Column
open Finset Classical
variable {r p:ℕ} {D:Levels r} {A:On D} {x y z:Fin r}
def Ear (A:On D) (x:Fin r):Prop:=
 x < A.val x ∧ ((∀ z ∈ D,x < z → z < A.val x → False) ∨
   (∀ z ∈ D,x ≤ z ∧ z ≤ A.val x))
lemma separate (h:x < A.val x) (k:y < A.val y) (e:x≠y) :
   x≠A.val y ∧ A.val x≠y ∧ A.val x≠A.val y:=by
 refine ⟨?_,?_,fun t => e (A.property.1.inv.injective t)⟩
 · intro b
   rw [b,A.property.1.inv] at h
   exact lt_asymm h k
 · intro b
   rw [← b,A.property.1.inv] at k
   exact lt_asymm h k
lemma inner (hx:x < z) (hz:z < A.val x):x < A.val z ∧ A.val z < A.val x:=by
 have e:= A.property.1.inv
 constructor
 · rcases lt_trichotomy x (A.val z) with a|a|a
   · exact a
   · rw [a,e] at hz
     exact (lt_irrefl _ hz).elim
   exact (A.property.1.nest z x a hx hz).elim
 rcases lt_trichotomy (A.val z) (A.val x) with a|a|a
 · exact a
 · exact (hx.ne (e.injective a.symm)).elim
 exact (A.property.1.nest (A.val x) z (by rwa [e]) hz a).elim
lemma smallest_inside (h:x < A.val x) :
   ∃ y,Ear A y ∧ x ≤ y ∧ A.val y ≤ A.val x:=by
 let S:= (openings A.val).filter fun y => x ≤ y ∧ A.val y ≤ A.val x
 have hm (u):u ∈ S ↔ u<A.val u ∧ x≤u ∧ A.val u≤A.val x:=by
   simp only [S,mem_filter,opens]
 obtain ⟨y,hy,best⟩:= exists_max_image S id ⟨x,(hm _).mpr ⟨h,le_rfl,le_rfl⟩⟩
 obtain ⟨a,b,c⟩:= (hm _).mp hy
 refine ⟨y,⟨a,.inl ?_⟩,b,c⟩
 intro u hu l w
 obtain ⟨v,t⟩:= inner (A:=A) l w
 rcases lt_or_gt_of_ne ((On.active A).mp hu) with z|z
 · exact v.not_ge (best (A.val u) ((hm _).mpr
     ⟨by rwa [A.property.1.inv],b.trans v.le,by rw [A.property.1.inv];exact w.le.trans c⟩))
 exact l.not_ge (best u ((hm _).mpr ⟨z,b.trans l.le,t.le.trans c⟩))
lemma two_ears (size:D.card = 2*p) (hp:2 ≤ p) (A:On D) :
   ∃ x y,Ear A x ∧ Ear A y ∧ x ≠ y:=by
 let S:= openings A.val
 have hS:S.card=p:= On.opening_size A size
 have ne:S.Nonempty:= card_pos.mp (by omega)
 obtain ⟨x,hx,left⟩:= exists_min_image S id ne
 obtain ⟨y,hy,right⟩:= exists_max_image S A.val ne
 have a:x<A.val x:= opens.mp hx
 have b:y<A.val y:= opens.mp hy
 by_cases e:x=y
 · subst y
   have u:Ear A x:=by
     refine ⟨a,.inr ?_⟩
     intro z hz
     rcases lt_or_gt_of_ne ((On.active A).mp hz) with h|h
     · have t:A.val z ∈ S:= opens.mpr (by rwa [A.property.1.inv])
       have g:= right _ t
       rw [A.property.1.inv] at g
       exact ⟨(left _ t).trans h.le,g⟩
     have t:z ∈ S:= opens.mpr h
     exact ⟨left _ t,h.le.trans (right _ t)⟩
   have v:(S.erase x).Nonempty:= card_pos.mp (by rw [card_erase_of_mem hx];omega)
   obtain ⟨z,hz⟩:= v
   obtain ⟨e,w⟩:= mem_erase.mp hz
   obtain ⟨k,t,l,_⟩:= smallest_inside (A:=A) (opens.mp w)
   exact ⟨x,k,u,t,((lt_of_le_of_ne (left _ w) e.symm).trans_le l).ne⟩
 have xy:x < y:= lt_of_le_of_ne (left _ hy) e
 have d:A.val x < y:=by
   rcases lt_trichotomy (A.val x) y with t|t|t
   · exact t
   · exact ((separate a b e).2.1 t).elim
   exact ((inner (A:=A) xy t).2.not_ge (right _ hx)).elim
 obtain ⟨i,f,_,g⟩:= smallest_inside (A:=A) a
 obtain ⟨j,t,u,_⟩:= smallest_inside (A:=A) b
 exact ⟨i,j,f,t,(((f.1.trans_le g).trans d).trans_le u).ne⟩
end Gaps.Column
namespace Gaps.Column
open Finset Classical
variable {r p:ℕ} {D S:Levels r} {A:On D} {x y z:Fin r}
def join (h:Ear A x) (hx:x∈S) (hy:A.val x∈S) (sub:S ⊆ D)
   (f:On (rem S x (A.val x))):On S:=by
 let g:= fun z => if z=x then A.val x else if z=A.val x then x else f.val z
 have a:x<A.val x:= h.1
 have e:= f.property.1.inv
 have old (u) (b:u≠x) (c:u≠A.val x):g u=f.val u:=by simp [g,b,c]
 have gx:g x=A.val x:=by simp [g]
 have gy:g (A.val x)=x:=by simp [g,a.ne']
 have shrink (u) (b:u ≠ x) (c:u ≠ A.val x) :
     f.val u ≠ x ∧ f.val u ≠ A.val x:=by
   have q:f.val x=x:= (f.property.2 x).mpr (by simp [mem_rem])
   have t:f.val (A.val x)=A.val x:= (f.property.2 _).mpr (by simp [mem_rem])
   exact ⟨fun z => b (e.injective (z.trans q.symm)),fun z => c (e.injective (z.trans t.symm))⟩
 have fixed (u):g u=u ↔ u∉S:=by
   by_cases b:u=x
   · rw [b,gx];exact iff_of_false a.ne' (not_not.mpr hx)
   by_cases c:u=A.val x
   · rw [c,gy];exact iff_of_false a.ne (not_not.mpr hy)
   rw [old u b c,f.property.2,mem_rem,and_iff_left (And.intro b c)]
 have span (u) (q:g u ≠ u):u∈D:= sub (by by_contra k;exact q ((fixed u).mpr k))
 have inv:Function.Involutive g:=by
   intro u
   by_cases b:u=x
   · rw [b,gx,gy]
   by_cases c:u=A.val x
   · rw [c,gy,gx]
   have m:= shrink u b c
   rw [old u b c,old _ m.1 m.2,e]
 refine ⟨g,⟨inv,?_⟩,fixed⟩
 intro u v l m k
 have su:= span u (l.trans m).ne
 have sv:= span v (m.trans k).ne'
 have lu:= span (g u) (by rw [inv];exact (l.trans m).ne')
 have lv:= span (g v) (by rw [inv];exact (m.trans k).ne)
 by_cases b:u=x
 · rw [b,gx] at l;exact a.asymm (l.trans (b ▸ m))
 by_cases c:u=A.val x
 · rw [c,gy] at l
   rw [c] at m k
   rcases h.2 with w|w
   · exact w v sv l m
   exact k.not_ge (w _ lv).2
 by_cases d:v=x
 · rw [d,gx] at k
   rw [d] at l m
   rcases h.2 with w|w
   · exact w u su m k
   exact l.not_ge (w _ lu).1
 by_cases t:v=A.val x
 · rw [t,gy] at k;rw [t] at m;exact a.asymm (m.trans k)
 rw [old u b c] at l;rw [old v d t] at k
 exact f.property.1.nest _ _ l m k
end Gaps.Column
namespace Gaps.Column
open Finset Classical
variable {r p:ℕ} {D:Levels r} {A:On D} {x y z:Fin r}
abbrev Options (A:On D):= Σ L:Marks A 2 true,On (D \ L.val)
instance finiteOptions (A:On D):Finite (Options A):=
 finSigma (fun _ => inferInstance)
def links (v:Options A):= v.2.val
lemma link_eq (v:Options A) (t:Fin r) (ht:t∈D) :
   links v t=t ↔ t∈v.1.val:=by
 simp [links,v.2.property.2,ht]
lemma links_injective:Function.Injective (links (A:=A)):=by
 rintro ⟨L,f⟩ ⟨K,g⟩ h
 have e:L=K:=by
   apply Subtype.ext
   ext t
   by_cases ht:t∈D
   · exact (link_eq ⟨L,f⟩ t ht).symm.trans (by rw [h];exact link_eq ⟨K,g⟩ t ht)
   exact iff_of_false (fun u => ht (L.property.1 u)) (fun u => ht (K.property.1 u))
 subst K
 exact Sigma.ext rfl (heq_of_eq (Subtype.ext h:f=g))
def budget (p:ℕ):= p.choose 2 * 2^2 * catalan (p-1)
lemma options_card (A:On D) (size:D.card = 2*p) :
   Nat.card (Options A) = budget p:=by
 refine (sigma_const (N:=catalan (p-1))
   (β:=fun L:Marks A 2 true => On (D \ L.val)) ?_).trans ?_
 · intro L
   apply On.card
   rw [card_sdiff_of_subset L.property.1,size,L.property.2.1];omega
 rw [Marks.card A 2 size,budget]
lemma rem_diff (D K:Levels r) (x y):rem (D \ K) x y = rem D x y \ K:=by
 ext
 simp only [mem_rem,mem_sdiff]
 tauto
def transport {T U:Levels r} (f:On T) (e:T=U):On U:=
 ⟨f.val,by rw [← e];exact f.property⟩
lemma gap (_hx:x < A.val x) (k:z≠x) (l:z≠A.val x) :
   (drop A x).val z = A.val z:=by
 rw [drop_val,ite_eq_right (not_or.mpr ⟨k,l⟩)]
abbrev Shared (A:On D) (x:Fin r):= {v:Options A // links v x=A.val x}
def addEdge (h:Ear A x) (v:Options (drop A x)):Options A:=by
 let L:Marks A 2 true:= ⟨v.1.val,fun t e => (mem_rem.mp (v.1.property.1 e)).1,
   v.1.property.2.1,by
     intro _ t ht
     have k:= mem_rem.mp (v.1.property.1 ht)
     rw [← gap h.1 k.2.1 k.2.2]
     exact v.1.property.2.2 rfl t ht⟩
 have a:x∈D\L.val:= mem_sdiff.mpr ⟨(On.active A).mpr h.1.ne',fun e =>
   (mem_rem.mp (v.1.property.1 e)).2.1 rfl⟩
 have b:A.val x∈D\L.val:= mem_sdiff.mpr ⟨On.partner A ((On.active A).mpr h.1.ne'),fun e =>
   (mem_rem.mp (v.1.property.1 e)).2.2 rfl⟩
 exact ⟨L,join h a b sdiff_subset (transport v.2 (rem_diff D L.val x (A.val x)).symm)⟩
lemma add_links (h:Ear A x) (v:Options (drop A x)) (z) :
   links (addEdge h v) z =
     if z=x then A.val x else if z=A.val x then x else links v z:= rfl
lemma add_inj (h:Ear A x):Function.Injective (addEdge h):=by
 intro v u e
 apply links_injective
 funext t
 by_cases k:t=x ∨ t=A.val x
 · have out:t ∉ rem D x (A.val x):=by rw [mem_rem];tauto
   exact ((v.2.property.2 t).mpr (fun w => out (mem_sdiff.mp w).1)).trans
     ((u.2.property.2 t).mpr (fun w => out (mem_sdiff.mp w).1)).symm
 have z:= congrFun (congrArg links e) t
 rw [add_links,add_links,ite_eq_right (not_or.mp k).1,ite_eq_right (not_or.mp k).1,
   ite_eq_right (not_or.mp k).2,ite_eq_right (not_or.mp k).2] at z
 exact z
def removeEdge (a:x<A.val x) (v:Shared A x):Options (drop A x):=by
 have e:v.val.2.val x=A.val x:= v.property
 have hx:x∈D:= (On.active A).mpr a.ne'
 have hy:A.val x∈D:= On.partner A hx
 have ex:x∉v.val.1.val:= fun t => a.ne' (e.symm.trans ((link_eq v.val _ hx).mpr t))
 have ey:A.val x∉v.val.1.val:=by
   intro t
   have z:= (link_eq v.val _ hy).mpr t
   change v.val.2.val _=_ at z
   exact a.ne ((v.val.2.property.1.inv x).symm.trans ((congrArg v.val.2.val e).trans z))
 let L:Marks (drop A x) 2 true:=
   ⟨v.val.1.val,fun t ht => mem_rem.mpr ⟨v.val.1.property.1 ht,fun u => ex (u ▸ ht),
       fun u => ey (u ▸ ht)⟩,v.val.1.property.2.1,by
      intro _ t ht
      rw [gap a (fun u => ex (u ▸ ht)) (fun u => ey (u ▸ ht))]
      exact v.val.1.property.2.2 rfl _ ht⟩
 exact ⟨L,transport (drop v.val.2 x) (by rw [e,rem_diff])⟩
lemma remove_links (a:x<A.val x) (v:Shared A x) (z) :
   links (removeEdge a v) z =
     if z=x ∨ z=A.val x then z else links v.val z:=by
 change (if z=x ∨ z=links v.val x then z else links v.val z) = _
 rw [v.property]
lemma remove_inj (a:x<A.val x):Function.Injective (removeEdge a):=by
 intro v u e
 apply Subtype.ext
 apply links_injective
 funext t
 by_cases k:t=x ∨ t=A.val x
 · rcases k with rfl|rfl
   · exact v.property.trans u.property.symm
   have hit (w:Shared A x):links w.val (A.val x) = x:=by
     exact (congrArg (links w.val) w.property.symm).trans (w.val.2.property.1.inv x)
   exact (hit v).trans (hit u).symm
 have z:= congrFun (congrArg links e) t
 rw [remove_links,remove_links,ite_eq_right k,ite_eq_right k] at z
 exact z
lemma charge_union {α:Type} [Finite α] (P Q R:α → Prop)
   (v:∀ u,R u → ¬ P u) (w:∀ u,R u → ¬ Q u) :
   Nat.card {u // R u} + Nat.card {u // P u} + Nat.card {u // Q u} ≤
     Nat.card α + Nat.card {u:{a // Q a} // P u.val}:=by
 let g:= fun u:{a // Q a} => P u.val
 have h:Nat.card {u // P u} + Nat.card {u // ¬ P u} = Nat.card α:=by
   rw [← Nat.card_sum,Nat.card_congr (Equiv.sumCompl P)]
 have k:Nat.card {u // g u} + Nat.card {u // ¬ g u} = Nat.card {a // Q a}:=by
   rw [← Nat.card_sum,Nat.card_congr (Equiv.sumCompl g)]
 let f:{u // R u} ⊕ {u // ¬ g u} → {u // ¬ P u}
   | .inl a => ⟨a.val,v a.val a.property⟩
   | .inr a => ⟨a.val.val,a.property⟩
 have i:Function.Injective f:=by
   rintro (a|a) (b|b) e
   · have t:a.val=b.val:= congrArg (fun u:{u // ¬ P u} => u.val) e
     exact congrArg Sum.inl (Subtype.ext t)
   · have t:a.val=b.val.val:= congrArg Subtype.val e
     exact (w _ a.property (t.symm ▸ b.val.property)).elim
   · have t:a.val.val=b.val:= congrArg Subtype.val e
     exact (w _ b.property (t ▸ a.val.property)).elim
   have t:a.val.val=b.val.val:= congrArg (fun u:{u // ¬ P u} => u.val) e
   exact congrArg Sum.inr (Subtype.ext (Subtype.ext t))
 have j:= Nat.card_le_card_of_injective f i
 rw [Nat.card_sum] at j
 change _ ≤ _ + Nat.card {u // g u}
 omega
lemma drop_size (e:x<A.val x) (size:D.card=2*p) :
   (rem D x (A.val x)).card=2*(p-1):=by
 have hx:= (On.active A).mpr e.ne'
 rw [rem_card hx (On.partner A hx) e.ne,size];omega
lemma shared_card (h:Ear A x) (size:D.card=2*p) :
   Nat.card (Shared A x) = budget (p-1):=by
 rw [← options_card (drop A x) (drop_size h.1 size)]
 apply le_antisymm (Nat.card_le_card_of_injective (removeEdge h.1) (remove_inj h.1))
 let f:Options (drop A x) → Shared A x:= fun u =>
   ⟨addEdge h u,by rw [add_links,ite_eq_left rfl]⟩
 exact Nat.card_le_card_of_injective f (fun _ _ e => add_inj h (congrArg Subtype.val e))
lemma intersection (a:x<A.val x) (b:y<A.val y) (e:x≠y) (size:D.card=2*p) :
   Nat.card {v:Shared A x // links v.val y=A.val y} ≤ budget (p-2):=by
 have c:= (separate a b e).2.1.symm
 have r:(drop A x).val y=A.val y:= gap a e.symm c
 have u:y < (drop A x).val y:= b.trans_eq r.symm
 let g:{v:Shared A x // links v.val y=A.val y} → Shared (drop A x) y:=
   fun v => ⟨removeEdge a v.val,by
     rw [remove_links,ite_eq_right (not_or.mpr ⟨e.symm,c⟩)]
     exact v.property.trans r.symm⟩
 have hu:Function.Injective g:= fun _ _ eq =>
   Subtype.ext (remove_inj a (congrArg Subtype.val eq))
 refine (Nat.card_le_card_of_injective _ hu).trans ?_
 refine (Nat.card_le_card_of_injective _ (remove_inj u)).trans_eq ?_
 rw [options_card (drop (drop A x) y) (drop_size u (drop_size a size))]
 rw [Nat.sub_sub]
def apart (v:Options A):Prop:= ∀ x ∈ D,links v x ≠ A.val x
abbrev Simple (A:On D):= {v:Options A // apart v}
def limit (p:ℕ):= budget p + budget (p-2) - 2*budget (p-1)
theorem simple_le (size:D.card=2*p) (hp:2 ≤ p) (A:On D) :
   Nat.card (Simple A) ≤ limit p:=by
 obtain ⟨x,y,u,v,e⟩:= two_ears size hp A
 have h:= charge_union (fun z:Options A => links z y=A.val y)
   (fun z => links z x=A.val x) apart
   (fun _ a => a _ ((On.active A).mpr v.1.ne'))
   (fun _ a => a _ ((On.active A).mpr u.1.ne'))
 change Nat.card (Simple A) + Nat.card (Shared A y) + Nat.card (Shared A x) ≤ _ at h
 rw [shared_card v size,shared_card u size,options_card A size] at h
 have z:= h.trans (Nat.add_le_add_left (intersection u.1 v.1 e size) _)
 unfold limit
 omega
end Gaps.Column
end
end
noncomputable section
namespace LeapsInBounds.Proofs.MapFoldingCatalan
open Folding Gaps Gaps.Column Finset
variable {m n p:ℕ}
private def vAll (s:Stack (m+1) n) (q:Fin 2) (x:Lev (m+1) n):=
 s (step q (s.symm x).1,(s.symm x).2)
private lemma vAt (s:Stack (m+1) n) (q:Fin 2) (i:Fin (m+1)) (j:Fin (n+1)) :
   vAll s q (s (i,j)) = s (step q i,j):=by simp [vAll]
private lemma vAll_match (s:Stack (m+1) n) (hs:IsFolding s) (q:Fin 2):Matching (vAll s q):=by
 refine ⟨fun x => by simp [vAll,step_twice q _],?_⟩
 intro x y
 obtain ⟨⟨i,j⟩,rfl⟩:= s.surjective x
 obtain ⟨⟨k,l⟩,rfl⟩:= s.surjective y
 rw [vAt,vAt]
 intro h₁ h₂ h₃
 have hi:step q i ≠ i:=by intro e; rw [e] at h₁; exact lt_asymm h₁ h₂
 have hk:step q k ≠ k:=by intro e; rw [e] at h₃; exact lt_asymm h₂ h₃
 rcases step_dir q i hi with ⟨pa,ea⟩ | ⟨pa,ea⟩ <;>
   rcases step_dir q k hk with ⟨pb,eb⟩ | ⟨pb,eb⟩
 · apply hs.1 (i,j) (step q i,j) (k,l) (step q k,l) ea rfl eb rfl (pa.trans pb.symm)
   unfold Cross; omega
 · apply hs.1 (i,j) (step q i,j) (step q k,l) (k,l) ea rfl eb rfl (pa.trans pb.symm)
   unfold Cross; omega
 · apply hs.1 (step q i,j) (i,j) (k,l) (step q k,l) ea rfl eb rfl (pa.trans pb.symm)
   unfold Cross; omega
 · apply hs.1 (step q i,j) (i,j) (step q k,l) (k,l) ea rfl eb rfl (pa.trans pb.symm)
   unfold Cross; omega
private def spine (s:Stack (m+1) n) (q:Fin 2) (x:Lev (m+1) n):=
 if x ∈ firsts s then vAll s q x else x
private lemma fst_mem (s:Stack (m+1) n) (i:Fin (m+1)):s (i,0)∈firsts s:=
 (mem_firsts _ _).mpr ⟨i,rfl⟩
private lemma spine_at (s:Stack (m+1) n) (q:Fin 2) (i:Fin (m+1)) :
   spine s q (s (i,0)) = s (step q i,0):=by
 rw [spine,ite_eq_left (fst_mem _ _),vAt]
private lemma spine_match (s:Fold (m+1) n) (q:Fin 2):Matching (spine s.val q):=by
 refine ⟨?_,?_⟩
 · intro x
   by_cases h:x∈firsts s.val
   · obtain ⟨i,h⟩:= (mem_firsts _ _).mp h
     change s.val (i,0)=x at h
     rw [← h,spine_at,spine_at,step_twice]
   rw [spine,spine,ite_eq_right h,ite_eq_right h]
 intro x y a b c
 rw [spine] at a c
 split at a
 · split at c
   · exact (vAll_match s.val s.property q).nest x y a b c
   exact b.asymm c
 exact a.asymm b
private def firstPair (hm:m+1=2*p) (s:Fold (m+1) n):On (firsts s.val):=by
 refine ⟨spine s.val 0,spine_match s 0,?_⟩
 intro x
 refine ⟨?_,fun h => ite_eq_right h⟩
 intro e h
 obtain ⟨i,h⟩:= (mem_firsts _ _).mp h
 change s.val (i,0)=x at h
 rw [← h,spine_at] at e
 exact rowFree hm i (Prod.mk.inj (s.val.injective e)).1
private def outerPoints (s:Stack (m+1) n):Levels ((m+1)*(n+1)):=
 {s (0,0),s (Fin.last m,0)}
private lemma row_right (hm:m+1=2*p) (i:Fin (m+1)) :
   step 1 i = i ↔ i=0 ∨ i=Fin.last m:=by
 rw [step_fixed]
 change (i=0 ∧ 0 ≠ (1:ℕ)) ∨ (i=Fin.last m ∧ m%2=1) ↔ _
 omega
private lemma points (s:Stack (m+1) n) (i:Fin (m+1)) :
   s (i,0) ∈ outerPoints s ↔ i=0 ∨ i=Fin.last m:=by
 simp [outerPoints,s.injective.eq_iff]
private def edgePair (hm:m+1=2*p) (hp:2≤p) (s:Fold (m+1) n) :
   Marks (firstPair hm s) 2 true:=by
 refine ⟨outerPoints s.val,?_,?_,?_⟩
 · intro x hx
   rw [outerPoints,mem_insert,mem_singleton] at hx
   rcases hx with rfl|rfl <;> exact fst_mem _ _
 · have e:s.val (0,0) ≠ s.val (Fin.last m,0):=by
     rw [ne_eq,s.val.injective.eq_iff,Prod.ext_iff];simp only [Fin.ext_iff,Fin.val_last,Fin.val_zero]
     omega
   simp [outerPoints,e]
 intro _ x hx
 change spine s.val 0 x ∉ outerPoints s.val
 rw [outerPoints,mem_insert,mem_singleton] at hx
 have away (i:Fin (m+1)) (e:i=0 ∨ i=Fin.last m) :
     ¬(step 0 i=0 ∨ step 0 i=Fin.last m):=by
   have h:= step_dir 0 i (rowFree hm i)
   simp only [Fin.ext_iff,Fin.val_zero,Fin.val_last] at e ⊢
   omega
 rcases hx with rfl|rfl <;> rw [spine_at,points]
 · exact away _ (.inl rfl)
 exact away _ (.inr rfl)
private def otherColumn (hm:m+1=2*p) (hp:2≤p) (s:Fold (m+1) n) :
   Simple (firstPair hm s):=by
 refine ⟨⟨edgePair hm hp s,⟨spine s.val 1,spine_match s 1,?_⟩⟩,?_⟩
 · intro x
   by_cases h:x∈firsts s.val
   · obtain ⟨i,h⟩:= (mem_firsts _ _).mp h
     change s.val (i,0)=x at h
     change _ ↔ x ∉ firsts s.val \ outerPoints s.val
     rw [← h,spine_at,s.val.injective.eq_iff,Prod.ext_iff,and_iff_left rfl,
       row_right hm,mem_sdiff,points,and_iff_right (fst_mem _ _),not_not]
   rw [spine,ite_eq_right h]
   exact iff_of_true rfl (fun v => h (mem_sdiff.mp v).1)
 intro x hx
 obtain ⟨i,h⟩:= (mem_firsts _ _).mp hx
 change s.val (i,0)=x at h
 change spine s.val 1 x ≠ spine s.val 0 x
 rw [← h,spine_at,spine_at,ne_eq,s.val.injective.eq_iff,Prod.ext_iff]
 unfold step
 split_ifs <;> simp only [Fin.ext_iff,Fin.val_zero,Fin.val_one] at * <;> omega
end LeapsInBounds.Proofs.MapFoldingCatalan
namespace LeapsInBounds.Proofs.MapFoldingCatalan
open Folding Gaps Gaps.Column Gaps.Squares Finset
variable {m p n:ℕ}
private def compressCol {r:ℕ} {D:Levels r} (A:On D)
   (h:D.card=2*p) (hp:2≤p):Simple A ↪ Fin (Column.limit p):=by
 classical
 let:= Fintype.ofFinite (Simple A)
 have z:= simple_le h hp A
 rw [Nat.card_eq_fintype_card] at z
 exact Classical.choice (Function.Embedding.nonempty_of_card_le (by rwa [Fintype.card_fin]))
private lemma decodeCol {r:ℕ} {D E:Levels r} {A:On D} {B:On E}
   (h:D.card=2*p) (g:E.card=2*p) (hp:2≤p)
   {x:Simple A} {y:Simple B} (e:D=E) (a:A.val=B.val)
   (b:compressCol A h hp x=compressCol B g hp y) :
   x.val.1.val=y.val.1.val ∧ links x.val=links y.val:=by
 subst E
 have u:= Subtype.ext a
 subst B
 have w:= (compressCol A h hp).injective b
 subst y
 exact ⟨rfl,rfl⟩
private def colTicket (hm:m+1=2*p) (hp:2≤p) (s:Fold (m+1) n):=
 (compressCol (firstPair hm s) ((card_firsts _).trans hm) hp (otherColumn hm hp s),
   decide (s.val (0,0)<s.val (Fin.last m,0)))
private lemma sortedTwo {α:Type} [LinearOrder α] {a b c d:α}
   (e:({a,b}:Finset α) = {c,d}) (h:a<b ↔ c<d):a=c:=by
 have u:a∈({c,d}:Finset α):=by rw [← e];simp
 have v:c∈({a,b}:Finset α):=by rw [e];simp
 simp only [mem_insert,mem_singleton] at u v
 rcases u with u|rfl
 · exact u
 rcases v with v|rfl
 · exact v.symm
 exact le_antisymm (le_of_not_gt (fun t => t.asymm (h.mpr t)))
   (le_of_not_gt (fun t => t.asymm (h.mp t)))
private lemma firstPair_eq (hm:m+1=2*p) (ho:n%2=0) (s t:Fold (m+1) n)
   (hv:vertical s.val=vertical t.val) (e:mate s.val=mate t.val) :
   (firstPair hm s).val=(firstPair hm t).val:=by
 funext x
 change (if x∈firsts s.val then vertical s.val x else x)=
   (if x∈firsts t.val then vertical t.val x else x)
 rw [sameFirsts ho s.val t.val e,hv]
private lemma col_equal (hm:m+1=2*p) (hp:2≤p) (ho:n%2=0) (s t:Fold (m+1) n)
   (hv:vertical s.val=vertical t.val) (e:mate s.val=mate t.val)
   (k:colTicket hm hp s=colTicket hm hp t):s=t:=by
 obtain ⟨q,d⟩:= decodeCol (A:=firstPair hm s) (B:=firstPair hm t)
   (x:=otherColumn hm hp s) (y:=otherColumn hm hp t)
   ((card_firsts s.val).trans hm) ((card_firsts t.val).trans hm) hp
   (sameFirsts ho s.val t.val e) (firstPair_eq hm ho s t hv e) (congrArg Prod.fst k)
 change outerPoints s.val=outerPoints t.val at q
 have first:s.val (0,0)=t.val (0,0):=
   sortedTwo q (decide_eq_decide.mp (congrArg Prod.snd k))
 have cmp:spine s.val=spine t.val:=by
   funext u;fin_cases u
   · exact firstPair_eq hm ho s t hv e
   exact d
 have all (i:Fin (m+1)):s.val (i,0)=t.val (i,0):=by
   induction i using Fin.induction with
   | zero => exact first
   | succ i ih =>
     let u:Fin 2:= ⟨i.val%2,by omega⟩
     have h:step u i.castSucc=i.succ:=by simp [step,u,i.isLt,Fin.ext_iff]
     have a:= congrFun (congrFun cmp u) (s.val (i.castSucc,0))
     rw [spine_at,ih,spine_at,h] at a
     exact a
 apply Subtype.ext
 apply Equiv.ext
 rintro ⟨i,j⟩
 induction j using Fin.induction with
 | zero => exact all i
 | succ j ih =>
   let u:Fin 2:= ⟨j.val%2,by omega⟩
   have h:step u j.castSucc=j.succ:=by simp [step,u,j.isLt,Fin.ext_iff]
   have a:= congrFun (congrFun e u) (s.val (i,j.castSucc))
   rw [mate_cell,ih,mate_cell,h] at a
   exact a
@[expose] public def colBudget (p:ℕ):=
 Audit.choose p 2 * 2^2 * Audit.cat (p-1)
@[expose] public def colLimit (p:ℕ):=
 colBudget p + colBudget (p-2) - 2*colBudget (p-1)
end LeapsInBounds.Proofs.MapFoldingCatalan
namespace LeapsInBounds.Proofs.MapFoldingCatalan
open Folding Gaps Gaps.Squares Gaps.Patches Finset
variable {m p n t v:ℕ} {ids:List ℕ}
public theorem survive_column_upper (hm:m+1=2*p) (hp:2≤p) (hn:2≤n) (ho:n%2=0) :
   UpperBound (m+1) (n+1)
     (Nat.card (Survive ((m+1)*(n+1)) p p) * (Column.limit p * 2)):=by
 have a:missA p n=p:=by rw [missA,ite_eq_left ho]
 have b:missB p n=p:=by rw [missB,ite_eq_left ho]
 unfold UpperBound
 have c:Nat.card (Survive ((m+1)*(n+1)) (missA p n) (missB p n) ×
     (Fin (Column.limit p) × Bool)) =
     Nat.card (Survive ((m+1)*(n+1)) p p) * (Column.limit p * 2):=by
   rw [a,b,Nat.card_prod,Nat.card_prod,Nat.card_fin]
   simp [Nat.card_eq_fintype_card]
 rw [← c]
 let f:= fun s:Fold (m+1) n => (actualRow hm hn s,colTicket hm hp s)
 apply Nat.card_le_card_of_injective f
 intro s t e
 obtain ⟨hv,he⟩:= actualRecover hm hn s t (congrArg Prod.fst e)
 exact col_equal hm hp ho s t hv he (congrArg Prod.snd e)
