module
public import LeapsInBounds.Proofs.Staircase.Projection
import all LeapsInBounds.Proofs.MapFoldingCatalan
import all LeapsInBounds.Proofs.RootedGaps.Bridge
import all LeapsInBounds.Proofs.Staircase.Projection
set_option maxHeartbeats 2500000
namespace LeapsInBounds.Proofs.MapFoldingCatalan
open Folding
public theorem three_pairings {a b c d:ℕ} (ab:a ≠ b) (ac:a ≠ c)
   (ad:a ≠ d) (bc:b ≠ c) (bd:b ≠ d) (cd:c ≠ d)
   (h:¬Cross a b c d) (v:¬Cross a c b d):Cross a d b c:=by
 simp only [Cross,min_def,max_def] at *
 split_ifs at * <;> omega
end LeapsInBounds.Proofs.MapFoldingCatalan
@[expose] public section
noncomputable section
open LeapsInBounds.Folding
namespace Gaps.Flags
variable {r m k:ℕ}
def X (a b c d:Fin r):= Cross a b c d
def Around (a b c d:Fin r):=
 (a<b∧b<c∧c<d)∨(b<c∧c<d∧d<a) ∨
 (c<d∧d<a∧a<b)∨(d<a∧a<b∧b<c)
lemma alternate (a b c d:Fin r):X a b c d ↔ Around a c b d∨Around a d b c:=by
 simp only [X,Cross,Around,Fin.lt_def,min_def,max_def]
 constructor
 · split_ifs <;> rintro (⟨h,g,t⟩|⟨h,g,t⟩) <;> omega
 · rintro ((⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)|(⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)) <;>
     split_ifs <;> omega
lemma x_embed (f:Fin k → Fin r) (hf:StrictMono f) (a b c d) :
   X (f a) (f b) (f c) (f d) ↔ X a b c d:=by
 simp only [alternate,Around,hf.lt_iff_lt]
lemma rotate_back (i a b c d:Fin r) :
   Around (turn i a) (turn i b) (turn i c) (turn i d) → Around a b c d:=by
 rintro (⟨x,y,z⟩|⟨x,y,z⟩|⟨x,y,z⟩|⟨x,y,z⟩)
 · exact cyclic_four i _ _ _ _ x y z
 · have:= cyclic_four i _ _ _ _ x y z; unfold Around; tauto
 · have:= cyclic_four i _ _ _ _ x y z; unfold Around; tauto
 · have:= cyclic_four i _ _ _ _ x y z; unfold Around; tauto
lemma x_rotate (i a b c d:Fin r) :
   X (turn i a) (turn i b) (turn i c) (turn i d) ↔ X a b c d:=by
 have e (a b c d:Fin r):Around (turn i a) (turn i b) (turn i c) (turn i d) ↔ Around a b c d:=by
   refine ⟨rotate_back _ _ _ _ _,fun h => ?_⟩
   let z:= turn i i
   have he (x):turn (turn i z) (turn i x) = x:=by
     rw [turn_comp,Equiv.symm_apply_apply]
     apply Fin.ext
     simp only [turn_val,Fin.le_def,show z.val = 0 from turn_self i]
     split <;> omega
   apply rotate_back (turn i z)
   simpa only [he]
 rw [alternate,alternate,e,e]
end Gaps.Flags
end
end
noncomputable section
namespace LeapsInBounds.Proofs.MapFoldingCatalan
open Folding Gaps Finset
variable {m n:ℕ}
private def indexRow (s u:Stack m n) (i:Fin m):= (u.symm (s (i,0))).1
private theorem indexInj (s u:Stack m n) (h:mate s = mate u) :
   Function.Injective (indexRow s u):=by
 intro i j e
 obtain ⟨⟨k,l⟩,he⟩:= s.surjective (u (indexRow s u i,0))
 have h':k = i:=by
   have a:= same_row u s h.symm (indexRow s u i) (u.symm (s (i,0))).2
   change (s.symm (u ((u.symm (s (i,0))).1,(u.symm (s (i,0))).2))).1 = _ at a
   rw [Prod.mk.eta,Equiv.apply_symm_apply,Equiv.symm_apply_apply,← he,Equiv.symm_apply_apply] at a
   exact a.symm
 have a:= same_row u s h.symm (indexRow s u j) (u.symm (s (j,0))).2
 rw [e] at he
 rw [← he,Equiv.symm_apply_apply] at a
 change (s.symm (u ((u.symm (s (j,0))).1,(u.symm (s (j,0))).2))).1 = _ at a
 rw [Prod.mk.eta,Equiv.apply_symm_apply,Equiv.symm_apply_apply] at a
 exact h'.symm.trans a.symm
private def orderRows (s:Fold m n):Equiv.Perm (Fin m):=
 let h:= indexInj s.val (reference s.val) (ref_mate _).symm
 Equiv.ofBijective _ ⟨h,Finite.surjective_of_injective h⟩
private theorem rowCases (s t:Stack m n) (ho:n%2 ≠ 0) (h:mate s = mate t)
   (i:Fin m) (he:(t.symm (s (i,0))).1 = i) :
   (∀ j,s (i,j) = t (i,j)) ∨ (∀ j,s (i,j) = t (i,Fin.rev j)):=by
 have e:= (edge_iff t _).1 ((even_edges _ _ ho h _).1
   ((edge_iff s (s (i,0))).2 (by simp)))
 rcases e with e|e
 · left
   intro j
   induction j using Fin.induction with
   | zero => exact (t.apply_symm_apply _).symm.trans (congrArg t (Prod.ext he e))
   | succ j ih =>
     let p:Fin 2:= ⟨j.val%2,by omega⟩
     have hj:step p j.castSucc = j.succ:=by simp [step,p,j.isLt,Fin.ext_iff]
     have a:= congrFun (congrFun h p) (s (i,j.castSucc))
     rw [mate_cell,ih,mate_cell] at a
     simpa only [hj] using a
 · right
   intro j
   induction j using Fin.induction with
   | zero =>
     rw [Fin.rev_zero]
     exact (t.apply_symm_apply _).symm.trans (congrArg t (Prod.ext he e))
   | succ j ih =>
     let p:Fin 2:= ⟨j.val%2,by omega⟩
     have hj:step p j.castSucc = j.succ:=by simp [step,p,j.isLt,Fin.ext_iff]
     have hr:step p j.castSucc.rev = j.succ.rev:=by
       unfold step
       split_ifs <;> simp only [p,Fin.ext_iff,Fin.val_rev,Fin.val_succ,Fin.val_castSucc] at * <;> omega
     have a:= congrFun (congrFun h p) (s (i,j.castSucc))
     rw [mate_cell,ih,mate_cell] at a
     simpa only [hj,hr] using a
private theorem rigidity (s t:Fold m n) (ho:n%2 ≠ 0) (h:mate s.val = mate t.val)
   (hp:orderRows s = orderRows t) (hm:0 < m)
   (hb:s.val (⟨0,hm⟩,0) < s.val (⟨0,hm⟩,Fin.last n) ↔
         t.val (⟨0,hm⟩,0) < t.val (⟨0,hm⟩,Fin.last n)):s = t:=by
 let u:= reference s.val
 have ht:mate t.val = mate u:= h.symm.trans (ref_mate _).symm
 have rows (i:Fin m):(t.val.symm (s.val (i,0))).1 = i:=by
   apply indexInj t.val u ht
   have hi:= DFunLike.congr_fun hp i
   change indexRow s.val u i = indexRow t.val (reference t.val) i at hi
   rw [← ref_eq h] at hi
   rw [← hi]
   have a:= same_row t.val u ht (t.val.symm (s.val (i,0))).1 (t.val.symm (s.val (i,0))).2
   rw [Prod.mk.eta,Equiv.apply_symm_apply] at a
   exact a.symm
 obtain _|m:= m
 · omega
 have allRows (i:Fin (m+1)):∀ j,s.val (i,j) = t.val (i,j):=by
   induction i using Fin.induction with
   | zero =>
     rcases rowCases _ _ ho h 0 (rows _) with good|bad
     · exact good
     · have e₀:= bad 0
       have e₁:= bad (Fin.last n)
       rw [Fin.rev_zero] at e₀
       rw [show (Fin.last n).rev = 0 by apply Fin.ext; simp] at e₁
       change s.val (0,0) < s.val (0,Fin.last n) ↔ t.val (0,0) < t.val (0,Fin.last n) at hb
       rw [e₀,e₁] at hb
       have ne:t.val (0,0) ≠ t.val (0,Fin.last n):=by
         simp only [ne_eq,t.val.injective.eq_iff,Prod.mk.injEq,Fin.ext_iff,Fin.val_last,Fin.val_zero]
         omega
       omega
   | succ i ih =>
     rcases rowCases _ _ ho h i.succ (rows _) with good|bad
     · exact good
     · let l:Fin (n+1):= ⟨n/2,by omega⟩
       let r:Fin (n+1):= ⟨n/2+1,by omega⟩
       have hl:l.rev = r:=by simp only [Fin.ext_iff,l,r,Fin.val_rev]; omega
       have hr:r.rev = l:=by simp only [Fin.ext_iff,l,r,Fin.val_rev]; omega
       have h₁:= t.property.2 (i.castSucc,l) (i.castSucc,r) (i.succ,l) (i.succ,r)
         rfl rfl rfl rfl rfl
       have h₂:= t.property.1 (i.castSucc,l) (i.succ,l) (i.castSucc,r) (i.succ,r)
         rfl rfl rfl rfl rfl
       have h₃:= s.property.1 (i.castSucc,l) (i.succ,l) (i.castSucc,r) (i.succ,r)
         rfl rfl rfl rfl rfl
       rw [ih,ih,bad,bad,hl,hr] at h₃
       exfalso
       apply h₃
       apply three_pairings _ _ _ _ _ _ h₁ h₂ <;>
         simp only [ne_eq,← Fin.ext_iff,t.val.injective.eq_iff,Prod.mk.injEq] <;>
         simp only [Fin.ext_iff,Fin.val_succ,Fin.val_castSucc,l,r] <;> omega
 exact Subtype.ext (Equiv.ext fun ⟨i,j⟩ => allRows i j)
end LeapsInBounds.Proofs.MapFoldingCatalan
namespace LeapsInBounds.Proofs.MapFoldingCatalan
open Folding Gaps Gaps.Squares Finset
variable {m n p:ℕ}
private def jointRef (s:Stack (m+1) n):Stack (m+1) n:=
 Classical.choose (show ∃ u:Stack (m+1) n,mate u=mate s ∧ vertical u=vertical s from ⟨s,rfl,rfl⟩)
private theorem sameRef (s:Stack (m+1) n) :
   mate (jointRef s)=mate s ∧ vertical (jointRef s)=vertical s:=
 Classical.choose_spec
   (show ∃ u:Stack (m+1) n,mate u=mate s ∧ vertical u=vertical s from ⟨s,rfl,rfl⟩)
private theorem congrRef {s t:Stack (m+1) n} (hv:vertical s=vertical t) (hp:mate s=mate t) :
   jointRef s=jointRef t:=by
 unfold jointRef
 congr 1
 funext u
 rw [hv,hp]
private def pairIndex (s:Fold (m+1) n):= indexRow s.val (jointRef s.val)
private lemma pairIndex_step (s:Fold (m+1) n) (i:Fin (m+1)) :
   pairIndex s (step 0 i) = step 0 (pairIndex s i):=by
 let u:= jointRef s.val
 change (u.symm (s.val (step 0 i,0))).1 = step 0 (u.symm (s.val (i,0))).1
 have e:vertical u = vertical s.val:= (sameRef s.val).2
 rw [← vcell,← e,vertical,Equiv.symm_apply_apply]
private def initial (hm:m+1=2*p) (u:Fin p):Fin (m+1):= ⟨2*u.val,by omega⟩
private def groupIndex (hm:m+1=2*p) (i:Fin (m+1)):Fin p:= ⟨i.val/2,by omega⟩
private lemma step_iff (hm:m+1=2*p) (i j:Fin (m+1)) :
   groupIndex hm i = groupIndex hm j ↔ i=j ∨ i=step 0 j:=by
 unfold groupIndex step
 split_ifs <;> simp only [Fin.ext_iff,Fin.val_zero] at * <;> omega
private def groups (hm:m+1=2*p) (s:Fold (m+1) n):=
 fun i:Fin p => groupIndex hm (pairIndex s (initial hm i))
private lemma groups_inj (hm:m+1=2*p) (s:Fold (m+1) n):Function.Injective (groups hm s):=by
 have hi:Function.Injective (pairIndex s):=
   indexInj _ _ (sameRef s.val).1.symm
 intro i j e
 rcases (step_iff hm _ _).mp e with a|a
 · have b:= hi a
   simp only [initial,Fin.ext_iff] at b
   exact Fin.ext (by omega)
 · rw [← pairIndex_step] at a
   have b:= hi a
   unfold initial step at b
   split_ifs at b <;> simp only [Fin.val_zero,Fin.ext_iff] at * <;> omega
public abbrev PairOrder (p:ℕ):= Equiv.Perm (Fin p) × (Fin p → Bool)
private def rowTicket (hm:m+1=2*p) (s:Fold (m+1) n):PairOrder p:=
 (Equiv.ofBijective _ ⟨groups_inj hm s,Finite.surjective_of_injective (groups_inj hm s)⟩,
   fun i => decide ((pairIndex s (initial hm i)).val%2=0))
private theorem sameIndex (hm:m+1=2*p) {s t:Fold (m+1) n} (e:rowTicket hm s=rowTicket hm t) :
   pairIndex s=pairIndex t:=by
 have a (j:Fin p):pairIndex s (initial hm j)=pairIndex t (initial hm j):=by
   have b:groups hm s j=groups hm t j:= DFunLike.congr_fun (congrArg Prod.fst e) j
   have c:decide ((pairIndex s (initial hm j)).val%2=0) =
       decide ((pairIndex t (initial hm j)).val%2=0):= congrFun (congrArg Prod.snd e) j
   simp only [groups,groupIndex,Fin.ext_iff] at b
   simp only [decide_eq_decide] at c
   exact Fin.ext (by omega)
 funext i
 have hi:groupIndex hm i = groupIndex hm (initial hm (groupIndex hm i)):=by
   simp only [groupIndex,initial,Fin.ext_iff]
   omega
 rcases (step_iff hm _ _).mp hi with h|h
 · exact (congrArg (pairIndex s) h).trans ((a _).trans (congrArg (pairIndex t) h.symm))
 calc
   _ = pairIndex s (step 0 (initial hm (groupIndex hm i))):= congrArg _ h
   _ = pairIndex t (step 0 (initial hm (groupIndex hm i))):=by rw [pairIndex_step,pairIndex_step,a]
   _ = _:= congrArg _ h.symm
private theorem align (hm:m+1=2*p) {s t:Fold (m+1) n}
   (hv:vertical s.val=vertical t.val) (hp:mate s.val=mate t.val)
   (e:rowTicket hm s=rowTicket hm t) (i:Fin (m+1)) :
   (t.val.symm (s.val (i,0))).1 = i:=by
 let u:= jointRef s.val
 have ht:mate t.val=mate u:= hp.symm.trans (sameRef s.val).1.symm
 apply indexInj t.val u ht
 have h:= congrFun (sameIndex hm e) i
 unfold pairIndex at h
 rw [← congrRef hv hp] at h
 change indexRow t.val u _=indexRow t.val u _
 rw [← h]
 have a:= same_row t.val u ht (t.val.symm (s.val (i,0))).1 (t.val.symm (s.val (i,0))).2
 rw [Prod.mk.eta,Equiv.apply_symm_apply] at a
 exact a.symm
private theorem rigidPairs (hm:m+1=2*p) {s t:Fold (m+1) n}
   (hv:vertical s.val=vertical t.val) (hp:mate s.val=mate t.val)
   (e:rowTicket hm s=rowTicket hm t) :
   orderRows s=orderRows t:=by
 apply Equiv.ext
 intro i
 have a:= same_row t.val (reference s.val) (hp.symm.trans (ref_mate _).symm)
   (t.val.symm (s.val (i,0))).1 (t.val.symm (s.val (i,0))).2
 rw [Prod.mk.eta,Equiv.apply_symm_apply,align hm hv hp e,ref_eq hp] at a
 change indexRow s.val (reference s.val) i = indexRow t.val (reference t.val) i
 rw [ref_eq hp]
 exact a
private lemma pairedOdd (hm:m+1=2*p) (ho:n%2=0) (s t:Fold (m+1) n)
   (hv:vertical s.val=vertical t.val) (hp:mate s.val=mate t.val)
   (e:rowTicket hm s=rowTicket hm t):s=t:=by
 apply Subtype.ext
 apply Equiv.ext
 rintro ⟨i,j⟩
 induction j using Fin.induction with
 | zero =>
   have h1:mate s.val 1 (s.val (i,0)) = s.val (i,0):=by
     rw [mate_cell];simp [step]
   rw [hp,fixed_levels] at h1
   obtain ⟨k,hk⟩:= (show ∃ k,starts t.val k = s.val (i,0) by
     rcases h1 with h|h
     · exact h.1
     · have g:= h.2
       simp [ho] at g)
   change t.val (k,0) = _ at hk
   have w:= align hm hv hp e i
   rw [← hk,Equiv.symm_apply_apply] at w
   change k=i at w
   exact hk.symm.trans (congrArg t.val (Prod.ext w rfl))
 | succ j ih =>
   let a:Fin 2:= ⟨j.val%2,by omega⟩
   have hj:step a j.castSucc = j.succ:=by simp [step,a,j.isLt,Fin.ext_iff]
   have b:= congrFun (congrFun hp a) (s.val (i,j.castSucc))
   rw [mate_cell,ih,mate_cell] at b
   simpa only [hj] using b
end LeapsInBounds.Proofs.MapFoldingCatalan
end
@[expose] public section
namespace Gaps.Returns
variable {l r:List ℕ} {n a b k:ℕ}
def test (p g:ℕ):ℕ:= if p < g then 1 else 0
def high (p:ℕ) (w:List ℕ):= w.countP fun x => decide (p < x)
def side (p q g:ℕ):= test p g + test q g
lemma high_cons (p a:ℕ) (s:List ℕ):high p (a::s) = high p s + test p a:=by
 simp [high,List.countP_cons,test]
end Gaps.Returns
namespace Gaps.Returns
open Finset LeapsInBounds.Folding
variable {r n:ℕ} {y x v:Fin (n+1) → Fin r} {i j:Fin (n+1)}
def seen (y:Fin (n+1) → Fin r) (z:Fin r):= univ.filter fun i => y i < z
def idx (y:Fin (n+1) → Fin r) (z:Fin r):= (seen y z).card
def slots (y x:Fin (n+1) → Fin r):= List.ofFn (idx y ∘ x)
def levels (x:Fin (n+1) → Fin r):= univ.image x
lemma idx_mono (y:Fin (n+1) → Fin r):Monotone (idx y):=by
 intro a b e
 exact card_le_card fun i h => mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp h).2 e⟩
lemma idx_cmp (y:Fin (n+1) → Fin r) (i) (z) :
   idx y (y i) < idx y z ↔ y i < z:=by
 constructor
 · exact fun a => lt_of_not_ge (fun t => (idx_mono y t).not_gt a)
 intro a
 apply card_lt_card
 apply ssubset_iff_of_subset (show seen y (y i) ⊆ seen y z from fun j h =>
   mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.trans a⟩) |>.mpr
 exact ⟨i,mem_filter.mpr ⟨mem_univ _,a⟩,by simp [seen]⟩
structure Valid (y x:Fin (n+1) → Fin r):Prop where
 base:(y 0).val = 0
 known:Function.Injective y
 fresh:Function.Injective x
 apart:∀ i j,y i ≠ x j
 vertical:∀ i j,¬ Cross (y i) (x i) (y j) (x j)
 page:∀ i j:Fin n,i.val%2=j.val%2 →
   ¬ Cross (y i.castSucc) (y i.succ) (x j.castSucc) (x j.succ)
lemma same_side (a b c d:ℕ) (ac:a≠c) (ad:a≠d) (bc:b≠c) (bd:b≠d)
   (h:¬ Cross a b c d) :
   (test a c + test b c)%2=(test a d + test b d)%2:=by
 simp only [test,Cross,min_def,max_def] at *
 split_ifs at * <;> omega
private lemma single_order {a b c d:ℕ} (ab:a ≠ b) (cd:c ≠ d)
   (ac:a≠c) (bc:b≠c) (ad:a≠d) (bd:b≠d)
   (x:a<c ↔ a<d) (y:b<c ↔ b<d) (one:¬Cross a c b d) :
   c<d ↔ ((a<c ↔ b<d) ↔ b<a):=by
 simp only [Cross,min_def,max_def] at one
 split_ifs at one <;> omega
private lemma ordering {a b c d u v:ℕ} (ab:a ≠ b) (cd:c ≠ d) (uv:u ≠ v)
   (ac:a≠c) (bc:b≠c) (ad:a≠d) (bd:b≠d)
   (au:a≠u) (bu:b≠u) (av:a≠v) (bv:b≠v)
   (x:a<c ↔ a<d) (y:b<c ↔ b<d) (s:a<c ↔ a<u) (t:b<d ↔ b<v) (s':b<c ↔ b<u) (t':a<d ↔ a<v)
   (one:¬Cross a c b d) (two:¬Cross a u b v):c<d ↔ u<v:=by
 rw [single_order ab cd ac bc ad bd x y one,
   single_order ab uv au bu av bv (s.symm.trans (x.trans t')) (s'.symm.trans (y.trans t)) two,s,t]
lemma Valid.order (z:Valid y x) (w:Valid y v)
   (p:idx y ∘ x = idx y ∘ v) (i j:Fin (n+1)) :
   x i < x j ↔ v i < v j:=by
 have same (i:Fin (n+1)):idx y (x i) = idx y (v i):= congrFun p i
 rcases lt_trichotomy (idx y (x i)) (idx y (x j)) with e|e|e
 · have g:= e
   rw [same,same] at g
   exact iff_of_true (lt_of_not_ge fun a => (idx_mono y a).not_gt e)
     (lt_of_not_ge fun a => (idx_mono y a).not_gt g)
 · by_cases ij:i=j
   · simp [ij]
   have u (a:Fin (n+1)):y a < x i ↔ y a < x j:=by rw [← idx_cmp,← idx_cmp y a (x j),e]
   have g (a b:Fin (n+1)):y a < x b ↔ y a < v b:=by rw [← idx_cmp,← idx_cmp y a (v b),same]
   exact ordering (fun f => ij (z.known (Fin.ext f)))
     (fun f => ij (z.fresh (Fin.ext f))) (fun f => ij (w.fresh (Fin.ext f)))
     (fun f => z.apart _ _ (Fin.ext f)) (fun f => z.apart _ _ (Fin.ext f))
     (fun f => z.apart _ _ (Fin.ext f)) (fun f => z.apart _ _ (Fin.ext f))
     (fun f => w.apart _ _ (Fin.ext f)) (fun f => w.apart _ _ (Fin.ext f))
     (fun f => w.apart _ _ (Fin.ext f)) (fun f => w.apart _ _ (Fin.ext f))
     (u i) (u j) (g i i) (g j j) (g j i) (g i j) (z.vertical i j) (w.vertical i j)
 · have g:= e
   rw [same,same] at g
   exact iff_of_false (fun a => (idx_mono y a.le).not_gt e)
     (fun a => (idx_mono y a.le).not_gt g)
end Gaps.Returns
namespace Gaps.Returns
open Finset LeapsInBounds.Folding LeapsInBounds.Proofs.StampFoldingCount
variable {r n:ℕ} {y x v:Fin (n+1) → Fin r}
lemma index_levels (hx:Function.Injective x) (a:Fin r) :
   idx x a = ((levels x).filter fun z => z<a).card:=by
 have e:(seen x a).image x = ((levels x).filter fun z => z<a):=by
   ext b
   simp only [seen,levels,mem_filter,mem_image,mem_univ,true_and]
   constructor
   · rintro ⟨i,h,rfl⟩
     exact ⟨⟨i,rfl⟩,h⟩
   · rintro ⟨⟨i,rfl⟩,h⟩
     exact ⟨i,h,rfl⟩
 rw [← e,card_image_of_injective _ hx]
 rfl
lemma Valid.exact_order (z:Valid y x) (w:Valid y v)
   (f:levels x = levels v) (e:slots y x = slots y v):x=v:=by
 have order:= z.order w (List.ofFn_injective e)
 have same (a):idx x a = idx v a:=by
   rw [index_levels z.fresh,index_levels w.fresh,f]
 funext i
 have eq:idx x (x i) = idx v (v i):=by
   unfold idx
   congr 1
   ext j
   simp [seen,order]
 apply le_antisymm
 · exact le_of_not_gt fun d => ((idx_cmp v i _).mpr d).ne (eq.symm.trans (same _))
 · exact le_of_not_gt fun d => ((idx_cmp x i _).mpr d).ne (eq.trans (same _).symm)
end Gaps.Returns
end
@[expose] public section
noncomputable section
open Finset LeapsInBounds.Folding
namespace Gaps.Returns
variable {m d r n:ℕ}
abbrev Grid (m d:ℕ):= {s:Fin m × Fin d ≃ Fin (m*d) // IsFolding s}
abbrev incl (a:Fin m × Fin d):Fin (m+1) × Fin d:= (a.1.castSucc,a.2)
abbrev old (s:Grid (m+1) d) (a:Fin m × Fin d):= s.val (incl a)
abbrev top (s:Grid (m+1) d) (j:Fin d):= s.val (Fin.last m,j)
def places (s:Grid (m+1) d):= univ.image (old s)
theorem old_inj (s:Grid (m+1) d):Function.Injective (old s):=by
 intro i j e
 have a:= s.val.injective e
 exact Prod.ext ((Fin.castSucc_injective _) (congrArg Prod.fst a)) (congrArg (@Prod.snd (Fin (m+1)) _) a)
lemma old_top (s:Grid (m+1) d) (a) (j):old s a ≠ top s j:=by
 intro h
 exact Fin.castSucc_ne_last _ (congrArg Prod.fst (s.val.injective h))
lemma place_count (s:Grid (m+1) d):(places s).card=m*d:=by
 rw [places,card_image_of_injective _ (old_inj s),card_univ]
 simp
def place (s:Grid (m+1) d):Pick (univ:Levels ((m+1)*d)) (m*d):=
 ⟨places s,mem_powersetCard.mpr ⟨subset_univ _,place_count _⟩⟩
def read (a:Pick (univ:Levels r) (m*d)):Fin (m*d) ↪o Fin r:=
 a.val.orderEmbOfFin a.size
def baseEq (s:Grid (m+1) d):Fin m × Fin d ≃ Fin (m*d):=
 let f:Fin m × Fin d → ↥(places s):= fun a => ⟨old s a,mem_image_of_mem _ (mem_univ _)⟩
 let e:= Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
   ⟨fun _ _ h => old_inj s (congrArg Subtype.val h),by simp [place_count]⟩)
 e.trans ((places s).orderIsoOfFin (place_count s)).toEquiv.symm
lemma read_base (s:Grid (m+1) d) (a):read (place s) (baseEq s a) = old s a:=by
 let v:↥(places s):= ⟨old s a,mem_image_of_mem _ (mem_univ _)⟩
 exact congrArg Subtype.val (((places s).orderIsoOfFin (place_count s)).apply_symm_apply v)
lemma base_valid (s:Grid (m+1) d):IsFolding (baseEq s):=by
 have back (a b c e) (h:Cross (baseEq s a) (baseEq s b) (baseEq s c) (baseEq s e)) :
     Cross (old s a) (old s b) (old s c) (old s e):=by
   have v:= (Flags.x_embed _ (read (place s)).strictMono _ _ _ _).mpr h
   simpa only [read_base,Flags.X] using v
 constructor
 · intro a b c e u v w t p h
   exact s.property.1 (incl a) (incl b) (incl c) (incl e) u v w t p (back _ _ _ _ h)
 · intro a b c e u v w t p h
   exact s.property.2 (incl a) (incl b) (incl c) (incl e)
     u (congrArg Fin.castSucc v) w (congrArg Fin.castSucc t) p (back _ _ _ _ h)
def base (s:Grid (m+1) d):Grid m d:= ⟨baseEq s,base_valid s⟩
lemma top_iff (s:Grid (m+1) d) (z):(∃ i,top s i=z) ↔ z∉places s:=by
 constructor
 · rintro ⟨j,rfl⟩ h
   obtain ⟨a,_,u⟩:= mem_image.mp h
   exact old_top s a j u
 intro h
 obtain ⟨⟨i,j⟩,rfl⟩:= s.val.surjective z
 cases i using Fin.lastCases with
 | last => exact ⟨j,rfl⟩
 | cast i => exact False.elim (h (mem_image.mpr ⟨(i,j),mem_univ _,rfl⟩))
lemma grid_eq {s t:Grid (m+1) d} (a:old s = old t) (b:top s = top t):s=t:=by
 apply Subtype.ext
 apply Equiv.ext
 rintro ⟨i,j⟩
 cases i using Fin.lastCases with
 | last => exact congrFun b j
 | cast i => exact congrFun a (i,j)
end Gaps.Returns
end
end
noncomputable section
namespace LeapsInBounds.Proofs.MapFoldingCatalan
open Folding Gaps Gaps.Squares Gaps.Patches Finset
variable {m p n t v:ℕ} {ids:List ℕ}
public theorem survive_gate_upper (hm:m+1=2*p) (hn:2≤n) :
   UpperBound (m+1) (n+1)
     (Nat.card (Survive ((m+1)*(n+1)) (missA p n) (missB p n)) * (p.factorial * 2^p) *
       (if n%2=0 then 1 else 2)):=by
 have c:Nat.card (PairOrder p) = p.factorial * 2^p:=by
   simp [PairOrder,Nat.card_eq_fintype_card,Fintype.card_perm]
 unfold UpperBound
 rw [← c,← Nat.card_prod]
 by_cases ho:n%2=0
 · rw [ite_eq_left ho,mul_one]
   let f:= fun s:Fold (m+1) n => (actualRow hm hn s,rowTicket hm s)
   apply Nat.card_le_card_of_injective f
   intro s t e
   obtain ⟨hv,hp⟩:= actualRecover hm hn s t (congrArg Prod.fst e)
   exact pairedOdd hm ho s t hv hp (congrArg Prod.snd e)
 · rw [ite_eq_right ho,show 2 = Nat.card Bool by simp [Nat.card_eq_fintype_card],← Nat.card_prod]
   let f:= fun s:Fold (m+1) n =>
     ((actualRow hm hn s,rowTicket hm s),decide (s.val (0,0)<s.val (0,Fin.last n)))
   apply Nat.card_le_card_of_injective f
   intro s t e
   obtain ⟨hv,hp⟩:= actualRecover hm hn s t (congrArg Prod.fst (congrArg Prod.fst e))
   apply rigidity s t ho hp (rigidPairs hm hv hp (congrArg (fun x => x.1.2) e)) (Nat.succ_pos _)
   exact decide_eq_decide.mp (congrArg Prod.snd e)
