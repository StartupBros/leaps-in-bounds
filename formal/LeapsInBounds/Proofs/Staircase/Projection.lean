module
public import LeapsInBounds.Proofs.Staircase.Verifier
import all LeapsInBounds.Proofs.MapFoldingCatalan
import all LeapsInBounds.Proofs.RootedGaps.Bridge
set_option maxHeartbeats 2500000
noncomputable section
namespace LeapsInBounds.Proofs.MapFoldingCatalan
open Folding Gaps Finset
variable {m n v:ℕ}
private def vertical (s:Stack (m+1) n) (x:Fin ((m+1)*(n+1))):=
 s (step 0 (s.symm x).1,(s.symm x).2)
private lemma vcell (s:Stack (m+1) n) (i:Fin (m+1)) (j:Fin (n+1)) :
   vertical s (s (i,j)) = s (step 0 i,j):=by simp [vertical]
private lemma vmatch (s:Stack (m+1) n) (hs:IsFolding s):Matching (vertical s):=by
 refine ⟨fun x => by simp [vertical,step_twice 0 _],?_⟩
 intro x y
 obtain ⟨⟨i,j⟩,rfl⟩:= s.surjective x
 obtain ⟨⟨k,l⟩,rfl⟩:= s.surjective y
 rw [vcell,vcell]
 intro h₁ h₂ h₃
 have hi:step 0 i ≠ i:=by intro e; rw [e] at h₁; exact lt_asymm h₁ h₂
 have hk:step 0 k ≠ k:=by intro e; rw [e] at h₃; exact lt_asymm h₂ h₃
 rcases step_dir 0 i hi with ⟨pa,ea⟩ | ⟨pa,ea⟩ <;>
   rcases step_dir 0 k hk with ⟨pb,eb⟩ | ⟨pb,eb⟩
 · apply hs.1 (i,j) (step 0 i,j) (k,l) (step 0 k,l) ea rfl eb rfl (pa.trans pb.symm)
   unfold Cross; omega
 · apply hs.1 (i,j) (step 0 i,j) (step 0 k,l) (k,l) ea rfl eb rfl (pa.trans pb.symm)
   unfold Cross; omega
 · apply hs.1 (step 0 i,j) (i,j) (k,l) (step 0 k,l) ea rfl eb rfl (pa.trans pb.symm)
   unfold Cross; omega
 · apply hs.1 (step 0 i,j) (i,j) (step 0 k,l) (k,l) ea rfl eb rfl (pa.trans pb.symm)
   unfold Cross; omega
end LeapsInBounds.Proofs.MapFoldingCatalan
namespace LeapsInBounds.Proofs.MapFoldingCatalan
open Folding Gaps Gaps.Squares Finset
variable {m n p:ℕ}
@[expose] public def missA (p n:ℕ):= if n%2=0 then p else 0
@[expose] public def missB (p n:ℕ):= if n%2=0 then p else 2*p
private lemma rowFree (hm:m+1=2*p) (i:Fin (m+1)):step 0 i ≠ i:=by
 rw [ne_eq,step_fixed]
 simp only [Fin.val_zero,ne_eq,not_true_eq_false,and_false,false_or]
 omega
private def pairPM (hm:m+1=2*p) (s:Fold (m+1) n):PM ((m+1)*(n+1)):=
 ⟨vertical s.val,vmatch _ s.property,by
   intro x
   obtain ⟨⟨i,j⟩,rfl⟩:= s.val.surjective x
   rw [vcell]
   exact fun e => rowFree hm i (Prod.mk.inj (s.val.injective e)).1⟩
private lemma orbit_layer (hm:m+1=2*p) (s:Fold (m+1) n) (a:Fin 2) :
   Layer (pairPM hm s) (mate s.val a):=by
 refine ⟨⟨mate_twice _ _,nested_mate s.property _⟩,?_,?_⟩
 · intro x
   change mate s.val a (vertical s.val x) = vertical s.val (mate s.val a x)
   simp [mate,vertical]
 · intro x
   obtain ⟨⟨i,j⟩,rfl⟩:= s.val.surjective x
   change mate s.val a _ ≠ vertical s.val _
   rw [vcell,mate_cell]
   exact fun e => rowFree hm i (Prod.mk.inj (s.val.injective e)).1.symm
private theorem mapping (hm:m+1=2*p) (hn:0<n) (s:Fold (m+1) n) :
   Pairing (pairPM hm s) (mate s.val 0) (mate s.val 1) (missA p n) (missB p n)
     ((p*(n+1)-missA p n)/2) ((p*(n+1)-missB p n)/2):=by
 have l:= legal s.val s.property (Nat.succ_pos _) hn rfl (ban:=false) (by simp)
 have a:= orbit_layer hm s 0
 have b:= orbit_layer hm s 1
 have u (x):mate s.val 0 x = x ↔ x ∈ (raw s.val).L ∧ n%2=0:=by
   change (raw s.val).P 0 x = x ↔ _
   rw [l.fixed]
   by_cases h:n%2=0 <;> simp [h]
 have v (x):mate s.val 1 x = x ↔ x ∈ (raw s.val).F ∨ (x ∈ (raw s.val).L ∧ n%2≠0):=by
   change (raw s.val).P 1 x = x ↔ _
   rw [l.fixed]
   by_cases h:n%2=0 <;> simp [h]
 have e:(skip (pairPM hm s) (mate s.val 0)).card=missA p n:=by
   apply Nat.eq_of_mul_eq_mul_left (show 0<2 by decide)
   rw [a.skip_count]
   by_cases h:n%2=0
   · have w:(univ.filter fun x => mate s.val 0 x=x) = (raw s.val).L:=by
       ext x;simp [u,h]
     rw [w,l.cl,missA,ite_eq_left h,hm]
   · have w:(univ.filter fun x => mate s.val 0 x=x) = ∅:=by
       ext x;simp [u,h]
     rw [w,card_empty,missA,ite_eq_right h,mul_zero]
 have f:(skip (pairPM hm s) (mate s.val 1)).card=missB p n:=by
   apply Nat.eq_of_mul_eq_mul_left (show 0<2 by decide)
   rw [b.skip_count]
   by_cases h:n%2=0
   · have w:(univ.filter fun x => mate s.val 1 x=x) = (raw s.val).F:=by
       ext x;simp [v,h]
     rw [w,l.cf,missB,ite_eq_left h,hm]
   · have w:(univ.filter fun x => mate s.val 1 x=x) = (raw s.val).F ∪ (raw s.val).L:=by
       ext x;simp [v,h]
     rw [w,l.union,missB,ite_eq_right h,hm]
 have c:(openings (pairPM hm s).val).card = p*(n+1):=by
   have q:= twice (pairPM hm s)
   have z:(m+1)*(n+1)=2*(p*(n+1)):=by rw [hm,mul_assoc]
   omega
 refine ⟨a,b,e,f,?_,?_,?_⟩
 · intro x hx hy
   obtain ⟨t,w⟩:= (u x).mp hx
   rcases (v x).mp hy with a|a
   · exact l.sep _ a t
   exact a.2 w
 · rw [lives,card_sdiff_of_subset (skip_in _ _),c,e]
 · rw [lives,card_sdiff_of_subset (skip_in _ _),c,f]
end LeapsInBounds.Proofs.MapFoldingCatalan
namespace LeapsInBounds.Proofs.MapFoldingCatalan
open Folding Gaps Gaps.Squares Finset
variable {m p n t:ℕ}
private def triple (hm:m+1=2*p) (hn:0<n) (s:Fold (m+1) n):=
 (mapping hm hn s).triple
private lemma recoverTriple (hm:m+1=2*p) (hn:0<n) (s t:Fold (m+1) n)
   (e:triple hm hn s=triple hm hn t) :
   vertical s.val = vertical t.val ∧ mate s.val = mate t.val:=by
 obtain ⟨q,q₀,q₁⟩:= Pairing.readTriple (t:=mapping hm hn s) (u:=mapping hm hn t) e
 refine ⟨congrArg Subtype.val q,?_⟩
 funext i;fin_cases i
 · exact q₀
 · exact q₁
private lemma fixed_bd (s:Stack m n) (q:Fin 2) (x:Lev m n) (e:mate s q x=x) :
   (s.symm x).2=0 ∨ (s.symm x).2=Fin.last n:=by
 obtain ⟨⟨i,j⟩,rfl⟩:= s.surjective x
 rw [mate_cell,s.injective.eq_iff,Prod.ext_iff,and_iff_right rfl,step_fixed] at e
 rw [s.symm_apply_apply]
 exact e.imp And.left And.left
private lemma avoid_bd (s:Stack m n) (hn:2≤n) (u v:Fin 2) {M:PM (m*(n+1))}
   (h:Layer M (mate s v)) (sep:∀ x,mate s u x=x → mate s v x=x → False) :
   avoids (down M (mate s u)) (skip M (mate s v)):=by
 intro x hx hy
 have a:= (mem_filter.mp hx).2
 have b:= (mem_filter.mp hy).2
 have c:= boundary_partner_interior s hn u x (fun e => sep x e a) (fixed_bd s v x a)
 have d:mate s v (mate s u x)=mate s u x:=by
   rw [down,ite_eq_left (Gaps.opens.mp (skip_in _ _ hx)),rep] at b
   rcases min_choice (mate s u x) (M.val (mate s u x)) with e|e <;> rw [e] at b
   · exact b
   rw [h.comm] at b
   exact M.property.1.inv.injective b
 exact (fixed_bd s v _ d).elim c.1 c.2
private def refined (hm:m+1=2*p) (hn:2≤n) (s:Fold (m+1) n):=
 let z:= mapping hm (by omega:0<n) s
 narrow z.triple ⟨avoid_bd s.val hn 0 1 z.snd z.sep,
   avoid_bd s.val hn 1 0 z.fst (fun x a b => z.sep x b a)⟩
end LeapsInBounds.Proofs.MapFoldingCatalan
namespace LeapsInBounds.Proofs.MapFoldingCatalan
open Folding Gaps Gaps.Squares Gaps.Patches Finset
variable {m p n t v:ℕ} {ids:List ℕ}
private def actualRow (hm:m+1=2*p) (hn:2≤n) (s:Fold (m+1) n) :
   Survive ((m+1)*(n+1)) (missA p n) (missB p n):=by
 refine ⟨refined hm hn s,?_⟩
 change ∀ x,mate s.val 0 x ≠ mate s.val 1 x
 intro x
 obtain ⟨⟨i,j⟩,rfl⟩:= s.val.surjective x
 rw [mate_cell,mate_cell,ne_eq,s.val.injective.eq_iff,Prod.ext_iff,and_iff_right rfl,Fin.ext_iff]
 simp only [step,Fin.val_zero,Fin.val_one]
 split_ifs <;> simp only <;> omega
private lemma actualRecover (hm:m+1=2*p) (hn:2≤n) (s t:Fold (m+1) n)
   (h:actualRow hm hn s=actualRow hm hn t) :
   vertical s.val=vertical t.val ∧ mate s.val=mate t.val:=
 recoverTriple hm (by omega) s t (congrArg widen (congrArg Subtype.val h))
