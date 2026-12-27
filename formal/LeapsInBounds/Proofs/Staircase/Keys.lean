module
public import LeapsInBounds.Proofs.Staircase.Projection
import all LeapsInBounds.Proofs.MapFoldingCatalan
import all LeapsInBounds.Proofs.RootedGaps.Bridge
import all LeapsInBounds.Proofs.Staircase.Projection
set_option maxHeartbeats 1800000
@[expose] public section
noncomputable section
namespace Gaps.Strip
open LeapsInBounds.Proofs.StampFoldingCount Finset
variable {m r:ℕ}
def word (p:Fin m → Fin m):= List.ofFn (fun i => (p i).val)
lemma pair_at {p:Fin m → Fin m} {a b:ℕ} {t u:List ℕ}
   (he:word p = t ++ a::b::u) :
   ∃ i j:Fin m,i.val=t.length ∧ j.val=i.val+1 ∧ (p i).val=a ∧ (p j).val=b:=by
 have h:= congrArg List.length he
 simp [word] at h
 let i:Fin m:= ⟨t.length,by omega⟩
 let j:Fin m:= ⟨t.length+1,by omega⟩
 have eq (k:Fin m):(word p)[k.val]? = some (p k).val:=by simp [word,k.isLt]
 have a₁:= eq i
 have a₂:= eq j
 rw [he] at a₁ a₂
 simp [i,j] at a₁ a₂
 exact ⟨i,j,rfl,rfl,a₁.symm,a₂.symm⟩
end Gaps.Strip
end
end
@[expose] public section
namespace Gaps.Strip
open LeapsInBounds.Proofs.StampFoldingCount Finset
variable {m r v:ℕ}
def jump (m i:ℕ):ℕ:= if i%2=0 then if i+1<m then i+1 else i else i-1
def labelKey (m:ℕ) (w:List ℕ):ℕ:=
 (List.ofFn fun i:Fin m =>
   2 ^ (w.getD i.val 0 * m + w.getD (jump m i.val) 0):List ℕ).sum
end Gaps.Strip
end
@[expose] public section
noncomputable section
namespace Gaps.Strip
open LeapsInBounds.Proofs.StampFoldingCount Finset
variable {m r v:ℕ} {A:Fin r → Fin r} {F:Levels r}
lemma sameKey {p q:Fin m → Fin m} (hp:Function.Injective p)
   (hq:Function.Injective q) (σ:Fin m → Fin m)
   (hs:∀ i,jump m i.val = (σ i).val)
   (h:∀ i j,p i=q j → p (σ i)=q (σ j)) :
   labelKey m (word p) = labelKey m (word q):=by
 let u:= Equiv.ofBijective p ⟨hp,Finite.surjective_of_injective hp⟩
 let t:= Equiv.ofBijective q ⟨hq,Finite.surjective_of_injective hq⟩
 let e:= u.trans t.symm
 have a (i):p i = q (e i):= (t.apply_symm_apply (u i)).symm
 have b (i):= h i (e i) (a i)
 simp only [labelKey,List.sum_ofFn]
 apply Fintype.sum_equiv e
 intro i
 have read (f:Fin m → Fin m) (i:Fin m):(word f).getD i.val 0=(f i).val:=by
   simp [word,List.getD_eq_getElem?_getD,i.isLt]
 rw [hs,hs,read,read,read,read,a,b]
end Gaps.Strip
end
end
noncomputable section
namespace LeapsInBounds.Proofs.MapFoldingCatalan
open Folding Gaps Gaps.Squares Gaps.Strip Finset
variable {m n v p:ℕ}
private lemma jump_step (i:Fin (m+1)):jump (m+1) i.val = (step 0 i).val:=by
 unfold jump step
 split_ifs <;> simp only [Fin.val_zero] at * <;> omega
