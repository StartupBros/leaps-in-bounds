module
public import LeapsInBounds.Proofs.Staircase.Parity
public import LeapsInBounds.Proofs.Staircase.Keys
public import LeapsInBounds.Proofs.Staircase.Column
import all LeapsInBounds.Proofs.MapFoldingCatalan
import all LeapsInBounds.Proofs.RootedGaps.Bridge
import all LeapsInBounds.Proofs.Staircase.Projection
import all LeapsInBounds.Proofs.Staircase.Keys
import all LeapsInBounds.Proofs.Staircase.Column
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
@[expose] public section
namespace Gaps.Strip.Pinned
open LeapsInBounds.Proofs.StampFoldingCount
def free (i j:ℕ):List ℕ → Bool
 | a::b::t => !crossb i j a b && free i j t
 | _ => true
def fresh:List ℕ → Bool
 | i::j::t => free i j t
 | _ => true
def lift (x y:ℕ):= if y<x then y else y+1
def grow (m:ℕ) (w:List ℕ):=
 ((List.range (m+1)).map fun x => x :: w.map (lift x)).filter fresh
def stamps:ℕ → List (List ℕ)
 | 0 => [[]]
 | m+1 => (stamps m).flatMap (grow m)
def pool (m:ℕ):= (stamps m).map fun w => (labelKey m w,w)
def limited (m c:ℕ) (ids:List ℕ):Prop:=
 let L:= pool m
 (L.all fun z => ids.contains z.1) = true ∧
 (ids.all fun k => decide ((L.filter fun z => z.1 == k).length ≤ c)) = true
def cases8:List ℕ:= [
 290499906672525570,1161999622378488840,4647715923615551520,72624976668147840,
 1161999622429212930,4647719248123134210,297307978787193090,4647732545088259080,
 4647715949586285600,74327124550485120,81135170694418560,72638273683996800,
 4647732545138983170,81135196665152640]
theorem eight:limited 8 124 cases8:=by
 unfold limited
 decide +kernel
end Gaps.Strip.Pinned
end
@[expose] public section
noncomputable section
namespace Gaps.Strip.Pinned
open LeapsInBounds.Proofs.StampFoldingCount Finset Flags
variable {m c:ℕ} {ids:List ℕ}
def legal (p:Fin m → Fin m):Prop:=
 ∀ i j k l,j.val = i.val+1 → l.val = k.val+1 → i.val%2=k.val%2 →
   ¬ X (p i) (p j) (p k) (p l)
lemma skip {i j:ℕ} (L:List ℕ)
   (h:∀ a b:ℕ,∀ t u:List ℕ,t.length%2=0 →
     L = t ++ a::b::u → crossb i j a b = false) :
   free i j L = true:=by
 match L with
 | [] => rfl
 | [_] => rfl
 | a::b::l =>
   have hx:= h a b [] l rfl rfl
   rw [free,hx]
   have hy:= skip l (by
     intro c d t u ht hu
     exact h c d (a::b::t) u (by simp;omega) (by simp [hu]))
   simp [hy]
lemma passes {p:Fin m → Fin m} (h:legal p) :
   fresh (word p)=true:=by
 match a:word p with
 | [] => rfl
 | [_] => rfl
 | i::j::L =>
   apply skip
   intro b d t u ht e
   obtain ⟨i',j',h₁,h₂,v,w⟩:= pair_at (t:=[]) a
   rw [e] at a
   obtain ⟨b',d',h₃,h₄,x,y⟩:= pair_at (t:=i::j::t) (u:=u) (a:=b) (b:=d) a
   apply Bool.eq_false_iff.mpr
   rw [ne_eq,crossb_iff,← v,← w,← x,← y]
   exact h i' j' b' d' h₂ h₄ (by simp only [List.length_nil,List.length_cons] at h₁ h₃;omega)
lemma step_lift (x:Fin (m+1)) (y:Fin m) :
   lift x.val y.val=(x.succAbove y).val:=by
 unfold lift
 split
 · rename_i h
   rw [Fin.succAbove_of_castSucc_lt _ _ h]
   rfl
 · rename_i h
   rw [Fin.succAbove_of_le_castSucc _ _ (show x.val≤y.val from le_of_not_gt h)]
   rfl
theorem produced (p:Fin m → Fin m) (i:Function.Injective p)
   (h:legal p):word p ∈ stamps m:=by
 induction m with
 | zero => simp [stamps,word]
 | succ m ih =>
   let x:= p 0
   have existsQ (j:Fin m):∃ y,x.succAbove y=p j.succ:=
     Fin.exists_succAbove_eq (fun e => Fin.succ_ne_zero j (i e))
   choose q he using existsQ
   have inj:Function.Injective q:=by
     intro a b e
     apply Fin.succ_injective
     apply i
     rw [← he,← he,e]
   have ok:legal q:=by
     intro a b d e f g t r
     have z:= (x_embed _ (Fin.strictMono_succAbove x) _ _ _ _).mpr r
     simp only [he] at z
     exact h _ _ _ _ (by simp;omega) (by simp;omega) (by simp;omega) z
   rw [stamps]
   refine List.mem_flatMap.mpr ⟨word q,ih q inj ok,List.mem_filter.mpr ⟨?_,passes h⟩⟩
   apply List.mem_map.mpr
   refine ⟨x.val,List.mem_range.mpr x.isLt,?_⟩
   unfold word
   rw [List.map_ofFn,List.ofFn_succ (n:=m)]
   congr 1
   exact congrArg List.ofFn (funext fun j => (step_lift x (q j)).trans (congrArg Fin.val (he j)))
theorem class_bound {α:Type} [Finite α] (h:limited m c ids)
   (p:α → Fin m → Fin m)
   (inj:Function.Injective p)
   (perm:∀ x,Function.Injective (p x))
   (good:∀ x,legal (p x))
   (eq:∀ x y,labelKey m (word (p x)) = labelKey m (word (p y))) :
   Nat.card α ≤ c:=by
 let f:= fun x => word (p x)
 have wi:Function.Injective f:=by
   intro x y u
   exact inj (funext fun j => Fin.ext (congrFun (List.ofFn_injective u) j))
 have mem (x:α):(labelKey m (f x),f x) ∈ pool m:=
   List.mem_map.mpr ⟨_,produced _ (perm x) (good x),rfl⟩
 cases isEmpty_or_nonempty α with
 | inl e => simp
 | inr e =>
   obtain ⟨x⟩:= e
   let k:= labelKey m (f x)
   let L:= (pool m).filter (fun y => y.1 == k)
   have hk:k ∈ ids:= List.contains_iff_mem.mp (List.all_eq_true.mp h.1 _ (mem x))
   have b:L.length ≤ c:= of_decide_eq_true (List.all_eq_true.mp h.2 _ hk)
   let q:α → ↥L.toFinset:= fun i => ⟨(labelKey m (f i),f i),
     List.mem_toFinset.mpr (List.mem_filter.mpr ⟨mem i,by simp [k,f,eq i x]⟩)⟩
   have a:= Nat.card_le_card_of_injective q
     (show Function.Injective q from fun i j p => wi (congrArg (fun z => z.val.2) p))
   rw [Nat.card_eq_finsetCard] at a
   exact a.trans ((List.toFinset_card_le _).trans b)
end Gaps.Strip.Pinned
open Finset LeapsInBounds.Folding
namespace Gaps.Returns
variable {m d r n:ℕ}
theorem fiber_bound {α β:Type} [Finite α] [Finite β] (f:α → β) {b:ℕ}
   (h:∀ y,Nat.card {x // f x=y} ≤ b):Nat.card α ≤ Nat.card β * b:=by
 let:= Fintype.ofFinite β
 rw [count_fibers f]
 exact (sum_le_sum fun y _ => h y).trans_eq (by simp [Nat.card_eq_fintype_card])
end Gaps.Returns
end
end
noncomputable section
namespace LeapsInBounds.Proofs.MapFoldingCatalan
open Folding Gaps Gaps.Squares Gaps.Strip Gaps.Strip.Pinned Finset
variable {m n p v:ℕ} {ids:List ℕ}
private def pin (s:Stack m n) (i:Fin m):Fin m:=
 Fin.cast (one_mul m) (strip s (0,i))
private lemma pin_inj (s:Stack m n):Function.Injective (pin s):=by
 intro i j h
 have t:= congrArg Fin.val h
 have e:strip s (0,i)=strip s (0,j):= Fin.ext t
 exact congrArg Prod.snd ((strip s).injective e)
private lemma pin_legal (s:Fold m n):Pinned.legal (pin s.val):=by
 intro i j k l a b c
 exact (strip_folds _ s.property).2 (0,i) (0,j) (0,k) (0,l) a rfl b rfl c
private lemma ranks_back {N:ℕ} {A B:Finset (Fin N)} {ha:A.card = m}
   {hb:B.card = m} {x:↥A} {y:↥B}
   (h:A=B) (e:x.val=y.val):ranks A ha x=ranks B hb y:=by
 subst B
 rw [Subtype.ext e]
private lemma pin_same {s t:Stack m n} (e:firsts s=firsts t) (i j:Fin m) :
   pin s i=pin t j ↔ s (i,0)=t (j,0):=by
 constructor
 · intro h
   have t':= congrArg Fin.val h
   exact ranks_inj (ha:=card_firsts s) (hb:=card_firsts t)
     (x:=member s i) (y:=member t j) e (Fin.ext t')
 intro h
 exact congrArg (Fin.cast (one_mul _)) (ranks_back (ha:=card_firsts s) (hb:=card_firsts t)
   (x:=member s i) (y:=member t j) e h)
private lemma pin_recovers {s t:Fold (m+1) n} (ho:n%2=0)
   (hm:mate s.val=mate t.val) (e:pin s.val=pin t.val):s=t:=by
 apply Subtype.ext
 apply Equiv.ext
 rintro ⟨i,j⟩
 induction j using Fin.induction with
 | zero =>
   exact (pin_same (sameFirsts ho s.val t.val hm) i i).mp (congrFun e i)
 | succ j ih =>
   let u:Fin 2:= ⟨j.val%2,by omega⟩
   have h:step u j.castSucc=j.succ:=by simp [step,u,j.isLt,Fin.ext_iff]
   have a:= congrFun (congrFun hm u) (s.val (i,j.castSucc))
   rw [mate_cell,ih,mate_cell,h] at a
   exact a
end LeapsInBounds.Proofs.MapFoldingCatalan
namespace LeapsInBounds.Proofs.MapFoldingCatalan
open Folding Gaps Gaps.Squares Gaps.Strip Gaps.Strip.Pinned Gaps.Patches Finset
variable {m p n t v:ℕ} {ids:List ℕ}
public theorem survive_prescribed_column (hc:Pinned.limited (m+1) v ids)
   (hm:m+1=2*p) (hn:2≤n) (ho:n%2=0) :
   UpperBound (m+1) (n+1)
     (Nat.card (Survive ((m+1)*(n+1)) p p) * v):=by
 have a:missA p n=p:=by rw [missA,ite_eq_left ho]
 have b:missB p n=p:=by rw [missB,ite_eq_left ho]
 unfold UpperBound
 have w:Nat.card (Survive ((m+1)*(n+1)) (missA p n) (missB p n)) =
     Nat.card (Survive ((m+1)*(n+1)) p p):=by rw [a,b]
 rw [← w]
 apply Returns.fiber_bound (actualRow hm hn)
 intro y
 let D:= {s:Fold (m+1) n // actualRow hm hn s=y}
 have same (s t:D):vertical s.val.val=vertical t.val.val ∧
     mate s.val.val=mate t.val.val:=
   actualRecover hm hn _ _ (s.property.trans t.property.symm)
 apply class_bound hc (fun s:D => pin s.val.val)
 · intro s t e
   exact Subtype.ext (pin_recovers ho (same s t).2 e)
 · exact fun s => pin_inj s.val.val
 · exact fun s => pin_legal s.val
 · intro s t
   apply sameKey (pin_inj _) (pin_inj _) (step 0) jump_step
   intro i j e
   obtain ⟨f,g⟩:= same s t
   have k:= sameFirsts ho s.val.val t.val.val g
   have z:= (pin_same k i j).mp e
   apply (pin_same k _ _).mpr
   have q:= congrFun f (s.val.val (i,0))
   rw [vcell,z,vcell] at q
   exact q
end LeapsInBounds.Proofs.MapFoldingCatalan
namespace LeapsInBounds.Proofs.PairedRows
open Folding
variable {m n:ℕ}
private def transposed (s:{ℓ:Fin m × Fin n ≃ Fin (m*n) // IsFolding ℓ}) :
   {ℓ:Fin n × Fin m ≃ Fin (n*m) // IsFolding ℓ}:=
 ⟨((Equiv.prodComm _ _).trans s.val).trans (finCongr (Nat.mul_comm m n)),
  by
     constructor
     · intro a b c d h₁ h₂ h₃ h₄ h₅
       exact s.property.2 a.swap b.swap c.swap d.swap h₁ h₂ h₃ h₄ h₅
     · intro a b c d h₁ h₂ h₃ h₄ h₅
       exact s.property.1 a.swap b.swap c.swap d.swap h₁ h₂ h₃ h₄ h₅⟩
public theorem transpose_count (m n:ℕ):count m n ≤ count n m:=by
 unfold count
 apply Nat.card_le_card_of_injective (transposed (m:=m) (n:=n))
 intro s t h
 apply Subtype.ext
 apply Equiv.ext
 rintro ⟨i,j⟩
 exact (finCongr (Nat.mul_comm m n)).injective
   (DFunLike.congr_fun (congrArg Subtype.val h) (j,i))
public theorem transpose_upper {u:ℕ} (h:UpperBound n m u):UpperBound m n u:=
 (transpose_count m n).trans h
