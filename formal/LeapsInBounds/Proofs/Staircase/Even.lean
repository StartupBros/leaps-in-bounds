module
public import LeapsInBounds.Proofs.Staircase.Keys
public import LeapsInBounds.Proofs.Staircase.Reserve
import all LeapsInBounds.Proofs.MapFoldingCatalan
import all LeapsInBounds.Proofs.RootedGaps.Bridge
import all LeapsInBounds.Proofs.Staircase.Projection
import all LeapsInBounds.Proofs.Staircase.Keys
import all LeapsInBounds.Proofs.Staircase.Parity
set_option maxHeartbeats 16000000
set_option maxRecDepth 200000
@[expose] public section
open LeapsInBounds.Proofs.StampFoldingCount
namespace Gaps.Strip
def lo (m i:ℕ):= (m+1)*i
def hi (m:ℕ) (q:List ℕ) (i:ℕ):= (m+1)*q.getD i 0-(i+1)
def ends2 (m:ℕ) (q:List ℕ) (i j:ℕ):=
 let a:=lo m i
 let b:=hi m q i
 let c:=lo m j
 let d:=hi m q j
 if crossb a c b d then ((a,d),(b,c)) else ((a,c),(b,d))
def conflict (m:ℕ) (q:List ℕ) (i j k l:ℕ):=
 let (u,v):=ends2 m q i j
 let (x,y):=ends2 m q k l
 crossb u.1 u.2 x.1 x.2 || crossb u.1 u.2 y.1 y.2 ||
 crossb v.1 v.2 x.1 x.2 || crossb v.1 v.2 y.1 y.2
def avoid (m:ℕ) (q:List ℕ) (i j:ℕ):List ℕ → Bool
| k::l::t => !conflict m q i j k l && avoid m q i j t
| _ => true
def fine (m:ℕ) (q:List ℕ):List ℕ → Bool
| i::j::t => avoid m q i j t && fine m q (j::t)
| _ => true
end Gaps.Strip
end
@[expose] public section
noncomputable section
open LeapsInBounds.Folding
namespace Gaps.Flags
variable {r m k:ℕ}
lemma x_exchange (a b c d:Fin r):X a b c d ↔ X c d a b:=by
 unfold X Cross
 exact or_comm
lemma matching_x {A:Fin r → Fin r} (h:Matching A) (x y) :
   ¬X x (A x) y (A y):=by
 rw [alternate]
 have hx:= h.inv x
 have hy:= h.inv y
 rintro ((⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)|(⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩))
 · exact h.nest (A x) y (by rw [hx]; exact a) b c
 · exact h.nest (A y) (A x) (by rw [hy]; exact a) b (by rw [hx]; exact c)
 · exact h.nest x (A y) a b (by rw [hy]; exact c)
 · exact h.nest y x a b c
 · exact h.nest (A x) (A y) (by rw [hx]; exact a) b (by rw [hy]; exact c)
 · exact h.nest y (A x) a b (by rw [hx]; exact c)
 · exact h.nest x y a b c
 · exact h.nest (A y) x (by rw [hy]; exact a) b c
end Gaps.Flags
namespace Gaps.Strip
open Finset
variable {m r:ℕ}
structure Layout (m r:ℕ) where
 A:Fin r → Fin r
 mat:Matching A
 l:Fin m → Fin r
 inc:StrictMono l
 lt:∀ i,l i < A (l i)
namespace Layout
variable (s:Layout m r)
abbrev h (i:Fin m):= s.A (s.l i)
def before (i:Fin m):= univ.filter fun j => s.l j < s.h i
def q (i):= (s.before i).card
def shape:= List.ofFn s.q
lemma get (i:Fin m):s.shape.getD i.val 0 = s.q i:=by
 simp [shape,List.getD_eq_getElem?_getD,i.isLt]
lemma th (i j:Fin m):s.l j < s.h i ↔ j.val < s.q i:=by
 unfold q
 rw [← Fin.card_Iio j]
 constructor
 · intro a
   apply card_lt_card
   have sub:Iio j ⊆ s.before i:= fun x hx =>
     mem_filter.mpr ⟨mem_univ _,(s.inc (mem_Iio.mp hx)).trans a⟩
   exact (ssubset_iff_of_subset sub).2 ⟨j,mem_filter.mpr ⟨mem_univ _,a⟩,by simp⟩
 · intro a
   by_contra he
   have sub:s.before i ⊆ Iio j:=by
     intro x hx
     exact mem_Iio.mpr (s.inc.lt_iff_lt.mp (lt_of_lt_of_le
       (mem_filter.mp hx).2 (le_of_not_gt he)))
   exact (not_lt_of_ge (card_le_card sub)) a
lemma bounds (i):i.val < s.q i ∧ s.q i ≤ m:=
 ⟨(s.th i i).mp (s.lt i),(card_le_univ _).trans_eq (Fintype.card_fin _)⟩
lemma distinct (i j):s.h i ≠ s.l j:=by
 intro a
 have e:s.h j = s.l i:=by rw [h,← a];exact s.mat.inv _
 have u:= s.lt i
 have v:= s.lt j
 change s.l i < s.h i at u
 change s.l j < s.h j at v
 rw [a] at u
 rw [e] at v
 exact lt_asymm u v
lemma inner {i j} (a:i < j) (b:s.l j < s.h i):s.h j < s.h i:=by
 have ne:s.h i ≠ s.h j:= fun e => a.ne (s.inc.injective (s.mat.inv.injective e))
 exact (lt_or_gt_of_ne ne).resolve_left fun t =>
   s.mat.nest (s.h i) (s.l j) (by rw [h,s.mat.inv];exact s.inc a) b t
def openAt (i:Fin m):= lo m i.val
def closeAt (i:Fin m):= hi m s.shape i.val
lemma open_lt (i j:Fin m):openAt i < openAt j ↔ s.l i < s.l j:=by
 rw [s.inc.lt_iff_lt]
 exact Nat.mul_lt_mul_left (Nat.succ_pos _)
lemma coord (i:Fin m) :
   openAt (⟨s.q i-1,by have:= s.bounds i; omega⟩:Fin m) < s.closeAt i ∧
     s.closeAt i < (m+1)*s.q i:=by
 simp only [closeAt,openAt,lo,hi,s.get]
 have h:= s.bounds i
 have t:= Nat.mul_le_mul_left (m+1) (show 1 ≤ s.q i by omega)
 rw [Nat.mul_sub,Nat.mul_one]
 omega
lemma oh (i j:Fin m):openAt i < s.closeAt j ↔ s.l i < s.h j:=by
 rw [s.th]
 have h:= s.coord j
 constructor
 · intro a
   exact (Nat.mul_lt_mul_left (Nat.succ_pos _)).mp (a.trans h.2)
 · intro a
   exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (show i.val ≤ s.q j - 1 by omega)) h.1
lemma ho (i j:Fin m):s.closeAt i < openAt j ↔ s.h i < s.l j:=by
 have h:= s.coord i
 constructor
 · intro e
   exact lt_of_le_of_ne (le_of_not_gt (fun a => lt_asymm e ((s.oh _ _).mpr a))) (s.distinct _ _)
 · intro a
   have b:= le_of_not_gt (fun e => lt_asymm a ((s.th i j).mpr e))
   exact lt_of_lt_of_le h.2 (Nat.mul_le_mul_left _ b)
lemma nested_coord {i j:Fin m} (a:i < j) (e:s.l j < s.h i) :
   s.closeAt j < s.closeAt i:=by
 have d:= s.inner a e
 have sub:s.before j ⊆ s.before i:= fun x hx =>
   mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.trans d⟩
 have h:= Nat.mul_le_mul_left (m+1) (show s.q j ≤ s.q i from card_le_card sub)
 have t:= Nat.mul_le_mul_left (m+1) (show 1 ≤ s.q i by have:= s.bounds i; omega)
 simp only [closeAt,hi,s.get]
 omega
lemma hh (i j:Fin m):s.closeAt i < s.closeAt j ↔ s.h i < s.h j:=by
 have direction (i j:Fin m) (a:i < j) :
     (s.closeAt i < s.closeAt j ∧ s.h i < s.h j) ∨
     (s.closeAt j < s.closeAt i ∧ s.h j < s.h i):=by
   rcases lt_or_gt_of_ne (s.distinct i j) with e|e
   · exact .inl ⟨((s.ho _ _).2 e).trans ((s.oh _ _).2 (s.lt j)),e.trans (s.lt j)⟩
   · exact .inr ⟨s.nested_coord a e,s.inner a e⟩
 rcases lt_trichotomy i j with h|rfl|h
 · rcases direction i j h with ⟨a,b⟩|⟨a,b⟩
   · exact iff_of_true a b
   · exact iff_of_false (not_lt_of_ge a.le) (not_lt_of_ge b.le)
 · simp
 · rcases direction j i h with ⟨a,b⟩|⟨a,b⟩
   · exact iff_of_false (not_lt_of_ge a.le) (not_lt_of_ge b.le)
   · exact iff_of_true a b
end Layout
end Gaps.Strip
namespace Gaps.Strip
open LeapsInBounds.Folding LeapsInBounds.Proofs.StampFoldingCount Gaps.Flags
open LeapsInBounds.Proofs.MapFoldingCatalan
variable {m r:ℕ}
def Clear (x:Fin m → Bool → Fin r):=
 ∀ i j k l:Fin m,j.val = i.val+1 → l.val = k.val+1 → i.val%2 = k.val%2 →
   ∀ a b:Bool,¬ X (x i a) (x j a) (x k b) (x l b)
namespace Layout
variable (s:Layout m r)
abbrev pt (i:Fin m) (t:Bool):= if t then s.h i else s.l i
def enc (i:Fin m) (t:Bool):= if t then s.closeAt i else openAt i
lemma rel (i j:Fin m) (t u:Bool):s.enc i t < s.enc j u ↔ s.pt i t < s.pt j u:=by
 cases t <;> cases u
 · exact s.open_lt i j
 · exact s.oh i j
 · exact s.ho i j
 · exact s.hh i j
lemma natural (i j k l:Fin m) (a b c d) :
   Cross (s.enc i a) (s.enc j b) (s.enc k c) (s.enc l d) ↔
   X (s.pt i a) (s.pt j b) (s.pt k c) (s.pt l d):=by
 unfold X Cross
 have h (i j:Fin m) (a b):s.enc i a < s.enc j b ↔ (s.pt i a).val < (s.pt j b).val:= s.rel _ _ _ _
 have e (i j:Fin m) (a b):s.enc i a ≤ s.enc j b ↔ (s.pt i a).val ≤ (s.pt j b).val:=by rw [← not_lt,h,not_lt]
 simp only [min_def,max_def,e]
 split_ifs <;> simp only [h]
lemma force {i j:Fin m} (ne:i ≠ j) (a b:Bool)
   (hv:¬X (s.pt i a) (s.pt j b) (s.pt i (!a)) (s.pt j (!b))) :
   Cross (openAt i) (openAt j) (s.closeAt i) (s.closeAt j) ↔ a ≠ b:=by
 change Cross (s.enc i false) (s.enc j false) (s.enc i true) (s.enc j true) ↔ _
 rw [s.natural]
 have force:¬ X (s.l i) (s.h j) (s.h i) (s.l j) →
     X (s.l i) (s.l j) (s.h i) (s.h j):=by
   intro h
   by_contra q
   apply h
   apply three_pairings _ _ _ _ _ _ (matching_x s.mat (s.l i) (s.l j)) q
   · exact fun e => (s.lt i).ne (Fin.ext e)
   · exact fun e => ne (s.inc.injective (Fin.ext e))
   · exact fun e => s.distinct j i (Fin.ext e.symm)
   · exact fun e => s.distinct i j (Fin.ext e)
   · exact fun e => ne (s.inc.injective (s.mat.inv.injective (Fin.ext e)))
   · exact fun e => (s.lt j).ne (Fin.ext e)
 cases a <;> cases b
 · exact iff_of_false hv (not_not.mpr rfl)
 · exact iff_of_true (force hv) (by decide)
 · exact iff_of_true (force (fun h => hv ((x_exchange _ _ _ _).mp h))) (by decide)
 · exact iff_of_false (fun h => hv ((x_exchange _ _ _ _).mp h)) (not_not.mpr rfl)
lemma connect {i j:Fin m} (ne:i ≠ j) (a b:Bool)
   (hv:¬X (s.pt i a) (s.pt j b) (s.pt i (!a)) (s.pt j (!b)))
   (e:ℕ × ℕ) (he:e = (ends2 m s.shape i j).1 ∨ e = (ends2 m s.shape i j).2) :
   ∃ t:Bool,e = (s.enc i (a ^^ t),s.enc j (b ^^ t)):=by
 have g:= s.force ne a b hv
 unfold ends2 at he
 change e = (if crossb (openAt i) (openAt j) (s.closeAt i) (s.closeAt j) then
     ((openAt i,s.closeAt j),(s.closeAt i,openAt j)) else
     ((openAt i,openAt j),(s.closeAt i,s.closeAt j))).1 ∨
     e = (if crossb (openAt i) (openAt j) (s.closeAt i) (s.closeAt j) then
     ((openAt i,s.closeAt j),(s.closeAt i,openAt j)) else
     ((openAt i,openAt j),(s.closeAt i,s.closeAt j))).2 at he
 cases a <;> cases b <;> simp only [crossb_iff,g] at he <;>
   simp [Bool.exists_bool,enc] at he ⊢ <;> tauto
def Permitted (p:Fin m → Fin m):=
 ∃ a:Fin m → Bool,Clear (fun i t => s.pt (p i) (a i ^^ t))
lemma safe {p:Fin m → Fin m} (hp:Function.Injective p) (h:s.Permitted p)
   (i j k l:Fin m) (x:j.val=i.val+1) (y:l.val=k.val+1) (z:i.val%2=k.val%2) :
   conflict m s.shape (p i) (p j) (p k) (p l) = false:=by
 obtain ⟨a,h⟩:= h
 have link (i j:Fin m) (x:j.val=i.val+1):=
   s.connect (i:=p i) (j:=p j) (fun e => by have:= hp e; omega) (a i) (a j)
     (by simpa using h i j i j x x rfl false true)
 have aux (e f:ℕ × ℕ)
     (he:e = (ends2 m s.shape (p i) (p j)).1 ∨ e = (ends2 m s.shape (p i) (p j)).2)
     (hf:f = (ends2 m s.shape (p k) (p l)).1 ∨ f = (ends2 m s.shape (p k) (p l)).2) :
     crossb e.1 e.2 f.1 f.2 = false:=by
   obtain ⟨t,rfl⟩:= link i j x e he
   obtain ⟨u,rfl⟩:= link k l y f hf
   simp only [Bool.eq_false_iff,ne_eq,crossb_iff]
   exact fun bad => h i j k l x y z t u ((s.natural _ _ _ _ _ _ _ _).mp bad)
 simp only [conflict,Bool.or_eq_false_iff]
 exact ⟨⟨⟨aux _ _ (.inl rfl) (.inl rfl),aux _ _ (.inl rfl) (.inr rfl)⟩,
   aux _ _ (.inr rfl) (.inl rfl)⟩,aux _ _ (.inr rfl) (.inr rfl)⟩
end Layout
end Gaps.Strip
namespace Gaps.Strip
open LeapsInBounds.Proofs.StampFoldingCount Finset
variable {m r:ℕ} {s:Layout m r}
lemma skip {q:List ℕ} {i j:ℕ} (L:List ℕ)
   (h:∀ a b:ℕ,∀ t:List ℕ,∀ l:List ℕ,t.length%2=0 →
     L = t ++ a::b::l → conflict m q i j a b = false) :
   avoid m q i j L = true:=by
 match L with
 | [] => rfl
 | [_] => rfl
 | a::b::l =>
   have hx:= h a b [] l rfl rfl
   rw [avoid,hx]
   have hy:= skip l (by
     intro c d t u ht hu
     exact h c d (a::b::t) u (by simp; omega) (by simp [hu]))
   simp [hy]
lemma pass {q:List ℕ} (L:List ℕ)
   (h:∀ i j a b:ℕ,∀ t u l:List ℕ,u.length%2=0 →
     L = t ++ i::j::(u ++ a::b::l) → conflict m q i j a b = false) :
   fine m q L = true:=by
 match L with
 | [] => rfl
 | [_] => rfl
 | i::j::l =>
   have ha:= skip (m:=m) (q:=q) (i:=i) (j:=j) l (by
     intro a b u t hu ht
     exact h i j a b [] u t hu (by simp [ht]))
   have hb:= pass (j::l) (by
     intro x y a b t u v e he
     exact h x y a b (i::t) u v e (by simp [← he]))
   rw [fine,ha,hb];rfl
abbrev Orders (s:Layout m r):=
 {p:Fin m → Fin m // Function.Injective p ∧ s.Permitted p}
end Gaps.Strip
end
end
@[expose] public section
namespace Gaps.Strip
open LeapsInBounds.Proofs.StampFoldingCount Finset
variable {m r:ℕ}
def gen:ℕ → ℕ → List (List ℕ)
| 0,_ => [[]]
| k+1,m => (gen k m).flatMap (fun q =>
 (((List.range (m-k)).map fun i => i+k+1).filter fun x =>
   q.all fun y => decide (y ≤ k) || decide (x ≤ y)).map fun x => q ++ [x])
lemma gen_spec (k:ℕ) (q:Fin k → ℕ)
   (h:∀ i,i.val < q i ∧ q i ≤ m)
   (nest:∀ i j:Fin k,i < j → j.val < q i → q j ≤ q i) :
   List.ofFn q ∈ gen k m:=by
 induction k with
 | zero => simp [gen]
 | succ k ih =>
   rw [gen,List.ofFn_succ',List.mem_flatMap]
   refine ⟨_,ih (fun i => q i.castSucc) (fun i => h i.castSucc)
     (fun i j => nest i.castSucc j.castSucc),?_⟩
   have a:= h (Fin.last k)
   rw [Fin.val_last] at a
   refine List.mem_map.mpr ⟨q (Fin.last k),List.mem_filter.mpr ⟨?_,?_⟩,by simp⟩
   · exact List.mem_map.mpr ⟨q (Fin.last k)-k-1,List.mem_range.mpr (by omega),by omega⟩
   · apply List.all_eq_true.mpr
     intro y hy
     obtain ⟨i,rfl⟩:= List.mem_ofFn.mp hy
     by_cases e:q i.castSucc ≤ k
     · simp [e]
     · have x:= nest i.castSucc (Fin.last k) (by simp) (by simpa using lt_of_not_ge e)
       simp [x]
theorem Layout.generated2 (s:Layout m r):s.shape ∈ gen m m:=by
 apply gen_spec m s.q s.bounds
 intro i j a b
 have h:= s.inner a ((s.th _ _).2 b)
 exact card_le_card (show s.before j ⊆ s.before i from fun x hx =>
   mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.trans h⟩)
abbrev Quad:= ℕ × ℕ × ℕ × ℕ
def conflicts (m:ℕ) (q:List ℕ):List Quad:=
 (List.range m).flatMap fun i => (List.range m).flatMap fun j =>
 (List.range m).flatMap fun k => (List.range m).flatMap fun l =>
 if i < j ∧ k < l ∧ i < k ∧ j ≠ k ∧ j ≠ l ∧ conflict m q i j k l = true then
   [(i,j,k,l)] else []
def restricts (m:ℕ) (s t u:List ℕ):Bool:=
 decide (u.length = m) && decide u.Nodup && (u.all (· < m)) &&
   (conflicts m t).all fun (i,j,k,l) =>
     conflict m s (u.getD i 0) (u.getD j 0) (u.getD k 0) (u.getD l 0)
lemma symA (m:ℕ) (q:List ℕ) (i j k l:ℕ) :
   conflict m q i j k l = conflict m q j i k l:=by
 have h (x y z w):crossb x y z w = crossb y x z w:=by
   simp only [crossb,min_comm x y,max_comm x y]
 have e (x y z w):crossb x y z w = crossb y x w z:=by
   simp only [crossb,min_comm x y,max_comm x y,min_comm z w,max_comm z w]
 unfold conflict
 generalize ends2 m q k l = v
 unfold ends2
 simp only [e (lo m j) (lo m i) (hi m q j) (hi m q i)]
 split <;> simp only [h (lo m j) (hi m q i),h (hi m q j) (lo m i),
   h (lo m j) (lo m i),h (hi m q j) (hi m q i),Bool.or_assoc,Bool.or_left_comm,Bool.or_comm]
lemma symB (m:ℕ) (q:List ℕ) (i j k l:ℕ) :
   conflict m q i j k l = conflict m q k l i j:=by
 have e (x y z w):crossb x y z w = crossb z w x y:=by
   simp only [crossb,Bool.or_comm]
 unfold conflict
 generalize ends2 m q i j = u
 generalize ends2 m q k l = v
 simp only [e v.1.1 v.1.2 u.1.1 u.1.2,e v.1.1 v.1.2 u.2.1 u.2.2,
   e v.2.1 v.2.2 u.1.1 u.1.2,e v.2.1 v.2.2 u.2.1 u.2.2,
   Bool.or_assoc,Bool.or_left_comm,Bool.or_comm]
lemma pull {s t u:List ℕ} (h:restricts m s t u = true)
   (i j k l:Fin m) (a:i ≠ j) (b:k ≠ l) (c:i ≠ k) (d:i ≠ l)
   (e:j ≠ k) (f:j ≠ l) :
   conflict m t i j k l = true →
   conflict m s (u.getD i 0) (u.getD j 0) (u.getD k 0) (u.getD l 0) = true:=by
 let R (i j k l:Fin m):= conflict m t i j k l = true →
   conflict m s (u.getD i 0) (u.getD j 0) (u.getD k 0) (u.getD l 0) = true
 have base (i j k l:Fin m) (a:i<j) (b:k<l) (c:i<k) (e:j≠k) (f:j≠l) :
     R i j k l:=by
   intro x
   have mem:(i.val,j.val,k.val,l.val) ∈ conflicts m t:=by
     simp only [conflicts,List.mem_flatMap,List.mem_range]
     refine ⟨i,i.isLt,j,j.isLt,k,k.isLt,l,l.isLt,?_⟩
     rw [ite_eq_left ⟨a,b,c,fun q => e (Fin.ext q),fun q => f (Fin.ext q),x⟩]
     simp
   simp only [restricts,Bool.and_eq_true,List.all_eq_true] at h
   exact h.2 (i.val,j.val,k.val,l.val) mem
 have two (i j k l:Fin m) (a:i<j) (b:k<l) (c:i≠k) (d:i≠l)
     (e:j≠k) (f:j≠l):R i j k l:=by
   rcases lt_or_gt_of_ne c with g|g
   · exact base i j k l a b g e f
   · unfold R; rw [symB,symB m s];exact base k l i j b a g d.symm f.symm
 have one (i j k l:Fin m) (a:i≠j) (b:k<l) (c:i≠k) (d:i≠l)
     (e:j≠k) (f:j≠l):R i j k l:=by
   rcases lt_or_gt_of_ne a with g|g
   · exact two i j k l g b c d e f
   · unfold R; rw [symA,symA m s];exact two j i k l g b e f c d
 rcases lt_or_gt_of_ne b with g|g
 · exact one i j k l a g c d e f
 · rw [symB,symB m s,symA,symA m s,symB,symB m s];exact one i j l k a g d c f e
end Gaps.Strip
namespace Gaps.Strip
variable {m v:ℕ}
abbrev Row:= List ℕ × ℕ × List ℕ
def tests (m:ℕ) (ts:List (List ℕ)) (rows:List Row):Bool:=
 rows.all fun (q,i,u) => decide (i < ts.length) && restricts m q (ts.getD i []) u
lemma addTests {ts:List (List ℕ)} {a b:List Row}
   (h:tests m ts a = true) (g:tests m ts b = true) :
   tests m ts (a ++ b) = true:=by
 unfold tests at *
 simp only [List.all_append,h,g,Bool.and_self]
end Gaps.Strip
end
@[expose] public section
noncomputable section
namespace Gaps.Strip
open LeapsInBounds.Proofs.StampFoldingCount Finset
variable {m r v:ℕ} {s:Layout m r}
lemma relabel {q t u:List ℕ} (h:restricts m q t u = true) :
   ∃ p:Equiv.Perm (Fin m),∀ i,(p i).val = u.getD i.val 0:=by
 have a:u.length = m ∧ u.Nodup ∧ ∀ i ∈ u,i < m:=by
   simp only [restricts,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
   exact ⟨h.1.1.1,h.1.1.2,h.1.2⟩
 let j:Fin m → Fin u.length:= fun i => ⟨i.val,by rw [a.1]; exact i.isLt⟩
 let e:Fin m → Fin m:= fun i => ⟨u.get (j i),a.2.2 _ (List.get_mem _ _)⟩
 have inj:Function.Injective e:=by
   intro i k he
   have eq:u.get (j i) = u.get (j k):= congrArg Fin.val he
   exact Fin.ext (congrArg (@Fin.val u.length) (a.2.1.get_inj_iff.mp eq))
 refine ⟨Equiv.ofBijective e ⟨inj,Finite.surjective_of_injective inj⟩,?_⟩
 intro i
 change u.get (j i) = _
 have lt:i.val < u.length:=by rw [a.1];exact i.isLt
 simp [j,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem lt]
lemma weaken {t u:List ℕ} (h:restricts m s.shape t u = true)
   (e:Equiv.Perm (Fin m)) (he:∀ i,(e i).val = u.getD i.val 0)
   (x:Orders s):fine m t (word (e.symm ∘ x.val)) = true:=by
 apply pass
 intro i j a b t₀ u₀ l hu hw
 obtain ⟨i',j',e₁,e₂,rfl,rfl⟩:= pair_at hw
 let p:= e.symm ∘ x.val
 have h':word p = (t₀ ++ (p i').val::(p j').val::u₀) ++ a::b::l:=by
   unfold p; simp [hw]
 obtain ⟨k',l',e₃,e₄,rfl,rfl⟩:= pair_at h'
 have pinj:Function.Injective p:= e.symm.injective.comp x.property.1
 have aux:= s.safe x.property.1 x.property.2 i' j' k' l' e₂ e₄ (by simp at e₃;omega)
 have f (i):u.getD (p i).val 0 = (x.val i).val:=by rw [← he];simp [p]
 simp only [List.length_append,List.length_cons] at e₃
 apply Bool.eq_false_iff.mpr
 intro bad
 have ne {x y} (g:x ≠ y):p x ≠ p y:= fun h => g (pinj h)
 have v:= pull h (p i') (p j') (p k') (p l') (ne (by omega)) (ne (by omega))
   (ne (by omega)) (ne (by omega)) (ne (by omega)) (ne (by omega)) bad
 simp only [f,aux,Bool.false_eq_true] at v
lemma permuted {p:Fin m → Fin m} (hp:Function.Injective p) :
   (word p).Perm (List.range m):=by
 have inj:Function.Injective (fun i => (p i).val):= fun _ _ h => hp (Fin.ext h)
 unfold word
 rw [List.perm_ext_iff_of_nodup (List.nodup_ofFn.mpr inj) List.nodup_range]
 intro x
 simp only [List.mem_ofFn,List.mem_range]
 constructor
 · rintro ⟨i,rfl⟩;exact (p i).isLt
 · intro hx
   obtain ⟨i,he⟩:= Finite.surjective_of_injective hp ⟨x,hx⟩
   exact ⟨i,congrArg Fin.val he⟩
end Gaps.Strip
namespace Gaps.Strip
open Finset
variable {m r v:ℕ} {A:Fin r → Fin r} {F:Levels r}
def oriented (A:Fin r → Fin r) (f:Fin m → Fin r) (u:Fin m → Bool):=
 fun i (t:Bool) => if u i ^^ t then A (f i) else f i
def Possible (A:Fin r → Fin r) (f:Fin m → Fin r):=
 ∃ u,Clear (oriented A f u)
abbrev Deck (A:Fin r → Fin r) (F:Levels r) (m:ℕ):=
 {f:Fin m → Fin r // (Function.Injective f ∧ univ.image f = F) ∧ Possible A f}
structure Bank (A:Fin r → Fin r) (F:Levels r) (m:ℕ):Prop where
 mat:Matching A
 size:F.card = m
 sep:∀ x ∈ F,A x ∉ F
def lower (A:Fin r → Fin r) (x:Fin r):= min x (A x)
namespace Bank
variable (h:Bank A F m)
include h
lemma lo_inj:Set.InjOn (lower A) ↑F:=by
 intro i hi j hj e
 unfold lower at e
 rcases min_choice i (A i) with a|a <;> rcases min_choice j (A j) with b|b <;> rw [a,b] at e
 · exact e
 · exact (h.sep j hj (e ▸ hi)).elim
 · exact (h.sep i hi (e.symm ▸ hj)).elim
 · exact h.mat.inv.injective e
lemma lo_lt {x} (hx:x ∈ F):lower A x < A (lower A x):=by
 have ne:A x ≠ x:= fun e => h.sep x hx (by rwa [e])
 unfold lower
 rcases lt_or_gt_of_ne ne with a|a
 · rw [min_eq_right a.le,h.mat.inv];exact a
 · rw [min_eq_left a.le];exact a
lemma sz:(F.image (lower A)).card = m:=
 (card_image_of_injOn h.lo_inj).trans h.size
def layout:Layout m r:=by
 let e:= (F.image (lower A)).orderEmbOfFin h.sz
 refine ⟨A,h.mat,e,e.strictMono,?_⟩
 intro i
 have a:e i ∈ F.image (lower A):= orderEmbOfFin_mem _ _ _
 obtain ⟨x,hx,b⟩:= mem_image.mp a
 rw [← b];exact h.lo_lt hx
lemma enum {x} (hx:x ∈ F):∃ i,h.layout.l i = lower A x:=by
 have a:lower A x ∈ F.image (lower A):= mem_image_of_mem _ hx
 have e:univ.image h.layout.l = F.image (lower A):= image_orderEmbOfFin_univ _ _
 rw [← e] at a
 obtain ⟨i,_,hi⟩:= mem_image.mp a
 exact ⟨i,hi⟩
lemma recover {x} (hx:x ∈ F) {i} (he:h.layout.l i = lower A x) :
   ∃ b,∀ t:Bool,h.layout.pt i (b ^^ t) = if t then A x else x:=by
 have ne:A x ≠ x:= fun e => h.sep x hx (by rwa [e])
 rcases lt_or_gt_of_ne ne with a|a
 · refine ⟨true,?_⟩
   rw [lower,min_eq_right a.le] at he
   intro t
   change (if true ^^ t then A (h.layout.l i) else h.layout.l i) = _
   cases t <;> simp [he,h.mat.inv x]
 · refine ⟨false,?_⟩
   rw [lower,min_eq_left a.le] at he
   intro t
   change (if false ^^ t then A (h.layout.l i) else h.layout.l i) = _
   cases t <;> simp [he]
end Bank
end Gaps.Strip
end
end
@[expose] public section
namespace Gaps.Strip
open LeapsInBounds.Proofs.StampFoldingCount Finset
variable {m r v:ℕ}
def wordsFor (m:ℕ) (t:List ℕ):=
 ((perms (List.range m)).filter (fine m t)).map fun w => (labelKey m w,w)
def checkKeys (v:ℕ) (w:List (ℕ × List ℕ)):=
 w.all fun z => decide ((w.filter fun y => y.1 == z.1).length ≤ v)
def fitsPairs (m v:ℕ) (t:List ℕ):Prop:=
 checkKeys v (wordsFor m t) = true
def keepsPairs (m v:ℕ):= ∀ q ∈ gen m m,
 ∃ t u,fitsPairs m v t ∧ restricts m q t u = true
lemma certifyPairs {ts:List (List ℕ)} {rows:List Row}
   (base:∀ t ∈ ts,fitsPairs m v t)
   (all:tests m ts rows = true) (eq:gen m m = rows.map Prod.fst):keepsPairs m v:=by
 intro q h
 rw [eq] at h
 obtain ⟨⟨s,i,u⟩,hrow,rfl⟩:= List.mem_map.mp h
 have a:= List.all_eq_true.mp all _ hrow
 simp only [Bool.and_eq_true,decide_eq_true_eq] at a
 refine ⟨_,u,base _ ?_,a.2⟩
 simp [List.getD_eq_getElem?_getD,a.1]
lemma keyed {α:Type} [Finite α] {t:List ℕ}
   (h:fitsPairs m v t) (f:α → List ℕ) (inj:Function.Injective f)
   (mem:∀ i,(labelKey m (f i),f i) ∈ wordsFor m t)
   (eq:∀ i j,labelKey m (f i) = labelKey m (f j)) :
   Nat.card α ≤ v:=by
 cases isEmpty_or_nonempty α with
 | inl e => simp
 | inr e =>
   obtain ⟨x⟩:= e
   let L:= (wordsFor m t).filter (fun y => y.1 == labelKey m (f x))
   have b:L.length ≤ v:= of_decide_eq_true (List.all_eq_true.mp h _ (mem x))
   let g:α → ↥L.toFinset:= fun i => ⟨(labelKey m (f i),f i),
     List.mem_toFinset.mpr (List.mem_filter.mpr ⟨mem i,by simp [eq i x]⟩)⟩
   have a:= Nat.card_le_card_of_injective g
     (show Function.Injective g from fun i j p => inj (congrArg (fun z => z.val.2) p))
   rw [Nat.card_eq_finsetCard] at a
   exact a.trans ((List.toFinset_card_le _).trans b)
end Gaps.Strip
end
@[expose] public section
noncomputable section
namespace Gaps.Strip
open LeapsInBounds.Proofs.StampFoldingCount Finset
variable {m r v:ℕ} {A:Fin r → Fin r} {F:Levels r}
abbrev Prescribed (A:Fin r → Fin r) (F:Levels r) (σ:Fin m → Fin m) (V:Fin r → Fin r):=
 {f:Deck A F m // ∀ i,lower A (f.val (σ i)) = V (lower A (f.val i))}
theorem fixed_pair_cap (hc:keepsPairs m v) (h:Bank A F m)
   (σ:Fin m → Fin m) (hs:∀ i,jump m i.val=(σ i).val) (V:Fin r → Fin r) :
   Nat.card (Prescribed A F σ V) ≤ v:=by
 obtain ⟨t,u,lim,tests⟩:= hc _ h.layout.generated2
 obtain ⟨e,he⟩:= relabel tests
 have mem (f:Deck A F m) (i:Fin m):f.val i ∈ F:=by
   have a:f.val i ∈ univ.image f.val:= mem_image_of_mem _ (mem_univ _)
   simpa only [f.property.1.2] using a
 let p (f:Deck A F m) (i:Fin m):= (h.enum (mem f i)).choose
 have ep (f:Deck A F m) (i):h.layout.l (p f i) = lower A (f.val i):=
   (h.enum (mem f i)).choose_spec
 have inj (f:Deck A F m):Function.Injective (p f):=by
   intro i j a
   exact f.property.1.1 (h.lo_inj (mem f i) (mem f j) (by rw [← ep,← ep,a]))
 have ok (f:Deck A F m):h.layout.Permitted (p f):=by
   obtain ⟨w,g⟩:= f.property.2
   let z (i):= (h.recover (mem f i) (ep f i)).choose
   have ew (i t):h.layout.pt (p f i) ((z i ^^ w i) ^^ t) = oriented A f.val w i t:=by
     rw [Bool.xor_assoc]
     exact (h.recover (mem f i) (ep f i)).choose_spec _
   refine ⟨fun i => z i ^^ w i,?_⟩
   simpa only [Clear,ew] using g
 let d (f:Prescribed A F σ V):= e.symm ∘ p f.val
 have di (f):Function.Injective (d f):= e.symm.injective.comp (inj f.val)
 apply keyed lim (fun f => word (d f))
 · intro f g heq
   apply Subtype.ext
   apply Subtype.ext
   funext i
   have a:p f.val i=p g.val i:= e.symm.injective
     (Fin.ext (congrFun (List.ofFn_injective heq) i))
   exact h.lo_inj (mem f.val i) (mem g.val i) (by rw [← ep,← ep,a])
 · intro f
   exact List.mem_map.mpr ⟨word (d f),List.mem_filter.mpr
     ⟨mem_perms (permuted (di f)),weaken tests e he ⟨p f.val,inj f.val,ok f.val⟩⟩,rfl⟩
 · intro f g
   apply sameKey (di f) (di g) σ hs
   intro i j a
   have b:p f.val i=p g.val j:= e.symm.injective a
   apply congrArg e.symm
   apply h.layout.inc.injective
   rw [ep,ep,f.property,g.property,← ep,← ep,b]
end Gaps.Strip
end
end
noncomputable section
namespace LeapsInBounds.Proofs.MapFoldingCatalan
open Folding Gaps Gaps.Strip Finset
variable {m n v:ℕ}
private theorem rowCompare (s t:Stack m n) (ho:n%2 ≠ 0) (h:mate s = mate t)
   (i k:Fin m) (he:(t.symm (s (i,0))).1 = k) :
   (∀ j,s (i,j) = t (k,j)) ∨ (∀ j,s (i,j) = t (k,Fin.rev j)):=by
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
private def central (n:ℕ):Fin (n+1):= ⟨n/2,by omega⟩
private def side (n:ℕ):Fin 2:= ⟨(n/2)%2,by omega⟩
private def chooseMid (u:Stack m n) (i:Fin m):= u (i,central n)
private lemma mid_step (u:Stack m n) (ho:n%2 ≠ 0) (i:Fin m) :
   mate u (side n) (chooseMid u i) = u (i,(central n).rev):=by
 unfold chooseMid
 rw [mate_cell]
 have hs:step (side n) (central n) = (central n).rev:=by
   have ht:(central n).val < n:= show n/2 < n by omega
   unfold step
   rw [ite_eq_left (show (central n).val % 2 = (side n).val from rfl),dite_eq_left ht]
   apply Fin.ext
   simp only [central,Fin.val_rev]
   omega
 exact congrArg (fun j => u (i,j)) hs
private lemma midInj (u:Stack m n):Function.Injective (chooseMid u):=by
 intro i j e
 exact (Prod.mk.inj (u.injective e)).1
private def centralRows (u:Stack m n) (p:Equiv.Perm (Fin m)):= chooseMid u ∘ p
private def midSet (u:Stack m n):Levels (m*(n+1)):= univ.image (chooseMid u)
private lemma midBank (u:Stack m n) (ho:n%2 ≠ 0) (hu:Matching (mate u (side n))) :
   Bank (mate u (side n)) (midSet u) m:=by
 refine ⟨hu,?_,?_⟩
 · simp only [midSet,card_image_of_injective _ (midInj _),card_univ,Fintype.card_fin]
 · intro x hx hy
   obtain ⟨i,_,rfl⟩:= mem_image.mp hx
   obtain ⟨j,_,hj⟩:= mem_image.mp hy
   rw [mid_step _ ho] at hj
   have e:= (Prod.mk.inj (u.injective hj)).2
   simp only [central,Fin.ext_iff,Fin.val_rev] at e
   omega
private abbrev OrdersMid (u:Stack m n):= Deck (mate u (side n)) (midSet u) m
private lemma refMatch (s:Fold m n):Matching (mate (reference s.val) (side n)):=by
 rw [ref_mate];exact ⟨mate_twice _ _,nested_mate s.property _⟩
private def midTag (s:Fold m n) (ho:n%2 ≠ 0):OrdersMid (reference s.val):=by
 let u:= reference s.val
 let f:= centralRows u (orderRows s)
 have rev:(central n).rev.rev = central n:= Fin.rev_rev _
 have cmp (i:Fin m):∃ b:Bool,∀ t:Bool,
     (if b ^^ t then mate u (side n) (f i) else f i) =
       s.val (i,if t then (central n).rev else central n):=by
   have hm:mate u (side n) (f i) = u (orderRows s i,(central n).rev):=
     mid_step u ho _
   rcases rowCompare s.val u ho (ref_mate _).symm i (orderRows s i) rfl with a|a
   · refine ⟨false,?_⟩
     intro t
     cases t <;> simp [a,hm]; rfl
   · refine ⟨true,?_⟩
     intro t
     cases t <;> simp [a,hm,rev]; rfl
 let w (i):= (cmp i).choose
 have e (i t):oriented (mate u (side n)) f w i t =
     s.val (i,if t then (central n).rev else central n):= (cmp i).choose_spec t
 refine ⟨f,⟨(midInj u).comp (orderRows s).injective,?_⟩,w,?_⟩
 · unfold f centralRows midSet
   rw [image_comp,image_univ_of_surjective (orderRows s).surjective]
 · intro i j k l a b c x y
   change ¬ Flags.X (oriented (mate u (side n)) f w i x) _ _ _
   rw [e,e,e,e]
   exact s.property.1 _ _ _ _ a rfl b rfl c
end LeapsInBounds.Proofs.MapFoldingCatalan
namespace LeapsInBounds.Proofs.MapFoldingCatalan
open Folding Gaps Gaps.Squares Gaps.Strip Finset
variable {m n v p:ℕ}
private def pushPartner (s:Stack (m+1) n):=
 fun x => lower (mate s (side n)) (vertical s x)
private lemma turnLower (s:Stack (m+1) n) (x:Lev (m+1) n) :
   lower (mate s (side n)) (mate s (side n) x)=lower (mate s (side n)) x:=by
 rw [lower,mate_twice,lower,min_comm]
private lemma push_lower (s:Stack (m+1) n) (x:Lev (m+1) n) :
   pushPartner s (lower (mate s (side n)) x)=
   lower (mate s (side n)) (vertical s x):=by
 rcases min_choice x (mate s (side n) x) with h|h
 · unfold pushPartner
   rw [show lower (mate s (side n)) x=x from h]
 have a:vertical s (mate s (side n) x)=mate s (side n) (vertical s x):=by
   obtain ⟨⟨i,j⟩,rfl⟩:= s.surjective x
   rw [mate_cell,vcell,vcell,mate_cell]
 unfold pushPartner
 rw [show lower (mate s (side n)) x=mate s (side n) x from h,a,turnLower]
private lemma rank_mid (s:Fold (m+1) n) (ho:n%2 ≠ 0) (i:Fin (m+1)) :
   lower (mate (reference s.val) (side n)) ((midTag s ho).val i)=
     lower (mate s.val (side n)) (s.val (i,central n)):=by
 let u:= reference s.val
 change lower (mate u (side n)) (chooseMid u (orderRows s i))=_
 have z:mate u=mate s.val:= ref_mate _
 rcases rowCompare s.val u ho z.symm i (orderRows s i) rfl with a|a
 · rw [a,← z];rfl
 rw [a,← z,← mid_step _ ho,turnLower]
private abbrev BoundMiddle (u:Stack (m+1) n) (V:Lev (m+1) n → Lev (m+1) n):=
 Prescribed (mate u (side n)) (midSet u) (step (n:=m) 0) V
private def attached (s:Fold (m+1) n) (ho:n%2 ≠ 0) :
   BoundMiddle (reference s.val) (pushPartner s.val):=by
 refine ⟨midTag s ho,?_⟩
 intro i
 rw [rank_mid,rank_mid,push_lower,vcell]
private def numberMid (hc:keepsPairs (m+1) v) (ho:n%2 ≠ 0)
   (u:Stack (m+1) n) (hu:Matching (mate u (side n))) (V:Lev (m+1) n → Lev (m+1) n) :
   BoundMiddle u V ↪ Fin v:=by
 classical
 let:= Fintype.ofFinite (BoundMiddle u V)
 have h:Nat.card (BoundMiddle u V) ≤ v:=
   fixed_pair_cap hc (midBank u ho hu) _ jump_step V
 rw [Nat.card_eq_fintype_card] at h
 exact Classical.choice (Function.Embedding.nonempty_of_card_le (by rwa [Fintype.card_fin]))
private lemma sameMid (hc:keepsPairs (m+1) v) (ho:n%2 ≠ 0)
   {u w:Stack (m+1) n} (hu:Matching (mate u (side n))) (hw:Matching (mate w (side n)))
   {V W:Lev (m+1) n → Lev (m+1) n} {a:BoundMiddle u V} {b:BoundMiddle w W}
   (eq:u=w) (ev:V=W) (h:numberMid hc ho u hu V a=numberMid hc ho w hw W b) :
   a.val.val=b.val.val:=by
 subst w W
 exact congrArg (fun x => x.val.val) ((numberMid hc ho u hu V).injective h)
end LeapsInBounds.Proofs.MapFoldingCatalan
end
namespace Gaps.Strip.C6
private def models:List (List ℕ):= [[1,2,3,4,5,6],[1,6,4,4,6,6]]
private def specs:List (ℕ × List ℕ):=[(0,[0,1,2,3,4,5]),(0,[0,1,2,3,5,4]),(0,[0,1,2,4,3,5]),(0,[0,1,2,4,5,3]),(0,[0,1,2,5,4,3]),(1,[0,1,2,3,4,5]),(0,[0,1,3,2,4,5]),(1,[0,1,3,2,5,4]),(0,[0,1,3,4,2,5]),(0,[0,1,4,3,2,5]),(0,[0,1,3,4,5,2]),(0,[0,1,3,5,4,2]),(0,[0,1,4,3,5,2]),(0,[0,1,4,5,3,2]),(0,[0,1,5,4,3,2]),(1,[0,5,2,1,4,3])]
private def batch (d:ℕ) (is:List ℕ):List Row:=
 ((gen 6 6).drop d).zip (is.map fun i => specs.getD i (0,[]))
private def b0:List Row:= batch 0 [0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,1,2,3,4,0,1,0,1,0,0,0,0,0,0,0,0,0]
private theorem okb0:tests 6 models b0 = true:=by decide +kernel
private def b1:List Row:= batch 32 [0,0,5,0,0,0,0,0,0,0,0,1,2,3,4,6,7,8,9,10,11,12,13,14,0,1,2,3,4,0,1,2]
private theorem okb1:tests 6 models b1 = true:=by decide +kernel
private def b2:List Row:= batch 64 [3,4,0,1,0,1,0,1,0,1,0,1,0,0,0,0,0,0,15,0,0,0,0,0,0,0,0,0,0,0,0,0]
private theorem okb2:tests 6 models b2 = true:=by decide +kernel
private def b3:List Row:= batch 96 [1,0,0,0,0,0,0,0,0,1,2,3,4,0,1,0,1,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0]
private theorem okb3:tests 6 models b3 = true:=by decide +kernel
private def b4:List Row:= batch 128 [0,0,0,0]
private theorem okb4:tests 6 models b4 = true:=by decide +kernel
private theorem fx0:fitsPairs 6 32 [1,2,3,4,5,6]:=by unfold fitsPairs; decide +kernel
private theorem fx1:fitsPairs 6 32 [1,6,4,4,6,6]:=by unfold fitsPairs; decide +kernel
private theorem known:∀ t ∈ models,fitsPairs 6 32 t:=by
 intro t ht
 simp only [models,List.mem_cons,List.not_mem_nil,or_false] at ht
 rcases ht with rfl|rfl
 · exact fx0
 · exact fx1
public theorem paired_six:keepsPairs 6 32:=by
 have h:gen 6 6 = List.map Prod.fst (b0 ++ (b1 ++ (b2 ++ (b3 ++ b4)))):=by decide +kernel
 exact certifyPairs known (addTests okb0 (addTests okb1 (addTests okb2 (addTests okb3 okb4)))) h
end Gaps.Strip.C6
noncomputable section
namespace LeapsInBounds.Proofs.MapFoldingCatalan
open Folding Gaps Gaps.Squares Gaps.Strip Gaps.Patches Finset
variable {m p n t v:ℕ} {ids:List ℕ}
public theorem survive_middle_quota (hc:keepsPairs (m+1) v) (hm:m+1=2*p) (hn:2≤n)
   (ho:n%2 ≠ 0) :
   UpperBound (m+1) (n+1)
     (Nat.card (Survive ((m+1)*(n+1)) (missA p n) (missB p n)) * v * 2):=by
 unfold UpperBound
 rw [show 2=Nat.card Bool by simp [Nat.card_eq_fintype_card],
   show v=Nat.card (Fin v) from (Nat.card_fin _).symm,← Nat.card_prod,← Nat.card_prod]
 let q (s:Fold (m+1) n):= numberMid hc ho (reference s.val) (refMatch s)
   (pushPartner s.val) (attached s ho)
 let f:= fun s:Fold (m+1) n =>
   ((actualRow hm hn s,q s),decide (s.val (0,0)<s.val (0,Fin.last n)))
 apply Nat.card_le_card_of_injective f
 intro s t e
 obtain ⟨hv,hp⟩:= actualRecover hm hn s t
   (congrArg Prod.fst (congrArg Prod.fst e))
 apply rigidity s t ho hp _ (Nat.succ_pos _)
 · exact decide_eq_decide.mp (congrArg Prod.snd e)
 have ep:pushPartner s.val=pushPartner t.val:=by unfold pushPartner; rw [hp,hv]
 have a:= sameMid hc ho (refMatch s) (refMatch t) (a:=attached s ho)
   (b:=attached t ho) (ref_eq hp) ep (congrArg (fun x => x.1.2) e)
 change centralRows (reference s.val) (orderRows s) = centralRows (reference t.val) (orderRows t) at a
 rw [← ref_eq hp] at a
 exact Equiv.ext fun i => midInj _ (congrFun a i)
