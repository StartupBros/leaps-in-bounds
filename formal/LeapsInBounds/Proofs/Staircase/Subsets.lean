module
public import LeapsInBounds.Proofs.Staircase.Deletion
set_option maxHeartbeats 2700000
@[expose] public section
namespace Gaps.Dual.Sweep
open LeapsInBounds.Folding
def priority (l a b x:ℕ):ℕ:=
 if a<b then
   if x<a then l-x else if x<b then x else l+l-x
 else
   if x<b then l+x else if x<a then l-x else x
lemma cases4 {a b x y:ℕ} (ab:a≠b) (xy:x≠y)
   (h1:a≠x) (h2:a≠y) (h3:b≠x) (h4:b≠y)
   (hor:¬Cross a b x y) (ver:¬Cross a x b y) :
   (a<x ∧ x<y ∧ y<b) ∨ (y<x ∧ x<a ∧ a<b) ∨ (a<b ∧ b<y ∧ y<x) ∨
   (x<a ∧ a<b ∧ b<y) ∨
   (b<y ∧ y<x ∧ x<a) ∨ (x<y ∧ y<b ∧ b<a) ∨ (b<a ∧ a<x ∧ x<y) ∨
   (y<b ∧ b<a ∧ a<x):=by
 simp only [Cross,min_def,max_def] at hor ver
 grind (splits:= 40)
lemma two_axes {l a b x y A B X Y:ℕ} (xl:x<l) (yl:y<l)
   (ne:a≠b) (ab:a<b ↔ A<B) (xy:x<y → X<Y) (yx:y<x → Y<X)
   (ax:a≤x ↔ A<X) (ay:a≤y ↔ A<Y) (bx:b≤x ↔ B<X) (by':b≤y ↔ B<Y)
   (h1:A≠X) (h2:A≠Y) (h3:B≠X) (h4:B≠Y) (ne':A≠B)
   (hor:¬Cross A B X Y) (ver:¬Cross A X B Y) :
   x=y ∨ priority l a b x < priority l a b y:=by
 by_cases eq:x=y
 · exact Or.inl eq
 right
 have s:X≠Y:=by rcases lt_or_gt_of_ne eq with k|k; exact (xy k).ne; exact (yx k).ne'
 have z:= cases4 ne' s h1 h2 h3 h4 hor ver
 clear hor ver
 revert z
 have a1:x<y ↔ X<Y:=by omega
 have a2:y<x ↔ Y<X:=by omega
 have a3:b<a ↔ B<A:=by omega
 have a4:x<a ↔ X<A:=by omega
 have a5:y<b ↔ Y<B:=by omega
 intro z
 simp only [← ab,← a1,← a2,← a3,← a4,← a5,← ax,← by'] at z
 clear h1 h2 h3 h4 ab a1 a2 a3 a4 a5 xy yx ax ay bx by'
 unfold priority
 rcases z with z|z|z|z|z|z|z|z <;> split_ifs <;> omega
end Gaps.Dual.Sweep
end
@[expose] public section
noncomputable section
namespace Gaps.Dual.Sweep
open Finset
variable {G B:Type} [DecidableEq B]
def earlier (s:Finset G) (f:G → B) (r:G → ℕ) (x:G):=
 s.filter fun y => f y=f x ∧ r y<r x
end Gaps.Dual.Sweep
namespace Gaps.Dual.Sweep
open Finset
variable {G B:Type} [Fintype G] [DecidableEq B]
def mass (f:G → B) (v:G → ℕ) (b:B):= ∑ x∈cell f b,v x
lemma mass_sum (f:G → B) (v:G → ℕ) :
   ∑ b∈palette f,mass f v b = ∑ x,v x:=
 sum_fiberwise_of_maps_to (s:= univ) (g:= f) (fun _ hg => mem_image_of_mem _ hg) v
def advance (f:G → B) (r v:G → ℕ) (x:G):=
 v x + ∑ y∈earlier univ f r x,v y
lemma next_cap (f:G → B) (r v:G → ℕ) (x:G) :
   advance f r v x ≤ mass f v (f x):=by
 classical
 have h:x ∉ earlier univ f r x:=by simp [earlier]
 rw [advance,← sum_insert h]
 apply sum_le_sum_of_subset
 intro y hy
 rcases mem_insert.mp hy with rfl|m
 · exact belongs.mpr rfl
 exact belongs.mpr (mem_filter.mp m).2.1
def paths (C:ℕ → G → B) (ρ:ℕ → G → ℕ):ℕ → G → ℕ
 | 0,_ => 1
 | i+1,x => advance (C i) (ρ i) (paths C ρ i) x
end Gaps.Dual.Sweep
namespace Gaps.Dual.Sweep
open Finset
variable {G B Ω:Type} [Fintype G] [DecidableEq B] [Finite Ω] {n:ℕ}
def sortedOn (ρ:ℕ → G → ℕ) (w:Fin (n+1) → G):Prop:=
 ∀ i:Fin n,w i.castSucc=w i.succ ∨ ρ i.val (w i.castSucc) < ρ i.val (w i.succ)
lemma last_cost (C:ℕ → G → B) (ρ:ℕ → G → ℕ) (f:Ω → Fin (n+1) → G)
   (inj:Function.Injective f) (walk:∀ x,Follows C (f x))
   (sort:∀ x,sortedOn ρ (f x)) (b:G) (at_b:∀ x,f x (Fin.last n)=b) :
   Nat.card Ω ≤ paths C ρ n b:=by
 classical
 induction n generalizing Ω b with
 | zero =>
   have hu:Function.Injective (fun _:Ω => (0:Fin 1)):=by
     intro x y _
     apply inj
     funext i
     rw [show i=Fin.last 0 by omega,at_b x,at_b y]
   simpa only [paths,Nat.card_eq_fintype_card,Fintype.card_fin] using Nat.card_le_card_of_injective _ hu
 | succ n ih =>
   let S:= insert b (earlier univ (C n) (ρ n) b)
   have h (x):f x (Fin.last n).castSucc ∈ S:=by
     have h1:= walk x (Fin.last n)
     have h2:= sort x (Fin.last n)
     have h3:f x (Fin.last n).succ=b:= at_b x
     rw [h3] at h1 h2
     rcases h2 with h|h
     · exact mem_insert.mpr (Or.inl h)
     exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,h1,h⟩)
   let w:= fun x => (⟨_,h x⟩:↥S)
   have k:b ∉ earlier univ (C n) (ρ n) b:=by simp [earlier]
   rw [paths,advance,← sum_insert k]
   apply fiber_price S w (paths C ρ n)
   intro j
   let g:= fun x:{x // w x=j} => fun i:Fin (n+1) => f x.val i.castSucc
   apply ih g _ (fun x i => walk x.val i.castSucc)
     (fun x i => sort x.val i.castSucc) j.val (fun x => congrArg Subtype.val x.property)
   intro x y e
   apply Subtype.ext
   apply inj
   funext i
   cases i using Fin.lastCases with
   | last => exact (at_b x.val).trans (at_b y.val).symm
   | cast i => exact congrFun e i
end Gaps.Dual.Sweep
namespace Gaps.Dual.Sweep
open Finset LeapsInBounds.Folding Returns
variable {m n:ℕ}
def headRow (m:ℕ):↥(anchors m):= ⟨Fin.last m,last_mem m⟩
def ranks (e:Band m n) (k:ℕ) (x:Fin (reps m*(n+1))):ℕ:=
 if h:k<n then
   let j:Fin n:= ⟨k,h⟩
   priority (reps m*(n+1)) (e (headRow m,j.castSucc)) (e (headRow m,j.succ)) x
 else 0
lemma word_cmp (s:Root m n) (i j) (v:word s i<word s j) :
   top s.val i < top s.val j:=by
 by_contra h
 have t:left s j ⊆ left s i:=by
   intro z hz
   obtain ⟨⟨a,k⟩,rfl⟩:= (marks (base s.val)).surjective z
   exact (left_mem s a i k).mpr (((left_mem s a j k).mp hz).trans_le (le_of_not_gt h))
 have:= card_le_card t
 simp only [word,Fin.lt_def] at v
 omega
lemma ranks_sorted (s:Root m n) :
   sortedOn (ranks (marks (base s.val))) (word s):=by
 let e:= marks (base s.val)
 have cmp (i j):(e (headRow m,i)).val≤(word s j).val ↔
     (adjacent s i).val < (top s.val j).val:=by
   rw [← Nat.lt_succ_iff,threshold,left_mem]
   rfl
 have mn (i j):(e (headRow m,i)).val<(e (headRow m,j)).val ↔
     (adjacent s i).val < (adjacent s j).val:=by
   rw [← Fin.lt_def,← (narrow (base s.val)).strictMono.lt_iff_lt]
   dsimp only [e]
   rw [narrow_marks,narrow_marks]
   change (baseEq s.val (Fin.last m,i)) < (baseEq s.val (Fin.last m,j)) ↔ _
   rw [← (order s.val).strictMono.lt_iff_lt,read_base,read_base]
   rfl
 intro j
 have z:= rooted_valid s
 have nn:j.castSucc ≠ j.succ:=by
   intro f
   have t:j.val=j.val+1:= congrArg Fin.val f
   omega
 have u:(e (headRow m,j.castSucc)).val ≠ (e (headRow m,j.succ)).val:=by
   intro t
   have h:= congrArg Prod.snd (e.injective (Fin.ext t))
   exact nn h
 simp only [ranks,dite_eq_left j.isLt,Fin.eta]
 rw [Fin.ext_iff]
 exact two_axes (word s j.castSucc).isLt (word s j.succ).isLt u (mn _ _)
   (word_cmp s _ _) (word_cmp s _ _) (cmp _ _) (cmp _ _) (cmp _ _) (cmp _ _)
   (fun h => z.apart _ _ (Fin.ext h)) (fun h => z.apart _ _ (Fin.ext h))
   (fun h => z.apart _ _ (Fin.ext h)) (fun h => z.apart _ _ (Fin.ext h))
   (fun h => nn (z.known (Fin.ext h)))
   (z.page j j rfl) (z.vertical _ _)
end Gaps.Dual.Sweep
namespace Gaps.Dual.Sweep.Profile
open Finset
variable {G B:Type} [DecidableEq B]
def addends (q:ℕ → ℕ):ℕ → ℕ
 | 0 => 0
 | d+1 => addends q d + q (d+1)
lemma prefix_cap (s:Finset G) (f:G → B) (r:G → ℕ) (q:ℕ → ℕ) (up:Monotone q) (start:q 0=0) :
   ∑ x∈s,q (earlier s f r x).card ≤ addends q (s.card-(s.image f).card):=by
 classical
 induction s using Finset.strongInductionOn with
 | _ s ih =>
   by_cases e:s.Nonempty
   · obtain ⟨x,hx,hi⟩:= exists_max_image s r e
     let t:= s.erase x
     have a:= ih t (erase_ssubset hx)
     have b:∀ y,earlier s f r y = earlier t f r y ∨ y∉s:=by
       intro y
       by_cases hy:y∈s
       · left
         ext z
         simp only [earlier,t,mem_filter,mem_erase]
         have:= hi y hy
         constructor
         · exact fun ⟨hz,h⟩ => ⟨⟨fun u => by subst z;omega,hz⟩,h⟩
         exact fun h => ⟨h.1.2,h.2⟩
       exact Or.inr hy
     rw [← add_sum_erase s _ hx]
     have v:s=insert x t:= (insert_erase hx).symm
     have lt:x∉t:= notMem_erase _ _
     have cs:s.card=t.card+1:=by conv => lhs; rw [v,card_insert_of_notMem lt]
     have im:s.image f=insert (f x) (t.image f):=by conv => lhs; rw [v,image_insert]
     have k:∑ y∈t,q (earlier s f r y).card ≤ addends q (t.card-(t.image f).card):=by
       refine le_trans (le_of_eq ?_) a
       refine sum_congr rfl ?_
       intro y hy
       rw [(b y).resolve_right (not_not.mpr (mem_of_mem_erase hy))]
     rw [im,cs]
     by_cases h:f x ∈ t.image f
     · rw [insert_eq_of_mem h]
       have bd:(t.image f).card ≤ t.card:= card_image_le
       rw [show t.card+1-(t.image f).card=t.card-(t.image f).card+1 by omega,addends,add_comm]
       refine Nat.add_le_add k (up ?_)
       have sub:t.image f ⊆ insert (f x) ((t \ earlier s f r x).image f):=by
         intro u hu
         obtain ⟨z,hz,rfl⟩:= mem_image.mp hu
         by_cases he:f z=f x
         · simp [he]
         exact mem_insert_of_mem (mem_image_of_mem _
           (mem_sdiff.mpr ⟨hz,fun hn => he (mem_filter.mp hn).2.1⟩))
       have sub':earlier s f r x ⊆ t:=by
         intro z hz
         obtain ⟨ha,hb,hc⟩:= mem_filter.mp hz
         exact mem_erase.mpr ⟨fun u => by subst z;omega,ha⟩
       have a1:= (card_le_card sub).trans ((card_insert_le _ _).trans
         (Nat.add_le_add_right card_image_le 1))
       rw [card_sdiff_of_subset sub'] at a1
       have a2:= card_le_card sub'
       omega
     · have u:earlier s f r x=∅:=by
         apply eq_empty_of_forall_notMem
         intro z hz
         obtain ⟨ha,hb,hc⟩:= mem_filter.mp hz
         exact h (mem_image.mpr ⟨z,mem_erase.mpr ⟨fun u => by subst z;omega,ha⟩,hb⟩)
       rw [u,card_empty,start,zero_add,
         card_insert_of_notMem h,Nat.add_sub_add_right]
       exact k
   rw [not_nonempty_iff_eq_empty.mp e]
   simp [addends]
end Gaps.Dual.Sweep.Profile
namespace Gaps.Dual.Limited
open Finset Sweep Sweep.Profile
variable {G B:Type} [Fintype G] [DecidableEq B]
def shared (F:ℕ → ℕ) (K t:ℕ):=
   addends F (min t K) + addends F (t-K)
lemma slide {F:ℕ → ℕ} (up:Monotone F) {a b:ℕ} (h:a≤b) (x:ℕ) :
   addends F (a+x)+addends F b ≤ addends F a+addends F (b+x):=by
 induction x with
 | zero => simp
 | succ x ih =>
   rw [← Nat.add_assoc,← Nat.add_assoc b x 1,addends,addends]
   have z:= up (show a+x+1 ≤ b+x+1 by omega)
   omega
lemma combine {F:ℕ → ℕ} (up:Monotone F) {a K:ℕ} (h:a≤K) (t:ℕ) :
   addends F a + shared F K t ≤ shared F K (a+t):=by
 unfold shared
 by_cases w:K≤t
 · have u:= slide up (Nat.zero_le (t-K)) a
   rw [addends,Nat.zero_add,zero_add,show t-K+a=a+t-K by omega] at u
   rw [min_eq_right w,min_eq_right (show K≤a+t by omega)]
   omega
 rw [min_eq_left (by omega:t≤K),Nat.sub_eq_zero_of_le (by omega:t≤K),addends,add_zero]
 by_cases v:a+t≤K
 · rw [min_eq_left v,Nat.sub_eq_zero_of_le v,addends,add_zero]
   have u:= slide up (Nat.zero_le t) a
   rwa [addends,Nat.zero_add,zero_add,add_comm t a] at u
 rw [min_eq_right (by omega:K≤a+t),add_comm (addends F K)]
 have u:= slide up (a:=a+t-K) (b:=t) (by omega) (K-t)
 rwa [show a+t-K+(K-t)=a by omega,show t+(K-t)=K by omega] at u
lemma gather (T:Finset B) (z F:B → ℕ) (u:ℕ → ℕ) (up:Monotone u)
   (K:ℕ) (cap:∀ b∈T,z b ≤ K) (pay:∀ b∈T,F b ≤ addends u (z b)) :
   ∑ b∈T,F b ≤ shared u K (∑ b∈T,z b):=by
 induction T using Finset.induction_on with
 | empty => simp
 | @insert b t h ih =>
   rw [sum_insert h,sum_insert h]
   refine le_trans (Nat.add_le_add (pay b (mem_insert_self _ _)) ?_)
     (combine up (cap b (mem_insert_self _ _)) _)
   exact ih (fun i v => cap i (mem_insert_of_mem v))
     (fun i v => pay i (mem_insert_of_mem v))
lemma total_terms (f:G → B) :
   ∑ b∈palette f,((cell f b).card-1)=Fintype.card G - (palette f).card:=by
 have eq:∑ b∈palette f,((cell f b).card-1) + ∑ _b∈palette f,1 = Fintype.card G:=by
   rw [← sum_add_distrib]
   have c:= mass_sum f (fun _ => 1)
   simp only [mass,sum_const,smul_eq_mul,mul_one,card_univ] at c
   refine Eq.trans (sum_congr rfl ?_) c
   intro b hb
   obtain ⟨a,_,rfl⟩:= mem_image.mp hb
   exact Nat.sub_add_cancel (card_pos.mpr ⟨a,belongs.mpr rfl⟩)
 rw [sum_const,smul_eq_mul,mul_one] at eq
 omega
lemma degree_sum (f:G → B) (r:G → ℕ) {u:ℕ → ℕ}
   (up:Monotone u) (start:u 0=0) (K:ℕ)
   (cap:∀ b,(cell f b).card ≤ K+1) :
   ∑ x,u (earlier univ f r x).card ≤ shared u K (Fintype.card G - (palette f).card):=by
 rw [← mass_sum f,← total_terms f]
 refine gather _ _ _ _ up K (fun b _ => Nat.sub_le_iff_le_add.mpr (cap b)) ?_
 intro b hb
 obtain ⟨a,_,rfl⟩:= mem_image.mp hb
 have size:((cell f (f a)).image f).card=1:=by
   rw [card_eq_one]
   refine ⟨f a,?_⟩
   ext w
   simp only [mem_image,belongs,mem_singleton]
   exact ⟨fun ⟨z,u,v⟩ => v.symm.trans u,fun e => ⟨a,rfl,e.symm⟩⟩
 have p:= prefix_cap (cell f (f a)) f r u up start
 rw [size] at p
 refine le_trans (le_of_eq ?_) p
 unfold mass
 refine sum_congr rfl ?_
 intro x hx
 have e:earlier univ f r x=earlier (cell f (f a)) f r x:=by
   ext y
   simp only [earlier,mem_filter,mem_univ,true_and,belongs,belongs.mp hx]
   tauto
 simp only [e]
end Gaps.Dual.Limited
namespace Gaps.Dual.Sweep.Profile
open Finset
variable {G B:Type} [Fintype G] [DecidableEq B]
def Repeats (f g:G → B) (c:ℕ):=
 ∀ A:Finset G,A.card - (A.image (fun x => (f x,g x))).card ≤ c
lemma grouped (g:G → B) (v:G → ℕ) (T:Finset B) :
   ∑ b∈T,mass g v b = ∑ x∈univ.filter (fun x => g x∈T),v x:=by
 let U:= univ.filter fun x => g x∈T
 rw [← sum_fiberwise_of_maps_to (s:= U) (t:= T) (g:= g)
   (fun _ h => (mem_filter.mp h).2) v]
 apply sum_congr rfl
 intro b hb
 have e:U.filter (fun x => g x=b) = cell g b:=by
   ext x
   simp only [U,mem_filter,belongs]
   exact ⟨fun a => a.2,fun a => ⟨⟨mem_univ _,a.symm ▸ hb⟩,a⟩⟩
 rw [e,mass]
lemma skipped (g:G → B) (v:G → ℕ) {a t:ℕ}
   (many:a+1≤(palette g).card)
   (pay:∑ x,v x ≤ t) (pos:∀ x,1≤v x) (T:Finset B) :
   ∑ b∈T,mass g v b ≤ t-(a+1-T.card):=by
 classical
 rw [grouped]
 let U:= univ.filter fun x => g x∈T
 have m:palette g ⊆ T ∪ (univ \ U).image g:=by
   intro b hb
   obtain ⟨x,hx,rfl⟩:= mem_image.mp hb
   by_cases e:g x∈T
   · exact mem_union_left _ e
   exact mem_union_right _ (mem_image_of_mem _ (mem_sdiff.mpr
     ⟨hx,fun h => e (mem_filter.mp h).2⟩))
 have l:= many.trans ((card_le_card m).trans ((card_union_le _ _).trans
   (Nat.add_le_add_left card_image_le _)))
 have u:a+1-T.card ≤ (univ \ U).card:=by omega
 have o:(univ \ U).card ≤ ∑ x∈univ \ U,v x:=by
   simpa using (sum_le_sum (s:=univ \ U) (fun x _ => pos x))
 apply Nat.le_sub_of_add_le
 rw [add_comm]
 exact (Nat.add_le_add_right (u.trans o) _).trans
   ((sum_sdiff (subset_univ U)).le.trans pay)
lemma one (f:G → B) (v:G → ℕ) {S:ℕ → ℕ}
   (m:∀ T:Finset B,∑ b∈T,mass f v b ≤ S T.card) (b:B) :
   mass f v b ≤ S 1:=by simpa using m {b}
end Gaps.Dual.Sweep.Profile
open Finset LeapsInBounds.Folding
namespace Gaps.Dual.Sweep.Profile
open Returns
variable {m n:ℕ}
lemma global_repeats {R:Type} [Fintype R] {L:ℕ} (s:Layout R n L)
   (p:0<L) (k:ℕ):Repeats (colour s k) (colour s (k+1)) (Fintype.card R-1):=by
 classical
 intro S
 let U:= S.filter (late s k)
 let V:= S.filter fun g => ¬ late s k g
 have count:U.card + V.card = S.card:= card_filter_add_card_filter_not _
 let first:= (s.symm ⟨0,p⟩).1
 have few:U.card ≤ (univ.erase first).card:=by
   apply card_le_card_of_injOn (fun g => (s.symm g).1)
   · intro h a
     apply mem_erase.mpr
     exact ⟨fun e => (Nat.lt_irrefl 0) (at_end (mem_filter.mp a).2 ⟨0,p⟩ e.symm).1,mem_univ _⟩
   · intro h a j c e
     exact le_antisymm (at_end (mem_filter.mp c).2 _ e).2
       (at_end (mem_filter.mp a).2 _ e.symm).2
 let j:= fun g => (colour s k g,colour s (k+1) g)
 have distinct {g h:Fin L} (a:h∈V) (e:j g=j h) (lt:g<h):False:=
   (mem_filter.mp a).2 ⟨g,lt,congrArg Prod.fst e,congrArg Prod.snd e⟩
 have many:V.card ≤ (S.image j).card:=by
   apply card_le_card_of_injOn j
   · exact fun _ h => mem_image_of_mem _ (mem_filter.mp h).1
   · intro i a b c e
     exact le_antisymm (le_of_not_gt (distinct a e.symm)) (le_of_not_gt (distinct c e))
 rw [card_erase_of_mem (mem_univ _),card_univ] at few
 change S.card - (S.image j).card ≤ _
 omega
end Gaps.Dual.Sweep.Profile
namespace Gaps.Dual.Sweep.Missing
open Finset Profile
variable {G B:Type} [Fintype G] [DecidableEq B]
omit [Fintype G] in
lemma single_peak (s:Finset G) (f:G → B) (v:G → ℕ) (w:B → ℕ) (q:ℕ)
   (each:∀ x,v x ≤ w (f x))
   (tie:∀ x∈s,∀ y∈s,x≠y → f x=f y → v x≤q ∨ v y≤q) :
   ∑ x∈s,v x ≤ ∑ b∈s.image f,w b + (s.card - (s.image f).card)*q:=by
 classical
 induction s using Finset.strongInductionOn with
 | _ s ih =>
   by_cases d:Set.InjOn f ↑s
   · rw [sum_image d,card_image_of_injOn d,Nat.sub_self,zero_mul,add_zero]
     exact sum_le_sum fun x _ => each x
   have low:∃ x∈s,∃ y∈s,x≠y ∧ f x=f y ∧ v x≤q:=by
     by_contra h
     apply d
     intro x hx y hy a
     by_contra ne
     rcases tie _ hx _ hy ne a with k|k
     · exact h ⟨x,hx,y,hy,ne,a,k⟩
     exact h ⟨y,hy,x,hx,Ne.symm ne,a.symm,k⟩
   obtain ⟨x,hx,y,hy,ne,e,k⟩:= low
   let t:= s.erase x
   have sub:t⊆s:= erase_subset _ _
   have p:= ih t (erase_ssubset hx) (fun u hu z hz => tie u (sub hu) z (sub hz))
   have l:s=insert x t:= (insert_erase hx).symm
   have mem:f x∈t.image f:= mem_image.mpr ⟨y,mem_erase.mpr ⟨ne.symm,hy⟩,e.symm⟩
   have sz:(t.image f).card ≤ t.card:= card_image_le
   have lt:x∉t:= notMem_erase _ _
   rw [l,sum_insert lt,image_insert,insert_eq_of_mem mem,card_insert_of_notMem lt,
     show t.card+1-(t.image f).card=t.card-(t.image f).card+1 by omega,Nat.succ_mul]
   omega
def Reduced (f g:G → B) (v:G → ℕ) (q:ℕ):=
 ∀ (A:Finset G) b,A⊆cell f b → ∀ x∈A,∀ y,y∉A → f y=f x → g y=g x →
   ∑ z∈A,v z ≤ q
lemma cheap {f g:G → B} {v:G → ℕ} {q:ℕ}
   (h:Reduced f g v q) (r:G → ℕ) {x y:G}
   (ne:x≠y) (a:f x=f y) (b:g x=g y) (ord:r x≤r y) :
   advance f r v x ≤ q:=by
 classical
 have l:x∉earlier univ f r x:=by simp [earlier]
 rw [advance,← sum_insert l]
 apply h _ (f x) _ x (mem_insert_self _ _) y _ a.symm b.symm
 · exact insert_subset (belongs.mpr rfl) (fun _ hz => belongs.mpr (mem_filter.mp hz).2.1)
 simp only [mem_insert,earlier,mem_filter,ne.symm,not_lt_of_ge ord,and_false,or_self,not_false_eq_true]
lemma discounted {f g:G → B} {v:G → ℕ} {q:ℕ}
   (h:Reduced f g v q) (r:G → ℕ) {x y:G}
   (ne:x≠y) (a:f x=f y) (b:g x=g y) :
   advance f r v x ≤ q ∨ advance f r v y ≤ q:=by
 rcases le_total (r x) (r y) with u|u
 · exact .inl (cheap h r ne a b u)
 exact .inr (cheap h r ne.symm a.symm b.symm u)
lemma pay_face (f g:G → B) (r v:G → ℕ) {q:ℕ}
   (h:Reduced f g v q) (A:Finset G) (b:B) (sub:A⊆cell g b) :
   ∑ x∈A,advance f r v x ≤
     ∑ b∈ A.image f,mass f v b + (A.card - (A.image f).card)*q:=
 single_peak _ f _ (mass f v) q (next_cap f r v)
   fun _ hx _ hy ne a => discounted h r ne a
     ((belongs.mp (sub hx)).trans (belongs.mp (sub hy)).symm)
lemma limit_repeats (f g:G → B) {c:ℕ} (h:Repeats f g c)
   (A:Finset G) (b:B) (sub:A⊆cell g b) :
   A.card - (A.image f).card ≤ c:=by
 have e:A.image (fun x => (f x,g x)) ⊆ (A.image f).image (fun a => (a,b)):=by
   intro y hy
   obtain ⟨x,hx,rfl⟩:= mem_image.mp hy
   simp only [belongs.mp (sub hx)]
   exact mem_image_of_mem _ (mem_image_of_mem f hx)
 have l:= (card_le_card e).trans card_image_le
 have u:= h A
 omega
lemma group (f g:G → B) (r v:G → ℕ) {q c t:ℕ}
   (h:Repeats f g c) (red:Reduced f g v q)
   (pay:∑ x,v x ≤ t) (T:Finset B) :
   ∑ b∈T,mass g (advance f r v) b ≤ T.card*t+c*q:=by
 rw [grouped]
 let U:= univ.filter (fun x => g x∈T)
 let j:= fun x => (f x,g x)
 let w:= fun b:B × B => mass f v b.1
 have sub:U.image j ⊆ palette f ×ˢ T:=by
   intro y hy
   obtain ⟨x,hx,rfl⟩:= mem_image.mp hy
   exact mem_product.mpr ⟨mem_image_of_mem _ (mem_univ x),(mem_filter.mp hx).2⟩
 refine (single_peak U j _ w q (next_cap f r v)
   (fun _ _ _ _ ne e => discounted red r ne (congrArg Prod.fst e) (congrArg Prod.snd e))).trans ?_
 refine Nat.add_le_add ?_ (Nat.mul_le_mul_right _ (h U))
 refine (sum_le_sum_of_subset sub).trans ?_
 rw [sum_product]
 simp only [w,sum_const,smul_eq_mul,← mul_sum,mass_sum]
 exact Nat.mul_le_mul_left _ pay
lemma reduced_start (f g:G → B) {a:ℕ}
   (h:a+1 ≤ (palette f).card) :
   Reduced f g (fun _ => 1) (max 1 (Fintype.card G-a-1)):=by
 classical
 intro A b sub x hx y hy e _
 have m:insert y A ⊆ cell f b:=
   insert_subset (belongs.mpr (e.trans (belongs.mp (sub hx)))) sub
 have p:= (card_le_card m).trans (largest f b h)
 rw [card_insert_of_notMem hy] at p
 rw [sum_const,smul_eq_mul,mul_one]
 omega
