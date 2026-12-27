module
public import LeapsInBounds.Proofs.Staircase.Subsets
set_option maxHeartbeats 2200000
@[expose] public section
noncomputable section
namespace Gaps.Dual.Sweep.Signal
open Finset Returns
variable {G B:Type} [DecidableEq B] {L n:ℕ}
abbrev Bit:= Fin 2
def buckets (A:Finset G) (f:G → B) (w:G → Bit) (b:B):=
 ∑ x ∈ A with f x=b,w x
lemma bucket_sum (A:Finset G) (f:G → B) (w:G → Bit) :
   ∑ b ∈ A.image f,buckets A f w b = ∑ x ∈ A,w x:=
 sum_fiberwise_of_maps_to (fun _ h => mem_image_of_mem _ h) w
lemma recover_bucket (A:Finset G) (f:G → B) (b:B) (u v:G → Bit)
   (hb:b ∈ A.image f)
   (h:∀ a ∈ (A.image f).erase b,buckets A f u a = buckets A f v a)
   (total:∑ x∈A,u x = ∑ x∈A,v x) :
   ∀ a∈A.image f,buckets A f u a = buckets A f v a:=by
 intro a ha
 by_cases e:a=b
 · subst a
   rw [← bucket_sum A f,← bucket_sum A f v,← add_sum_erase _ _ hb,
     ← add_sum_erase _ (buckets A f v) hb,sum_congr rfl h] at total
   exact add_right_cancel total
 exact h _ (mem_erase.mpr ⟨e,ha⟩)
lemma counted (A:Finset G) (f:G → B) (p:B → Prop) [DecidablePred p]
   (u v:G → Bit)
   (h:∀ a∈A.image f,buckets A f u a = buckets A f v a) :
   ∑ x∈A with p (f x),u x = ∑ x∈A with p (f x),v x:=by
 have rule (w:G → Bit) :
     ∑ b ∈ A.image f,(if p b then buckets A f w b else 0) =
       ∑ x∈A with p (f x),w x:=by
   rw [sum_filter,← sum_fiberwise_of_maps_to (s:=A) (g:=f)
     (t:=A.image f) (fun _ ha => mem_image_of_mem _ ha) (fun x => if p (f x) then w x else 0)]
   refine sum_congr rfl fun b _ => ?_
   rw [buckets]
   by_cases z:p b
   · rw [ite_eq_left z]
     exact sum_congr rfl fun _ hx => by rw [(mem_filter.mp hx).2,ite_eq_left z]
   rw [ite_eq_right z]
   exact (sum_eq_zero fun _ hx => by rw [(mem_filter.mp hx).2,ite_eq_right z]).symm
 rw [← rule,← rule]
 exact sum_congr rfl fun _ hb => by rw [h _ hb]
def headBit (A:Finset (Fin L)) (w:Fin L → Bit) (k:ℕ):=
 ∑ g∈A with g.val<k,w g
lemma interval_sum (A:Finset (Fin L)) (w:Fin L → Bit) (p q:Fin L) (h:p≤q) :
   headBit A w p.val + (∑ g∈A with shade p q g=1,w g) = headBit A w q.val:=by
 let X:= A.filter fun g => g.val<p.val
 let Y:= A.filter fun g => shade p q g=1
 have mid (g:Fin L):shade p q g=1 ↔ p.val≤g.val ∧ g.val<q.val:=by
   simp only [shade,side,test]
   split_ifs <;> norm_num <;> omega
 have dis:Disjoint X Y:=by
   refine disjoint_left.mpr fun g hx hy => ?_
   exact (not_le_of_gt (mem_filter.mp hx).2) ((mid _).mp (mem_filter.mp hy).2).1
 have all:X∪Y = A.filter (fun g => g.val<q.val):=by
   ext g
   simp only [X,Y,mem_union,mem_filter,mid]
   by_cases a:g∈A <;> simp [a]
   omega
 exact (sum_union dis).symm.trans (congrArg (fun t => ∑ g∈t,w g) all)
lemma pass (A:Finset (Fin L)) (u v:Fin L → Bit) (p q:Fin L)
   (eq:∑ g∈A with shade p q g=1,u g = ∑ g∈A with shade p q g=1,v g) :
   headBit A u p.val = headBit A v p.val ↔ headBit A u q.val = headBit A v q.val:=by
 rcases le_total p q with h|h
 · rw [← interval_sum _ u p q h,← interval_sum _ v p q h,eq]
   exact (add_left_inj _).symm
 have flip:shade p q = shade q p:=by
   ext x
   simp only [shade,side,add_comm]
 rw [flip] at eq
 rw [← interval_sum _ u q p h,← interval_sum _ v q p h,eq]
 exact add_left_inj _
lemma signal_le (A:Finset (Fin L)) (w:Fin L → Bit) {g:Fin L} (hg:g ∈ A) :
   w g + headBit A w g.val = headBit A w (g.val+1):=by
 have fresh:g∉A.filter (fun i => i.val<g.val):=by simp
 have eq:insert g (A.filter fun i => i.val<g.val) =
     A.filter (fun i => i.val<g.val+1):=by
   ext i
   simp only [mem_insert,mem_filter]
   by_cases i0:i=g
   · simp [i0,hg]
   simp only [i0,false_or]
   have a:i.val≠g.val:= fun h => i0 (Fin.ext h)
   by_cases b:i∈A <;> simp [b]
   omega
 rw [headBit,headBit,← sum_insert fresh,eq]
end Gaps.Dual.Sweep.Signal
namespace Gaps.Dual.Sweep.Signal
open Finset
variable {G B Y:Type} [Fintype G] [DecidableEq B] [DecidableEq Y]
def absent (A:Finset G) (p:G → Y):= palette p \ A.image p
lemma sum_away (A:Finset G) (p:G → Y) (π:Y → B) (b:B) (ne:b ∉ A.image (π ∘ p))
   (u v:G → Bit)
   (h:∀ y∈absent A p,buckets univ p u y = buckets univ p v y) :
   buckets univ (π ∘ p) u b = buckets univ (π ∘ p) v b:=by
 let V:= (absent A p).filter fun y => π y=b
 have rule (w:G → Bit) :
     ∑ y∈V,buckets univ p w y = buckets univ (π ∘ p) w b:=by
   let U:= univ.filter fun x => π (p x)=b
   have sub:∀ x∈U,p x∈V:=by
     intro x hx
     have eq:= (mem_filter.mp hx).2
     refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_univ x),?_⟩,eq⟩
     intro e
     obtain ⟨z,hz,r⟩:= mem_image.mp e
     exact ne (mem_image.mpr ⟨z,hz,(congrArg π r).trans eq⟩)
   refine Eq.trans ?_ (sum_fiberwise_of_maps_to sub w)
   exact sum_congr rfl fun y hy => by
       have a:U.filter (fun x => p x=y) = univ.filter (fun x => p x=y):=by
         ext x
         simp only [U,mem_filter]
         exact ⟨fun i => ⟨i.1.1,i.2⟩,fun i => ⟨⟨i.1,by rw [i.2];exact (mem_filter.mp hy).2⟩,i.2⟩⟩
       rw [a,buckets]
 rw [← rule,← rule]
 exact sum_congr rfl fun y hy => h y (mem_filter.mp hy).1
abbrev pair (f g:G → B) (x:G):= (f x,g x)
lemma unpack (A:Finset G) (f g:G → B) (b:B) (hb:b∈A.image g)
   (u v:G → Bit)
   (m:∀ y∈absent A (pair f g),buckets univ (pair f g) u y = buckets univ (pair f g) v y)
   (l:∀ y∈A.image f,buckets univ f u y = buckets univ f v y)
   (r:∀ y∈(A.image g).erase b,buckets univ g u y = buckets univ g v y) :
   (∀ y∈palette f,buckets univ f u y = buckets univ f v y) ∧
   (∀ y∈palette g,buckets univ g u y = buckets univ g v y) ∧
   ∑ x,u x=∑ x,v x:=by
 have a:∀ y∈palette f,buckets univ f u y = buckets univ f v y:=by
   intro y _
   by_cases t:y∈A.image f
   · exact l _ t
   exact sum_away A (pair f g) Prod.fst y t u v m
 have z:∑ x,u x=∑ x,v x:=by
   rw [← bucket_sum univ f,← bucket_sum univ f v]
   exact sum_congr rfl a
 refine ⟨a,recover_bucket univ g b u v (image_subset_image (subset_univ _) hb) ?_ z,z⟩
 intro y hy
 by_cases t:y∈A.image g
 · exact r _ (mem_erase.mpr ⟨(mem_erase.mp hy).1,t⟩)
 exact sum_away A (pair f g) Prod.snd y t u v m
end Gaps.Dual.Sweep.Signal
namespace Gaps.Dual.Sweep.Signal
open Finset Returns
variable {R:Type} [Fintype R] {L n:ℕ}
lemma transmit (s:Layout R n L) (k:ℕ) (u v:Fin L → Bit)
   (h:∀ y∈palette (colour s k),buckets univ (colour s k) u y =
     buckets univ (colour s k) v y)
   (a:R) (i:Fin n) (eq:i.val%2=k%2) :
   headBit univ u (s (a,i.castSucc)).val = headBit univ v (s (a,i.castSucc)).val ↔
   headBit univ u (s (a,i.succ)).val = headBit univ v (s (a,i.succ)).val:=by
 classical
 apply pass
 have t:= counted univ (colour s k) (fun y => y (a,i)=1) u v h
 simpa only [colour,ite_eq_left eq] using t
lemma point_recover (s:Layout R n L) (k:ℕ) (u v:Fin L → Bit)
   (h:∀ y∈palette (colour s k),buckets univ (colour s k) u y =
     buckets univ (colour s k) v y)
   (j:∀ y∈palette (colour s (k+1)),buckets univ (colour s (k+1)) u y =
     buckets univ (colour s (k+1)) v y)
   (a:R) (z i:Fin (n+1)) :
   headBit univ u (s (a,z)).val = headBit univ v (s (a,z)).val ↔
   headBit univ u (s (a,i)).val = headBit univ v (s (a,i)).val:=by
 have t (x:Fin (n+1)) :
     headBit univ u (s (a,0)).val = headBit univ v (s (a,0)).val ↔
     headBit univ u (s (a,x)).val = headBit univ v (s (a,x)).val:=by
   induction x using Fin.induction with
   | zero => rfl
   | succ x ih =>
     refine ih.trans ?_
     by_cases p:x.val%2=k%2
     · exact transmit s k u v h a x p
     exact transmit s (k+1) u v j a x (by omega)
 exact (t z).symm.trans (t i)
lemma readings [DecidableEq R] (s:Layout R n L) (k:ℕ) (p:0<L)
   (u v:Fin L → Bit)
   (h:∀ y∈palette (colour s k),buckets univ (colour s k) u y =
     buckets univ (colour s k) v y)
   (j:∀ y∈palette (colour s (k+1)),buckets univ (colour s (k+1)) u y =
     buckets univ (colour s (k+1)) v y)
   (z:∀ a∈univ.erase (s.symm ⟨0,p⟩).1,
     headBit univ u (s (a,0)).val = headBit univ v (s (a,0)).val)
   (all:∑ g,u g=∑ g,v g):u=v:=by
 have passAt (x:Fin L):headBit univ u x.val=headBit univ v x.val:=by
   let a:= (s.symm x).1
   let b:= s.symm ⟨0,p⟩
   have q:s (a,(s.symm x).2)=x:= s.apply_symm_apply x
   have r (i:Fin (n+1)):= point_recover s k u v h j a i (s.symm x).2
   by_cases eq:a=b.1
   · have e:= r b.2
     rw [q,eq,Prod.mk.eta] at e
     apply e.mp
     simp [b,headBit]
   have e:= r 0
   rw [q] at e
   exact e.mp (z a (mem_erase.mpr ⟨eq,mem_univ _⟩))
 have finish (w:Fin L → Bit):headBit univ w L=∑ g,w g:=by
   rw [headBit,filter_true_of_mem (fun g _ => g.isLt)]
 funext g
 apply (add_left_inj (headBit univ u g.val)).mp
 rw [signal_le univ u (mem_univ _),passAt,signal_le univ v (mem_univ _)]
 by_cases small:g.val+1<L
 · exact passAt ⟨_,small⟩
 rw [show g.val+1=L by omega,finish,finish]
 exact all
end Gaps.Dual.Sweep.Signal
namespace Gaps.Dual.Sweep.Signal
open Finset Profile
variable {R G B:Type} [Fintype R] [Fintype G] [DecidableEq B] {L n:ℕ}
def repeats (f g:G → B):= Fintype.card G - (palette (pair f g)).card
def Sparse (f g:G → B) (c q:ℕ):=
 ∀ A:Finset G,A.Nonempty →
   (A.image (pair f g)).card + q + 1 ≤ (A.image f).card + (A.image g).card + c
lemma bound_repeats (f g:G → B):Repeats f g (repeats f g):=by
 classical
 intro A
 have h:palette (pair f g) ⊆ A.image (pair f g) ∪ (univ \ A).image (pair f g):=by
   intro y hy
   obtain ⟨x,hx,rfl⟩:= mem_image.mp hy
   by_cases u:x∈A
   · exact mem_union_left _ (mem_image_of_mem _ u)
   exact mem_union_right _ (mem_image_of_mem _ (mem_sdiff.mpr ⟨hx,u⟩))
 have z:= (card_le_card h).trans ((card_union_le _ _).trans
   (Nat.add_le_add_left card_image_le _))
 rw [card_sdiff_of_subset (subset_univ _),card_univ] at z
 have:= card_le_univ A
 change A.card-(A.image (pair f g)).card ≤ Fintype.card G - (palette (pair f g)).card
 omega
lemma reverse (f g:G → B):repeats g f = repeats f g:=by
 have e:palette (pair g f) = (palette (pair f g)).image Prod.swap:=by
   rw [palette,palette,image_image]
   rfl
 have inj:Function.Injective (@Prod.swap B B):=by
   rintro ⟨x,y⟩ ⟨z,t⟩ h
   exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
 rw [repeats,repeats,e,card_image_of_injective _ inj]
lemma sparse (s:Layout R n L) (k:ℕ) (p:0<L) :
   Sparse (colour s k) (colour s (k+1)) (Fintype.card R-1)
     (repeats (colour s k) (colour s (k+1))):=by
 classical
 intro A ha
 let f:= colour s k
 let g:= colour s (k+1)
 let Y:= absent A (pair f g)
 obtain ⟨a,ea⟩:= ha
 let first:= (s.symm ⟨0,p⟩).1
 let targets:= (A.image g).erase (g a)
 let other:= univ.erase first
 let enc:(Fin L → Bit) → (↥Y → Bit) × (↥(A.image f) → Bit) ×
       (↥targets → Bit) × (↥other → Bit):= fun w =>
   ⟨fun y => buckets univ (pair f g) w y.val,
    fun b => buckets univ f w b.val,
    fun b => buckets univ g w b.val,
    fun z => headBit univ w (s (z.val,0)).val⟩
 have inj:Function.Injective enc:=by
   intro u v h
   obtain ⟨l,r,c⟩:= unpack A f g (g a) (mem_image_of_mem g ea) u v
     (fun y hy => congrFun (congrArg Prod.fst h) ⟨y,hy⟩)
     (fun y hy => congrFun (congrArg Prod.fst (congrArg Prod.snd h)) ⟨y,hy⟩)
     (fun y hy => congrFun (congrArg Prod.fst (congrArg Prod.snd (congrArg Prod.snd h))) ⟨y,hy⟩)
   exact readings s k p u v l r
     (fun z hz => congrFun (congrArg Prod.snd (congrArg Prod.snd (congrArg Prod.snd h))) ⟨z,hz⟩) c
 have count:= Fintype.card_le_of_injective enc inj
 simp only [Bit,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,
   Fintype.card_coe,← pow_add] at count
 have w:= (Nat.pow_le_pow_iff_right (show 1<(2:ℕ) by decide)).mp count
 have i:A.image (pair f g) ⊆ palette (pair f g):=
   image_subset_image (subset_univ A)
 have ub:(palette (pair f g)).card ≤ L:=by
   unfold palette
   exact card_image_le.trans (by rw [card_univ,Fintype.card_fin])
 have pos:= card_pos.mpr (show (A.image g).Nonempty from ⟨_,mem_image_of_mem g ea⟩)
 simp only [Y,absent,targets,other,card_sdiff_of_subset i,
   card_erase_of_mem (mem_image_of_mem g ea),card_erase_of_mem (mem_univ _),card_univ] at w
 have:= card_le_card i
 change (A.image (pair f g)).card + repeats f g + 1 ≤
   (A.image f).card+(A.image g).card+(Fintype.card R-1)
 rw [repeats,Fintype.card_fin]
 omega
end Gaps.Dual.Sweep.Signal
namespace Gaps.Dual.Sweep.Signal
open Finset Profile
variable {G B:Type} [Fintype G] [DecidableEq B]
lemma incident (f g:G → B) (r v:G → ℕ) {t c q p u:ℕ}
   (sp:Sparse f g c q) (h:Repeats f g q) (red:Missing.Reduced f g v u)
   (pay:∑ x,v x ≤ t) (peak:∀ b,mass f v b ≤ p) (T:Finset B) :
   ∑ b∈T,mass g (advance f r v) b ≤
     t+q*u+(T.card+c-(q+1))*p:=by
 rw [grouped]
 let U:= univ.filter fun x => g x ∈ T
 let J:= U.image (pair f g)
 let w:= mass f v
 have short:= Missing.single_peak U (pair f g) _ (w ∘ Prod.fst) u (next_cap f r v)
   (fun _ _ _ _ ne e => Missing.discounted red r ne (congrArg Prod.fst e) (congrArg Prod.snd e))
 have more:= project_sum J Prod.fst w p (fun _ => peak _)
 have i:J.image Prod.fst = U.image f:=by rw [show J=U.image (pair f g) from rfl,image_image]; rfl
 have sub:J.image Prod.fst ⊆ palette f:=by
   rw [i]
   exact image_subset_image (subset_univ _)
 have v0:∑ b ∈ J.image Prod.fst,w b ≤ t:=
   (sum_le_sum_of_subset sub).trans ((mass_sum f v).le.trans pay)
 have limit:J.card-(J.image Prod.fst).card ≤ T.card+c-(q+1):=by
   rw [i]
   by_cases z:U.Nonempty
   · have n:U.image g ⊆ T:=by
       intro y hy
       obtain ⟨x,hx,rfl⟩:= mem_image.mp hy
       exact (mem_filter.mp hx).2
     have lim:J.card+q+1 ≤ (U.image f).card+(U.image g).card+c:= sp U z
     have:= card_le_card n
     omega
   change (U.image (pair f g)).card - _ ≤ _
   rw [not_nonempty_iff_eq_empty.mp z]
   simp
 refine short.trans ?_
 have e:∑ b∈J,w b.1 ≤ t+(T.card+c-(q+1))*p:=
   more.trans (Nat.add_le_add v0 (Nat.mul_le_mul_right _ limit))
 rw [add_right_comm]
 exact Nat.add_le_add e (Nat.mul_le_mul_right _ (h U))
end Gaps.Dual.Sweep.Signal
open Finset LeapsInBounds.Folding
namespace Gaps.Dual.Sweep.Signal
open Returns
variable {m n:ℕ}
open Profile
def peak (f:ℕ → ℕ):ℕ → ℕ
 | 0 => f 0
 | i+1 => max (peak f i) (f (i+1))
lemma price_le_peak (f:ℕ → ℕ) (i n:ℕ) (h:i≤n):f i ≤ peak f n:=by
 induction n with
 | zero => rw [show i=0 by omega,peak]
 | succ n ih =>
   rw [peak]
   rcases Nat.eq_or_lt_of_le h with e|e
   · rw [e];exact le_max_right _ _
   exact (ih (by omega)).trans (le_max_left _ _)
def excess (q:Pointed (corner m n)):=
 repeats (colour (marks q.val) 0) (colour (marks q.val) 1)
end Gaps.Dual.Sweep.Signal
open Finset LeapsInBounds.Folding
namespace Gaps.Dual.Separation
open Returns
variable {m d n:ℕ}
lemma ordered {s t:Grid m d} (e:∀ i j,s.val i < s.val j ↔ t.val i < t.val j):s=t:=by
 have rank (u:Grid m d) (j):(univ.filter fun i => u.val i < u.val j).card=(u.val j).val:=by
   rw [← card_image_of_injective _ u.val.injective,← Fin.card_Iio]
   congr 1
   ext x
   obtain ⟨k,rfl⟩:= u.val.surjective x
   simp
 apply Subtype.ext
 apply Equiv.ext
 intro j
 apply Fin.ext
 rw [← rank,← rank t]
 simp only [e]
def split (s:Grid 2 d):= ∀ i j,old s (0,i)<top s j
lemma opposite {s:Grid 2 d} (a:split s) (i j) :
   top s i < top s j ↔ old s (0,j) < old s (0,i):=by
 have no:¬Cross (old s (0,i)) (top s i) (old s (0,j)) (top s j):=
   s.property.1 (0,i) (1,i) (0,j) (1,j) rfl rfl rfl rfl rfl
 by_cases e:i=j
 · simp [e]
 have lo:old s (0,i) ≠ old s (0,j):= fun h => e (congrArg Prod.snd (old_inj s h))
 have hi:= (top_inj s).ne e
 have u:= a i i
 have v:= a i j
 have w:= a j i
 have x:= a j j
 unfold Cross at no
 omega
lemma unique {s t:Grid 2 d} (a:split s) (b:split t) (h:base s=base t):s=t:=by
 have u:baseEq s=baseEq t:= congrArg Subtype.val h
 have r (i j):old s (0,i)<old s (0,j) ↔ old t (0,i)<old t (0,j):=by
   rw [← read_base,← read_base s,← read_base t,← read_base t,u]
   exact (read _).strictMono.lt_iff_lt.trans (read _).strictMono.lt_iff_lt.symm
 apply ordered
 rintro ⟨k,i⟩ ⟨l,j⟩
 fin_cases k <;> fin_cases l
 · exact r i j
 · exact iff_of_true (a i j) (b i j)
 · exact iff_of_false (not_lt_of_ge (a j i).le) (not_lt_of_ge (b j i).le)
 · exact (opposite a i j).trans ((r j i).trans (opposite b i j).symm)
lemma recover (q:Pointed (corner m n)) (i) :
   orient ((orient i q.val).val (corner m n)) (orient i q.val)=q.val:=by
 apply Subtype.ext
 apply Equiv.ext
 intro x
 change turn (turn i (q.val.val _)) (turn i (q.val.val _))=_
 rw [turn_comp,Equiv.symm_apply_apply]
 apply Fin.ext
 simp [turn_val,Fin.le_def,q.property]
def separate (q:Pointed (corner 1 n)):= ∃ i,split (orient i q.val)
theorem rare (n:ℕ) :
   Nat.card {q:Pointed (corner 1 n) // separate q} ≤ count 1 (n+1):=by
 let u:= fun q:{q:Pointed (corner 1 n) // separate q} =>
   orient q.property.choose q.val.val
 refine Nat.card_le_card_of_injective (fun q => base (u q)) ?_
 intro q r e
 have a:u q=u r:= unique q.property.choose_spec r.property.choose_spec e
 apply Subtype.ext
 apply Subtype.ext
 exact (recover q.val q.property.choose).symm.trans
   ((congrArg (fun x:Grid 2 (n+1) => orient (x.val (corner 1 n)) x) a).trans
   (recover r.val r.property.choose))
end Gaps.Dual.Separation
open Finset LeapsInBounds.Folding
namespace Gaps.Dual.Separation
open Returns Sweep.Signal
variable {n:ℕ}
lemma distinct (q:Pointed (corner 1 n)) (no:¬ separate q) :
   excess q=0:=by
 classical
 let s:= q.val
 let e:= marks s
 let k:= Sweep.Signal.pair (colour e 0) (colour e 1)
 let y:↥(anchors 1):= ⟨Fin.last 1,last_mem _⟩
 let z:↥(anchors 1):= ⟨0,by simp⟩
 have uniq (g h) (lt:g<h) (p:k g=k h):False:=by
   let A:= narrow s g
   let B:= narrow s h
   have less:A<B:= (narrow s).strictMono lt
   have cl (r:↥(anchors 1)) (i j) :
       (A<s.val (r.val,i) ∧ s.val (r.val,i)≤B) ↔
       (A<s.val (r.val,j) ∧ s.val (r.val,j)≤B):=by
     have a:= interval (s:=e) (k:=0) lt (congrArg Prod.fst p) (congrArg Prod.snd p) r i j
     dsimp only [A,B]
     rw [← narrow_marks s r i,← narrow_marks s r j]
     simpa using a
   have outside (j):¬(A<top s j ∧ top s j≤B):=by
     intro u
     have a:= (cl y j 0).mp u
     have b:(s.val (y.val,0)).val=0:= q.property
     omega
   have inside (j):A<old s (0,j) ∧ old s (0,j)≤B:=by
     obtain ⟨⟨r,i⟩,hi⟩:= s.val.surjective B
     fin_cases r
     · exact (cl z i j).mp ⟨lt_of_lt_of_eq less hi.symm,hi.le⟩
     · exact False.elim (outside i ⟨lt_of_lt_of_eq less hi.symm,hi.le⟩)
   let a:Fin (2*(n+1)):= ⟨A.val+1,by omega⟩
   apply no
   refine ⟨a,fun i j => ?_⟩
   change turn a (old s (0,i)) < turn a (top s j)
   have x:= inside i
   have v:= outside j
   simp only [Fin.lt_def,turn_val,Fin.le_def,a]
   split_ifs <;> omega
 have inj:Function.Injective k:=by
   intro g h u
   exact le_antisymm (le_of_not_gt fun lt => uniq _ _ lt u.symm)
     (le_of_not_gt fun lt => uniq _ _ lt u)
 change Fintype.card (Fin (reps 1*(n+1))) - (univ.image k).card=0
 rw [card_image_of_injective _ inj,card_univ,Nat.sub_self]
end Gaps.Dual.Separation
open Finset LeapsInBounds.Folding
namespace Gaps.Dual.Separation
open Returns Sweep.Signal
variable {n:ℕ}
theorem weighted {α β:Type} [Finite α] [Finite β] (f:α → β)
   (p:β → Prop) (a b:ℕ)
   (normal:∀ y,¬ p y → Nat.card {x // f x=y} ≤ a)
   (all:∀ y,Nat.card {x // f x=y} ≤ b) :
   Nat.card α ≤ Nat.card β * a + Nat.card {y // p y} * (b-a):=by
 classical
 let:= Fintype.ofFinite β
 rw [count_fibers f]
 calc
   _ ≤ ∑ y,(a + if p y then b-a else 0):=by
     apply sum_le_sum
     intro y _
     split
     · have:= all y
       omega
     rename_i h
     simpa using normal y h
   _ = _:=by
     rw [sum_add_distrib,← sum_filter]
     simp [Nat.card_eq_fintype_card,Fintype.card_subtype]
end Gaps.Dual.Separation
open Finset LeapsInBounds.Folding
namespace Gaps.Dual.Separation
open Returns Sweep.Signal
variable {n L m:ℕ} {R:Type} [Fintype R]
lemma paid (s:Layout R n L) {y:R} (root:(s (y,0)).val=0)
   (eq:repeats (colour s 0) (colour s 1) = Fintype.card R - 1)
   (i:R) (ne:i≠y) :
   ∃ h,late s 0 h ∧ (s.symm h).1=i:=by
 classical
 let U:= univ.filter (late s 0)
 let V:= univ.filter fun h => ¬ late s 0 h
 have count:U.card + V.card = Fintype.card (Fin L):=by
   rw [← card_univ]
   exact card_filter_add_card_filter_not _
 let j:= Sweep.Signal.pair (colour s 0) (colour s 1)
 have distinct {g h:Fin L} (a:h∈V) (e:j g=j h) (lt:g<h):False:=
   (mem_filter.mp a).2 ⟨g,lt,congrArg Prod.fst e,congrArg Prod.snd e⟩
 have many:V.card ≤ (palette j).card:=by
   apply card_le_card_of_injOn j
   · exact fun _ h => mem_image_of_mem _ (mem_filter.mp h).1
   · intro a b c d e
     exact le_antisymm (le_of_not_gt (distinct b e.symm)) (le_of_not_gt (distinct d e))
 by_contra bad
 have few:U.card ≤ ((univ.erase y).erase i).card:=by
   apply card_le_card_of_injOn (fun g => (s.symm g).1)
   · intro h a
     have v:= (mem_filter.mp a).2
     refine mem_erase.mpr ⟨fun e => bad ⟨h,v,e⟩,mem_erase.mpr ⟨?_,mem_univ _⟩⟩
     intro e
     have u:= (at_end v (s (y,0)) (by rw [s.symm_apply_apply]; exact e.symm)).1
     omega
   · intro h a z b e
     exact le_antisymm (at_end (mem_filter.mp b).2 _ e).2
       (at_end (mem_filter.mp a).2 _ e.symm).2
 have hi:i ∈ univ.erase y:= mem_erase.mpr ⟨ne,mem_univ _⟩
 have pos:= card_pos.mpr (show (univ.erase y).Nonempty from ⟨i,hi⟩)
 rw [card_erase_of_mem hi,card_erase_of_mem (mem_univ _),card_univ] at few
 rw [card_erase_of_mem (mem_univ _),card_univ] at pos
 change Fintype.card (Fin L) - (palette j).card= _ at eq
 omega
lemma confined (s:Layout R n L) {y:R} (root:(s (y,0)).val=0)
   (eq:repeats (colour s 0) (colour s 1) = Fintype.card R - 1)
   (i:R) (ne:i≠y) (j k:Fin (n+1)) :
   s (i,j) < s (y,k) ↔ s (i,0) < s (y,k):=by
 obtain ⟨h,⟨g,lt,a,b⟩,r⟩:= paid s root eq i ne
 have w (l):g<s (i,l) ∧ s (i,l)≤h:=by
   have z:= interval lt a b (s.symm h).1 (s.symm h).2 l
   rw [Prod.mk.eta,s.apply_symm_apply,r] at z
   exact z.mp ⟨lt,le_rfl⟩
 have no:¬(g<s (y,k) ∧ s (y,k)≤h):=by
   intro u
   have t:= ((interval lt a b y k 0).mp u).1
   omega
 have:= w j
 have:= w 0
 omega
def packed (s:Grid (m+2) (n+1)):= ∀ i∈anchors m,∀ j k,
   old s (i,j)<top s k ↔ old s (i,0)<top s k
theorem packed_of_full (q:Pointed (corner (m+1) n)) (ev:m%2=0)
   (eq:excess q = reps (m+1)-1):packed q.val:=by
 intro i hi j k
 let y:↥(anchors (m+1)):= ⟨Fin.last (m+1),last_mem _⟩
 let z:↥(anchors (m+1)):= ⟨i.castSucc,(anchor_iff _).mpr (by
   rw [anchor_iff] at hi
   simp only [Fin.val_castSucc]
   omega)⟩
 have ne:z≠y:= fun e => Fin.castSucc_ne_last i (congrArg Subtype.val e)
 have root:(marks q.val (y,0)).val=0:=by
   have v:= narrow_marks q.val y 0
   have u:(q.val.val (y.val,0)).val=0:= q.property
   let a:Fin (reps (m+1)*(n+1)):=
     ⟨0,Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)⟩
   have lt:marks q.val (y,0) ≤ a:=by
     rw [← (narrow q.val).strictMono.le_iff_le,v]
     omega
   exact Nat.eq_zero_of_le_zero lt
 have size:Fintype.card ↥(anchors (m+1))=reps (m+1):=by
   rw [← Nat.card_eq_fintype_card,Nat.card_eq_finsetCard,anchors_card]
 have w:= confined (marks q.val) root (by rw [size]; exact eq) z ne j k
 have c (l):old q.val (i,l)<top q.val k ↔
     marks q.val (z,l)<marks q.val (y,k):=by
   rw [← (narrow q.val).strictMono.lt_iff_lt,narrow_marks,narrow_marks]
 exact (c j).trans (w.trans (c 0).symm)
end Gaps.Dual.Separation
open Finset LeapsInBounds.Folding
namespace Gaps.Dual.Separation
open Returns
variable {m n:ℕ}
def heads (s:Grid (m+1) (n+1)):=
 (anchors m).image fun i => s.val (i,0)
lemma head_size (s:Grid (m+1) (n+1)):(heads s).card = reps m:=by
 rw [heads,card_image_of_injective _ (show Function.Injective
   (fun i => s.val (i,0)) from fun _ _ h => congrArg Prod.fst (s.val.injective h)),anchors_card]
def landmarks (s:Grid (m+1) (n+1)):= (heads s).orderEmbOfFin (head_size s)
lemma head_at (s:Grid (m+2) (n+1)) (i) (hi:i∈anchors m) :
   ∃ j,landmarks (base s) j=baseEq s (i,0):=by
 have h:baseEq s (i,0)∈heads (base s):= mem_image_of_mem _ hi
 rw [← image_orderEmbOfFin_univ _ (head_size _),mem_image] at h
 exact ⟨h.choose,h.choose_spec.2⟩
abbrev Form (m n:ℕ):= Pointed (corner (m+1) n)
lemma above_bound (q:Form m n) (u):above q.val u ≤ n:=by
 obtain ⟨a,rfl⟩:= (baseEq q.val).surjective u
 let s:= q.val
 have t:(places s)ᶜ = univ.image (top s):=by
   ext z
   simp only [mem_compl,← top_iff,mem_image,mem_univ,true_and]
 have v:((places s)ᶜ.filter (old s a < ·)) ⊂ (places s)ᶜ:=by
   refine (ssubset_iff_of_subset (filter_subset _ _)).mpr ⟨top s 0,?_,?_⟩
   · exact mem_compl.mpr ((top_iff s _).mp ⟨_,rfl⟩)
   have u:(top s 0).val=0:= q.property
   exact fun h => (not_lt_of_ge (show top s 0 ≤ old s a by omega)) (mem_filter.mp h).2
 have g:= card_lt_card v
 rw [t,card_image_of_injective _ (top_inj s),card_univ,Fintype.card_fin] at g
 rw [above_old,high_sites]
 rw [t]
 exact Nat.le_of_lt_succ g
def points (q:Form m n) (j:Fin (reps m)):Fin (reps m+n):=
 ⟨j.val + (n-above q.val (landmarks (base q.val) j)),by omega⟩
lemma increasing (q:Form m n):StrictMono (points q):=by
 intro i j h
 have v:= above_antitone q.val ((landmarks (base q.val)).monotone h.le)
 simp only [points,Fin.lt_def]
 omega
abbrev Ticket (m n:ℕ):= Pick (univ:Levels (reps m+n)) (reps m)
def ticket (q:Form m n):Ticket m n:=
 ⟨univ.image (points q),mem_powersetCard.mpr ⟨subset_univ _,by
   rw [card_image_of_injective _ (increasing q).injective,card_univ,Fintype.card_fin]⟩⟩
lemma ticket_card (m n:ℕ):Nat.card (Ticket m n) = (reps m+n).choose (reps m):=by
 rw [pick_card,card_univ,Fintype.card_fin]
lemma ticket_eq {s t:Form m n} (e:ticket s=ticket t):points s=points t:=by
 apply List.ofFn_injective
 apply (List.pairwise_ofFn.mpr (increasing s)).eq_of_mem_iff
   (List.pairwise_ofFn.mpr (increasing t))
 intro x
 have m:univ.image (points s)=univ.image (points t):= congrArg Subtype.val e
 simpa only [List.mem_ofFn,mem_image,mem_univ,true_and] using
   (show x∈univ.image (points s) ↔ x∈univ.image (points t) by rw [m])
lemma at_head {s t:Form m n} (h:base s.val=base t.val)
   (e:ticket s=ticket t) (i) (hi:i∈anchors m) :
   above s.val (baseEq s.val (i,0))=above t.val (baseEq t.val (i,0)):=by
 obtain ⟨j,u⟩:= head_at s.val i hi
 have v:landmarks (base t.val) j=baseEq t.val (i,0):=by
   change landmarks (base t.val) j=(base t.val).val (i,0)
   rw [← h]
   exact u
 have z:= congrArg Fin.val (congrFun (ticket_eq e) j)
 simp only [points,u,v] at z
 have:= above_bound s (baseEq s.val (i,0))
 have:= above_bound t (baseEq t.val (i,0))
 omega
end Gaps.Dual.Separation
open Finset LeapsInBounds.Folding
namespace Gaps.Dual.Separation
open Returns
variable {m n r:ℕ}
lemma constant {s:Grid (m+2) (n+1)} (p:packed s) {i} (hi:i∈anchors m) (j) :
   above s (baseEq s (i,j)) = above s (baseEq s (i,0)):=by
 rw [above_old,above_old]
 apply high_agree (x:=Fin.val ∘ top s) (y:=Fin.val ∘ top s)
 intro k
 simp only [test,Function.comp_apply,← Fin.lt_def,p i hi j k]
lemma recover_old {s t:Form m n} (p:packed s.val) (q:packed t.val)
   (h:base s.val=base t.val) (e:ticket s=ticket t) :
   old s.val=old t.val:=by
 have u (i) (hi:i ∈ anchors m) (j) :
     above s.val (baseEq s.val (i,j))=above t.val (baseEq t.val (i,j)):=by
   rw [constant p hi,constant q hi,at_head h e i hi]
 funext x
 obtain ⟨i,j⟩:= x
 apply Fin.ext
 have f:= position s.val (baseEq s.val (i,j))
 have g:= position t.val (baseEq t.val (i,j))
 have b:baseEq s.val=baseEq t.val:= congrArg Subtype.val h
 rw [order,read_base,all_above h u i j,b] at f
 rw [order,read_base] at g
 omega
lemma turn_test {a b c:Fin r} (ac:a≠c) (bc:b≠c) (e:b<c ↔ a<c) :
   turn a b < turn a c ↔ a ≤ b:=by
 simp only [Fin.lt_def,turn_val,Fin.le_def]
 split_ifs <;> omega
lemma single_gap {s:Grid (m+2) (n+1)} (p:packed s) (i j) :
   lower s i<upper s j ↔ focus s ≤ old s (Fin.last m,i):=
 turn_test (old_top _ _ _) (old_top _ _ _) (p _ (last_mem _) i j)
lemma recover_top {s t:Grid (m+2) (n+1)} (p:packed s) (q:packed t)
   (h:old s=old t):s=t:=by
 have f:focus s=focus t:= congrFun h _
 have a:lower s=lower t:=by unfold lower; rw [f,h]
 have w:= valid_pair t
 rw [← a] at w
 have b:levels (upper s)=levels (upper t):=by
   rw [upper_levels,upper_levels,f,places,places,h]
 have e:slots (lower s) (upper s)=slots (lower s) (upper t):=by
   unfold slots
   congr 1
   funext j
   simp only [Function.comp_apply,idx]
   congr 1
   ext i
   simp only [seen,mem_filter,mem_univ,true_and,single_gap p]
   rw [a,single_gap q,f,h]
 have z:= (valid_pair s).exact_order w b e
 apply grid_eq h
 funext i
 have g:= congrFun z i
 simp only [upper,Function.comp_apply,f] at g
 exact (turn _).injective g
theorem few (m n:ℕ):Nat.card {q:Form m n // packed q.val} ≤
   count (m+1) (n+1) * (reps m+n).choose (reps m):=by
 let f:= fun q:{q:Form m n // packed q.val} => (base q.val.val,ticket q.val)
 have inj:Function.Injective f:=by
   intro s t h
   apply Subtype.ext
   apply Subtype.ext
   apply recover_top s.property t.property
   exact recover_old s.property t.property (congrArg Prod.fst h) (congrArg Prod.snd h)
 have v:= Nat.card_le_card_of_injective f inj
 rw [Nat.card_prod,ticket_card] at v
 exact v
end Gaps.Dual.Separation
open Finset LeapsInBounds.Folding
namespace Gaps.Dual.Limited
open Returns
variable {m n L:ℕ} {R:Type}
def finalSite (s:Layout R n L) (e:R × Fin n):=
 max (s (e.1,e.2.castSucc)) (s (e.1,e.2.succ))
def Proper (s:Layout R n L):= ∀ e f:R × Fin n,
 e.2.val%2=f.2.val%2 → ¬(initial s f < initial s e ∧
   initial s e<finalSite s f ∧ finalSite s f<finalSite s e)
lemma proper_marks (s:Rect m n):Proper (marks s):=by
 intro e f p cross
 have h:= s.property.2 (f.1.val,f.2.castSucc) (f.1.val,f.2.succ)
   (e.1.val,e.2.castSucc) (e.1.val,e.2.succ) rfl rfl rfl rfl p.symm
 have k:Flags.X (marks s (f.1,f.2.castSucc)) (marks s (f.1,f.2.succ))
   (marks s (e.1,e.2.castSucc)) (marks s (e.1,e.2.succ)):=by
   apply Or.inl
   simpa only [initial,finalSite,Fin.lt_def,Fin.val_min,Fin.val_max] using cross
 have v:= (Flags.x_embed _ (narrow s).strictMono _ _ _ _).mpr k
 simp only [narrow_marks,Flags.X] at v
 exact h v
def onArc (s:Layout R n L) (k:ℕ) (g:Fin L) (e:R × Fin n):=
   e.2.val%2=k%2 ∧ initial s e≤g ∧ g<finalSite s e
lemma onArc_value (s:Layout R n L) (k:ℕ) (g:Fin L) (e:R × Fin n) :
   colour s k g e = @ite ℕ (onArc s k g e) (Classical.propDecidable _) 1 0:=by
 simp only [colour,onArc,initial,finalSite,shade,side,test,Fin.lt_def,Fin.le_def,
   Fin.val_min,Fin.val_max]
 split_ifs <;> omega
lemma witnesses [Fintype R] (s:Layout R n L) (proper:Proper s) (k) (g) :
   colour s k g = (fun _ => 0) ∨
   ∃ e:R × Fin n,e.2.val%2=k%2 ∧ colour s k g=colour s k (initial s e):=by
 classical
 let S:= univ.filter (onArc s k g)
 by_cases z:S.Nonempty
 · right
   obtain ⟨e,he,top⟩:= exists_max_image S (initial s) z
   have ⟨p,ge,eg⟩:= (mem_filter.mp he).2
   refine ⟨e,p,?_⟩
   funext f
   have same:onArc s k g f ↔ onArc s k (initial s e) f:=by
     constructor
     · intro a
       have le:= top f (mem_filter.mpr ⟨mem_univ _,a⟩)
       exact ⟨a.1,le,ge.trans_lt a.2.2⟩
     rintro ⟨pf,b,c⟩
     refine ⟨pf,b.trans ge,lt_of_not_ge ?_⟩
     intro le
     have h:= p.trans pf.symm
     have ne:initial s f≠initial s e:=by
       intro u
       have eq:= matched s h u.symm
       subst f
       omega
     exact proper e f h ⟨lt_of_le_of_ne b ne,c,le.trans_lt eg⟩
   simp only [onArc_value,same]
 left
 funext f
 have h:¬onArc s k g f:= fun w => z ⟨f,mem_filter.mpr ⟨mem_univ _,w⟩⟩
 simp [onArc_value,h]
theorem small [Fintype R] (s:Layout R n L) (proper:Proper s) (k) :
   (palette (colour s k)).card ≤ spread (Fintype.card R) n k+1:=by
 classical
 let A:= R × Fin ((n+1-k%2)/2)
 let f:= fun i:A => colour s k (initial s (i.1,crease n k i.2))
 have sub:palette (colour s k) ⊆ insert (fun _ => 0) (univ.image f):=by
   intro v hv
   obtain ⟨g,_,rfl⟩:= mem_image.mp hv
   rcases witnesses s proper k g with h|⟨⟨i,j⟩,p,h⟩
   · exact mem_insert.mpr (Or.inl h)
   apply mem_insert_of_mem
   change j.val%2=k%2 at p
   let w:Fin ((n+1-k%2)/2):= ⟨j.val/2,by omega⟩
   have e:crease n k w=j:= Fin.ext (by simp only [crease,w]; omega)
   exact mem_image.mpr ⟨(i,w),mem_univ _,by simp only [f,e,h]⟩
 have h:= (card_le_card sub).trans ((card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _))
 simpa only [A,spread,card_univ,Fintype.card_prod,Fintype.card_fin] using h
end Gaps.Dual.Limited
namespace Gaps.Dual.Limited
open Finset Sweep Sweep.Profile Sweep.Signal
variable {G B:Type} [Fintype G] [DecidableEq B]
lemma degree {f g:G → B} {b q:ℕ} (other:(palette g).card ≤ b+1)
   (rev:Repeats g f q) (y):(cell f y).card ≤ b+q+1:=by
 have h:= Missing.limit_repeats g f rev (cell f y) y (by exact Subset.rfl)
 have w:= card_le_card (image_subset_image (f:=g) (subset_univ (cell f y)))
 unfold palette at other
 omega
