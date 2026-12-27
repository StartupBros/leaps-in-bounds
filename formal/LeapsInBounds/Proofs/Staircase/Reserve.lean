module
public import LeapsInBounds.Proofs.Staircase.Charges
set_option maxHeartbeats 2400000
@[expose] public section
noncomputable section
namespace Gaps.Dual.Reserve
open Finset Sweep Sweep.Profile Sweep.Signal Limited
variable {G B:Type} [Fintype G] [DecidableEq B]
omit [Fintype G] in
lemma inclusive (s:Finset G) (f:G → B) (r:G → ℕ) {F:ℕ → ℕ}
   (up:Monotone F) :
   ∑ x∈s,F ((earlier s f r x).card+1) ≤ addends F s.card:=by
 classical
 induction s using Finset.strongInductionOn with
 | _ s ih =>
   by_cases e:s.Nonempty
   · obtain ⟨x,hx,top⟩:= exists_max_image s r e
     let t:= s.erase x
     have sub (y) (hy:y∈s):earlier s f r y ⊆ t:=by
       intro z hz
       obtain ⟨a,_,c⟩:= mem_filter.mp hz
       exact mem_erase.mpr ⟨fun u => by rw [u] at c; exact (top y hy).not_gt c,a⟩
     have eq (y) (hy:y∈t):earlier s f r y = earlier t f r y:=by
       ext z
       constructor
       · intro hz
         exact mem_filter.mpr ⟨sub y (mem_of_mem_erase hy) hz,(mem_filter.mp hz).2⟩
       intro hz
       exact mem_filter.mpr ⟨mem_of_mem_erase (mem_filter.mp hz).1,(mem_filter.mp hz).2⟩
     have count:s.card = t.card+1:= (card_erase_add_one hx).symm
     rw [← add_sum_erase s _ hx,count,addends,add_comm]
     refine Nat.add_le_add ((le_of_eq ?_).trans (ih t (erase_ssubset hx)))
       (up (Nat.succ_le_succ (card_le_card (sub x hx))))
     exact sum_congr rfl fun y hy => by rw [eq y hy]
   rw [not_nonempty_iff_eq_empty.mp e]
   simp [addends]
lemma one_source (f:G → B) (r v:G → ℕ) {F:ℕ → ℕ} (up:Monotone F)
   (few:∀ (A:Finset G) b,A⊆cell f b → ∑ x∈A,v x ≤ F A.card)
   (p:ℕ) (A:Finset G) (y:B) (sub:A⊆cell f y) (ne:A.Nonempty) :
   ∑ x∈A,advance f r v x ≤ mass f v y + (A.card-1)*p +
     addends (fun i => F i-p) ((cell f y).card-1):=by
 classical
 obtain ⟨z,hz,top⟩:= exists_max_image A r ne
 let W:= (cell f y).erase z
 let H:= fun x => F ((earlier W f r x).card+1)-p
 have cut (x) (hx:x∈A.erase z):advance f r v x ≤ p+H x:=by
   have ma:= mem_of_mem_erase hx
   have e:f x=y:= belongs.mp (sub ma)
   have eq:earlier univ f r x=earlier W f r x:=by
     ext a
     constructor
     · intro ha
       obtain ⟨_,b,c⟩:= mem_filter.mp ha
       refine mem_filter.mpr ⟨mem_erase.mpr ⟨?_,belongs.mpr (b.trans e)⟩,b,c⟩
       exact fun h => by rw [h] at c;exact (top x ma).not_gt c
     intro ha
     exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2⟩
   have t:x∉earlier univ f r x:=by simp [earlier]
   rw [advance,← sum_insert t]
   refine (few _ y (insert_subset (sub ma)
     (fun _ h => belongs.mpr ((mem_filter.mp h).2.1.trans e)))).trans ?_
   rw [card_insert_of_notMem t,eq]
   unfold H
   omega
 have lim:A.erase z ⊆ W:= erase_subset_erase _ sub
 have small:∑ x∈A.erase z,H x ≤ addends (fun i => F i-p) W.card:=
   (sum_le_sum_of_subset lim).trans (inclusive W f r
     (fun _ _ h => Nat.sub_le_sub_right (up h) _))
 have last:advance f r v z ≤ mass f v y:=by
   simpa only [belongs.mp (sub hz)] using next_cap f r v z
 have sw:W.card=(cell f y).card-1:= card_erase_of_mem (sub hz)
 rw [sw] at small
 rw [← add_sum_erase A _ hz,add_assoc (mass _ _ _)]
 refine Nat.add_le_add last ((sum_le_sum cut).trans ?_)
 rw [sum_add_distrib,sum_const,smul_eq_mul,card_erase_of_mem hz]
 exact Nat.add_le_add_left small _
lemma excess_bound (f:G → B) (r v:G → ℕ) {F:ℕ → ℕ} (up:Monotone F)
   (few:∀ (A:Finset G) b,A⊆cell f b → ∑ x∈A,v x ≤ F A.card)
   {K:ℕ} (cap:∀ b,(cell f b).card ≤ K+1)
   (A:Finset G) (p:ℕ) :
   ∑ x∈A,advance f r v x ≤ ∑ y∈A.image f,mass f v y +
     (A.card - (A.image f).card)*p +
     shared (fun i => F i-p) K (Fintype.card G - (palette f).card):=by
 let U:= A.image f
 let part:= fun b => A.filter fun x => f x=b
 have fi (w:G → ℕ):∑ b∈U,∑ x∈part b,w x = ∑ x∈A,w x:=
   sum_fiberwise_of_maps_to (s:=A) (t:=U) (g:=f) (fun _ h => mem_image_of_mem _ h) w
 have hit (b) (hb:b∈U):(part b).Nonempty:=by
   obtain ⟨x,hx,rfl⟩:= mem_image.mp hb
   exact ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
 have sz:∑ b∈U,((part b).card-1) = A.card - U.card:=by
   have eq:∑ b∈U,((part b).card-1) + ∑ _b∈U,1 = A.card:=by
     have e:= fi (fun _ => 1)
     simp only [sum_const,smul_eq_mul,mul_one] at e
     rw [← sum_add_distrib]
     exact Eq.trans (sum_congr rfl (fun b hb => Nat.sub_add_cancel (card_pos.mpr (hit b hb)))) e
   rw [sum_const,smul_eq_mul,mul_one] at eq
   omega
 have tail:∑ b∈U,addends (fun i => F i-p) ((cell f b).card-1) ≤
     shared (fun i => F i-p) K (Fintype.card G - (palette f).card):=by
   rw [← total_terms f]
   refine (sum_le_sum_of_subset (show U⊆palette f from image_subset_image (subset_univ _))).trans ?_
   exact gather _ _ _ _ (fun _ _ h => Nat.sub_le_sub_right (up h) _) _
     (fun b _ => Nat.sub_le_iff_le_add.mpr (cap b)) (fun _ _ => le_rfl)
 rw [← fi]
 refine (sum_le_sum (s:=U) (fun y hy => one_source f r v up few p (part y) y
   (fun _ h => belongs.mpr (mem_filter.mp h).2) (hit y hy))).trans ?_
 rw [sum_add_distrib,sum_add_distrib,← sum_mul,sz]
 exact Nat.add_le_add_left tail _
end Gaps.Dual.Reserve
namespace Gaps.Dual.Reserve
open Finset Sweep Sweep.Profile Sweep.Signal
variable {G B:Type} [Fintype G] [DecidableEq B]
structure Plan where
 total:ℕ
 faces:ℕ → ℕ
 few:ℕ → ℕ
 disc:ℕ
def threshold (F:ℕ → ℕ) (K D j:ℕ):=
 F (max (min D K - j) ((D+1-j)/2))
def extra (F:ℕ → ℕ) (K D j:ℕ):=
 let b:= threshold F K D j
 j*b + Limited.shared (fun i => F i-b) K D
def quota (s:Plan) (K D j:ℕ):= min (j*s.disc) (extra s.few K D j)
def cap (s:Plan) (K D q k:ℕ):=
 min (k*s.faces 1) (peak (fun j => s.faces (k-j) + quota s K D j) (min q (k-1)))
def init (e a:ℕ):Plan:=
 ⟨e,fun k => e-(a+1-k),fun k => min k (e-a),max 1 (e-a-1)⟩
def renew (e c q a b:ℕ) (s:Plan):Plan:=
 let K:= b+q
 let D:= e-(a+1)
 let T:= s.total
 let t:= T+Limited.shared s.few K D
 ⟨t,fun k => min (min (t-(b+1-k)) (k*T+q*s.disc))
   (min (T+q*s.disc+(k+c-(q+1))*s.faces 1) (T+extra s.few K D (k+c-1))),
   peak (cap s K D q),T+quota s K D (q-1)⟩
def fees (e c q:ℕ) (a:ℕ → ℕ):ℕ → Plan
 | 0 => init e (a 0)
 | k+1 => renew e c q (a k) (a (k+1)) (fees e c q a k)
structure Good (f g:G → B) (v:G → ℕ) (s:Plan):Prop where
 up:Monotone s.few
 start:s.few 0=0
 partialFace:Missing.Reduced f g v s.disc
 positive:∀ x,1≤v x
 total:∑ x,v x ≤ s.total
 many:∀ T:Finset B,∑ y∈T,mass f v y ≤ s.faces T.card
 few:∀ (A:Finset G) b,A⊆cell f b → ∑ x∈A,v x ≤ s.few A.card
lemma initial (f g:G → B) {a:ℕ} (h:a+1≤(palette f).card) :
   Good f g (fun _ => 1) (init (Fintype.card G) a):=by
 have u:∑ _x:G,1 ≤ Fintype.card G:=by simp
 refine ⟨fun _ _ e => min_le_min e le_rfl,by simp [init],Missing.reduced_start f g h,
   fun _ => le_rfl,u,skipped f _ h u (fun _ => le_rfl),?_⟩
 intro A b sub
 simp only [sum_const,smul_eq_mul,init,mul_one]
 exact le_min le_rfl ((card_le_card sub).trans (largest f b h))
variable {f g:G → B} {v:G → ℕ} {s:Plan} {K D:ℕ}
lemma Good.selected (h:Good f g v s) (r:G → ℕ) (limit:∀ b,(cell f b).card ≤ K+1)
   (size:Fintype.card G - (palette f).card = D)
   (A:Finset G) {j:ℕ} (a:A.card-(A.image f).card ≤ j) :
   ∑ x∈A,advance f r v x ≤ ∑ y∈A.image f,mass f v y + extra s.few K D j:=by
 have c:= excess_bound f r v h.up h.few limit A (threshold s.few K D j)
 rw [size,add_assoc] at c
 exact c.trans (Nat.add_le_add_left
   (Nat.add_le_add_right (Nat.mul_le_mul_right _ a) _) _)
lemma Good.repeated (h:Good f g v s) (r:G → ℕ) (limit:∀ b,(cell f b).card ≤ K+1)
   (size:Fintype.card G - (palette f).card = D)
   (A:Finset G) (b:B) (sub:A ⊆ cell g b)
   {j:ℕ} (a:A.card-(A.image f).card ≤ j) :
   ∑ x∈A,advance f r v x ≤ ∑ y∈A.image f,mass f v y + quota s K D j:=by
 unfold quota
 have u:= (Missing.pay_face f g r v h.partialFace A b sub).trans
   (Nat.add_le_add_left (Nat.mul_le_mul_right _ a) _)
 have z:= h.selected r limit size A a
 omega
lemma Good.within (h:Good f g v s) (r:G → ℕ) (limit:∀ b,(cell f b).card ≤ K+1)
   (size:Fintype.card G - (palette f).card = D) {q:ℕ} (k:Repeats f g q)
   (A:Finset G) (b:B) (sub:A ⊆ cell g b) :
   ∑ x∈A,advance f r v x ≤ peak (cap s K D q) A.card:=by
 refine le_trans ?_ (price_le_peak _ _ _ le_rfl)
 by_cases ne:A.Nonempty
 · apply le_min
   · refine (sum_le_sum (s:=A) (fun x _ => next_cap f r v x)).trans ?_
     simpa only [smul_eq_mul] using (sum_le_card_nsmul A (fun x => mass f v (f x))
       (s.faces 1) (fun x _ => one _ _ h.many _))
   have w:= card_pos.mpr (ne.image f)
   have z:A.card-(A.image f).card ≤ min q (A.card-1):=
     le_min (Missing.limit_repeats f g k A b sub) (by omega)
   refine (h.repeated r limit size A b sub le_rfl).trans
     (le_trans ?_ (price_le_peak _ _ _ z))
   rw [Nat.sub_sub_self card_image_le]
   exact Nat.add_le_add_right (h.many _) _
 rw [not_nonempty_iff_eq_empty.mp ne,sum_empty]
 exact Nat.zero_le _
lemma Good.reduction (h:Good f g v s) (r:G → ℕ) (limit:∀ b,(cell f b).card ≤ K+1)
   (size:Fintype.card G - (palette f).card = D) {q:ℕ} (k:Repeats f g q) :
   Missing.Reduced g f (advance f r v) (s.total+quota s K D (q-1)):=by
 classical
 intro A b sub x hx y hy e j
 have sub':insert y A ⊆ cell g b:=
   insert_subset (belongs.mpr (e.trans (belongs.mp (sub hx)))) sub
 have p:= Missing.limit_repeats f g k _ b sub'
 have eq:f y∈ A.image f:= mem_image.mpr ⟨x,hx,j.symm⟩
 rw [card_insert_of_notMem hy,image_insert,insert_eq_of_mem eq] at p
 exact (h.repeated r limit size A b sub (show A.card-(A.image f).card ≤ q-1 by omega)).trans
   (Nat.add_le_add_right ((sum_le_sum_of_subset (image_subset_image (subset_univ _))).trans
     ((mass_sum f v).le.trans h.total)) _)
lemma Good.group (h:Good f g v s) (r:G → ℕ) (limit:∀ b,(cell f b).card ≤ K+1)
   (size:Fintype.card G - (palette f).card = D) {q c:ℕ} (k:Repeats f g q)
   (sp:Sparse f g c q) (T:Finset B) :
   ∑ y∈T,mass g (advance f r v) y ≤ s.total + extra s.few K D (T.card+c-1):=by
 rw [grouped]
 let U:= univ.filter fun x => g x ∈ T
 have w:U.card-(U.image f).card ≤ T.card+c-1:=by
   by_cases ne:U.Nonempty
   · have sub:U.image g ⊆ T:=by
       intro y hy
       obtain ⟨x,hx,rfl⟩:= mem_image.mp hy
       exact (mem_filter.mp hx).2
     have a:U.card-(U.image (Signal.pair f g)).card ≤ q:= k U
     have b:= sp U ne
     have n:= card_le_card sub
     omega
   rw [not_nonempty_iff_eq_empty.mp ne,card_empty,Nat.zero_sub]
   exact Nat.zero_le _
 exact (h.selected r limit size U w).trans (Nat.add_le_add_right
   ((sum_le_sum_of_subset (image_subset_image (subset_univ _))).trans
     ((mass_sum f v).le.trans h.total)) _)
lemma Good.next (h:Good f g v s) (r:G → ℕ) {a b c q:ℕ}
   (many:(palette f).card = a+1) (other:(palette g).card = b+1)
   (k:Repeats f g q) (rev:Repeats g f q) (sp:Sparse f g c q) :
   Good g f (advance f r v) (renew (Fintype.card G) c q a b s):=by
 have limit:= Limited.degree other.le rev
 have size:= congrArg (fun d => Fintype.card G-d) many
 have pos (x):1 ≤ advance f r v x:= (h.positive x).trans (Nat.le_add_right _ _)
 have total:∑ x,advance f r v x ≤
     s.total + Limited.shared s.few (b+q) (Fintype.card G-(a+1)):=by
   simp only [advance,sum_add_distrib]
   refine Nat.add_le_add h.total ?_
   rw [← many]
   refine le_trans ?_ (Limited.degree_sum f r h.up h.start _ limit)
   refine sum_le_sum fun x _ => h.few _ (f x) ?_
   exact fun _ hz => belongs.mpr (mem_filter.mp hz).2.1
 refine ⟨monotone_nat_of_le_succ ?_,by simp [renew,peak,cap],
   h.reduction r limit size k,pos,total,?_,h.within r limit size k⟩
 · intro i
   change peak (cap _ _ _ _) i ≤ peak (cap _ _ _ _) (i+1)
   rw [peak]
   exact le_max_left _ _
 intro T
 exact le_min (le_min (skipped g _ other.ge total pos T)
   (Missing.group f g r v k h.partialFace h.total T))
   (le_min (incident f g r v sp k h.partialFace h.total (one f v h.many) T)
     (h.group r limit size k sp T))
theorem estimate (C:ℕ → G → B) (ρ:ℕ → G → ℕ) (a:ℕ → ℕ) (c q:ℕ)
   (size:∀ i,(palette (C i)).card=a i+1)
   (period:∀ i,C (i+2)=C i)
   (ex:∀ i,Repeats (C i) (C (i+1)) q)
   (sp:∀ i,Sparse (C i) (C (i+1)) c q) (k:ℕ) :
   Good (C k) (C (k+1)) (paths C ρ k) (fees (Fintype.card G) c q a k):=by
 induction k with
 | zero => exact initial _ _ (size 0).ge
 | succ i ih =>
   have rev:Repeats (C (i+1)) (C i) q:=by
     simpa only [period] using ex (i+1)
   rw [period i]
   exact ih.next _ (size i) (size (i+1)) (ex i) rev (sp i)
theorem price {Ω:Type} [Finite Ω] {n:ℕ} (C:ℕ → G → B) (ρ:ℕ → G → ℕ)
   (a:ℕ → ℕ) (c q:ℕ)
   (size:∀ i,(palette (C i)).card=a i+1)
   (period:∀ i,C (i+2)=C i)
   (ex:∀ i,Repeats (C i) (C (i+1)) q)
   (sp:∀ i,Sparse (C i) (C (i+1)) c q)
   (f:Ω → Fin (n+1) → G) (inj:Function.Injective f) (walk:∀ x,Follows C (f x))
   (sort:∀ x,sortedOn ρ (f x)) :
   Nat.card Ω ≤ (fees (Fintype.card G) c q a n).total:=by
 let w:Ω → ↥(univ:Finset G):= fun x => ⟨f x (Fin.last n),mem_univ _⟩
 refine le_trans (fiber_price _ w (paths C ρ n) ?_) (estimate C ρ a c q size period ex sp n).total
 intro j
 exact last_cost C ρ (fun x:{i // w i=j} => f x.val) (inj.comp Subtype.val_injective)
   (fun x => walk _) (fun x => sort _) _ (fun x => congrArg Subtype.val x.property)
end Gaps.Dual.Reserve
open Finset LeapsInBounds.Folding
namespace Gaps.Dual.Reserve
open Returns Sweep Sweep.Profile Sweep.Signal Separation
variable {m n:ℕ}
def rate (r n q:ℕ):= (fees (r*(n+1)) (r-1) q (spread r n) n).total
def full (r n:ℕ):= peak (rate r n) (r-1)
lemma casesOn (q:Pointed (corner m n)) :
   excess q ≤ reps m-1 ∧
   Nat.card {s:Root m n // rootedBase s=q} ≤ rate (reps m) n (excess q):=by
 let f:= fun x:{s:Root m n // rootedBase s=q} => word x.val
 let e:= marks q.val
 have p:0<reps m*(n+1):= Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
 have c:Fintype.card ↥(anchors m) = reps m:=by
   rw [← Nat.card_eq_fintype_card,Nat.card_eq_finsetCard,anchors_card]
 have lim (k):(palette (colour e k)).card = spread (reps m) n k+1:=by
   apply le_antisymm
   · simpa only [c] using Limited.small e (Limited.proper_marks q.val) k
   simpa only [c] using colourful e p k
 have rep (k):Repeats (colour e k) (colour e (k+1)) (reps m-1):=
   by simpa only [c] using global_repeats e p k
 have walk (x):Follows (colour e) (f x):=by
   have h:base x.val.val=q.val:= congrArg Subtype.val x.property
   have t:= marks_walk x.val
   rw [h] at t
   exact t
 have inj:Function.Injective f:= fun i j h => Subtype.ext (decode
   (congrArg Subtype.val (i.property.trans j.property.symm)) h)
 have up (x):sortedOn (ranks e) (f x):=by
   have h:base x.val.val=q.val:= congrArg Subtype.val x.property
   have z:= ranks_sorted x.val
   rw [h] at z
   exact z
 have period (i):colour e (i+2) = colour e i:=by
   funext g p
   simp only [colour,show (i+2)%2=i%2 by omega]
 let d:= repeats (colour e 0) (colour e 1)
 have fix (i):repeats (colour e i) (colour e (i+1)) = d:=by
   induction i with
   | zero => rfl
   | succ i ih =>
     rw [period i,Sweep.Signal.reverse]
     exact ih
 have hd:d≤reps m-1:=by
   simpa only [card_univ,d,repeats,palette,pair,Nat.zero_add] using rep 0 univ
 have ex (i):Repeats (colour e i) (colour e (i+1)) d:=
   fix i ▸ bound_repeats _ _
 have sp (i):Sparse (colour e i) (colour e (i+1)) (reps m-1) d:=by
   simpa only [c,fix] using sparse e i p
 have y:= Reserve.price _ _ _ _ _ lim period ex sp _ inj walk up
 rw [Fintype.card_fin] at y
 exact ⟨hd,y⟩
lemma all_costs (q:Pointed (corner m n)) :
   Nat.card {s:Root m n // rootedBase s=q} ≤ full (reps m) n:=
 (casesOn q).2.trans (price_le_peak _ _ _ (casesOn q).1)
def basic (r n:ℕ):= peak (rate r n) (r-2)
theorem ordinary (q:Form m n) (ev:m%2=0) (no:¬ packed q.val) :
   Nat.card {s:Root (m+1) n // rootedBase s=q} ≤ basic (reps (m+1)) n:=by
 obtain ⟨a,b⟩:= casesOn q
 have lt:excess q < reps (m+1)-1:=
   lt_of_le_of_ne a (fun e => no (packed_of_full q ev e))
 exact b.trans (price_le_peak _ _ _ (by omega))
theorem bundle (n:ℕ) (ev:m%2=0) :
   Nat.card (Root (m+1) n) ≤ Nat.card (Form m n) * basic (reps (m+1)) n +
     count (m+1) (n+1) * (reps m+n).choose (reps m) *
       (full (reps (m+1)) n - basic (reps (m+1)) n):=by
 have z:= weighted (@rootedBase (m+1) n) (fun q => packed q.val)
   _ _ (fun q => ordinary q ev) all_costs
 exact z.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (few _ _)) _)
theorem packed_price {a b c:ℕ} (ev:m%2=0)
   (hi:UpperBound (m+2) (n+1) a) (lo:UpperBound (m+1) (n+1) b)
   (h:(m+3)*(n+1)*(a/((m+2)*(n+1))*basic (reps (m+1)) n +
     b * (reps m+n).choose (reps m) *
       (full (reps (m+1)) n - basic (reps (m+1)) n)) ≤ c) :
   UpperBound (m+3) (n+1) c:=by
 have y:Nat.card (Form m n) ≤ a/((m+2)*(n+1)):=by
   rw [Nat.le_div_iff_mul_le (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)),
     Nat.mul_comm,← rooted_count]
   exact hi
 unfold UpperBound
 rw [rooted_count (incl (corner (m+1) n))]
 refine le_trans (Nat.mul_le_mul_left _ ((bundle n ev).trans ?_)) h
 exact Nat.add_le_add (Nat.mul_le_mul_right _ y)
   (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ lo))
theorem three (n:ℕ) :
   Nat.card (Root 1 n) ≤ Nat.card (Pointed (corner 1 n)) * rate 2 n 0 +
     count 1 (n+1) * (full 2 n - rate 2 n 0):=by
 have a (q) (h:¬separate q):Nat.card {s:Root 1 n // rootedBase s=q} ≤ rate 2 n 0:=by
   have w:= (casesOn q).2
   rw [distinct q h] at w
   exact w
 exact (weighted (@rootedBase 1 n) separate _ _ a all_costs).trans
   (Nat.add_le_add_left (Nat.mul_le_mul_right _ (rare _)) _)
theorem certificate {a b c:ℕ} (two:UpperBound 2 (n+1) a)
   (one:StampUpperBound (n+1) b)
   (h:3*(n+1)*(a/(2*(n+1))*rate 2 n 0 + b*(full 2 n - rate 2 n 0)) ≤ c) :
   UpperBound 3 (n+1) c:=by
 have y:Nat.card (Pointed (corner 1 n)) ≤ a/(2*(n+1)):=by
   rw [Nat.le_div_iff_mul_le (by omega),Nat.mul_comm,← rooted_count]
   exact two
 unfold UpperBound
 rw [rooted_count (incl (corner 1 n))]
 refine le_trans (Nat.mul_le_mul_left _ ((three n).trans ?_)) h
 exact Nat.add_le_add (Nat.mul_le_mul_right _ y) (Nat.mul_le_mul_right _ one)
