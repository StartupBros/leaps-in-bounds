module
public import LeapsInBounds.Proofs.Staircase.Parity
set_option maxHeartbeats 1600000
@[expose] public section
noncomputable section
open Finset LeapsInBounds.Folding
namespace Gaps.Returns
variable {m n:ℕ}
def focus (s:Grid (m+2) (n+1)):= old s (Fin.last m,0)
def lower (s:Grid (m+2) (n+1)):= fun j => turn (focus s) (old s (Fin.last m,j))
def upper (s:Grid (m+2) (n+1)):= turn (focus s) ∘ top s
lemma valid_pair (s:Grid (m+2) (n+1)):Valid (lower s) (upper s):=by
 constructor
 · exact turn_self _
 · intro i j e
   have a:(Fin.last m,i) = (Fin.last m,j):= old_inj s ((turn (focus s)).injective e)
   exact congrArg Prod.snd a
 · intro i j e
   have a:(Fin.last (m+1),i) = (Fin.last (m+1),j):=
     s.val.injective ((turn (focus s)).injective e)
   exact congrArg Prod.snd a
 · exact fun i j h => old_top s _ _ ((turn (focus s)).injective h)
 · intro i j h
   exact s.property.1 (incl (Fin.last m,i)) (Fin.last (m+1),i)
     (incl (Fin.last m,j)) (Fin.last (m+1),j) rfl rfl rfl rfl rfl
     ((Flags.x_rotate (focus s) _ _ _ _).mp h)
 · intro i j e h
   exact s.property.2 (incl (Fin.last m,i.castSucc)) (incl (Fin.last m,i.succ))
     (Fin.last (m+1),j.castSucc) (Fin.last (m+1),j.succ) rfl rfl rfl rfl e
     ((Flags.x_rotate (focus s) _ _ _ _).mp h)
lemma upper_levels (s:Grid (m+2) (n+1)) :
   levels (upper s) = (places s)ᶜ.image (turn (focus s)):=by
 have t:univ.image (top s) = (places s)ᶜ:=by
   ext z
   simp only [mem_image,mem_univ,true_and,mem_compl,top_iff]
 rw [← t,image_image]
 rfl
end Gaps.Returns
open Finset LeapsInBounds.Folding
namespace Gaps.Returns
variable {m d n r k:ℕ}
def ticks (s:Grid (m+1) d):= List.ofFn (Fin.val ∘ top s)
abbrev order (s:Grid (m+1) d):= read (place s)
def above (s:Grid (m+1) d) (i:Fin (m*d)):= high (order s i) (ticks s)
def gap (s:Grid (m+1) d) (j:Fin d):Fin (m*d+1):=
 ⟨((places s).filter (· < top s j)).card,
   Nat.lt_succ_of_le ((card_filter_le _ _).trans_eq (place_count _))⟩
lemma above_old (s:Grid (m+1) d) (a) :
   above s (baseEq s a) = high (old s a) (ticks s):=by
 rw [above,order,read_base]
lemma order_range (s:Grid (m+1) d):univ.image (order s)=places s:=
 image_orderEmbOfFin_univ _ _
lemma gap_lt (s:Grid (m+1) d) (i j):i.val < (gap s j).val ↔ order s i < top s j:=by
 have t:(places s).filter (· < top s j) =
     (univ.filter (fun z => order s z < top s j)).image (order s):=by
   rw [← order_range s]
   ext z
   simp only [mem_filter,mem_image,mem_univ,true_and]
   constructor
   · rintro ⟨⟨i,rfl⟩,h⟩;exact ⟨i,h,rfl⟩
   · rintro ⟨i,h,rfl⟩;exact ⟨⟨i,rfl⟩,h⟩
 have e:= (order s).strictMono
 simp only [gap]
 rw [t,card_image_of_injective _ e.injective,← Fin.card_Iio i]
 constructor
 · intro h
   by_contra he
   apply (card_le_card _).not_gt h
   intro z hz
   exact mem_Iio.mpr (e.lt_iff_lt.mp ((mem_filter.mp hz).2.trans_le (le_of_not_gt he)))
 · intro h
   apply card_lt_card
   apply (ssubset_iff_of_subset (show Iio i ⊆ univ.filter (fun z => order s z < top s j)
     from fun z hz => mem_filter.mpr ⟨mem_univ _,(e (mem_Iio.mp hz)).trans h⟩)).mpr
   exact ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩,by simp⟩
lemma top_inj (s:Grid (m+1) d):Function.Injective (top s):=
 fun _ _ e => congrArg (@Prod.snd (Fin (m+1)) _) (s.val.injective e)
lemma high_sites (s:Grid (m+1) d) (p:Fin ((m+1)*d)) :
   high p (ticks s) = ((places s)ᶜ.filter (p < ·)).card:=by
 have nodup:(ticks s).Nodup:= List.nodup_ofFn.mpr (Fin.val_injective.comp (top_inj s))
 have e:((ticks s).filter (fun x => decide (p.val < x))).toFinset =
     ((places s)ᶜ.filter (p < ·)).image Fin.val:=by
   ext x
   simp only [ticks,List.mem_toFinset,List.mem_filter,List.mem_ofFn,
     Function.comp_apply,decide_eq_true_eq,mem_image,mem_filter,mem_compl,← top_iff]
   constructor
   · rintro ⟨⟨i,rfl⟩,h⟩
     exact ⟨_,⟨⟨i,rfl⟩,h⟩,rfl⟩
   · rintro ⟨_,⟨⟨i,rfl⟩,h⟩,rfl⟩
     exact ⟨⟨i,rfl⟩,h⟩
 rw [high,List.countP_eq_length_filter,← List.toFinset_card_of_nodup (nodup.filter _),e,
   card_image_of_injective _ Fin.val_injective]
theorem position (s:Grid (m+1) d) (i) :
   (order s i).val + above s i = i.val + d:=by
 have t:(places s).filter (order s i < ·) = (Ioi i).image (order s):=by
   rw [← order_range s]
   ext z
   simp only [mem_filter,mem_image,mem_univ,true_and,mem_Ioi]
   constructor
   · rintro ⟨⟨j,rfl⟩,h⟩; exact ⟨j,(order s).strictMono.lt_iff_lt.mp h,rfl⟩
   · rintro ⟨j,h,rfl⟩;exact ⟨⟨j,rfl⟩,(order s).strictMono h⟩
 have e:Ioi (order s i) =
     ((places s).filter (order s i < ·)) ∪ ((places s)ᶜ.filter (order s i < ·)):=by
   ext z
   simp only [mem_Ioi,mem_union,mem_filter,mem_compl];tauto
 have ds:Disjoint ((places s).filter (order s i < ·)) ((places s)ᶜ.filter (order s i < ·)):=
   disjoint_left.mpr fun z u v => (mem_compl.mp (mem_filter.mp v).1) (mem_filter.mp u).1
 have v:= congrArg Finset.card e
 rw [card_union_of_disjoint ds,t,card_image_of_injective _ (order s).injective,
     Fin.card_Ioi,Fin.card_Ioi,← high_sites] at v
 have lim:= (order s i).isLt
 have this:(m+1)*d=m*d+d:= Nat.succ_mul m d
 unfold above
 omega
lemma above_antitone (s:Grid (m+1) d):Antitone (above s):=by
 intro a b h
 rw [above,above,high_sites,high_sites]
 exact card_le_card (fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1,
   lt_of_le_of_lt ((order s).monotone h) (mem_filter.mp hz).2⟩)
end Gaps.Returns
open Finset LeapsInBounds.Folding
namespace Gaps.Returns
variable {m n d:ℕ}
def anchors (m:ℕ):Finset (Fin (m+1)):=
 univ.filter (fun i => i.val=m ∨ i.val%2=0)
def reps (m:ℕ):= (m+1)/2+1
@[simp] lemma anchor_iff (i:Fin (m+1)) :
   i ∈ anchors m ↔ i.val=m ∨ i.val%2=0:=by simp [anchors]
lemma last_mem (m:ℕ):Fin.last m ∈ anchors m:=by simp
theorem anchors_card (m:ℕ):(anchors m).card = reps m:=by
 suffices h:(anchors m).card=(univ:Finset (Fin (reps m))).card by simpa using h
 unfold reps
 apply card_bij (fun i _ => ⟨(i.val+1)/2,by omega⟩)
 · exact fun _ _ => mem_univ _
 · intro i a j b e
   simp only [anchor_iff,Fin.mk.injEq] at a b e
   exact Fin.ext (by omega)
 · intro j _
   let i:Fin (m+1):= ⟨min (2*j.val) m,by omega⟩
   exact ⟨i,(anchor_iff _).mpr (by dsimp [i];omega),Fin.ext (by dsimp [i];omega)⟩
lemma other {j:Fin (m+1)} (h:j ∉ anchors m) :
   ∃ i ∈ anchors m,(j.val=i.val+1 ∧ i.val%2=m%2) ∨ (i.val=j.val+1 ∧ j.val%2=m%2):=by
 rw [anchor_iff] at h
 by_cases hm:m%2=0
 · exact ⟨⟨j.val-1,by omega⟩,(anchor_iff _).mpr (by dsimp;omega),Or.inl (by dsimp;omega)⟩
 exact ⟨⟨j.val+1,by omega⟩,(anchor_iff _).mpr (by dsimp;omega),Or.inr (by dsimp;omega)⟩
private lemma side_exact {a b c d:ℕ} (ac:a≠c) (ad:a≠d) (bc:b≠c) (bd:b≠d)
   (h:¬Cross a b c d) :
   test a c + test b d = test a d + test b c:=by
 have t:= same_side a b c d ac ad bc bd h
 simp only [test] at t ⊢
 split_ifs at * <;> omega
lemma high_swap {a b c d:ℕ} {x y:Fin n → ℕ}
   (h:∀ j,test a (x j) + test d (y j)=test b (x j) + test c (y j)) :
   high a (List.ofFn x) + high d (List.ofFn y) =
   high b (List.ofFn x) + high c (List.ofFn y):=by
 induction n with
 | zero => simp [high]
 | succ n ih =>
   have f:= ih (x:= x ∘ Fin.succ) (y:= y ∘ Fin.succ) (fun j => h j.succ)
   simp only [List.ofFn_succ,high_cons]
   simp only [Function.comp_def] at f
   have:= h 0
   omega
theorem above_iff {s t:Grid (m+2) d} (h:base s = base t)
   (i j:Fin (m+1)) (e:j.val=i.val+1) (p:i.val%2=m%2) (k:Fin d) :
   above s (baseEq s (i,k))=above t (baseEq t (i,k)) ↔
   above s (baseEq s (j,k))=above t (baseEq t (j,k)):=by
 have ne (z:Grid (m+2) d) (b:Fin (m+1)) (w:b.val≠m) (u:Fin d) :
     (old z (b,k)).val ≠ (old z (Fin.last m,u)).val:=by
   intro r
   exact w (congrArg (fun l:Fin (m+1) × Fin d => l.1.val) (old_inj z (Fin.ext r)))
 have je:j.val ≠ m:=by omega
 have ex (z:Grid (m+2) d) (u:Fin d) :
     test (old z (i,k)) (old z (Fin.last m,u)) + test (old z (j,k)) (top z u) =
     test (old z (i,k)) (top z u) + test (old z (j,k)) (old z (Fin.last m,u)):=
   side_exact (ne _ _ (by omega) _) (fun v => old_top _ _ _ (Fin.ext v))
     (ne _ _ je _) (fun v => old_top _ _ _ (Fin.ext v))
     (z.property.1 (incl (i,k)) (incl (j,k)) (incl (Fin.last m,u))
       (Fin.last (m+1),u) e rfl rfl rfl p)
 have ord (z:Grid (m+2) d) (b c) :
     test (old z b) (old z c)=test (baseEq z b) (baseEq z c):=by
   rw [← read_base,← read_base z c]
   simp only [test,← Fin.lt_def,(read (place z)).strictMono.lt_iff_lt]
 have beq:baseEq s=baseEq t:= congrArg Subtype.val h
 have aux (u:Fin d) :
     test (old s (i,k)) (top s u) + test (old t (j,k)) (top t u) =
     test (old s (j,k)) (top s u) + test (old t (i,k)) (top t u):=by
   have g:= ex s u
   have q:= ex t u
   rw [ord,ord,beq] at g
   rw [ord,ord] at q
   omega
 have f:= high_swap (x:= Fin.val ∘ top s) (y:= Fin.val ∘ top t) aux
 simp only [above_old,ticks]
 omega
theorem above_pair {s t:Grid (m+2) d} (h:base s = base t)
   (i j:Fin (m+1)) (e:j.val=i.val+1) (p:i.val%2=m%2) (k:Fin d)
   (a:above s (baseEq s (i,k))=above t (baseEq t (i,k))) :
   above s (baseEq s (j,k))=above t (baseEq t (j,k)):=
 (above_iff h i j e p k).mp a
lemma all_above {s t:Grid (m+2) d} (h:base s = base t)
   (a:∀ i∈anchors m,∀ k,above s (baseEq s (i,k))=above t (baseEq t (i,k)))
   (j:Fin (m+1)) (k:Fin d) :
   above s (baseEq s (j,k))=above t (baseEq t (j,k)):=by
 by_cases z:j ∈ anchors m
 · exact a j z k
 obtain ⟨i,hv,e|e⟩:= other z
 · exact above_pair h i j e.1 e.2 k (a i hv k)
 exact (above_iff h j i e.1 e.2 k).mpr (a i hv k)
end Gaps.Returns
open Finset LeapsInBounds.Folding
namespace Gaps.Returns
variable {m d n:ℕ}
def kept (g:Grid (m+1) d):=
 ((anchors m) ×ˢ (univ:Finset (Fin d))).image g.val
lemma kept_card (g:Grid (m+1) d):(kept g).card=reps m*d:=by
 rw [kept,card_image_of_injective _ g.val.injective,card_product,anchors_card,card_univ,
   Fintype.card_fin]
lemma kept_mem (g:Grid (m+1) d) {i} (h:i∈anchors m) (j):g.val (i,j) ∈ kept g:=
 mem_image.mpr ⟨(i,j),mem_product.mpr ⟨h,mem_univ _⟩,rfl⟩
def narrow (g:Grid (m+1) d):Fin (reps m*d) ↪o Fin ((m+1)*d):=
 (kept g).orderEmbOfFin (kept_card g)
lemma wide {g:Grid (m+1) d} {i} (hi:i ∈ kept g):∃ j,narrow g j=i:=by
 have e:univ.image (narrow g) = kept g:= image_orderEmbOfFin_univ _ _
 rw [← e,mem_image] at hi
 exact ⟨hi.choose,hi.choose_spec.2⟩
end Gaps.Returns
namespace Gaps.Dual
open Finset
variable {G B:Type} [Fintype G] [DecidableEq B]
def cell (f:G → B) (b:B):= univ.filter fun g => f g=b
def palette (f:G → B):= univ.image f
@[simp] lemma belongs {f:G → B} {b} {g}:g∈cell f b ↔ f g=b:=by simp [cell]
omit [Fintype G] in
lemma project_sum (s:Finset G) (f:G → B) (w:B → ℕ) (u:ℕ)
   (h:∀ g,w (f g)≤u) :
   ∑ x∈s,w (f x) ≤ ∑ y∈s.image f,w y + (s.card-(s.image f).card)*u:=by
 classical
 induction s using Finset.induction_on with
 | empty => simp
 | @insert a s ne ih =>
   have low:(s.image f).card≤s.card:= card_image_le
   rw [sum_insert ne,image_insert,card_insert_of_notMem ne]
   by_cases e:f a∈s.image f
   · rw [insert_eq_of_mem e,show s.card+1-(s.image f).card=s.card-(s.image f).card+1 by omega,
       Nat.succ_mul]
     have:= h a
     omega
   · rw [sum_insert e,card_insert_of_notMem e,Nat.add_sub_add_right]
     omega
lemma largest (f:G → B) (b) {a:ℕ} (u:a+1 ≤ (palette f).card) :
   (cell f b).card ≤ Fintype.card G-a:=by
 classical
 have sub:palette f ⊆ insert b ((univ \ cell f b).image f):=by
   intro y h
   obtain ⟨g,_,rfl⟩:= mem_image.mp h
   by_cases e:f g=b
   · simp [e]
   exact mem_insert_of_mem (mem_image_of_mem _ (mem_sdiff.mpr ⟨mem_univ _,mt belongs.mp e⟩))
 have k:= (card_le_card sub).trans ((card_insert_le _ _).trans
   (Nat.add_le_add_right card_image_le _))
 rw [card_sdiff_of_subset (subset_univ _),card_univ] at k
 have:= card_le_univ (cell f b)
 omega
end Gaps.Dual
namespace Gaps.Dual
open Finset
variable {G B Ω:Type} [Fintype G] [DecidableEq B] [Finite Ω] {n:ℕ}
def Follows (C:ℕ → G → B) (w:Fin (n+1) → G):Prop:=
 ∀ i:Fin n,C i.val (w i.castSucc)=C i.val (w i.succ)
omit [DecidableEq B] in
lemma fiber_price (S:Finset B) (f:Ω → ↥S) (w:B → ℕ)
   (h:∀ i,Nat.card {x // f x=i} ≤ w i.val):Nat.card Ω ≤ ∑ b∈S,w b:=by
 rw [count_fibers f,← sum_coe_sort S]
 exact sum_le_sum fun i _ => h i
end Gaps.Dual
namespace Gaps.Dual
open Finset Returns
variable {R:Type} {L n:ℕ}
abbrev Layout (R:Type) (n L:ℕ):= R × Fin (n+1) ≃ Fin L
def shade {L:ℕ} (p q g:Fin L):= side p.val q.val (g.val+1)%2
def colour (s:Layout R n L) (k:ℕ) (g:Fin L):R × Fin n → ℕ:=
 fun e => if e.2.val%2=k%2 then
   shade (s (e.1,e.2.castSucc)) (s (e.1,e.2.succ)) g else 0
def initial (s:Layout R n L) (e:R × Fin n):=
 min (s (e.1,e.2.castSucc)) (s (e.1,e.2.succ))
lemma matched (s:Layout R n L) {e f:R × Fin n}
   (h:e.2.val%2=f.2.val%2) (u:initial s e=initial s f):e=f:=by
 simp only [initial,min_def] at u
 split_ifs at u
 all_goals
   have g:= s.injective u
   simp only [Prod.mk.injEq,Fin.ext_iff,Fin.val_castSucc,Fin.val_succ] at g
   exact Prod.ext g.1 (Fin.ext (by omega))
lemma new_one (s:Layout R n L) (k) (e:R × Fin n) (h:e.2.val%2=k%2) :
   colour s k (initial s e) e=1:=by
 have a:s (e.1,e.2.castSucc) ≠ s (e.1,e.2.succ):=by
   intro v
   have w:= congrArg Prod.snd (s.injective v)
   have t:e.2.val=e.2.val+1:= congrArg Fin.val w
   omega
 simp only [colour,ite_eq_left h,initial,shade,side,test,min_def]
 split_ifs <;> omega
lemma before (s:Layout R n L) (k) (e:R × Fin n) (g)
   (h:g < initial s e):colour s k g e=0:=by
 rw [initial,lt_min_iff] at h
 simp only [colour,shade,side,test]
 split_ifs <;> omega
def spread (r n k:ℕ):= r * ((n+1-k%2)/2)
def crease (n k:ℕ) (a:Fin ((n+1-k%2)/2)):Fin n:=
 ⟨2*a.val+k%2,by omega⟩
lemma crease_mod (n k:ℕ) (a):(crease n k a).val%2=k%2:=by
 simp only [crease];omega
theorem colourful [Fintype R] (s:Layout R n L) (p:0<L) (k) :
   spread (Fintype.card R) n k+1 ≤ (palette (colour s k)).card:=by
 classical
 let t:Fin L:= ⟨L-1,by omega⟩
 have dark (e):colour s k t e = 0:=by
   simp only [colour,shade,side,test,t]
   split_ifs <;> omega
 let A:= R × Fin ((n+1-k%2)/2)
 let g:A → R × Fin n:= fun e => (e.1,crease n k e.2)
 let f:A → (R × Fin n → ℕ):= fun e => colour s k (initial s (g e))
 have fresh (e:A):f e (g e)=1:= new_one _ _ _ (crease_mod _ _ _)
 have inj:Function.Injective f:=by
   intro i j h
   rcases lt_trichotomy (initial s (g i)) (initial s (g j)) with a|a|a
   · have w:= fresh j
     rw [← h] at w
     exact False.elim (zero_ne_one ((before _ k _ _ a).symm.trans w))
   · have e:= matched s ((crease_mod n k i.2).trans (crease_mod n k j.2).symm) a
     have b:(crease n k i.2).val=(crease n k j.2).val:=
       congrArg (fun t:R × Fin n => t.2.val) e
     simp only [crease] at b
     exact Prod.ext (congrArg (@Prod.fst R (Fin n)) e) (Fin.ext (by omega))
   · have w:= fresh i
     rw [h] at w
     exact False.elim (zero_ne_one ((before _ k _ _ a).symm.trans w))
 have ne:colour s k t ∉ univ.image f:=by
   intro h
   obtain ⟨i,_,e⟩:= mem_image.mp h
   have w:= fresh i
   rw [e,dark] at w
   exact zero_ne_one w
 have h:insert (colour s k t) (univ.image f) ⊆ palette (colour s k):=by
   intro x hx
   rcases mem_insert.mp hx with rfl|u
   · exact mem_image_of_mem _ (mem_univ _)
   obtain ⟨i,_,rfl⟩:= mem_image.mp u
   exact mem_image_of_mem (colour s k) (mem_univ (initial s (g i)))
 have w:= card_le_card h
 rw [card_insert_of_notMem ne,card_image_of_injective _ inj,card_univ] at w
 simpa only [A,spread,Fintype.card_prod,Fintype.card_fin] using w
end Gaps.Dual
namespace Gaps.Dual
open Finset Returns
variable {R:Type} {L n:ℕ} {s:Layout R n L} {g h:Fin L} {k:ℕ}
lemma change_iff (a b:Fin L) (lt:g<h) (w:shade a b g=shade a b h) :
   (g<a ∧ a≤h) ↔ (g<b ∧ b≤h):=by
 simp only [shade,side,test] at w
 split_ifs at w <;> omega
lemma interval (lt:g<h) (f:colour s k g=colour s k h)
   (t:colour s (k+1) g=colour s (k+1) h) (a:R) (i j:Fin (n+1)) :
   (g<s (a,i) ∧ s (a,i)≤h) ↔ (g<s (a,j) ∧ s (a,j)≤h):=by
 have p (i:Fin (n+1)):(g<s (a,0) ∧ s (a,0)≤h) ↔ (g<s (a,i) ∧ s (a,i)≤h):=by
   induction i using Fin.induction with
   | zero => rfl
   | succ i ih =>
     refine ih.trans (change_iff _ _ lt ?_)
     have b:i.val%2=k%2 ∨ i.val%2=(k+1)%2:=by omega
     rcases b with b|b
     · simpa only [colour,ite_eq_left b] using congrFun f (a,i)
     · simpa only [colour,ite_eq_left b] using congrFun t (a,i)
 exact (p i).symm.trans (p j)
def late (s:Layout R n L) (k:ℕ) (h:Fin L):Prop:=
 ∃ g<h,colour s k g=colour s k h ∧ colour s (k+1) g=colour s (k+1) h
lemma at_end (a:late s k h) (x:Fin L) (eq:(s.symm x).1=(s.symm h).1) :
   0<x.val ∧ x≤h:=by
 obtain ⟨g,lt,f,t⟩:= a
 have z:s ((s.symm h).1,(s.symm x).2)=x:=by rw [← eq,Prod.mk.eta,s.apply_symm_apply]
 have v:= interval lt f t (s.symm h).1 (s.symm h).2 (s.symm x).2
 rw [Prod.mk.eta,s.apply_symm_apply,z] at v
 have b:= v.mp ⟨lt,le_rfl⟩
 exact ⟨Nat.zero_lt_of_lt b.1,b.2⟩
end Gaps.Dual
open Finset LeapsInBounds.Folding
namespace Gaps.Dual
open Returns
variable {m n:ℕ}
abbrev Rect (m n:ℕ):= Grid (m+1) (n+1)
abbrev Root (m n:ℕ):= {s:Rect (m+1) n // (focus s).val=0}
abbrev Band (m n:ℕ):= Layout ↥(anchors m) n (reps m*(n+1))
def marks (g:Rect m n):Band m n:=
 let f:= fun x:↥(anchors m) × Fin (n+1) => (wide (kept_mem g x.1.property x.2)).choose
 Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr (by
   constructor
   · intro x y e
     have v (z:↥(anchors m) × Fin (n+1)):narrow g (f z) = g.val (z.1.val,z.2):=
       (wide (kept_mem g z.1.property z.2)).choose_spec
     have t:= congrArg (narrow g) e
     rw [v,v] at t
     have h:= g.val.injective t
     exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (@Prod.snd (Fin (m+1)) _) h)
   · rw [Fintype.card_prod,← Nat.card_eq_fintype_card,Nat.card_eq_finsetCard,
       anchors_card,Fintype.card_fin,Fintype.card_fin]))
theorem narrow_marks (g:Rect m n) (i j) :
   narrow g (marks g (i,j)) = g.val (i.val,j):=
 (wide (kept_mem g i.property j)).choose_spec
def left (s:Root m n) (j:Fin (n+1)):=
 univ.filter fun z => (narrow (base s.val) z).val < (gap s.val j).val
lemma left_mem (s:Root m n) (i j k) :
   marks (base s.val) (i,k) ∈ left s j ↔ old s.val (i.val,k)<top s.val j:=by
 simp only [left,mem_filter,mem_univ,true_and,narrow_marks,gap_lt]
 exact iff_of_eq (congrArg (· < top s.val j) (read_base s.val _))
lemma left_pos (s:Root m n) (j):0 < (left s j).card:=by
 let a:↥(anchors m):= ⟨Fin.last m,last_mem _⟩
 have e:(old s.val (a.val,0)).val=0:= s.property
 have v:= old_top s.val (a.val,0) j
 exact card_pos.mpr ⟨_,(left_mem s a j 0).mpr (by omega)⟩
def word (s:Root m n) (j:Fin (n+1)):Fin (reps m*(n+1)):=
 ⟨(left s j).card-1,by
   have lim:= (card_le_univ (left s j)).trans_eq (Fintype.card_fin _)
   have p:= left_pos s j
   omega⟩
lemma threshold (s:Root m n) (z j):z.val < (word s j).val+1 ↔ z ∈ left s j:=by
 have e:(word s j).val+1=(left s j).card:= Nat.sub_add_cancel (left_pos s j)
 rw [e,← Fin.card_Iio z]
 have mono {a b} (u:a≤b) (h:b∈left s j):a∈left s j:=
   mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt ((narrow _).monotone u) (mem_filter.mp h).2⟩
 constructor
 · intro h
   by_contra ne
   apply (card_le_card _).not_gt h
   intro a ha
   exact mem_Iio.mpr (lt_of_not_ge (fun t => ne (mono t ha)))
 intro h
 apply card_lt_card
 exact (ssubset_iff_of_subset (show Iio z ⊆ left s j from
   fun a ha => mono (mem_Iio.mp ha).le h)).mpr ⟨z,h,by simp⟩
lemma sign (s:Root m n) (i j k) :
   test (marks (base s.val) (i,k)) ((word s j).val+1) =
   test (old s.val (i.val,k)) (top s.val j):=by
 simp only [test,threshold,left_mem,Fin.lt_def]
theorem marks_walk (s:Root m n):Follows (colour (marks (base s.val))) (word s):=by
 intro j
 funext e
 obtain ⟨i,k⟩:= e
 simp only [colour,shade,side,sign]
 split
 · rename_i h
   exact same_side _ _ _ _ (fun t => old_top _ _ _ (Fin.ext t)) (fun t => old_top _ _ _ (Fin.ext t))
     (fun t => old_top _ _ _ (Fin.ext t)) (fun t => old_top _ _ _ (Fin.ext t))
     (s.val.property.2 (incl (i.val,k.castSucc)) (incl (i.val,k.succ))
       (Fin.last (m+1),j.castSucc) (Fin.last (m+1),j.succ) rfl rfl rfl rfl h)
 · rfl
end Gaps.Dual
open Finset LeapsInBounds.Folding
namespace Gaps.Dual
open Returns
variable {m n r:ℕ} {s t:Root m n}
lemma anchor_sign (a:base s.val = base t.val) (w:word s=word t)
   {i} (u:i ∈ anchors m) (k j) :
   test (old s.val (i,k)) (top s.val j)=test (old t.val (i,k)) (top t.val j):=by
 have h:= sign s ⟨i,u⟩ j k
 rw [a,w,sign] at h
 exact h.symm
lemma high_agree {p q:ℕ} {x y:Fin r → ℕ} (h:∀ j,test p (x j)=test q (y j)) :
   high p (List.ofFn x)=high q (List.ofFn y):=by
 induction r with
 | zero => simp [high]
 | succ r ih =>
   rw [List.ofFn_succ,List.ofFn_succ,high_cons,high_cons,h]
   exact congrArg (· + test q (y 0))
     (ih (x:= fun i => x i.succ) (y:= fun i => y i.succ) (fun i => h i.succ))
lemma placement (a:base s.val = base t.val) (w:word s=word t) :
   old s.val=old t.val:=by
 have keep (i) (h:i∈anchors m) (j) :
     above s.val (baseEq s.val (i,j))=above t.val (baseEq t.val (i,j)):=by
   rw [above_old,above_old]
   exact high_agree (x:= Fin.val ∘ top s.val) (y:= Fin.val ∘ top t.val) (anchor_sign a w h j)
 have all (i j) :
     above s.val (baseEq s.val (i,j))=above t.val (baseEq t.val (i,j)):=by
   exact all_above a keep i j
 funext x
 obtain ⟨i,j⟩:= x
 apply Fin.ext
 have f:= position s.val (baseEq s.val (i,j))
 have g:= position t.val (baseEq t.val (i,j))
 have b:baseEq s.val=baseEq t.val:= congrArg Subtype.val a
 rw [order,read_base,all,b] at f
 rw [order,read_base] at g
 omega
def adjacent (s:Root m n):= fun j => old s.val (Fin.last m,j)
lemma rooted_valid (s:Root m n):Valid (adjacent s) (top s.val):=by
 have eq (x):turn (focus s.val) x=x:=by
   apply Fin.ext
   simp [turn_val,Fin.le_def,s.property]
 have u:lower s.val=adjacent s:= funext fun _ => eq _
 have v:upper s.val=top s.val:= funext fun _ => eq _
 rw [← u,← v]
 exact valid_pair _
theorem decode (a:base s.val = base t.val) (w:word s=word t):s=t:=by
 have e:= placement a w
 have l:adjacent s=adjacent t:=by unfold adjacent;rw [e]
 have v:= rooted_valid t
 rw [← l] at v
 apply Subtype.ext
 apply grid_eq e
 apply (rooted_valid s).exact_order v
 · ext z
   simp only [levels,mem_image,mem_univ,true_and,top_iff,places,e]
 · unfold slots
   congr 1
   funext j
   simp only [Function.comp_apply,idx]
   congr 1
   ext i
   unfold seen
   rw [mem_filter,mem_filter]
   simp only [mem_univ,true_and,adjacent]
   have h:= anchor_sign a w (last_mem _) i j
   rw [← e] at h
   simp only [test] at h
   split_ifs at h <;> omega
end Gaps.Dual
open Finset LeapsInBounds.Folding
namespace Gaps.Dual
open Returns
variable {m d:ℕ}
def orient (i:Fin (m*d)) (s:Grid m d):Grid m d:=
 ⟨s.val.trans (turn i),by
   constructor
   · intro a b c e v w x y z h
     exact s.property.1 a b c e v w x y z ((Flags.x_rotate i _ _ _ _).mp h)
   · intro a b c e v w x y z h
     exact s.property.2 a b c e v w x y z ((Flags.x_rotate i _ _ _ _).mp h)⟩
lemma orient_inj (i:Fin (m*d)) :
   Function.Injective (orient (m:=m) (d:=d) i):=by
 intro s t h
 apply Subtype.ext
 apply Equiv.ext
 intro x
 exact (turn i).injective (congrArg (fun u:Grid m d => u.val x) h)
abbrev Pointed (q:Fin m × Fin d):= {s:Grid m d // (s.val q).val=0}
theorem rooted_count (q:Fin m × Fin d) :
   count m d = (m*d)*Nat.card (Pointed q):=by
 let f:Grid m d → Fin (m*d) × Pointed q:= fun s =>
   (s.val q,⟨orient (s.val q) s,turn_self _⟩)
 have bij:Function.Bijective f:=by
   constructor
   · intro a b h
     have e:a.val q=b.val q:= congrArg Prod.fst h
     have v:orient (a.val q) a=orient (b.val q) b:=
       congrArg (fun x => x.2.val) h
     rw [e] at v
     exact orient_inj _ v
   · rintro ⟨i,s⟩
     obtain ⟨t,ht⟩:= Finite.surjective_of_injective (orient_inj (m:=m) (d:=d) i) s.val
     have v:t.val q=i:=by
       apply (turn i).injective
       apply Fin.ext
       change ((orient i t).val q).val=_
       rw [ht,s.property,turn_self]
     exact ⟨t,Prod.ext v (Subtype.ext (show orient (t.val q) t=s.val by rwa [v]))⟩
 change Nat.card (Grid m d)=_
 rw [Nat.card_congr (Equiv.ofBijective f bij),Nat.card_prod,Nat.card_fin]
end Gaps.Dual
open Finset LeapsInBounds.Folding
namespace Gaps.Dual
open Returns
variable {m n:ℕ}
abbrev corner (m n:ℕ):Fin (m+1) × Fin (n+1):= (Fin.last m,0)
def rootedBase (s:Root m n):Pointed (corner m n):=by
 refine ⟨base s.val,?_⟩
 change (baseEq s.val (corner m n)).val=0
 by_contra h
 let z:Fin ((m+1)*(n+1)):= ⟨0,Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)⟩
 have u:z < baseEq s.val (corner m n):= Nat.pos_of_ne_zero h
 have v:= (order s.val).strictMono u
 rw [order,read_base] at v
 have z:(old s.val (corner m n)).val=0:= s.property
 omega
