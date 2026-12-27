module
public import LeapsInBounds.Proofs.Staircase.Transfer
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
set_option maxHeartbeats 2600000
set_option maxRecDepth 6000
@[expose] public section
noncomputable section
namespace Gaps.Patches.Diagram.Grove
section
open Twin Finset PowerSeries
abbrev S:= PowerSeries (Polynomial ℕ)
inductive Kind
 | red | blue | plain
open Kind
abbrev Plan:= Kind → S
def shadeOf:Kind → Hue
 | .red => cold
 | _ => some true
def credits:Kind → Bool
 | .plain => false
 | _ => true
def take (g:Bool) (u:Report):= if g && startsClosed u then 1 else 0
def mark (d a h:ℕ):S:= X^d * C (Polynomial.X^(28*a+h))
def wood (T:Plan) (r j w:ℕ):S:= T .red ^ r * T blue ^ j * T plain ^ w
variable {p t r j w:ℕ} {c:Hue}
def receipt (T:Plan) (g:Bool) (z:Pool c p t r):S:=
 mark t t (take g (showDeck z)) * wood T r (ticks z).card (p-r-(ticks z).card)
def branch (T:Plan) (g:Bool) (c:Hue):S:=by
 classical
 exact ∑ p∈range 28,∑ t∈range (28-p),∑ r∈range (p+1),
   letI:= Fintype.ofFinite (Pool c p t r)
   ∑ z:Pool c p t r,receipt T g z
def grow (T:Plan):Plan:= fun m => X * branch T (credits m) (shadeOf m)
def score (q a r b:ℕ):S →+ ℕ where
 toFun P:= ∑ h∈range (q+1),(coeff (q+a) P).coeff (28*a+h) * toll q r b h
 map_zero':=by simp
 map_add' P Q:=by simp only [map_add,Polynomial.coeff_add,add_mul,sum_add_distrib]
lemma read_mark {q a r b h:ℕ} (u:h≤q) :
   toll q r b h ≤ score q a r b (mark (q+a) a h):=by
 change _ ≤ ∑ i∈range (q+1),(coeff (q+a) (mark (q+a) a h)).coeff (28*a+i)*toll q r b i
 refine le_trans ?_ (single_le_sum (f:=fun i =>
   (coeff (q+a) (mark (q+a) a h)).coeff (28*a+i)*toll q r b i)
   (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le u)))
 rw [mark,coeff_mul_C,coeff_X_pow_self,one_mul,Polynomial.coeff_X_pow,ite_eq_left rfl,one_mul]
lemma mark_add (d a h e b i:ℕ) :
   mark d a h * mark e b i = mark (d+e) (a+b) (h+i):=by
 simp only [mark,show 28*(a+b)+(h+i)=28*a+h+(28*b+i) by omega,pow_add,map_mul]
 ac_rfl
lemma mark_zero:mark 0 0 0=1:=by simp [mark]
lemma mark_x:mark 1 0 0=X:=by simp [mark]
lemma wood_add (T:Plan) (r j w l k h:ℕ) :
   wood T r j w * wood T l k h=wood T (r+l) (j+k) (w+h):=by
 simp only [wood,pow_add]
 ac_rfl
section
variable {n:ℕ} {P Q U V:S} {T W:Plan}
def Same (n:ℕ) (P Q:S):= ∀ i<n,coeff i P=coeff i Q
def Approx (n:ℕ) (T W:Plan):= ∀ m,Same n (T m) (W m)
lemma Same.refl (n) (P:S):Same n P P:= fun _ _ => rfl
lemma Same.mul (a:Same n P Q) (b:Same n U V):Same n (P*U) (Q*V):=by
 intro i hi
 rw [coeff_mul,coeff_mul]
 refine sum_congr rfl fun x hx => ?_
 have y:x.1+x.2=i:= mem_antidiagonal.mp hx
 rw [a _ (by omega),b _ (by omega)]
lemma Same.pow (a:Same n P Q) (k:ℕ):Same n (P^k) (Q^k):=by
 induction k with
 | zero => simp only [pow_zero]; exact Same.refl _ _
 | succ k ih => rw [pow_succ,pow_succ]; exact ih.mul a
lemma same_sum {α:Type} (s:Finset α) {f g:α → S}
   (h:∀ i∈s,Same n (f i) (g i)):Same n (∑ i∈s,f i) (∑ i∈s,g i):=by
 intro i hi
 rw [map_sum,map_sum]
 exact sum_congr rfl fun x hx => h _ hx i hi
lemma Approx.step (h:Approx n T W):Approx (n+1) (grow T) (grow W):=by
 intro m i hi
 rw [grow,grow]
 cases i with
 | zero => rw [coeff_zero_X_mul,coeff_zero_X_mul]
 | succ i =>
   rw [coeff_succ_X_mul,coeff_succ_X_mul]
   suffices Same n (branch T (credits m) (shadeOf m)) (branch W (credits m) (shadeOf m)) from
     this i (by omega)
   unfold branch
   refine same_sum _ fun p _ => same_sum _ fun t _ => same_sum _ fun l _ => same_sum _ fun z _ => ?_
   exact (Same.refl _ _).mul ((((h .red).pow l).mul ((h blue).pow _)).mul ((h plain).pow _))
def generation:ℕ → Plan
 | 0 => fun _ => 0
 | n+1 => grow (generation n)
lemma stable {s t:ℕ} (a:n≤s) (b:n≤t):Approx n (generation s) (generation t):=by
 induction n generalizing s t with
 | zero => exact fun _ _ h => False.elim ((Nat.not_lt_zero _) h)
 | succ n ih =>
   cases s with
   | zero => omega
   | succ s =>
     cases t with
     | zero => omega
     | succ t => exact (ih (s:=s) (t:=t) (by omega) (by omega)).step
def forest:Plan:= fun m => PowerSeries.mk fun i => coeff i (generation (i+1) m)
lemma fixed:forest=grow forest:=by
 funext m
 apply PowerSeries.ext
 intro i
 have h:Approx i (generation i) forest:=by
   intro u j hj
   rw [forest,coeff_mk]
   exact stable (n:=j+1) (by omega) (le_refl _) u j (by omega)
 refine Eq.trans ?_ (h.step m i (by omega))
 rw [forest,coeff_mk]
 rfl
end
end
section
open Finset Twin
variable {N k l n s r j w h p t b:ℕ} {d e:Diagram N} {x:Fin N} {m:Kind}
def reds (d:Diagram N):= d.first.filter (fun x => d.red x=true)
def nr (d:Diagram N) (k:ℕ):= (d.waiting k (reds d)).card
lemma rsub (d:Diagram N):reds d ⊆ d.first:= filter_subset _ _
lemma raisedR (d:Diagram N) (k:ℕ):(reds d).filter (fun i => d.tag i=k)=d.warm k:=by
 ext
 simp [reds,warm,raised,and_assoc,and_left_comm,and_comm]
lemma beginR (d:Diagram N):nr d 1=(d.warm 0).card:=
 (d.first_in _ (rsub d)).trans (congrArg card (raisedR d _))
lemma stepR (u:x∈d.first) (z:d.number x=k) :
   nr d (k+1)+(if d.red x then 1 else 0)=nr d k + (d.warm k).card:=by
 have a:= d.balance _ (rsub d) u
 rw [z,raisedR] at a
 simpa only [nr,reds,mem_filter,u,true_and] using a
lemma red_here (u:x∈d.first) (z:d.number x=k) (a:d.red x=true):1≤nr d k:=by
 rw [← z]
 exact card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_filter.mpr ⟨u,a⟩,(mem_filter.mp (d.next_here u)).2⟩⟩
lemma extra (u:x∈d.first) (z:d.number x=k) (a:d.red x=false) (b:d.flagged x) :
   nr d k < d.line k:=by
 rw [← z]
 refine card_lt_card ⟨?_,?_⟩
 · intro y hy
   obtain ⟨v,t⟩:= mem_filter.mp hy
   exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp v).1,Or.inl (mem_filter.mp v).2⟩,t⟩
 intro q
 have w:x∈d.waiting (d.number x) d.chosen:=by
   rw [d.waiting_flags]
   exact mem_filter.mpr ⟨d.next_here u,b⟩
 have f:= (mem_filter.mp (mem_filter.mp (q w)).1).2
 exact Bool.false_ne_true (a.symm.trans f)
def R:Kind → ℕ | .red => 1 | _ => 0
def B:Kind → ℕ | .blue => 1 | _ => 0
def U:Kind → ℕ | .plain => 1 | _ => 0
def warmType:Kind → Bool | .red => true | _ => false
lemma one (m:Kind):R m+B m+U m=1:=by cases m <;> rfl
structure State (d:Diagram N) (k l n s r j w h:ℕ):Prop extends d.Remaining k l n s where
 size:d.inLine k=r+j+w
 countR:nr d k=r
 reserve:r+j≤d.line k
 paid:h≤d.past k
structure Pull (d:Diagram N) (x:Fin N) (k:ℕ) (m:Kind) (j:ℕ):Prop where
 seen:x∈d.first
 rank:d.number x=k
 hot:d.red x=warmType m
 grant:credits m=true → d.flagged x
 loose:m=.plain → d.flagged x → j=0
lemma Pull.move (a:Pull d x k m j) (q:d.Before e k):Pull e x k m j:=by
 obtain ⟨f,n,h⟩:= q.first a.seen a.rank
 have i:= q.promised a.seen a.rank
 exact ⟨f,n,h.symm.trans a.hot,fun b => i.mp (a.grant b),fun b v => a.loose b (i.mpr v)⟩
lemma Pull.front (a:Pull d x k m j):d.Front k (shadeOf m):=by
 refine .inr ⟨x,a.seen,a.rank,?_⟩
 rw [a.hot]
 cases m <;> rfl
lemma State.peel (f:State d k (l+1) n s r j w h) (pos:0<k) :
   ∃ x m r' j' w',r=r'+R m ∧ j=j'+B m ∧ w=w'+U m ∧ Pull d x k m j':=by
 have g:= f.groups
 obtain ⟨x,hx,u⟩:= d.realize pos (by omega:k≤d.first.card)
 by_cases a:d.red x=true
 · have m:= red_here hx u a
   rw [f.countR] at m
   exact ⟨x,.red,r-1,j,w,by change r=r-1+1;omega,rfl,rfl,⟨hx,u,a,fun _ => Or.inl a,by simp⟩⟩
 have blue:= Bool.eq_false_iff.mpr a
 by_cases z:d.flagged x
 · by_cases y:j=0
   · have b:= extra hx u blue z
     have c:= d.line_le k
     rw [f.countR] at b
     rw [f.size] at c
     exact ⟨x,.plain,r,j,w-1,rfl,rfl,by change w=w-1+1;omega,⟨hx,u,blue,by simp [credits],fun _ _ => y⟩⟩
   exact ⟨x,.blue,r,j-1,w,rfl,by change j=j-1+1;omega,rfl,⟨hx,u,blue,fun _ => z,by simp⟩⟩
 have c:= (d.access hx).2
 rw [u,request,ite_eq_right z,f.size] at c
 have b:= f.reserve
 exact ⟨x,.plain,r,j,w-1,rfl,rfl,by change w=w-1+1;omega,⟨hx,u,blue,by simp [credits],fun _ t => (z t).elim⟩⟩
lemma Pull.room (a:Pull d x k m j)
   (f:State d k (l+1) n s (r+R m) (j+B m) (w+U m) h) :
   r+j+d.request x≤d.line k:=by
 have v:= f.reserve
 rw [request]
 by_cases u:d.flagged x
 · rw [ite_eq_left u]
   by_cases y:m=.plain
   · have b:= extra a.seen a.rank (a.hot.trans (by rw [y];rfl)) u
     rw [f.countR,y] at b
     rw [a.loose y u]
     change r+0<d.line k at b
     omega
   cases m <;> simp only [R,B] at v <;> first | contradiction | omega
 rw [ite_eq_right u]
 omega
lemma Pull.reward (a:Pull d x k m j) :
   d.past k + take (credits m) (d.record k) ≤ d.past (k+1):=by
 have p:= d.written_step _ d.awarded_first a.seen
 rw [a.rank] at p
 rw [past,past,p,take]
 split
 next h =>
   obtain ⟨i,z⟩:= Bool.and_eq_true _ _ |>.mp h
   have v:x∈d.awarded:= mem_filter.mpr ⟨mem_filter.mpr ⟨a.seen,a.grant i⟩,by rwa [a.rank]⟩
   rw [ite_eq_left v]
 omega
end
section
open Twin Finset
variable {N k l n s r j w h p t b:ℕ} {d:Diagram N} {x:Fin N} {m:Kind} {c:Hue}
structure Shown (d:Diagram N) (k:ℕ) (z:Pool c p t b):Prop where
 opened:(d.raised k).card=p
 stops:(d.leaves k).card=t
 active:(d.warm k).card=b
 word:d.record k=showDeck z
lemma Shown.promises {z:Pool c p t b} (y:Shown d k z) (f:d.Front k c) :
   b+(ticks z).card≤(d.prospects k).card ∧ b+(ticks z).card≤p:=by
 obtain ⟨u,v⟩:= f.flags y.opened y.stops y.active
 rw [y.word] at u
 have a:= (Nat.add_le_add_left (tick_bound (p:=p) (t:=t) (r:=b) rfl z) b).trans u
 exact ⟨a,a.trans v⟩
lemma State.step (y:State d k (l+1) n s (r+R m) (j+B m) (w+U m) h) (f:Pull d x k m j)
   {z:Pool (shadeOf m) p t b} (v:Shown d k z) :
   State d (k+1) l (n-p) (s-t) (r+b) (j+(ticks z).card) (w+(p-b-(ticks z).card))
     (h+take (credits m) (showDeck z)):=by
 obtain ⟨a,g⟩:= v.promises f.front
 refine ⟨y.toRemaining.move v.opened v.stops,?_,?_,?_,?_⟩
 · have u:= d.change_all f.seen
   rw [f.rank,y.size,v.opened] at u
   have s:= one m
   omega
 · have u:= stepR f.seen f.rank
   rw [f.hot,y.countR,v.active,show (if warmType m then 1 else 0)=R m by cases m <;> rfl] at u
   omega
 · have u:= d.delta f.seen
   rw [f.rank] at u
   have q:= f.room y
   omega
 rw [← v.word]
 exact (Nat.add_le_add_right y.paid _).trans f.reward
lemma initial (y:d.Remaining 0 (l+1) l s) {z:Pool none p t b} (v:Shown d 0 z) :
   State d 1 l (l-p) (s-t) b (ticks z).card (p-b-(ticks z).card) 0:=by
 have f:d.Front 0 none:= .inl ⟨rfl,rfl⟩
 obtain ⟨a,g⟩:= v.promises f
 refine ⟨y.move v.opened v.stops,?_,?_,?_,Nat.zero_le _⟩
 · rw [d.line_one,v.opened];omega
 · rw [beginR,v.active]
 rwa [d.start_flags]
lemma State.over (f:State d k 0 n s r j w h) :
   k=d.first.card+1 ∧ s=0 ∧ r=0 ∧ j=0 ∧ w=0 ∧ h≤d.awarded.card:=by
 have a:k=d.first.card+1:=by have:= f.groups;omega
 have b:= f.single
 rw [unused,a,after_last] at b
 have v:d.inLine k=0:=by
   rw [inLine,card_eq_zero]
   apply eq_empty_of_forall_notMem
   intro x hx
   have y:= (mem_filter.mp hx).2.2
   have z:= d.number_le x
   omega
 rw [f.size] at v
 have e:= f.paid
 rw [past,a,all_written] at e
 exact ⟨a,b.symm,by omega,by omega,by omega,e⟩
lemma open_one (m:Kind):wood forest (R m) (B m) (U m)=forest m:=by
 cases m <;> simp [wood,R,B,U]
lemma pay (m:Kind) (D a h r j w:ℕ) :
   mark D a h * wood forest (r+R m) (j+B m) (w+U m) =
   mark (D+1) a h * wood forest r j w * branch forest (credits m) (shadeOf m):=by
 have f:forest m=grow forest m:= congrFun fixed m
 have y:mark (D+1) a h=mark D a h*mark 1 0 0:=by
   simp only [mark_add,add_zero]
 rw [← wood_add,open_one,f,grow,← mark_x,y]
 ac_rfl
lemma put (D a h r j w:ℕ) (g:Bool) (z:Pool c p t b) :
   mark D a h * wood forest r j w * receipt forest g z =
   mark (D+t) (a+t) (h+take g (showDeck z)) *
     wood forest (r+b) (j+(ticks z).card) (w+(p-b-(ticks z).card)):=by
 rw [receipt,← mark_add,← wood_add]
 ac_rfl
end
section
open Twin Finset
variable {N k l n s r j w h p t b q a u:ℕ} {c:Hue}
variable {α:Type} {d:α → Diagram N} {A:Finset α}
lemma split_bill (g:Bool) (P:S) (v:S →+ ℕ) (same:Reads d A k)
   (f:∀ i∈A,(d i).Front k c) (rem:∀ i∈A,(d i).Remaining k (l+1) n s) (size:n+s≤27)
   (next:∀ p t r,∀ z:Pool c p t r,p≤n → t≤s → ∀ D ⊆ A,
     Reads d D (k+1) → (∀ i∈D,Shown (d i) k z) → D.card≤v (P*receipt forest g z)) :
   A.card ≤ v (P * branch forest g c):=by
 classical
 rw [branch,mul_sum,map_sum,← Nat.mul_one A.card]
 refine partition_sum A _ (fun i => ((d i).raised k).card) _ _ ?_ ?_
 · intro i hi
   have j:= (rem i hi).full
   rw [raises] at j
   exact mem_range.mpr (by omega)
 intro p _ L sL ep
 rw [mul_sum,map_sum]
 refine partition_sum L _ (fun i => ((d i).leaves k).card) _ _ ?_ ?_
 · intro i hi
   have j:= (rem i (sL hi)).single
   have y:= (rem i (sL hi)).full
   rw [uses] at j
   rw [raises,ep i hi] at y
   exact mem_range.mpr (by omega)
 intro t _ M sM et
 rw [mul_sum,map_sum]
 refine partition_sum M _ (fun i => ((d i).warm k).card) _ _ ?_ ?_
 · intro i hi
   exact mem_range.mpr (Nat.lt_succ_of_le (((d i).warm_le k).trans_eq (ep i (sM hi))))
 intro r _ H sH er
 have sub:= (sH.trans sM).trans sL
 let:= Fintype.ofFinite (Pool c p t r)
 rw [mul_sum,map_sum]
 refine partition_code H (fun i => (d i).record k) (fun z:Pool c p t r => showDeck z)
   (fun z => v (P*receipt forest g z)) 1 ?_ ?_
 · exact fun i hi => (f _ (sub hi)).encode (ep _ (sM (sH hi))) (er _ hi) (et _ (sH hi))
 intro z D sD word
 rw [Nat.mul_one]
 by_cases ne:D.Nonempty
 swap
 · rw [not_nonempty_iff_eq_empty.mp ne,card_empty];exact Nat.zero_le _
 obtain ⟨i,hi⟩:= ne
 have f₀:= (rem i (sub (sD hi))).full
 have t₀:= (rem i (sub (sD hi))).single
 rw [raises,ep _ (sM (sH (sD hi)))] at f₀
 rw [uses,et _ (sH (sD hi))] at t₀
 refine next _ _ _ z (by omega) (by omega) D (sD.trans sub) ?_ ?_
 · exact fun i hi j hj =>
     (same _ (sub (sD hi)) _ (sub (sD hj))).extend ((word i hi).trans (word j hj).symm)
 exact fun j hj => ⟨ep _ (sM (sH (sD hj))),et _ (sH (sD hj)),er _ (sD hj),word _ hj⟩
def EndPrice (d:α → Diagram N) (A:Finset α) (q u b:ℕ):=
 ∀ X:Diagram N,∀ D ⊆ A,(∀ i∈D,d i=X) → ∀ h≤X.awarded.card,D.card≤toll q u b h
lemma complete {δ γ:ℕ} (same:Reads d A k)
   (last:EndPrice d A q u b) (pos:0<k)
   (fit:∀ i∈A,State (d i) k l n s r j w h)
   (full:∀ i∈A,(d i).first.card=q)
   (cap:n+s≤27) (len:δ+l+s=q+a) (spent:γ+s=a) :
   A.card≤score q a u b (mark δ γ h * wood forest r j w):=by
 induction l generalizing A k n s r j w h δ γ with
 | zero =>
   by_cases ne:A.Nonempty
   swap
   · rw [not_nonempty_iff_eq_empty.mp ne,card_empty];exact Nat.zero_le _
   obtain ⟨i,hi⟩:= ne
   obtain ⟨t,s₀,r₀,j₀,w₀,v⟩:= (fit i hi).over
   have equal (y) (hy:y∈A):d y=d i:=by
     have g:= same i hi y hy
     rw [t] at g
     exact g.inject.symm
   have a₀:= (card_le_card (d i).awarded_first).trans_eq (full _ hi)
   rw [r₀,j₀,w₀,show δ=q+a by omega,show γ=a by omega,wood,pow_zero,pow_zero,pow_zero,
     one_mul,one_mul,mul_one]
   exact (last _ A (Subset.refl _) equal h v).trans (read_mark (v.trans a₀))
 | succ l ih =>
   by_cases ne:A.Nonempty
   swap
   · rw [not_nonempty_iff_eq_empty.mp ne,card_empty];exact Nat.zero_le _
   obtain ⟨i,hi⟩:= ne
   obtain ⟨x,m,r',j',w',rfl,rfl,rfl,ticket⟩:= (fit i hi).peel pos
   have pull (y) (hy:y∈A):= ticket.move (same i hi y hy)
   rw [pay]
   refine split_bill _ _ _ same (fun y hy => (pull y hy).front)
     (fun y hy => (fit y hy).toRemaining) cap ?_
   intro p t f z hp ht D sub before words
   rw [put]
   exact ih before (fun X L sL => last X L (sL.trans sub)) (by omega)
     (fun y hy => (fit y (sub hy)).step (pull y (sub hy)) (words y hy))
     (fun y hy => full y (sub hy)) (by omega) (by omega) (by omega)
def tree:= branch forest false none
lemma root (last:EndPrice d A q u b) (size:q+a≤27)
   (full:∀ i∈A,(d i).first.card=q) (miss:∀ i∈A,(d i).singles.card=a) :
   A.card≤score q a u b tree:=by
 have rem (y) (hy:y∈A):= Remaining.start (full y hy) (miss y hy)
 have same:Reads d A 0:= fun _ _ _ _ i hi => False.elim ((Nat.not_lt_zero i) hi)
 rw [tree,← one_mul (branch _ _ _)]
 refine split_bill _ _ _ same (fun _ _ => Or.inl ⟨rfl,rfl⟩) rem size ?_
 intro p t r z hp ht D sub g word
 rw [one_mul,receipt,show take false (showDeck z)=0 by simp [take]]
 exact complete g (fun X L sL => last X L (sL.trans sub)) (by omega)
   (fun y hy => initial (rem y (sub hy)) (word y hy)) (fun y hy => full y (sub hy))
   (by omega) (by omega) (by omega)
theorem tree_bound {K:ℕ} (size:N=2*K) (half:K-b=2*u) (cap:(K-a)/2+a≤27) :
   Nat.card (Survive N a b) ≤ score ((K-a)/2) a u b tree:=by
 classical
 let:= Fintype.ofFinite (Survive N a b)
 rw [Nat.card_eq_fintype_card,← card_univ]
 refine root (d:=@front N a b) ?_ cap (fun i _ => (first_totals size i).1)
   (fun i _ => (first_totals size i).2.1)
 intro X D _ matchX h v
 obtain ⟨H,sH,y⟩:= exists_subset_card_eq v
 rw [← y]
 exact slice size half X (fun i hi => X.ready2 i (sH hi)) D matchX
