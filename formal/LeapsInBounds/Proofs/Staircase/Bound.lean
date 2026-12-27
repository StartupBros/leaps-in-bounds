module
public import LeapsInBounds.Proofs.Staircase.Bill
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
set_option exponentiation.threshold 1500
@[expose] public section
noncomputable section
namespace Gaps.Patches.Diagram.Grove
section
open Finset PowerSeries Twin
section
variable {P Q:PS} {d L:ℕ}
def norm (L d:ℕ) (P:PS):= ∑ i∈range (d+1),coeff i P * L^(d-i)
lemma norm_add (L d:ℕ) (P Q:PS):norm L d (P+Q)=norm L d P+norm L d Q:=by
 simp only [norm,map_add,add_mul,sum_add_distrib]
lemma norm_scale (L d u:ℕ) (P:PS):norm L d (C u*P)=u*norm L d P:=by
 simp only [norm,coeff_C_mul,mul_sum,mul_assoc]
lemma norm_C (L d u:ℕ):norm L d (C u)=u*L^d:=by
 rw [norm,sum_range_succ']
 simp only [coeff_C]
 simp
lemma norm_shift (L d:ℕ) (P:PS):norm L (d+1) (X*P)=norm L d P:=by
 rw [norm,sum_range_succ',coeff_zero_X_mul,zero_mul,add_zero]
 exact sum_congr rfl fun i _ => by rw [coeff_succ_X_mul,Nat.add_sub_add_right]
lemma norm_more (L d:ℕ) (P:PS):norm L d P*L≤norm L (d+1) P:=by
 rw [norm,norm,sum_range_succ (n:=d+1),sum_mul]
 refine (le_of_eq ?_).trans (Nat.le_add_right _ _)
 refine sum_congr rfl fun i hi => ?_
 rw [mem_range] at hi
 rw [mul_assoc,← pow_succ,show d-i+1=d+1-i by omega]
lemma norm_mul (L d:ℕ) (P Q:PS):norm L d (P*Q)*L^d ≤ norm L d P*norm L d Q:=by
 induction d generalizing P with
 | zero => simp [norm]
 | succ d ih =>
   let T:= PowerSeries.mk fun i => coeff (i+1) P
   have j:norm L d (T*Q) * L^(d+1) ≤ norm L d T*norm L (d+1) Q:=by
     rw [pow_succ,← mul_assoc]
     exact (Nat.mul_le_mul_right _ (ih T)).trans (by
       rw [mul_assoc];exact Nat.mul_le_mul_left _ (norm_more L d Q))
   have a:P=X*T+C (constantCoeff P):= eq_X_mul_shift_add_const P
   rw [a,add_mul,mul_assoc,norm_add,norm_shift,norm_scale,norm_add,norm_C,norm_shift,add_mul,add_mul]
   exact Nat.add_le_add j (le_of_eq (by ac_rfl))
lemma norm_sum {α:Type} (L d:ℕ) (F:Finset α) (g:α → PS) :
   norm L d (∑ i∈F,g i)=∑ i∈F,norm L d (g i):=by
 simp only [norm,map_sum,sum_mul]
 rw [sum_comm]
lemma norm_mark {t:ℕ} (v:t≤27) (L b:ℕ) :
   norm L 27 (X^t*C b)=b*L^(27-t):=by
 simp only [norm,coeff_mul_C,coeff_X_pow]
 rw [sum_eq_single_of_mem t (mem_range.mpr (by omega))]
 · rw [ite_eq_left rfl,one_mul]
 exact fun j _ hj => by rw [ite_eq_right hj,zero_mul,zero_mul]
end
def scale (a:ℕ):= 40*(a+1)^28
def size (a:ℕ) (P:S):= norm (scale a) 27 (atZ a P)
lemma scale_pos (a:ℕ):0<scale a:= Nat.mul_pos (by decide) (Nat.pow_pos (by omega))
def Fits (a:ℕ) (P:S) (i j:ℕ):= size a P*j ≤ i*scale a^27
variable {P Q:S} {a i j u v:ℕ}
lemma size_mul (a:ℕ) (P Q:S) :
   size a (P*Q)*scale a^27 ≤ size a P*size a Q:=by
 rw [size,map_mul]
 exact norm_mul _ _ _ _
end
section
open Finset PowerSeries Twin
variable {P Q:S} {a i j u v:ℕ}
lemma product_bound {Z A P Q:ℕ} (pos:0<A) (bound:Z*A≤P*Q)
   (f:P*j ≤ i*A) (g:Q*v≤u*A):Z*(j*v) ≤ i*u*A:=by
 apply Nat.le_of_mul_le_mul_right _ pos
 rw [mul_right_comm Z]
 refine le_trans (Nat.mul_le_mul_right _ bound) ?_
 rw [mul_mul_mul_comm P Q]
 exact (Nat.mul_le_mul f g).trans_eq (by ac_rfl)
lemma Fits.mul (h:Fits a P i j) (g:Fits a Q u v):Fits a (P*Q) (i*u) (j*v):=
 product_bound (Nat.pow_pos (n:=27) (scale_pos a)) (size_mul a P Q) h g
lemma size_one (a:ℕ):size a 1=scale a^27:=by
 rw [size,map_one]
 have u:= norm_C (scale a) 27 1
 rw [map_one,one_mul] at u
 exact u
lemma Fits.pow (h:Fits a P i j) (k:ℕ):Fits a (P^k) (i^k) (j^k):=by
 induction k with
 | zero => rw [pow_zero,pow_zero,pow_zero,Fits,size_one,mul_one,one_mul]
 | succ k ih => rw [pow_succ,pow_succ,pow_succ];exact ih.mul h
lemma size_sum {α:Type} (a:ℕ) (F:Finset α) (g:α → S) :
   size a (∑ i∈F,g i)=∑ i∈F,size a (g i):=by
 rw [size,map_sum,norm_sum];rfl
lemma fits_mark {t:ℕ} (v:t≤27) (a h:ℕ) :
   Fits a (mark t t h) ((a+1)^h) (40^t):=by
 rw [Fits,size,mark_at,norm_mark v,pow_add]
 refine le_of_eq ?_
 conv_rhs =>
   rw [show 27=t+(27-t) by omega,pow_add,show scale a^t=40^t*(a+1)^(28*t) by rw [scale,mul_pow,pow_mul]]
 simp only [mul_comm,mul_left_comm,mul_assoc]
end
section
open Finset PowerSeries Twin Audit
def testK (c:Hue):= total 28 fun p => total (28-p) fun t => total (p+1) fun r =>
 (choose (2*(p+t)+present c) (2*(r+t)+hot c) *
   (cat (r+t+hot c)*choose (r+t) t*cat (p-r+cool c))) * 2^p * 40^(27-p-t)
lemma upper_none:testK none≤2*40^27:=by decide +kernel
lemma upper_cold:testK (some false)≤2*40^27:=by decide +kernel
lemma upper_hot:testK (some true)≤2*40^27:=by decide +kernel
lemma budget (c:Hue) :
   (∑ p∈range 28,∑ t∈range (28-p),∑ r∈range (p+1),
     entry c p t r * 2^p * 40^(27-p-t)) ≤ 2 * 40^27:=by
 have u:testK c≤2*40^27:=by
   rcases c with _|(_|_)
   · exact upper_none
   · exact upper_cold
   exact upper_hot
 simpa only [testK,total_eq,choose_eq,cat_eq,entry] using u
end
section
open Finset PowerSeries Twin
variable {a p t r j w:ℕ} {c:Hue} {T:Plan}
def Safe (a:ℕ) (T:Plan):Prop:= ∀ m,Fits a (T m) 2 40
def amp (a:ℕ) (f:Bool):= if f then a+1 else 1
lemma Safe.wood (h:Safe a T) (r j w:ℕ) :
   Fits a (Grove.wood T r j w) (2^(r+j+w)) (40^(r+j+w)):=by
 have v:= (((h .red).pow r).mul ((h .blue).pow j)).mul ((h .plain).pow w)
 simp only [pow_add]
 exact v
lemma factor (a:ℕ) (g:Bool) (z:Report):(a+1)^take g z≤amp a g:=by
 cases g <;> cases h:startsClosed z <;> simp [take,amp,h]
lemma Safe.receipt (h:Safe a T) (g:Bool) (z:Pool c p t r) (l:r≤p) (v:t≤27) :
   Fits a (Grove.receipt T g z) (amp a g*2^p) (40^(p+t)):=by
 have u:= q_ticks l z
 have y:= (fits_mark v a (take g (showDeck z))).mul (h.wood r (ticks z).card (p-r-(ticks z).card))
 rw [show r+(ticks z).card+(p-r-(ticks z).card)=p by omega,← pow_add,add_comm t p] at y
 exact y.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (factor _ _ _)))
lemma term_bound {P:S} {k:ℕ} (v:p+t≤27) (f:Fits a P (k*2^p) (40^(p+t))) :
   size a P*40^27 ≤ k*(2^p*40^(27-p-t))*scale a^27:=by
 have hb:40^27=40^(p+t)*40^(27-p-t):=by rw [← pow_add,show p+t+(27-p-t)=27 by omega]
 rw [hb,← mul_assoc]
 unfold Fits at f
 have q:= Nat.mul_le_mul_right (40^(27-p-t)) f
 rw [mul_right_comm (k*2^p),mul_assoc k] at q
 exact q
lemma Safe.nominal (h:Safe a T) (g:Bool) (c:Hue) :
   size a (branch T g c)≤amp a g*2*scale a^27:=by
 classical
 apply Nat.le_of_mul_le_mul_right _ (by decide:0<40^27)
 have endcap:= Nat.mul_le_mul_right (scale a^27) (Nat.mul_le_mul_left (amp a g) (budget c))
 rw [← mul_assoc (amp a g) 2,mul_right_comm (amp a g*2)] at endcap
 refine le_trans ?_ endcap
 simp only [branch,size_sum,mul_sum,sum_mul]
 refine sum_le_sum fun p hp => sum_le_sum fun t ht => sum_le_sum fun r hr => ?_
 rw [mem_range] at hp ht hr
 let:= Fintype.ofFinite (Pool c p t r)
 have y:r≤p:=by omega
 have bound:= sum_le_sum (s:=(univ:Finset (Pool c p t r))) fun z _ =>
   term_bound (by omega:p+t≤27) (h.receipt g z y (by omega))
 refine bound.trans_eq ?_
 rw [sum_const,card_univ,← Nat.card_eq_fintype_card,deck_count (p:=p) (r:=r) (s:=t) rfl y,smul_eq_mul]
 simp only [mul_comm,mul_left_comm,mul_assoc]
lemma Safe.step (h:Safe a T):Safe a (grow T):=by
 intro m
 let P:= branch T (credits m) (shadeOf m)
 have y:= h.nominal (credits m) (shadeOf m)
 have cap:amp a (credits m) ≤ (a+1)^28:=by
   have l:a+1≤(a+1)^28:=by
     rw [show 28=27+1 by rfl,pow_succ']
     exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
   cases credits m <;> simp only [amp,ite_true,ite_eq_right Bool.false_ne_true] <;> omega
 have big:size a P ≤ (a+1)^28*2*scale a^27:=
   y.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ cap))
 have shift:size a (X*P)*scale a≤size a P:=by
   rw [size,size,map_mul,atZ,PowerSeries.map_X,norm_shift]
   exact norm_more _ 26 _
 change size a (X*P)*40 ≤ 2*scale a^27
 apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=28) (show 0<a+1 by omega))
 rw [mul_assoc,← scale]
 have f:= shift.trans big
 rw [mul_assoc ((a+1)^28),mul_comm ((a+1)^28)] at f
 exact f
lemma safe (a:ℕ):Safe a forest:=by
 have g (n:ℕ):Safe a (generation n):=by
   induction n with
   | zero =>
     intro m
     rw [generation,Fits,size,map_zero]
     simp [norm]
   | succ n ih => exact ih.step
 intro m
 have h:Same 28 (generation 28 m) (forest m):=by
   intro i hi
   rw [forest,coeff_mk]
   exact stable (n:=i+1) (by omega) (le_refl _) m i (by omega)
 have e:size a (generation 28 m)=size a (forest m):=by
   rw [size,size,norm,norm]
   refine sum_congr rfl fun i hi => ?_
   rw [mem_range] at hi
   rw [atZ,PowerSeries.coeff_map,PowerSeries.coeff_map,h i hi]
 rw [Fits,← e]
 exact g 28 m
lemma guarded (a:ℕ):size a tree≤2*scale a^27:=by
 have h:= (safe a).nominal false none
 rw [show amp a false=1 by rfl,one_mul] at h
 exact h
end
section
open Finset PowerSeries
lemma isolate_digit {n b:ℕ} {f:ℕ → ℕ} (u:∀ i<n,f i<b) (j:ℕ) :
   ((∑ i∈range n,f i*b^i)/b^j)%b = if j<n then f j else 0:=by
 induction n generalizing f j with
 | zero => simp
 | succ n ih =>
   have v:= u 0 (by omega)
   have y:= Nat.zero_lt_of_lt v
   have e:(∑ i∈range (n+1),f i*b^i) =
       f 0+b*(∑ i∈range n,f (i+1)*b^i):=by
     rw [sum_range_succ',pow_zero,mul_one,add_comm,mul_sum]
     exact congrArg (f 0+·) (sum_congr rfl fun i _ => by rw [pow_succ',mul_left_comm])
   rw [e]
   cases j with
   | zero => simp [Nat.mod_eq_of_lt v]
   | succ j =>
     rw [pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ y,Nat.div_eq_of_lt v,
       zero_add,ih (f:=fun i => f (i+1)) (fun i hi => u _ (by omega))]
     simp only [Nat.succ_lt_succ_iff]
lemma read_poly {b:ℕ} (P:Polynomial ℕ) (h:Polynomial.eval 1 P<b) (j:ℕ) :
   (Polynomial.eval b P/b^j)%b=P.coeff j:=by
 rw [Polynomial.eval_eq_sum_range] at h ⊢
 simp only [one_pow,mul_one] at h
 have q (i) (hi:i<P.natDegree+1):P.coeff i<b:=
   lt_of_le_of_lt (single_le_sum (f:=P.coeff) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)) h
 rw [isolate_digit q]
 split
 · rfl
 exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
end
section
open Finset PowerSeries
lemma sum_mass (a:ℕ) (P:S):(∑ i∈range 28,coeff i (atZ a P)) ≤ size a P:=by
 rw [size,norm]
 refine sum_le_sum fun i _ => ?_
 exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (scale_pos a))
lemma whole {Y:PS} {b:ℕ} (eq:(∑ i∈range 28,coeff i Y)<b) :
   word b Y<b^28:=by
 have v:= Nat.zero_lt_of_lt eq
 rw [word,show b^28=b*b^27 by rw [← pow_succ']]
 have u:= Nat.mul_lt_mul_of_pos_right eq (Nat.pow_pos (n:=27) v)
 rw [sum_mul] at u
 refine lt_of_le_of_lt (sum_le_sum ?_) u
 intro i hi
 rw [mem_range] at hi
 exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right v (by omega))
lemma read_word {Y:PS} {b:ℕ} (eq:(∑ i∈range 28,coeff i Y)<b) (i:ℕ) (h:i<28) :
   (word b Y / b^i)%b=coeff i Y:=by
 have s (j) (v:j<28):coeff j Y<b:=
   lt_of_le_of_lt (single_le_sum (f:=fun j => coeff j Y) (fun _ _ => Nat.zero_le _) (mem_range.mpr v)) eq
 rw [word,isolate_digit s,ite_eq_left h]
lemma digits (i:ℕ) (h:i<28):Polynomial.eval 1 (coeff i tree)<2^146:=by
 have y:= (sum_mass 0 tree).trans (guarded 0)
 have v:= single_le_sum (f:=fun j => coeff j (atZ 0 tree)) (fun _ _ => Nat.zero_le _) (mem_range.mpr h)
 have s:= (v.trans y).trans_lt (by decide:2*scale 0^27<2^146)
 rw [atZ,PowerSeries.coeff_map] at s
 exact s
lemma big_limit (a b:ℕ) (z:a+1=b) (h:2*40^27<b) :
   2*scale a^27<b^757:=by
 have p:= Nat.lt_trans (by decide:0<2*40^27) h
 rw [scale,z,mul_pow,← pow_mul,← mul_assoc]
 exact (Nat.mul_lt_mul_of_pos_right h (Nat.pow_pos (n:=28*27) p)).trans_eq
   (show b*b^(28*27)=b^757 by rw [← pow_succ'])
lemma small {a:ℕ} (v:a+1=2^146) :
   (∑ i∈range 28,coeff i (atZ a tree))<2^(146*757):=by
 rw [pow_mul]
 exact ((sum_mass a tree).trans (guarded a)).trans_lt (big_limit a _ v (by decide))
