module
public import LeapsInBounds.Proofs.Staircase.Unroll
public import Mathlib.Data.ZMod.Defs
public import LeapsInBounds.Proofs.Staircase.Harvest
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
@[expose] public section
noncomputable section
namespace Gaps.Patches.Diagram.Grove
section
open Finset PowerSeries
variable {D:Type} [CommSemiring D] {x:D}
def plug (x:D) (P:PS):= ∑ i∈range 28,((coeff i P:ℕ):D)*x^i
lemma plug_C (x:D) (u:ℕ):plug x (C u) = u:=by
 rw [plug,sum_range_succ']
 simp only [coeff_C]
 simp
lemma plug_add (x:D) (P Q:PS):plug x (P+Q)=plug x P+plug x Q:=by
 simp only [plug,map_add,Nat.cast_add,add_mul,sum_add_distrib]
lemma plug_X (hx:x^28=0) (P:PS):plug x (X*P)=x*plug x P:=by
 rw [plug,plug,show 28=27+1 by rfl,sum_range_succ',sum_range_succ (n:=27)
   (f:=fun i => ((coeff i P:ℕ):D)*x^i)]
 have f:x*(((coeff 27 P:ℕ):D)*x^27)=0:=by rw [mul_left_comm,← pow_succ',hx,mul_zero]
 rw [mul_add,f,add_zero,coeff_zero_X_mul,Nat.cast_zero,zero_mul,add_zero,mul_sum]
 refine sum_congr rfl fun i _ => ?_
 rw [coeff_succ_X_mul,pow_succ',mul_left_comm]
lemma plug_scale (x:D) (u:ℕ) (Q:PS):plug x (C u * Q)=u*plug x Q:=by
 simp only [plug,coeff_C_mul,Nat.cast_mul,mul_sum,mul_assoc]
lemma plug_mul (hx:x^28=0) (P Q:PS):plug x (P*Q)=plug x P*plug x Q:=by
 have g (k:ℕ) (y:D) (v:y*x^k=0) (T:PS) :
     y*plug x (T*Q)=y*(plug x T*plug x Q):=by
   induction k generalizing y T with
   | zero =>
     rw [pow_zero,mul_one] at v
     rw [v,zero_mul,zero_mul]
   | succ k ih =>
     have j:y*x*x^k=0:=by rw [mul_assoc,← pow_succ',v]
     have h:= ih (y*x) j (PowerSeries.mk fun i => coeff (i+1) T)
     rw [eq_X_mul_shift_add_const T,add_mul,mul_assoc,plug_add,plug_X hx,plug_scale,
       plug_add,plug_X hx,plug_C,add_mul,mul_add,mul_add]
     rw [← mul_assoc,h,mul_assoc,mul_assoc]
 simpa only [one_mul] using g 28 1 (by rw [one_mul,hx]) P
def spec (x:D) (hx:x^28=0):PS →+* D where
 toFun:= plug x
 map_zero':=by simpa only [map_zero,Nat.cast_zero] using plug_C x 0
 map_one':=by simpa only [map_one,Nat.cast_one] using plug_C x 1
 map_mul':= plug_mul hx
 map_add':= plug_add x
lemma spec_C (hx:x^28=0) (u:ℕ):spec x hx (C u)=u:= plug_C x u
lemma spec_X (hx:x^28=0):spec x hx X=x:=by
 have v:plug x 1=1:= (spec x hx).map_one
 change plug x X=x
 simpa only [mul_one,v] using plug_X hx 1
def matchAt (y a b:D):Prop:= y*a=y*b
namespace matchAt
variable {y a b c d:D}
lemma self (y a:D):matchAt y a a:= rfl
lemma add (s:matchAt y a b) (t:matchAt y c d):matchAt y (a+c) (b+d):=by
 unfold matchAt at *
 rw [mul_add,mul_add,s,t]
lemma mul (s:matchAt y a b) (t:matchAt y c d):matchAt y (a*c) (b*d):=by
 unfold matchAt at *
 rw [← mul_assoc,s,mul_assoc,mul_left_comm y b,t,mul_left_comm]
lemma pow (s:matchAt y a b) (n:ℕ):matchAt y (a^n) (b^n):=by
 induction n with
 | zero => rw [pow_zero,pow_zero];rfl
 | succ n ih => rw [pow_succ,pow_succ];exact ih.mul s
lemma sums {ι:Type} (F:Finset ι) (f g:ι → D)
   (u:∀ i∈F,matchAt y (f i) (g i)):matchAt y (∑ i∈F,f i) (∑ i∈F,g i):=by
 unfold matchAt at *
 rw [mul_sum,mul_sum]
 exact sum_congr rfl u
lemma step (w:matchAt (y*x) a b):matchAt y (x*a) (x*b):=by
 unfold matchAt at *
 rwa [← mul_assoc,← mul_assoc]
end matchAt
end
section
open Finset PowerSeries
variable {D:Type} [CommSemiring D] {e v x y:D} {d n:ℕ}
def packet (e:D) (n d:ℕ):=
 ∑ k∈range (d+1),((n+k-1).choose k:D) * e^k
lemma packet_zero (e:D) (d:ℕ):packet e 0 d=1:=by
 rw [packet,sum_range_succ',sum_eq_zero]
 · simp
 intro i _
 rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,zero_mul]
lemma packet_step (e:D) (n d:ℕ) :
   packet e (n+1) (d+1) = packet e n (d+1) + e * packet e (n+1) d:=by
 unfold packet
 rw [sum_range_succ',sum_range_succ' (n:=d+1)
   (f:=fun k => ((n+k-1).choose k:D)*e^k),add_right_comm _ _ (e*_),
   Nat.choose_zero_right,Nat.choose_zero_right,mul_sum,← sum_add_distrib]
 apply congrArg (· + _)
 refine sum_congr rfl fun k hk => ?_
 rw [show n+1+(k+1)-1=n+k+1 by omega,show n+(k+1)-1=n+k by omega,
     show n+1+k-1=n+k by omega,Nat.choose_succ_succ,Nat.cast_add,add_mul,pow_succ']
 rw [mul_left_comm e,add_comm]
lemma packet_tight (hv:v=1+e*v) (stop:y * e^(d+1)=0) (n:ℕ) :
   matchAt y (v^n) (packet e n d):=by
 induction d generalizing y n with
 | zero =>
   have f:matchAt y v 1:=by
     rw [pow_one] at stop
     unfold matchAt
     rw [hv,mul_add,← mul_assoc,stop,zero_mul,add_zero]
   simpa [packet] using f.pow n
 | succ d ih =>
   have st:y*e*e^(d+1)=0:=by rw [mul_assoc,← pow_succ',stop]
   induction n with
   | zero => rw [pow_zero,packet_zero];rfl
   | succ n h =>
     rw [packet_step]
     have eq:v^(n+1)=v^n+e*v^(n+1):=by
       rw [pow_succ',← mul_assoc,← one_add_mul,← hv]
     rw [eq]
     exact h.add ((ih st (n+1)).step)
lemma packet_eval (hx:x^28=0) (P:PS) (n d:ℕ) :
   spec x hx (poly P n d)=packet (spec x hx P) (n+1) d:=by
 simp only [poly,packet,map_sum,map_mul,spec_C,map_pow]
 exact sum_congr rfl fun k _ => by rw [show n+1+k-1=n+k by omega]
def unitSeries (e:D):= ∑ i∈range 28,e^i
lemma unit_ok (stop:e^28=0):unitSeries e=1+e*unitSeries e:=by
 unfold unitSeries
 conv_rhs =>
   rw [sum_range_succ,mul_add,← pow_succ',stop,add_zero,mul_sum]
 rw [sum_range_succ',pow_zero,add_comm]
 exact congrArg (1+·) (sum_congr rfl fun i _ => pow_succ' _ i)
def chip (a:ℕ) (F:Hue → D):= (a:D)*F none
def tone (a:ℕ) (F:Hue → D):= (((a+1)^28:ℕ):D)+(F cold+chip a F)
def series (c:Hue) (p q:D):=
 ∑ i∈range 28,∑ j∈range (28-i),(K c i j:D)*p^i*q^j
def picture (x v:D) (a:ℕ) (F:Hue → D) (c:Hue):=
 v^(present c+1)*series c (x*tone a F*v^2) (x*F (some true)*v^2)
structure System (a:ℕ) (x v:D) (F:Hue → D):Prop where
 unit:v=1+(x*chip a F)*v
 value:∀ c,F c=picture x v a F c
lemma evaluate_chips (hx:x^28=0) (a:ℕ) :
   spec x hx (E a)=x*chip a (fun c => spec x hx (A a c)):=by
 rw [E,map_mul,map_mul,spec_X,spec_C];rfl
lemma evaluate_tone (hx:x^28=0) (a:ℕ) :
   spec x hx (slot a)=x*tone a (fun c => spec x hx (A a c)):=by
 rw [slot,idle,redChild,map_add,map_add,map_mul,map_mul,spec_X,spec_C,evaluate_chips,
   tone,mul_add,mul_add]
lemma component (hx:x^28=0) (hv:v=1+(x*e)*v) (p q:D) (c:Hue)
   (i j:ℕ) (h:i+j≤27) :
   (K c i j:D)*(x*p)^i*(x*q)^j*packet (x*e) (2*(i+j)+present c+1) (27-i-j) =
   v^(present c+1)*((K c i j:D)*(x*p*v^2)^i*(x*q*v^2)^j):=by
 let y:= (K c i j:D)*(x*p)^i*(x*q)^j
 have u:y*(x*e)^(27-i-j+1)=0:=by
   unfold y
   rw [mul_pow,mul_pow,mul_pow]
   have step:x^i*x^j*x^(27-i-j+1)=0:=by
     rw [← pow_add,← pow_add,show i+j+(27-i-j+1)=28 by omega,hx]
   refine Eq.trans ?_ (show (x^i*x^j*x^(27-i-j+1))*
     ((K c i j:D)*p^i*q^j*e^(27-i-j+1))=0 by rw [step,zero_mul])
   simp only [mul_assoc,mul_comm,mul_left_comm]
 have t:= packet_tight hv u (2*(i+j)+present c+1)
 unfold matchAt y at t
 rw [← t,show 2*(i+j)+present c+1=present c+1+2*i+2*j by omega,pow_add,pow_add,
     pow_mul,pow_mul,mul_pow (x*p),mul_pow (x*q)]
 simp only [mul_assoc,mul_comm,mul_left_comm]
lemma solution (hx:x^28=0) (a:ℕ) :
   System a x (unitSeries (spec x hx (E a))) (fun c => spec x hx (A a c)):=by
 let F:= fun c => spec x hx (A a c)
 have u:(x*chip a F)^28=0:=by rw [mul_pow,hx,zero_mul]
 rw [evaluate_chips]
 refine ⟨unit_ok u,?_⟩
 intro c
 conv_lhs => rw [compress]
 rw [map_sum,picture,series,mul_sum]
 refine sum_congr rfl fun i hi => ?_
 rw [map_sum,mul_sum]
 refine sum_congr rfl fun j hj => ?_
 rw [mem_range] at hi hj
 rw [weight,map_mul,map_mul,map_mul,map_pow,map_pow,spec_C,evaluate_tone,freeChild,map_mul,spec_X,
   packet_eval,evaluate_chips]
 exact component hx (unit_ok u) (tone a F) (F (some true)) c i j (by omega)
end
section
open Finset PowerSeries
variable {D:Type} [CommSemiring D] {a:ℕ} {x v w y:D} {F G:Hue → D}
lemma series_same {p q p' q':D} (c:Hue) (hp:matchAt y p p') (hq:matchAt y q q') :
   matchAt y (series c p q) (series c p' q'):=by
 refine matchAt.sums _ _ _ fun i _ => matchAt.sums _ _ _ fun j _ => ?_
 exact ((matchAt.self _ _).mul (hp.pow i)).mul (hq.pow j)
lemma picture_same (c:Hue) (hv:matchAt y v w) (f:∀ c,matchAt (y*x) (F c) (G c)) :
   matchAt y (picture x v a F c) (picture x w a G c):=by
 have chipEq:matchAt (y*x) (chip a F) (chip a G):=
   (matchAt.self _ _).mul (f none)
 have toneEq:matchAt (y*x) (tone a F) (tone a G):=
   (matchAt.self _ _).add ((f cold).add chipEq)
 exact (hv.pow _).mul (series_same c (toneEq.step.mul (hv.pow _))
   ((f _).step.mul (hv.pow _)))
lemma System.unique (h:System a x v F) (t:System a x w G) (hx:x^28=0):F=G:=by
 have q (k:ℕ) (y:D) (u:y*x^k=0) :
     matchAt y v w ∧ ∀ c,matchAt y (F c) (G c):=by
   induction k generalizing y with
   | zero =>
     rw [pow_zero,mul_one] at u
     simp [matchAt,u]
   | succ k ih =>
     obtain ⟨e,b⟩:= ih (y*x) (by rw [mul_assoc,← pow_succ',u])
     have eq:matchAt y v w:=by
       have z:matchAt (y*x) (chip a F) (chip a G):= (matchAt.self _ _).mul (b none)
       unfold matchAt
       rw [h.unit,t.unit,mul_assoc x,mul_assoc x]
       exact (matchAt.self _ _).add ((z.mul e).step)
     refine ⟨eq,fun c => ?_⟩
     rw [h.value c,t.value c]
     exact picture_same c eq b
 funext c
 simpa only [matchAt,one_mul] using (q 28 1 (by rw [one_mul,hx])).2 c
open scoped Fin.CommRing in
lemma cast_iff_mod {a b m:ℕ} (hm:0<m) :
   (a:ZMod m)=b ↔ a%m=b%m:=by
 cases m with
 | zero => omega
 | succ n =>
   change (a:Fin (n+1))=(b:Fin (n+1)) ↔ _
   rw [Fin.ext_iff]
   rfl
def word (x:ℕ) (P:PS):= ∑ i∈range 28,coeff i P * x^i
lemma cast_word {m:ℕ} (hx:(x:D)^28=0) (e:(m:D)=x) (P:PS) :
   (word m P:D)=spec x hx P:=by
 change _=plug x P
 simp only [plug,word,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,e]
theorem recover {x:ℕ} (hx:0<x) (a:ℕ)
   (v:ZMod (x^28)) (f:Hue → ℕ)
   (s:System a (x:ZMod (x^28)) v (fun c => (f c:ZMod (x^28)))) (c:Hue) :
   word x (A a c) % (x^28)=f c % (x^28):=by
 have h:= Nat.pow_pos hx (n:=28)
 have e:(x:ZMod (x^28))^28=0:=by
   rw [← Nat.cast_pow,← Nat.cast_zero,cast_iff_mod h,Nat.mod_self,Nat.zero_mod]
 rw [← cast_iff_mod h,cast_word e rfl]
 exact congrFun ((solution e a).unique s e) c
end
section
open Finset Audit
def fastK (c:Hue) (i j:ℕ):= choose (2*(i+j)+present c) (2*i+hot c) *
 (cat (i+hot c)*cat (j+cool c))
lemma fast_eq (c:Hue) (i j:ℕ):fastK c i j=K c i j:=by
 simp only [fastK,K,entry,add_zero,Nat.choose_zero_right,mul_one,choose_eq,cat_eq,
   show i+j-i=j by omega]
def prune (b x:ℕ):= x &&& (2^b-1)
def nest (b q:ℕ):ℕ → (ℕ → ℕ) → ℕ
 | 0,_ => 0
 | n+1,f => prune b (f 0 + q * nest b q n (fun i => f (i+1)))
def formH (b:ℕ) (c:Hue) (p q:ℕ):=
 nest b p 28 fun i => nest b q (28-i) (fastK c i)
variable {m b:ℕ}
lemma prune_eq (h:m=2^b) (x:ℕ):(prune b x:ZMod m)=(x:ZMod m):=by
 have g:0<m:= h.symm ▸ Nat.pow_pos (by decide)
 rw [cast_iff_mod g,prune,Nat.and_two_pow_sub_one_eq_mod,h,Nat.mod_mod]
lemma nest_eq (h:m=2^b) (q n:ℕ) (f:ℕ → ℕ) :
   (nest b q n f:ZMod m) = ∑ i∈range n,(f i:ZMod m)*q^i:=by
 induction n generalizing f with
 | zero => simp [nest]
 | succ n ih =>
   rw [nest,prune_eq h,Nat.cast_add,Nat.cast_mul,ih,sum_range_succ',pow_zero,mul_one,add_comm,mul_sum]
   exact congrArg (·+_) (sum_congr rfl fun i _ => by rw [pow_succ',mul_left_comm])
lemma formH_eq (h:m=2^b) (c:Hue) (p q:ℕ) :
   (formH b c p q:ZMod m) = series c (p:ZMod m) q:=by
 rw [formH,nest_eq h,series]
 refine sum_congr rfl fun i _ => ?_
 rw [nest_eq h,sum_mul]
 exact sum_congr rfl fun j _ => by rw [fast_eq,mul_right_comm]
abbrev Seed:= ℕ × ℕ × ℕ × ℕ
def face (t:Seed):Hue → ℕ
 | none => t.1
 | some false => t.2.1
 | some true => t.2.2.1
def inv (t:Seed):= t.2.2.2
def rd (a d:ℕ) (t:Seed):= prune (28*d)
 (2^d*((a+1)^28+(t.2.1+a*t.1)) * (inv t)^2)
def bl (d:ℕ) (t:Seed):= prune (28*d) (2^d*t.2.2.1*(inv t)^2)
def test (a d:ℕ) (t:Seed) (c:Hue):=
 prune (28*d) (face t c) == prune (28*d) (inv t ^ (present c+1)*formH (28*d) c (rd a d t) (bl d t))
def reciprocal (a d:ℕ) (t:Seed):=
 prune (28*d) (inv t) == prune (28*d) (1+(2^d*(a*t.1))*inv t)
lemma passed (h:m=2^b) {i j:ℕ} (g:(prune b i == prune b j)=true) :
   (i:ZMod m)=j:=by
 rw [← prune_eq h i,← prune_eq h j,eq_of_beq g]
lemma result {a d:ℕ} {t:Seed} (recip:reciprocal a d t=true)
   (checked:∀ c,test a d t c=true) :
   word (2^d) (atZ a tree) % (2^d)^28 = t.1 % (2^d)^28:=by
 let m:= (2^d)^28
 let F:Hue → ZMod m:= fun c => face t c
 have h:m=2^(28*d):=by rw [mul_comm 28 d,pow_mul]
 let v:ZMod m:= inv t
 have input:System a ((2^d:ℕ):ZMod m) v F:=by
   refine ⟨?_,?_⟩
   · have u:= passed h recip
     simp only [Nat.cast_add,Nat.cast_one,Nat.cast_mul] at u
     exact u
   intro c
   have q:= passed h (checked c)
   rw [Nat.cast_mul,Nat.cast_pow,formH_eq h,rd,bl,prune_eq h,prune_eq h] at q
   simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_one] at q
   unfold picture tone chip
   simp only [Nat.cast_pow,Nat.cast_add,Nat.cast_one]
   exact q
 exact recover (Nat.pow_pos (by decide:0<2)) a v (face t) input none
