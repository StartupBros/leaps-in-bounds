module
public import LeapsInBounds.Proofs.Staircase.Harvest
set_option maxHeartbeats 2600000
set_option maxRecDepth 6000
@[expose] public section
noncomputable section
namespace Gaps.Patches.Diagram.Grove
section
open Finset PowerSeries Twin
section
variable {m:ℕ} {X Y:ℕ → ℕ}
lemma triangular (h:∀ k≤m,(∑ j∈range (m+1),X j*j.choose k) =
   ∑ j∈range (m+1),Y j*j.choose k) (k:ℕ) (u:k≤m):X k=Y k:=by
 have a (d:ℕ):∀ k≤m,m-k≤d → X k=Y k:=by
   induction d with
   | zero =>
     intro i v l
     have e:i=m:=by omega
     subst i
     have z (T:ℕ → ℕ):(∑ j∈range (m+1),T j*j.choose m) = T m:=by
       rw [sum_range_succ,Nat.choose_self,mul_one,sum_eq_zero,zero_add]
       exact fun j hj => by rw [Nat.choose_eq_zero_of_lt (mem_range.mp hj),mul_zero]
     exact (z X).symm.trans ((h m le_rfl).trans (z Y))
   | succ d ih =>
     intro i v l
     have e:= h i v
     have j:i∈range (m+1):= mem_range.mpr (by omega)
     have s:(∑ w∈(range (m+1)).erase i,X w*w.choose i)=
         ∑ w∈(range (m+1)).erase i,Y w*w.choose i:=by
       refine sum_congr rfl fun w hw => ?_
       rw [mem_erase,mem_range] at hw
       by_cases b:w < i
       · rw [Nat.choose_eq_zero_of_lt b,mul_zero,mul_zero]
       rw [ih _ (by omega) (by omega)]
     rw [← add_sum_erase _ _ j,← add_sum_erase _ (fun w => Y w*w.choose i) j,
       Nat.choose_self,mul_one,mul_one,s] at e
     exact Nat.add_right_cancel e
 exact a m k u (Nat.sub_le _ _)
lemma fibres {α M:Type} [AddCommMonoid M] (S:Finset α) (f:α → ℕ)
   (h:∀ i∈S,f i≤m) (g:ℕ → M) :
   (∑ i∈S,g (f i)) = ∑ j∈range (m+1),(S.filter fun i => f i=j).card • g j:=by
 rw [← sum_fiberwise_of_maps_to (s:=S) (t:=range (m+1)) (g:=f)
   (fun i hi => mem_range.mpr (Nat.lt_succ_of_le (h i hi))) (fun i => g (f i))]
 refine sum_congr rfl fun j _ => ?_
 rw [← sum_const]
 exact sum_congr rfl fun i hi => congrArg g (mem_filter.mp hi).2
lemma by_moments {α β M:Type} [AddCommMonoid M] (A:Finset α) (B:Finset β)
   (f:α → ℕ) (g:β → ℕ) (u:∀ x∈A,f x≤m) (v:∀ y∈B,g y≤m)
   (h:∀ k≤m,(∑ x∈A,(f x).choose k)=∑ y∈B,(g y).choose k) (w:ℕ → M) :
   (∑ x∈A,w (f x)) = ∑ y∈B,w (g y):=by
 rw [fibres A f u w,fibres B g v w]
 refine sum_congr rfl fun j hj => ?_
 have t:(A.filter fun i => f i=j).card=(B.filter fun i => g i=j).card:=by
   refine triangular (X:=fun j => (A.filter fun i => f i=j).card)
     (Y:=fun j => (B.filter fun i => g i=j).card) ?_ j (Nat.le_of_lt_succ (mem_range.mp hj))
   intro k hk
   have q:= h _ hk
   rw [fibres A f u (fun i => i.choose k),fibres B g v (fun i => i.choose k)] at q
   simpa only [smul_eq_mul] using q
 rw [t]
end
abbrev PS:= PowerSeries ℕ
def atZ (a:ℕ):S →+* PS:= PowerSeries.map (Polynomial.evalRingHom (a+1))
lemma mark_at (a d t h:ℕ) :
   atZ a (mark d t h)=X^d * C ((a+1)^(28*t+h)):=by simp [mark,atZ]
variable {p t r:ℕ} {c:Hue}
lemma closed_hist (l:r≤p) (hc:c≠none) [Fintype (Pool c p t r)] [Fintype (Pool none p t r)]
   (w:ℕ → PS) :
   (∑ z:Pool c p t r,if startsClosed (showDeck z) then w (ticks z).card else 0)=
     ∑ z:Pool none p t r,w (ticks z).card:=by
 rw [← sum_filter]
 refine by_moments _ _ (fun z => (ticks z).card) (fun z => (ticks z).card)
   (fun z _ => q_ticks l z) (fun z _ => q_ticks l z) ?_ w
 intro k hk
 rw [sum_filter,mark_fact (p:=p) (t:=t) (r:=r) rfl hk l hc,
   raw_fact (c:=none) (p:=p) (t:=t) (r:=r) rfl hk l]
 rfl
lemma rebate (a:ℕ) (T:Plan) (z:Pool c p t r) :
   atZ a (receipt T true z) = atZ a (receipt T false z) + C a *
     (if startsClosed (showDeck z) then atZ a (receipt T false z) else 0):=by
 simp only [receipt,map_mul,mark_at]
 by_cases y:startsClosed (showDeck z)=true
 · rw [ite_eq_left y,show take true (showDeck z)=1 by simp [take,y],
     show take false (showDeck z)=0 by simp [take],add_zero,pow_succ,map_mul,
     map_add (C:ℕ →+* PS) a 1,map_one]
   simp only [mul_add,add_mul,mul_one]
   rw [add_comm]
   congr 1; ac_rfl
 simp [take,y]
lemma closed_atZ (a:ℕ) (T:Plan) (hc:c≠none) :
   atZ a (branch T true c) = atZ a (branch T false c)+C a*atZ a (branch T false none):=by
 classical
 simp only [branch,map_sum,rebate,sum_add_distrib,mul_sum]
 apply congrArg (_+·)
 refine sum_congr rfl fun p _ => sum_congr rfl fun t _ => sum_congr rfl fun r hr => ?_
 rw [← mul_sum,← mul_sum]
 apply congrArg (_*·)
 let:= Fintype.ofFinite (Pool c p t r)
 let:= Fintype.ofFinite (Pool none p t r)
 exact closed_hist (p:=p) (t:=t) (r:=r) (Nat.le_of_lt_succ (mem_range.mp hr)) hc
   (fun j => atZ a (mark t t 0 * wood T r j (p-r-j)))
end
section
open Finset PowerSeries Twin
variable {p t r:ℕ} {c:Hue}
def A (a:ℕ) (c:Hue):= atZ a (branch forest false c)
def E (a:ℕ):PS:= X * (C a * A a none)
def redChild (a:ℕ):PS:= X * A a cold + E a
def freeChild (a:ℕ):PS:= X * A a (some true)
def idle (a:ℕ):PS:= X * C ((a+1)^28)
lemma atRed (a):atZ a (forest .red)=redChild a:=by
 rw [show forest .red=grow forest .red from congrFun fixed _,grow]
 change atZ a (X*branch forest true cold)=_
 rw [map_mul,closed_atZ a forest (by decide:cold≠none),mul_add]
 exact congrArg (fun x => x*atZ a (branch forest false cold)+x*(C a*atZ a (branch forest false none)))
   (PowerSeries.map_X _)
lemma atBlue (a):atZ a (forest .blue)=E a+freeChild a:=by
 rw [show forest .blue=grow forest .blue from congrFun fixed _,grow]
 change atZ a (X*branch forest true (some true))=_
 rw [map_mul,closed_atZ a forest (by decide:some true≠none),mul_add,add_comm]
 exact congrArg (fun x => x*(C a*atZ a (branch forest false none))+x*atZ a (branch forest false (some true)))
   (PowerSeries.map_X _)
lemma atPlain (a):atZ a (forest .plain)=freeChild a:=by
 rw [show forest .plain=grow forest .plain from congrFun fixed _,grow,map_mul]
 exact congrArg (· * atZ a (branch forest false (some true))) (PowerSeries.map_X _)
lemma atMark (a t):atZ a (mark t t 0)=idle a ^ t:=by
 rw [mark_at,add_zero,pow_mul,map_pow,idle,mul_pow]
lemma cash (i:ℕ):(i:PS)=C i:=by
 simpa only [Nat.cast_id] using (map_natCast (C:ℕ →+* PS) i).symm
lemma binomial (e u:PS) (j m:ℕ) (h:j≤m) :
   (e+u)^j*u^(m-j) = ∑ k∈range (m+1),C (j.choose k) * e^k * u^(m-k):=by
 rw [add_pow,sum_mul]
 refine Eq.trans ?_ (sum_subset (range_mono (Nat.succ_le_succ h))
   (f:=fun k => C (j.choose k) * e^k * u^(m-k)) ?_)
 · refine sum_congr rfl fun k hk => ?_
   rw [mem_range] at hk
   rw [cash,show m-k=j-k+(m-j) by omega,pow_add]
   ac_rfl
 intro i _ v
 rw [mem_range] at v
 rw [Nat.choose_eq_zero_of_lt (by omega),map_zero,zero_mul,zero_mul]
def summand (a:ℕ) (c:Hue) (p t r k:ℕ):PS:=
 C (((2*(p+t)+present c-k).choose k)*entry c (p-k) t r)*
   (E a ^ k * freeChild a ^ (p-r-k) * (idle a ^ t * redChild a ^ r))
lemma evaluate_one (a:ℕ) (z:Pool c p t r) (l:r≤p) :
   atZ a (receipt forest false z)=
     ∑ k∈range (p-r+1),C ((ticks z).card.choose k) *
       (E a ^ k * freeChild a ^ (p-r-k) * (idle a ^ t * redChild a ^ r)):=by
 rw [receipt,show take false (showDeck z)=0 by simp [take],map_mul,atMark,wood]
 simp only [map_mul,map_pow,atRed,atBlue,atPlain]
 rw [show idle a ^ t * (redChild a ^ r * (E a+freeChild a)^(ticks z).card *
   freeChild a^(p-r-(ticks z).card))=(E a+freeChild a)^(ticks z).card *
   freeChild a^(p-r-(ticks z).card) * (idle a^t * redChild a^r) by ac_rfl,
   binomial _ _ _ _ (q_ticks l z),sum_mul]
 exact sum_congr rfl fun _ _ => by simp only [mul_assoc]
lemma unroll (a:ℕ) (c:Hue) :
   A a c=∑ p∈range 28,∑ t∈range (28-p),∑ r∈range (p+1),∑ k∈range (p-r+1),summand a c p t r k:=by
 classical
 simp only [A,branch,map_sum]
 refine sum_congr rfl fun p _ => sum_congr rfl fun t _ => sum_congr rfl fun r hr => ?_
 let:= Fintype.ofFinite (Pool c p t r)
 have l:= Nat.le_of_lt_succ (mem_range.mp hr)
 rw [sum_congr rfl (fun z _ => evaluate_one a (c:=c) (t:=t) z l),sum_comm]
 refine sum_congr rfl fun k hk => ?_
 rw [← sum_mul,← map_sum,raw_fact (p:=p) (t:=t) (r:=r) rfl (Nat.le_of_lt_succ (mem_range.mp hk)) l]
 rfl
end
section
open Finset PowerSeries
abbrev Ix:= Σ _:ℕ,Σ _:ℕ,Σ _:ℕ,ℕ
def outer:Finset Ix:= (range 28).sigma fun p => (range (28-p)).sigma fun _ =>
 (range (p+1)).sigma fun r => range (p-r+1)
def inner:Finset Ix:= (range 28).sigma fun i => (range (28-i)).sigma fun j =>
 (range (28-i-j)).sigma fun _ => range (i+1)
def turn:Ix → Ix | ⟨p,t,r,k⟩ => ⟨r+t,p-r-k,k,t⟩
def back:Ix → Ix | ⟨i,j,k,t⟩ => ⟨i-t+j+k,t,i-t,k⟩
lemma rearrange (f:ℕ → ℕ → ℕ → ℕ → PS) :
   (∑ p∈range 28,∑ t∈range (28-p),∑ r∈range (p+1),∑ k∈range (p-r+1),f p t r k) =
   ∑ i∈range 28,∑ j∈range (28-i),∑ k∈range (28-i-j),∑ t∈range (i+1),f (i-t+j+k) t (i-t) k:=by
 let g (x:Ix):= f x.1 x.2.1 x.2.2.1 x.2.2.2
 have h:(∑ x∈outer,g x)=∑ y∈inner,g (back y):=by
   have b:∀ x∈outer,back (turn x)=x:=by
     rintro ⟨p,t,r,k⟩ hx
     simp only [outer,mem_sigma,mem_range] at hx
     simp only [turn,back,show r+t-t=r by omega,show r+(p-r-k)+k=p by omega]
   refine sum_nbij' turn back ?_ ?_ b ?_ (fun x hx => (congrArg g (b x hx)).symm)
   · rintro ⟨p,t,r,k⟩ hx
     simp only [inner,outer,turn,mem_sigma,mem_range] at *
     omega
   · rintro ⟨i,j,k,t⟩ hx
     simp only [inner,outer,back,mem_sigma,mem_range] at *
     omega
   rintro ⟨i,j,k,t⟩ hx
   simp only [inner,mem_sigma,mem_range] at hx
   simp only [turn,back,show i-t+t=i by omega,show i-t+j+k-(i-t)-k=j by omega]
 simpa only [outer,inner,sum_sigma,g,back] using h
def K (c:Hue) (i j:ℕ):= entry c (i+j) 0 i
def slot (a:ℕ):= idle a + redChild a
def weight (a:ℕ) (c:Hue) (i j:ℕ):= (C (K c i j):PS)*slot a^i*freeChild a^j
def poly (e:PS) (n d:ℕ):= ∑ k∈range (d+1),C ((n+k).choose k) * e^k
lemma choose_red (c:Hue) (i j t:ℕ) (h:t ≤ i) :
   entry c (i-t+j) t (i-t)=K c i j*i.choose t:=by
 simp only [K,entry,add_zero,Nat.choose_zero_right,show i-t+t=i by omega,
   show i-t+j+t=i+j by omega,show i-t+j-(i-t)=j by omega,show i+j-i=j by omega,mul_one]
 ac_rfl
lemma contracted (a:ℕ) (c:Hue) (i j k:ℕ) :
   (∑ t∈range (i+1),summand a c (i-t+j+k) t (i-t) k) =
   weight a c i j * (C ((2*(i+j)+present c+k).choose k) * E a^k):=by
 rw [weight,slot,add_pow,mul_sum,sum_mul,sum_mul]
 refine sum_congr rfl fun t ht => ?_
 rw [mem_range] at ht
 rw [summand,show 2*(i-t+j+k+t)+present c-k=2*(i+j)+present c+k by omega,
   show i-t+j+k-k=i-t+j by omega,show i-t+j+k-(i-t)-k=j by omega,choose_red _ _ _ _ (by omega),
   map_mul,map_mul,cash]
 simp only [mul_assoc,mul_comm,mul_left_comm]
lemma compress (a:ℕ) (c:Hue) :
   A a c=∑ i∈range 28,∑ j∈range (28-i),
     weight a c i j * poly (E a) (2*(i+j)+present c) (27-i-j):=by
 rw [unroll,rearrange]
 refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
 rw [mem_range] at hi hj
 rw [poly,mul_sum,show 27-i-j+1=28-i-j by omega]
 exact sum_congr rfl fun k _ => contracted a c i j k
