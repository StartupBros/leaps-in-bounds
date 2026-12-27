module
public import LeapsInBounds.Proofs.Staircase.Witness
public import LeapsInBounds.Proofs.Staircase.Bill
public import LeapsInBounds.Proofs.Staircase.Bound
public import LeapsInBounds.Proofs.Staircase.Verifier
set_option maxHeartbeats 280000000
set_option maxRecDepth 150000
set_option exponentiation.threshold 4000000
@[expose] public section
noncomputable section
namespace Gaps.Patches.Diagram.Grove
section
open Flowers
def radix:ℕ:= 2^146
def width:ℕ:= 146*757
def special:ℕ:= radix-1
theorem v_ok:reciprocal special width roots=true:=by decide +kernel
theorem root_ok:test special width roots none=true:=by decide +kernel
end
section
open Flowers
theorem cold_ok:test special width roots (some false)=true:=by decide +kernel
end
section
open Flowers
theorem fire_ok:test special width roots (some true)=true:=by decide +kernel
theorem known :
   word (2^width) (atZ special tree) % (2^width)^28=roots.1 % (2^width)^28:=by
 refine result v_ok ?_
 rintro (_|(_|_))
 · exact root_ok
 · exact cold_ok
 exact fire_ok
end
section
open Finset PowerSeries Audit
def getWord:ℕ:= Flowers.roots.1 % (2^width)^28
def sliceD (i:ℕ):= (getWord >>> (width*i)) % 2^width
def tally (i j:ℕ):= (sliceD i >>> (146*j)) % (2^146)
lemma digit_eq (i j:ℕ) (h:i<28):tally i j=(coeff i tree).coeff j:=by
 have s:special+1=2^146:=by decide
 have m:= small s
 have k:= known
 change (∑ i∈range 28,coeff i (atZ special tree))<2^width at m
 rw [Nat.mod_eq_of_lt (whole m)] at k
 have d:sliceD i=Polynomial.eval (2^146) (coeff i tree):=by
   rw [sliceD,getWord,←k,Nat.shiftRight_eq_div_pow,pow_mul,read_word m i h,atZ,PowerSeries.coeff_map]
   change Polynomial.eval (special+1) _=_
   rw [s]
 rw [tally,d,Nat.shiftRight_eq_div_pow,pow_mul,read_poly _ (digits i h)]
def totalBill (q a u b:ℕ):=
 total (q+1) fun h => tally (q+a) (28*a+h)*Charges.fee q u b h
lemma totalBill_eq {q a u b:ℕ} (cap:q+a≤27) (hu:u≤27) :
   totalBill q a u b=score q a u b tree:=by
 rw [totalBill,total_eq]
 change _ = ∑ h∈range (q+1),(coeff (q+a) tree).coeff (28*a+h)*toll q u b h
 refine sum_congr rfl fun h hv => ?_
 rw [mem_range] at hv
 rw [digit_eq _ _ (by omega),Charges.fee_eq hu (by omega)]
theorem paid {N K a b u L:ℕ} (size:N=2*K) (half:K-b=2*u)
   (cap:(K-a)/2+a≤27) (hu:u≤27) (v:totalBill ((K-a)/2) a u b=L) :
   Nat.card (Survive N a b) ≤ L:=by
 rw [←v,totalBill_eq cap hu]
 exact tree_bound size half cap
