module
public import LeapsInBounds.Proofs.Staircase.Transfer
public import LeapsInBounds.Proofs.Staircase.Table
set_option exponentiation.threshold 46000
set_option maxHeartbeats 6200000
set_option maxRecDepth 110000
@[expose] public section
noncomputable section
namespace Gaps.Patches
open Squares Finset
variable {N k r q a b h:ℕ} {D S H:Levels N} {F:Fin N → Fin N} {x y:Fin N}
section
namespace Charges
open Audit
variable {u v w i j d e L:ℕ}
def digitE (w i j:ℕ):ℕ:= (w >>> (64*(i*28+j))) % 2^64
def exactE (w:ℕ):= below 28 fun i =>
  digitE w i 0 == cat i && below 27 fun j =>
    digitE w i (j+1) == digitE w i j - digitE w (i-1) j
def table:ℕ:= avoid%
theorem correct:exactE table = true:= by decide +kernel
lemma agreed (s:i≤27) (t:j≤27):digitE table i j=excluding i j:= by
  induction j generalizing i with
  | zero =>
    have h₀:= below_sound correct i (by omega)
    rw [Bool.and_eq_true] at h₀
    have f:= h₀.1
    rw [excluding,eq_of_beq f,cat_eq]
  | succ j ih =>
    have h₁:= below_sound correct i (by omega)
    rw [Bool.and_eq_true] at h₁
    have f:= h₁.2
    have g:= eq_of_beq (below_sound f j (by omega))
    rw [g,ih s (by omega),ih (i:=i-1) (by omega) (by omega),excluding]
def fee (q r b h:ℕ):= total (b+1) fun u =>
  (choose h u * choose (q-h) (b-u)) * (2^b * digitE table r (h-u))
lemma fee_eq (s:r≤27) (t:h≤27):fee q r b h=toll q r b h:= by
  simp only [fee,total_eq,choose_eq,toll]
  refine sum_congr rfl fun u _ => ?_
  rw [agreed s (by omega)]
end Charges
end
end Gaps.Patches
