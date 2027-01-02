module
public import LeapsInBounds.Proofs.OutsideBlock.Local

/-!
Replacing either of two adjacent indices by a copy of the other puts
a common upper bound on the energy of their profile difference.
-/
@[expose] public section
noncomputable section
namespace LeapsInBounds.Proofs.OutsideBlock
open LeapsInBounds.Proofs.Third Matrix Finset

set_option maxHeartbeats 1500000

variable {I : Type} [Fintype I] [DecidableEq I] {n u : ℝ} {S : Set ℝ} {G : Matrix I I ℝ}


variable {L H C E Z : ℝ} (r : Ready G u L H C E Z) {i j : I}

theorem energy_flip (h : G.PosDef) (u : ℝ) (i j : I) :
    energy G u j i = energy G u i j := by
  rw [energy,energy,innerB_sub h,innerB_sub h,innerB_symm h (profile G u i) (profile G u j)]
  ring

namespace Ready
include r

theorem copyGain (ne : i ≠ j) (he : G i j = 3) :
    u^2 * (2 * innerB G (basis j) (profile G u i - profile G u j) -
      innerB G (basis j) (basis j) * energy G u i j) ≤ C := by
  apply r.gain
  · rw [Pi.sub_apply, profile_self r.ok (by ring) j,profile_apply,ite_eq_right ne.symm,
      mul_zero,sub_zero,r.ok.symm i j,he,sub_self]
  · intro k hk
    have hs : profile G u j k = G j k := by
      rw [profile_apply,ite_eq_right hk,mul_zero,sub_zero,r.ok.symm j k]
    rw [Pi.sub_apply,hs,add_sub_cancel]
    exact profile_allowed r.ok (by ring) i k

theorem adjacent (ne : i ≠ j) (he : G i j = 3) : energy G u i j ≤ E := by
  let w := profile G u i - profile G u j
  have step1 := r.copyGain ne he
  have step2 := r.copyGain ne.symm ((r.ok.symm i j).trans he)
  have ed : energy G u i j =
      u * (innerB G (basis j) w - innerB G (basis i) w) := by
    change innerB G (profile G u i - profile G u j) w = _
    have wi : w i = 0 := by
      simp only [w,Pi.sub_apply,profile_self r.ok (by ring : u = u+3-3) i]
      rw [profile_apply,ite_eq_right ne,he]
      ring
    have wj : w j = 0 := by
      simp only [w,Pi.sub_apply,profile_self r.ok (by ring : u = u+3-3) j]
      rw [profile_apply,ite_eq_right ne.symm,r.ok.symm i j,he]
      ring
    rw [inner_diff,eval_profile r.ok.pd,eval_profile r.ok.pd,wi,wj]
    ring
  rw [energy_flip r.ok.pd, inner_diff'] at step2
  rw [inner_diff'] at step1
  unfold w at ed
  rw [inner_diff',inner_diff'] at ed
  have bound : (corrDiag G u i + corrDiag G u j) * energy G u i j ≤ 2*C := by
    unfold corrDiag
    linarith only [step1,step2,congrArg (fun x : ℝ => u*x) ed]
  have lo := add_le_add (r.lower i) (r.lower j)
  have pos : 0 ≤ energy G u i j := innerB_nonneg r.ok.pd _
  apply le_of_mul_le_mul_left _ (show 0 < L by linarith [r.lim.low])
  linarith only [r.lim.step,bound,mul_le_mul_of_nonneg_right lo pos]

theorem offdiag (ne : i ≠ j) : |u^2 * G⁻¹ i j| ≤ 3 := by
  rw [← inner_basis,abs_le]
  rcases r.binary ne with he | he
  · obtain ⟨ha,hb⟩ := r.corridor ne
    constructor <;> linarith
  · have ha := r.adjacent ne he
    have hb : 0 ≤ energy G u i j := innerB_nonneg r.ok.pd _
    rw [energy_eq r.ok (by ring) i j ne,he] at ha hb
    constructor <;> linarith only [ha,hb,r.upper i,r.upper j,r.lower i,r.lower j,
      r.lim.stepMax,r.lim.low,r.lim.high]

end Ready

end LeapsInBounds.Proofs.OutsideBlock
