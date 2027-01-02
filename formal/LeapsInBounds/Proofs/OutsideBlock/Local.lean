module
public import LeapsInBounds.Proofs.OutsideBlock.Profiles

/-!
First variations at one entry. A large Gram determinant forces every
off-diagonal entry to be either −1 or 3. We retain a quantitative test
at the entries equal to −1.
-/
@[expose] public section
noncomputable section
namespace LeapsInBounds.Proofs.OutsideBlock
open LeapsInBounds.Proofs.Third Matrix Finset

set_option maxHeartbeats 1500000

variable {I : Type} [Fintype I] [DecidableEq I] {n u : ℝ} {S : Set ℝ} {G : Matrix I I ℝ}


structure Limits (u L H C E Z : ℝ) : Prop where
  scale : 20 ≤ u
  low : 1 ≤ L
  high : H ≤ 3/2
  delta : C ≤ 1
  diag : u-L ≤ u*Z
  unitZ : Z ≤ 1
  step : C ≤ L*E
  stepMax : E ≤ 521/1000
  separate : C + 8*H + 4*(2*E+6*(29/200)^2) + 16*Z^2 < 32

structure Ready (G : Matrix I I ℝ) (u L H C E Z : ℝ) : Prop where
  lim : Limits u L H C E Z
  ok : Good (u+3) Set.univ G
  lower : ∀ i, L ≤ corrDiag G u i
  upper : ∀ i, corrDiag G u i ≤ H
  gain : ∀ (j : I) (w : I → ℝ), w j = 0 →
    (∀ k, k ≠ j → allowed (G j k + w k)) →
    u^2 * (2 * innerB G (basis j) w - innerB G (basis j) (basis j) * innerB G w w) ≤ C

variable {L H C E Z : ℝ} (r : Ready G u L H C E Z) {i j : I}

namespace Ready
include r

theorem diagCap (i : I) : u * innerB G (basis i) (basis i) ≤ Z := by
  have h := r.lower i
  unfold corrDiag at h
  apply le_of_mul_le_mul_left _ (show 0 < u by linarith [r.lim.scale])
  linarith only [h,r.lim.diag]

theorem singleStep (ne : i ≠ j) (t : ℝ) (ha : allowed (G i j + t)) :
    2*t*(u^2 * innerB G (basis i) (basis j)) - t^2 * Z^2 ≤ C := by
  have hw : ∀ k, k ≠ i → allowed (G i k + (t • basis j) k) := by
    intro k hk
    by_cases hj : k = j
    · subst k
      simpa using ha
    simpa [hj] using (r.ok.entry i k hk.symm).2
  have step := r.gain i (t • basis j) (by simp [ne]) hw
  simp only [inner_left,inner_right] at step
  have hu : 0 ≤ u := by linarith [r.lim.scale]
  have hi := mul_nonneg hu (nonnegX r.ok.pd i)
  have hj := mul_nonneg hu (nonnegX r.ok.pd j)
  have h := mul_le_mul (r.diagCap i) (r.diagCap j) hj (hi.trans (r.diagCap i))
  linarith only [step,mul_le_mul_of_nonneg_left h (sq_nonneg t)]

theorem coarse (ne : i ≠ j) (t : ℝ) (ha : allowed (G i j + t)) :
    2*t*(u^2 * innerB G (basis i) (basis j)) - t^2 ≤ 1 := by
  have hu : 0 ≤ u := by linarith [r.lim.scale]
  have hz := (mul_nonneg hu (nonnegX r.ok.pd i)).trans (r.diagCap i)
  have hs := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz r.lim.unitZ 2) (sq_nonneg t)
  linarith only [r.singleStep ne t ha,hs,r.lim.delta]

theorem corridor (ne : i ≠ j) :
    -2 ≤ G i j + u^2 * innerB G (basis i) (basis j) ∧
    G i j + u^2 * innerB G (basis i) (basis j) ≤ 2 := by
  have hp := innerB_nonneg r.ok.pd (profile G u i + profile G u j)
  have hm := innerB_nonneg r.ok.pd (profile G u i - profile G u j)
  rw [innerB_add r.ok.pd] at hp
  rw [innerB_sub r.ok.pd] at hm
  have he : u = u+3-3 := by ring
  rw [profile_norm r.ok he,profile_norm r.ok he,profile_cross r.ok i j ne] at hp hm
  constructor <;> linarith only [hp,hm,r.lim.low,r.lower i,r.lower j]

theorem binary (ne : i ≠ j) : G i j = -1 ∨ G i j = 3 := by
  rcases (r.ok.entry i j ne).2 with he|he|he|he
  · exact Or.inl he
  · exact Or.inr he
  · have hs := r.coarse ne (-1-G i j) (Or.inl (by ring))
    have h := mul_le_mul_of_nonneg_left (r.corridor ne).1 (show 0 ≤ -1-G i j by linarith)
    exfalso
    nlinarith only [he,hs,h,sq_nonneg (G i j+5)]
  · have hs := r.coarse ne (3-G i j) (Or.inr (Or.inl (by ring)))
    have h := mul_le_mul_of_nonneg_left (r.corridor ne).2 (show 0 ≤ G i j-3 by linarith)
    exfalso
    nlinarith only [he,hs,h,sq_nonneg (G i j-5)]

theorem apart (ne : i ≠ j) (he : G i j = -1) :
    2*E + 6*(29/200)^2 < energy G u i j := by
  have hs := r.singleStep ne 4 (Or.inr (Or.inl (by rw [he]; norm_num)))
  rw [energy_eq r.ok (by ring) i j ne,he]
  linarith only [hs,r.lim.separate,r.upper i,r.upper j]

theorem bit (i k : I) : profile G u i k = -1 ∨ profile G u i k = 3 := by
  by_cases hki : k = i
  · subst k
    exact Or.inr (profile_self r.ok (by ring) i)
  rw [profile_apply,ite_eq_right hki,mul_zero,sub_zero]
  exact r.binary hki

end Ready

end LeapsInBounds.Proofs.OutsideBlock
