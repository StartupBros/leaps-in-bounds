module
public import LeapsInBounds.Proofs.ElevenSigns
public import LeapsInBounds.Proofs.ElevenEntries
import all LeapsInBounds.Proofs.HadamardMaxdetUpper

/-!
# Order eleven

Both Gram matrices switch to diagonal 11 and off-diagonal entries -1,3
in a hypothetical counterexample. The determinant check forces at
least three isolated vertices on each side, and at least three positions
on which all isolated rows agree. This contradicts their pair distances.
-/
namespace LeapsInBounds.Proofs.SmallEleven
open Matrix LeapsInBounds.HadamardMaxdet
open LeapsInBounds.Proofs.Third LeapsInBounds.Proofs.HadamardMaxdetUpper
open LeapsInBounds.Proofs.Eleven LeapsInBounds.Proofs.ElevenEntries
open LeapsInBounds.Proofs.HadamardGap
noncomputable section
set_option maxHeartbeats 1600000

private def realMatrix (M : Matrix V V ℤ) :=
  (switched M).map (Int.cast : ℤ → ℝ)

private theorem info {M : Matrix V V ℤ} (hM : IsSignMatrix M)
    (big : 108046319616 ≤ M.det^2) :
    Nice (realMatrix M * (realMatrix M)ᵀ) ∧
    (realMatrix M * (realMatrix M)ᵀ).det = ((M.det^2:ℤ):ℝ) ∧
    M.det^2 ≤ 120259084288 := by
  let B := realMatrix M
  let A := B * Bᵀ
  have he : A.det = ((M.det^2:ℤ):ℝ) := by
    have em : B.det = ((switched M).det:ℝ) := by
      simpa [B,realMatrix] using ((Int.castRingHom ℝ).map_det (switched M)).symm
    rw [← phase_square M, Int.cast_pow, sq]
    exact (det_mul B Bᵀ).trans (by rw [det_transpose,em])
  have hp : A.PosSemidef := by simpa [A] using posSemidef_self_mul_conjTranspose B
  have ent (i j : V) : A i j = (corr (switched M) i j : ℝ) := by
    simp [A,B,realMatrix,corr,Matrix.mul_apply]
  let S := insert (3:ℝ) (Set.range fun z : V × V => A z.1 z.2)
  have hf : S.Finite := (Set.finite_range _).insert _
  have hb : 108046319616 ≤ A.det := by rw [he]; exact_mod_cast big
  have hg : Good 11 S A := by
    refine ⟨hp.posDef_iff_det_ne_zero.mpr (by linarith), ?_, ?_⟩
    · intro i
      rw [ent,HadamardGap.diagonal (switch_sign hM)]
      norm_num [V]
    · intro i j _
      refine ⟨Set.mem_insert_of_mem _ ⟨(i,j),rfl⟩,?_⟩
      rw [ent]
      exact phase_three (by decide : 11 % 4 = 3) hM i j
  have alpha := alphabet (Set.mem_insert _ _) hf (Fintype.card_fin 11) hg hb
  have ub := overall (Set.mem_insert _ _) hf (Fintype.card_fin 11) hg
  rw [he] at ub
  refine ⟨⟨⟨by norm_num,hg.pd,by intro i; exact (hg.diag i).trans (by norm_num),?_⟩,alpha⟩,he,?_⟩
  · intro i j ij
    change 1 ≤ |A i j|
    rcases alpha i j ij with e|e <;> norm_num [e]
  · exact_mod_cast ub

public theorem upper_11 : UpperBound 11 327680 := by
  intro M hM
  by_contra! bad
  norm_num at bad
  have dv : (1024:ℤ) ∣ |M.det| := by
    have d : (1024:ℤ) ∣ M.det := two_pow_dvd_det (n:=11) (by decide) M hM
    rcases le_total M.det 0 with hh|hh
    · rw [abs_of_nonpos hh]
      exact dvd_neg.mpr d
    · rwa [abs_of_nonneg hh]
  obtain ⟨z,hz⟩ := dv
  have lo : 321 ≤ z := by omega
  have big : 108046319616 ≤ M.det ^ 2 := by
    rw [← sq_abs,hz]
    nlinarith
  obtain ⟨a,ea,u⟩ := info hM big
  obtain ⟨b,eb,_⟩ := info (transSign hM) (by rw [det_transpose]; exact big)
  have hi : z ≤ 338 := by
    rw [← sq_abs,hz] at u
    by_contra! q
    nlinarith [show 339 ≤ z by omega]
  let j := (z-321).toNat
  have hj : j < 18 := by unfold j; omega
  have e : M.det ^ 2 = target j := by
    rw [← sq_abs,hz,target,show 321+(j:ℤ) = z by unfold j; omega,mul_comm (1024:ℤ)]
  rw [e] at ea
  have tr : realMatrix Mᵀ = (realMatrix M)ᵀ := by
    unfold realMatrix
    rw [← switch_T]
    rfl
  rw [tr,transpose_transpose] at b eb
  rw [det_transpose,e] at eb
  refine impossible a b rfl (mul_assoc _ _ _) ?_ (special a hj ea) (special b hj eb)
  intro i k
  change (↑(switched M i k) : ℝ) = 1 ∨ (↑(switched M i k) : ℝ) = -1
  exact_mod_cast switch_sign hM i k

end
end LeapsInBounds.Proofs.SmallEleven
