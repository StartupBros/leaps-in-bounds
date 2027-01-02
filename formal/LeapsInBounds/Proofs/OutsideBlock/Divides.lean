module
public import LeapsInBounds.Proofs.ThirdApply
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
The divisibility argument of pinetail-a from HadamardMaxdetUpper.
MIT, copyright 2025 Daniel Munro. Only the algebraic part is needed.
-/
@[expose] public section
noncomputable section
namespace LeapsInBounds.Proofs.OutsideBlock
open LeapsInBounds.Proofs.Third Matrix Finset

set_option maxHeartbeats 1500000

open LeapsInBounds.HadamardMaxdet

/-- Any `n × n` `±1` matrix (`n ≥ 1`) has determinant divisible by `2^(n - 1)`. -/
theorem two_pow_dvd_det {n : ℕ} (hn : 1 ≤ n) (M : Matrix (Fin n) (Fin n) ℤ)
    (hM : IsSignMatrix M) : ((2 : ℤ) ^ (n - 1)) ∣ M.det := by
  have : NeZero n := ⟨by omega⟩
  -- Normalize column 0 to all `+1` by multiplying row `i` by `M i 0 ∈ {±1}`
  let S : Matrix (Fin n) (Fin n) ℤ := Matrix.diagonal (fun i => M i 0)
  let N : Matrix (Fin n) (Fin n) ℤ := S * M
  have hS_sq : S.det * S.det = 1 := by
    rw [Matrix.det_diagonal, ← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro i _
    rcases hM i 0 with h | h <;> simp [h]
  have hN_apply : ∀ i j, N i j = M i 0 * M i j := by
    intro i j
    simp [N, S, Matrix.diagonal_mul]
  have hN_sign : IsSignMatrix N := by
    intro i j
    rw [hN_apply]
    rcases hM i 0 with hi | hi <;> rcases hM i j with hj | hj <;> simp [hi, hj]
  -- Lower-triangular row operation matrix subtracting row 0 from rows i ≠ 0
  let E : Matrix (Fin n) (Fin n) ℤ :=
    Matrix.of fun i j => if i = j then 1 else if j = 0 then -1 else 0
  have hE_lt : E.IsLowerTriangular := by
    intro i j hij
    have hne : i ≠ j := ne_of_lt hij
    have hj0 : j ≠ 0 := by
      intro h0
      subst h0
      exact Nat.not_lt_zero i.val hij
    simp [E, hne, hj0]
  have hE_det : E.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular E hE_lt]
    apply Finset.prod_eq_one
    intro i _
    simp [E]
  -- Factor `E * N = W * B` where `W = diag(1, 2, ..., 2)`
  let W : Matrix (Fin n) (Fin n) ℤ := Matrix.diagonal (fun i : Fin n => if i = 0 then (1 : ℤ) else 2)
  let B : Matrix (Fin n) (Fin n) ℤ :=
    Matrix.of fun i j => if i = 0 then N 0 j else (N i j - N 0 j) / 2
  have hEN_eq : E * N = W * B := by
    ext i j
    rw [Matrix.mul_apply]
    have hWB : (W * B) i j = (if i = 0 then (1 : ℤ) else 2) * B i j := by
      simp [W, Matrix.diagonal_mul]
    rw [hWB]
    simp only [B, Matrix.of_apply]
    by_cases hi0 : i = 0
    · subst hi0
      simp only [ite_true, one_mul]
      rw [Finset.sum_eq_single (0 : Fin n)]
      · simp [E]
      · intro k _ hk0
        simp [E, hk0.symm, hk0]
      · intro h; exact absurd (Finset.mem_univ 0) h
    · simp only [hi0, ite_false]
      have hsum : ∑ k : Fin n, E i k * N k j = N i j - N 0 j := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hEi : E i i = 1 := by simp [E]
        rw [hEi, one_mul]
        have h0_mem : (0 : Fin n) ∈ Finset.univ.erase i :=
          Finset.mem_erase.mpr ⟨Ne.symm hi0, Finset.mem_univ 0⟩
        rw [← Finset.add_sum_erase _ _ h0_mem]
        have hE0 : E i 0 = -1 := by simp [E, hi0]
        rw [hE0, neg_one_mul]
        have hrest : ∑ k ∈ (Finset.univ.erase i).erase 0, E i k * N k j = 0 := by
          apply Finset.sum_eq_zero
          intro k hk
          have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
          have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          simp [E, hki.symm, hk0]
        rw [hrest, add_zero]
        ring
      rw [hsum]
      have heven : (2 : ℤ) ∣ (N i j - N 0 j) := by
        rcases hN_sign i j with h1 | h1 <;> rcases hN_sign 0 j with h2 | h2 <;>
          simp [h1, h2]
      exact (Int.mul_ediv_cancel' heven).symm
  have hW_det : W.det = (2 : ℤ) ^ (n - 1) := by
    rw [Matrix.det_diagonal]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : Fin n))]
    simp only [ite_true, one_mul]
    have hprod : ∏ i ∈ Finset.univ.erase (0 : Fin n), (if i = 0 then (1 : ℤ) else 2) =
        ∏ _i ∈ Finset.univ.erase (0 : Fin n), (2 : ℤ) := by
      apply Finset.prod_congr rfl
      intro i hi
      simp [(Finset.mem_erase.mp hi).1]
    rw [hprod, Finset.prod_const]
    have hcard : (Finset.univ.erase (0 : Fin n)).card = n - 1 := by simp
    rw [hcard]
  have hdet_eq : S.det * M.det = (2 : ℤ) ^ (n - 1) * B.det := by
    calc S.det * M.det = N.det := by rw [← Matrix.det_mul]
      _ = E.det * N.det := by rw [hE_det, one_mul]
      _ = (E * N).det := (Matrix.det_mul E N).symm
      _ = (W * B).det := by rw [hEN_eq]
      _ = W.det * B.det := Matrix.det_mul W B
      _ = (2 : ℤ) ^ (n - 1) * B.det := by rw [hW_det]
  refine ⟨S.det * B.det, ?_⟩
  calc M.det = (S.det * S.det) * M.det := by rw [hS_sq, one_mul]
    _ = S.det * (S.det * M.det) := by ring
    _ = S.det * ((2 : ℤ) ^ (n - 1) * B.det) := by rw [hdet_eq]
    _ = (2 : ℤ) ^ (n - 1) * (S.det * B.det) := by ring


end LeapsInBounds.Proofs.OutsideBlock
