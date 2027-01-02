import LeapsInBounds.Proofs.ThreeSteps.External
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.ThreeSteps
open Finset LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

open SimpleGraph LeapsInBounds.Proofs.CubicWalks LeapsInBounds.Proofs.RegularDefectTwo
  LeapsInBounds.Proofs.RegularDefectOne
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {d : ℕ} {x y z a b c v w : V}

open Matrix Polynomial

/-- The degree-ten cubic is already below -3 to the left of -5. -/
lemma lowest (h : DefE G 10 3 3) (hA : (G.adjMatrix ℝ).IsHermitian) (k : V) :
    -5 ≤ hA.eigenvalues k := by
  set l := hA.eigenvalues k with hl
  by_contra! low
  have le := (abs_le.mp (abs_Gpoly_le h.toReg hA k (by rw [← hl]; norm_num; linarith))).1
  rw [← hl] at le
  have val : (Gpoly 10 3).eval l = l^3 + l^2 - 18*l - 9 := by
    norm_num [Gpoly, sum_range_succ, wp]
    ring
  rw [val] at le
  norm_num at le
  have pos := mul_neg_of_neg_of_pos (show l + 5 < 0 by linarith)
    (show 0 < l ^ 2 - 4 * l + 2 by nlinarith [sq_nonneg l])
  linarith

omit [DecidableEq V] in
lemma transpose_dot (u v : V → ℝ) :
    u ⬝ᵥ (G.adjMatrix ℝ *ᵥ v) = (G.adjMatrix ℝ *ᵥ u) ⬝ᵥ v := by
  rw [dotProduct_mulVec, ← mulVec_transpose, transpose_adjMatrix]

omit [DecidableEq V] in
lemma ip (v w : EuclideanSpace ℝ V) : inner ℝ v w = (⇑v : V → ℝ) ⬝ᵥ (⇑w : V → ℝ) := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

lemma cut_spectrum (h : DefE G 10 3 3) (f : V → ℝ) :
    -5 * (f ⬝ᵥ f) ≤ f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f) := by
  have hA : (G.adjMatrix ℝ).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [conjTranspose_eq_transpose_of_trivial]
    exact G.isSymm_adjMatrix
  let u := hA.eigenvectorBasis
  let v : EuclideanSpace ℝ V := WithLp.toLp 2 f
  let w : EuclideanSpace ℝ V := WithLp.toLp 2 (G.adjMatrix ℝ *ᵥ f)
  have ev (k : V) : inner ℝ (u k) w = hA.eigenvalues k * inner ℝ (u k) v := by
    rw [ip, ip]
    change (⇑(u k) : V → ℝ) ⬝ᵥ (G.adjMatrix ℝ *ᵥ f) = _
    rw [transpose_dot, show G.adjMatrix ℝ *ᵥ (⇑(u k) : V → ℝ) =
      hA.eigenvalues k • (⇑(u k) : V → ℝ) from hA.mulVec_eigenvectorBasis k, smul_dotProduct]
    rfl
  change -5 * ((⇑v : V → ℝ) ⬝ᵥ (⇑v : V → ℝ)) ≤ (⇑v : V → ℝ) ⬝ᵥ (⇑w : V → ℝ)
  rw [← ip, ← ip, ← u.sum_inner_mul_inner v v, ← u.sum_inner_mul_inner v w, mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [ev, real_inner_comm v (u k)]
  nlinarith [mul_nonneg (sub_nonneg.mpr (lowest h hA k)) (sq_nonneg (inner ℝ v (u k)))]

end
end LeapsInBounds.Proofs.ThreeSteps
