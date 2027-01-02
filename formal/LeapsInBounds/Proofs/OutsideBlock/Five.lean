module
public import LeapsInBounds.Proofs.OutsideBlock.Sizes91
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.Field.ZMod

/-!
An elementary obstruction over the field with five elements.
Three independent, mutually orthogonal null vectors cannot be perpendicular
to a vector of square norm 7 in dimension seven. The determinant would be −7.
-/
@[expose] public section
noncomputable section
namespace LeapsInBounds.Proofs.OutsideBlock
open LeapsInBounds.Proofs.Third Matrix Finset

set_option maxHeartbeats 200000


abbrev F := ZMod 5
local instance fivePrime : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {J : Type} [Fintype J] [DecidableEq J]

theorem hyperbolic (D : Matrix (Fin 3) (Fin 3) F) :
    (fromBlocks (0 : Matrix (Fin 3) (Fin 3) F) 1 1 D).det = -1 := by
  let T := fromBlocks (1 : Matrix (Fin 3) (Fin 3) F) 0 (1-D) (1 : Matrix (Fin 3) (Fin 3) F)
  have hd : T.det = 1 := by simp [T]
  have he : T * fromBlocks (0 : Matrix (Fin 3) (Fin 3) F) 1 1 D =
      fromBlocks (0 : Matrix (Fin 3) (Fin 3) F) 1 1 (1 : Matrix (Fin 3) (Fin 3) F) := by
    simp [T,fromBlocks_multiply]
  have hm := congrArg Matrix.det he
  rw [det_mul,hd,one_mul,det_fromBlocks_one₂₂] at hm
  simpa [Matrix.det_neg,show (-1:F)^3 = -1 by decide] using hm

theorem extendedDet (D : Matrix (Fin 3) (Fin 3) F)
    (V : Matrix (Fin 3) Unit F) (W : Matrix Unit (Fin 3) F)
    (R : Matrix Unit Unit F) (hr : R.det = 7) :
    (fromBlocks (fromBlocks (0 : Matrix (Fin 3) (Fin 3) F) 1 1 D) (fromRows 0 V) (fromCols 0 W) R).det = -7 := by
  have hu : IsUnit R.det := isUnit_iff_ne_zero.mpr (by rw [hr]; decide)
  let _ := (R.isUnit_iff_isUnit_det.mpr hu).invertible
  have he : fromBlocks (0 : Matrix (Fin 3) (Fin 3) F) 1 1 D - (fromRows 0 V) * ⅟R * (fromCols 0 W) =
      fromBlocks (0 : Matrix (Fin 3) (Fin 3) F) 1 1 (D - V * ⅟R * W) := by
    rw [fromRows_mul,fromRows_mul_fromCols]
    ext (i|i) (j|j) <;> simp
  rw [det_fromBlocks₂₂,he,hr,hyperbolic,mul_neg_one]

omit [DecidableEq J] in
theorem square_gram {K : Type} [Fintype K] [DecidableEq K] (A : Matrix K J F)
    (h : Fintype.card K = Fintype.card J) : ∃ x, (A * Aᵀ).det = x^2 := by
  let e := Fintype.equivOfCardEq h
  let B := A.submatrix id e
  have eq : B * Bᵀ = A * Aᵀ := by
    simp [B]
  refine ⟨B.det,?_⟩
  rw [← eq,det_mul,det_transpose,sq]

omit [DecidableEq J] in
theorem dual_rows (A : Matrix (Fin 3) J F) (ha : LinearIndependent F A.row) :
    ∃ B : Matrix (Fin 3) J F, A * Bᵀ = 1 := by
  have hs : Function.Surjective A.mulVec :=
    (mulVec_surjective_iff_rank_eq_card (M := A)).mpr (LinearIndependent.rank_matrix (M := A) ha)
  choose b hb using fun i : Fin 3 => hs ((1 : Matrix (Fin 3) (Fin 3) F).col i)
  refine ⟨of b,?_⟩
  ext i j
  exact congrFun (hb j) i

omit [DecidableEq J] in
theorem no_three (hJ : Fintype.card J = 7)
    (x : Fin 3 → J → F) (hx : LinearIndependent F x)
    (ho : ∀ i j, x i ⬝ᵥ x j = 0) (hs : ∀ i, ∑ j,x i j = 0) : False := by
  let A := Matrix.of x
  let c : Matrix Unit J F := Matrix.of fun _ _ => 1
  obtain ⟨B,hb⟩ := dual_rows A hx
  have h1 : B * Aᵀ = 1 := by simpa using congrArg Matrix.transpose hb
  have h2 : A * Aᵀ = 0 := by ext i j; exact ho i j
  have h3 : A * cᵀ = 0 := by
    ext i j
    simpa [Matrix.mul_apply,A,c] using hs i
  have h4 : c * Aᵀ = 0 := by simpa using congrArg Matrix.transpose h3
  have h5 : (c * cᵀ).det = 7 := by
    simp [det_unique,Matrix.mul_apply,c,hJ]
  let T := fromRows (fromRows A B) c
  obtain ⟨a,hsq⟩ := square_gram T (by simp [hJ])
  dsimp only [T] at hsq
  rw [transpose_fromRows, transpose_fromRows, fromRows_mul_fromCols,
    fromRows_mul_fromCols,fromRows_mul,mul_fromCols,hb,h1,h2,h3,h4,extendedDet _ _ _ _ h5] at hsq
  exact (by decide : ∀ t : ZMod 5, (-7 : ZMod 5) ≠ t^2) a hsq

end LeapsInBounds.Proofs.OutsideBlock
