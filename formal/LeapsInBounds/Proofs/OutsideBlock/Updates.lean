module
public import LeapsInBounds.Proofs.OutsideBlock.Ceilings

/-!
A symmetric rank-two update, and a principal cofactor from the same identity.
All scalar products in these formulas use the inverse of the original Gram matrix.
-/
@[expose] public section
noncomputable section
namespace LeapsInBounds.Proofs.OutsideBlock
open LeapsInBounds.Proofs.Third Matrix Finset

set_option maxHeartbeats 1500000

variable {I : Type} [Fintype I] [DecidableEq I] {n u : ℝ} {S : Set ℝ} {G : Matrix I I ℝ}


def basis (i : I) : I → ℝ := Pi.single i 1

omit [Fintype I] in
@[simp] theorem basis_apply (i j : I) : basis i j = if j = i then 1 else 0 :=
  Pi.single_apply _ _ _

def change (G : Matrix I I ℝ) (i : I) (w : I → ℝ) : Matrix I I ℝ :=
  G + (twoRows w (basis i))ᴴ * twoRows (basis i) w

omit [Fintype I] in
theorem change_apply (G : Matrix I I ℝ) (i : I) (w : I → ℝ) (j k : I) :
    change G i w j k = G j k + (if j = i then w k else 0) +
      (if k = i then w j else 0) := by
  simp [Function.swap, change, twoRows, Matrix.mul_apply, Fin.sum_univ_two]
  split_ifs <;> ring

theorem mixed (G : Matrix I I ℝ) (C D : Matrix (Fin 2) I ℝ) (i j : Fin 2) :
    (C * G⁻¹ * Dᴴ) i j = innerB G (C i) (D j) := by
  rw [innerB, dotProduct_mulVec, ← mul_apply_eq_vecMul, Matrix.mul_apply]
  simp [dotProduct]

theorem det_change (h : G.PosDef) (i : I) (w : I → ℝ) :
    (change G i w).det = G.det *
      ((1 + innerB G (basis i) w)^2 - innerB G (basis i) (basis i) * innerB G w w) := by
  rw [change, det_add_mul _ _ (isUnit_iff_ne_zero.mpr h.det_pos.ne'), det_fin_two]
  simp only [Matrix.add_apply, mixed, Matrix.one_apply, zero_ne_one, one_ne_zero,
    ite_true, ite_false, zero_add]
  change G.det * ((1 + innerB G (basis i) w) * (1 + innerB G w (basis i)) -
    innerB G (basis i) (basis i) * innerB G w w) = _
  rw [innerB_symm h w (basis i), sq]

theorem inner_basis (G : Matrix I I ℝ) (i j : I) :
    innerB G (basis i) (basis j) = G⁻¹ i j := by
  simp [basis,innerB, mulVec_single]

theorem inner_left (G : Matrix I I ℝ) (a : ℝ) (v w : I → ℝ) :
    innerB G (a • v) w = a * innerB G v w := by
  simp only [innerB,smul_dotProduct,smul_eq_mul]

theorem inner_right (G : Matrix I I ℝ) (a : ℝ) (v w : I → ℝ) :
    innerB G v (a • w) = a * innerB G v w := by
  simp only [innerB,Matrix.mulVec_smul,dotProduct_smul,smul_eq_mul]

theorem inner_diff (G : Matrix I I ℝ) (v w x : I → ℝ) :
    innerB G (v-w) x = innerB G v x - innerB G w x := by
  simp only [innerB,sub_dotProduct]

theorem inner_diff' (G : Matrix I I ℝ) (v w x : I → ℝ) :
    innerB G x (v-w) = innerB G x v - innerB G x w := by
  simp only [innerB,mulVec_sub,dotProduct_sub]

/-- Delete the index i. Comparing the two formulas for a diagonal increment
avoids any cofactor signs, indexing choices or assumption on the ordering of I. -/
theorem deleted (h : Good n S G) (i : I) :
    G.det * innerB G (basis i) (basis i) =
      (G.submatrix (fun j : {j // j ≠ i} => j.val) (fun j : {j // j ≠ i} => j.val)).det := by
  let e := pivot i
  let B := G.submatrix (fun j : {j // j ≠ i} => j.val) (fun j : {j // j ≠ i} => j.val)
  let v : {j // j ≠ i} → ℝ := fun j => G i j.val
  let w := (1/2:ℝ) • basis i
  have hp : B.PosDef := h.pd.submatrix Subtype.val_injective
  have h0 : G.submatrix e e = border n B v := peel (h.sub e.injective)
  have h1 : (change G i w).submatrix e e = border (n+1) B v := by
    have pv (x : Unit) : e (.inl x) = i := rfl
    have pr (x : {j // j ≠ i}) : e (.inr x) = x.val := rfl
    ext (_|j) (_|k)
    · simp [pv,change_apply,w,border,h.diag]
      ring
    · simp [pv,pr,change_apply,w,border,oneRow,k.property,v]
    · simp [pv,pr,change_apply,w,border,oneRow,Function.swap,j.property,v,h.symm i j.val]
    · simp [pr,change_apply,w,border,j.property,k.property,B]
  have a := congrArg Matrix.det h0
  have b := congrArg Matrix.det h1
  rw [det_submatrix_equiv_self,det_border hp,width] at a b
  rw [det_change h.pd] at b
  dsimp only [w] at b
  rw [inner_left,inner_right] at b
  change _ = B.det
  linarith only [b,a]

end LeapsInBounds.Proofs.OutsideBlock
