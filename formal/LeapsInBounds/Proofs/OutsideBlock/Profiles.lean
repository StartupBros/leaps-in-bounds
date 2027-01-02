module
public import LeapsInBounds.Proofs.OutsideBlock.Caps

/-!
Column profiles and their energy in the inverse Gram form.
The diagonal correction p is squeezed by deleting an index and by adjoining a copy.
-/
@[expose] public section
noncomputable section
namespace LeapsInBounds.Proofs.OutsideBlock
open LeapsInBounds.Proofs.Third Matrix Finset

set_option maxHeartbeats 1500000

variable {I : Type} [Fintype I] [DecidableEq I] {n u : ℝ} {S : Set ℝ} {G : Matrix I I ℝ}


def profile (G : Matrix I I ℝ) (u : ℝ) (i : I) : I → ℝ :=
  G *ᵥ basis i - u • basis i

def corrDiag (G : Matrix I I ℝ) (u : ℝ) (i : I) :=
  u - u^2 * innerB G (basis i) (basis i)

def energy (G : Matrix I I ℝ) (u : ℝ) (i j : I) :=
  innerB G (profile G u i - profile G u j) (profile G u i - profile G u j)

theorem profile_apply (G : Matrix I I ℝ) (u : ℝ) (i j : I) :
    profile G u i j = G j i - u * (if j = i then 1 else 0) := by
  simp [profile,basis,mulVec_single,Pi.single_apply]

theorem eval_profile (h : G.PosDef) (i : I) (u : ℝ) (v : I → ℝ) :
    innerB G (profile G u i) v = v i - u * innerB G (basis i) v := by
  rw [profile,inner_diff,inner_left,← innerB_symm h v (G *ᵥ basis i)]
  have e : G⁻¹ *ᵥ (G *ᵥ basis i) = basis i := by
    rw [mulVec_mulVec,nonsing_inv_mul G (isUnit_iff_ne_zero.mpr h.det_pos.ne'),one_mulVec]
  rw [innerB,e]
  simp [basis]

theorem profile_self (h : Good n S G) (hu : u = n-3) (i : I) :
    profile G u i i = 3 := by
  rw [profile_apply,h.diag, ite_eq_left rfl,hu]
  ring

theorem profile_allowed (h : Good n S G) (hu : u = n-3) (i j : I) :
    allowed (profile G u i j) := by
  by_cases hj : j = i
  · subst j
    exact Or.inr (Or.inl (profile_self h hu i))
  simpa [profile_apply,hj] using (h.entry j i hj).2

theorem profile_norm (h : Good n S G) (hu : u = n-3) (i : I) :
    innerB G (profile G u i) (profile G u i) = 3 - corrDiag G u i := by
  rw [eval_profile h.pd,profile_self h hu,innerB_symm h.pd,eval_profile h.pd,
    basis_apply, ite_eq_left rfl,corrDiag]
  ring

theorem profile_cross (h : Good n S G) (i j : I) (hne : i ≠ j) (u : ℝ) :
    innerB G (profile G u i) (profile G u j) = G i j + u^2 * innerB G (basis i) (basis j) := by
  rw [eval_profile h.pd,profile_apply, ite_eq_right hne,
    innerB_symm h.pd,eval_profile h.pd,basis_apply,ite_eq_right hne.symm,innerB_symm h.pd]
  ring

theorem energy_eq (h : Good n S G) (hu : u = n-3) (i j : I) (hne : i ≠ j) :
    energy G u i j = 6 - corrDiag G u i - corrDiag G u j -
      2 * (G i j + u^2 * innerB G (basis i) (basis j)) := by
  rw [energy,innerB_sub h.pd,profile_norm h hu,profile_norm h hu,profile_cross h i j hne]
  ring

theorem nonnegX (h : G.PosDef) (i : I) : 0 ≤ innerB G (basis i) (basis i) :=
  innerB_nonneg h _

theorem diag_lower {L V : ℝ} (h : Good n S G)
    (hr : Roof n (Fintype.card I - 1) V) (ha : u^2 * V ≤ (u-L) * G.det) (i : I) :
    L ≤ corrDiag G u i := by
  let B := G.submatrix (fun j : {j // j ≠ i} => j.val) (fun j : {j // j ≠ i} => j.val)
  have hb : Good n S B := h.sub Subtype.val_injective
  have hd := Fintype.card_congr (pivot i)
  rw [Fintype.card_sum,Fintype.card_unit] at hd
  have he : G.det * innerB G (basis i) (basis i) ≤ V := by
    rw [deleted h i]
    exact hr (by omega) hb
  apply le_of_mul_le_mul_right _ h.pd.det_pos
  unfold corrDiag
  linarith only [ha, mul_le_mul_of_nonneg_left he (sq_nonneg u)]

theorem diag_upper {H V : ℝ} (h : Good n S G) (hu : u = n-3)
    (hv : 0 ≤ V) (hr : Roof n (Fintype.card I + 1) V) (ha : V ≤ (u+H) * G.det) (i : I) :
    corrDiag G u i ≤ H := by
  have he := edgeCap hv hr rfl h (profile G u i) (profile_allowed h hu i)
  rw [det_border h.pd,width,profile_norm h hu] at he
  apply le_of_mul_le_mul_right _ h.pd.det_pos
  linarith only [ha,he,congrArg (fun x => x * G.det) hu]

end LeapsInBounds.Proofs.OutsideBlock
