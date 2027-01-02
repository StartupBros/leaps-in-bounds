module
public import LeapsInBounds.Proofs.OutsideBlock.Copies

/-!
Column differences use the alphabet 0, ±4. The L1 mass of a short
difference is small. At a common middle column the coordinate products
of successive differences are nonpositive, so the cross term costs far
less than a generic inner-product bound.
-/
@[expose] public section
noncomputable section
namespace LeapsInBounds.Proofs.OutsideBlock
open LeapsInBounds.Proofs.Third Matrix Finset

set_option maxHeartbeats 1500000

variable {I : Type} [Fintype I] [DecidableEq I] {n u : ℝ} {S : Set ℝ} {G : Matrix I I ℝ}


def mass (x : I → ℝ) := ∑ i, |x i|

omit [DecidableEq I] in
theorem mass_nonneg (x : I → ℝ) : 0 ≤ mass x :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

omit [DecidableEq I] in
theorem mass_bound (M : Matrix I I ℝ) (x y : I → ℝ)
    (h : ∀ i j, x i * (M i j * y j) ≤ 3 * |x i| * |y j|) :
    x ⬝ᵥ (M *ᵥ y) ≤ 3 * mass x * mass y := by
  unfold dotProduct mulVec mass
  simp only [dotProduct,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm (f := fun j i => 3 * |x i| * |y j|)]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j

theorem term_bound (a b t : ℝ) (h : |t| ≤ 3) : a * (t * b) ≤ 3 * |a| * |b| := by
  apply (le_abs_self _).trans
  rw [abs_mul,abs_mul,←mul_assoc,mul_comm |a|]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (abs_nonneg _)) (abs_nonneg _)

theorem cs_self (h : G.PosDef) (w : I → ℝ) :
    (w ⬝ᵥ w)^2 ≤ (w ⬝ᵥ (G *ᵥ w)) * innerB G w w := by
  have ht := h.star_dotProduct_mulVec_mul_le w (G⁻¹ *ᵥ w)
  have e : G *ᵥ (G⁻¹ *ᵥ w) = w := by
    rw [mulVec_mulVec,mul_nonsing_inv G (isUnit_iff_ne_zero.mpr h.det_pos.ne'),one_mulVec]
  rw [e] at ht
  simpa [sq,innerB,dotProduct_comm (G⁻¹ *ᵥ w)] using ht

variable {L H C E Z : ℝ} (r : Ready G u L H C E Z) {i j : I}

namespace Ready
include r

theorem formCap (w : I → ℝ) :
    w ⬝ᵥ (G *ᵥ w) ≤ u * (w ⬝ᵥ w) + 3 * mass w * mass w := by
  have ha : w ⬝ᵥ ((G-u • (1 : Matrix I I ℝ)) *ᵥ w) ≤ 3 * mass w * mass w := by
    apply mass_bound
    intro i j
    apply term_bound
    have h : |profile G u j i| ≤ 3 := by
      rcases r.bit j i with e|e <;> rw [e] <;> norm_num
    simpa [profile_apply,Matrix.one_apply] using h
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul] at ha
  linarith only [ha]

theorem length_four (i j : I) :
    let w := profile G u i - profile G u j
    w ⬝ᵥ w = 4 * mass w := by
  dsimp only
  rw [dotProduct,mass,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Pi.sub_apply]
  rcases r.bit i k with ei|ei <;> rcases r.bit j k with ej|ej <;> rw [ei,ej] <;> norm_num

theorem light (ne : i ≠ j) (he : G i j = 3) :
    mass (profile G u i - profile G u j) ≤ (29/200)*u := by
  let w := profile G u i - profile G u j
  have hw : w ⬝ᵥ w = 4 * mass w := r.length_four i j
  have hc := cs_self r.ok.pd w
  have ha : innerB G w w ≤ 521/1000 := (r.adjacent ne he).trans r.lim.stepMax
  have hn : 0 ≤ w ⬝ᵥ (G *ᵥ w) := by
    simpa using r.ok.pd.posSemidef.dotProduct_mulVec_nonneg w
  have hb := mul_le_mul ha (r.formCap w) hn (by norm_num)
  have hu : 20 ≤ u := r.lim.scale
  by_contra! bad
  change 29/200 * u < mass w at bad
  have hs : 0 < mass w := by linarith
  rw [hw] at hc hb
  linarith only [hc,hb,mul_lt_mul_of_pos_left bad hs,sq_nonneg (mass w)]

theorem oriented (i j k : I) :
    innerB G (profile G u i-profile G u j) (profile G u j-profile G u k) * u^2 ≤
      3 * mass (profile G u i-profile G u j) * mass (profile G u j-profile G u k) := by
  let x := profile G u i-profile G u j
  let y := profile G u j-profile G u k
  have he : innerB G x y * u^2 = x ⬝ᵥ ((u^2 • G⁻¹) *ᵥ y) := by
    rw [Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,innerB,mul_comm]
  rw [he]
  apply mass_bound
  intro a b
  rw [Matrix.smul_apply,smul_eq_mul]
  by_cases hab : a = b
  · subst b
    have hxy : x a * y a ≤ 0 := by
      dsimp only [x,y,Pi.sub_apply]
      rcases r.bit i a with hi|hi <;> rcases r.bit j a with hj|hj <;>
        rcases r.bit k a with hk|hk <;> rw [hi,hj,hk] <;> norm_num
    have hx : 0 ≤ G⁻¹ a a := by rw [← inner_basis]; exact nonnegX r.ok.pd _
    have hs := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sq_nonneg u) hx) hxy
    apply le_trans _ (show 0 ≤ 3 * |x a| * |y a| by positivity)
    linarith only [hs]
  exact term_bound _ _ _ (r.offdiag hab)

end Ready

end LeapsInBounds.Proofs.OutsideBlock
