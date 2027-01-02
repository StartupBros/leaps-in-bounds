module
public import LeapsInBounds.Proofs.OutsideBlock.Kernel

/-!
Lift kernel vectors to integers. A dot product of their images is
divisible by 25. Cancelling a single factor of five on the other side
forces pairwise orthogonality of the original coefficients modulo five.
-/
@[expose] public section
noncomputable section
namespace LeapsInBounds.Proofs.OutsideBlock
open LeapsInBounds.Proofs.Third Matrix Finset

set_option maxHeartbeats 1500000

attribute [local instance] prime5
variable {J : Type} [Fintype J] [DecidableEq J]


variable {f : P → J}

def lift5 (x : J → F) : J → ℤ := fun j => (x j).val
def mod5 (X : Matrix P P ℤ) : Matrix P P F := X.map (Int.castRingHom F)

omit [Fintype J] [DecidableEq J] in
@[simp] theorem cast_lift (x : J → F) (i : J) : (↑(lift5 x i) : F) = x i := by
  simp [lift5,F]

omit [Fintype J] in
theorem map_base {X : Matrix P P ℤ} (hg : X * Xᵀ = blocks ℤ f) :
    mod5 X * (mod5 X)ᵀ = blocks F f := by
  have a := congrArg (fun T : Matrix P P ℤ => T.map (Int.castRingHom F)) hg
  rw [Matrix.map_mul] at a
  unfold mod5
  rw [← Matrix.transpose_map, a]
  ext i j
  by_cases he : i = j <;> by_cases hf : f j = f i <;> simp [blocks,he,hf] <;> decide

omit [Fintype J] [DecidableEq J] in
theorem div_image (X : Matrix P P ℤ) (x : J → F)
    (hx : (mod5 X)ᵀ *ᵥ (x ∘ f) = 0) (i : P) :
    (5:ℤ) ∣ (Xᵀ *ᵥ (lift5 x ∘ f)) i := by
  rw [← show ((5:ℕ):ℤ) = 5 by norm_num,← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simpa [Matrix.mulVec,dotProduct,mod5,F,lift5] using congrFun hx i

omit [DecidableEq J] in
theorem div_sum (x : J → F) (hx : ∑ j,x j = 0) : (5:ℤ) ∣ ∑ j,lift5 x j := by
  rw [← show ((5:ℕ):ℤ) = 5 by norm_num,← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simpa [Int.cast_sum,F,lift5] using hx

namespace Classes
variable (d : Classes f)
include d

theorem pairing {X : Matrix P P ℤ} (hg : X * Xᵀ = blocks ℤ f) (x y : J → ℤ) :
    (Xᵀ *ᵥ (x ∘ f)) ⬝ᵥ (Xᵀ *ᵥ (y ∘ f)) =
      1820 * (x ⬝ᵥ y) - 169 * (∑ j,x j) * (∑ j,y j) := by
  rw [Matrix.mulVec_transpose,← dotProduct_mulVec,mulVec_mulVec,hg]
  have h : ∑ i,x (f i)*y (f i) = 13 * ∑ j,x j*y j := d.all_sum (fun j => x j*y j)
  simp only [dotProduct,d.compressed,Function.comp_apply,mul_sub,← mul_assoc,Finset.sum_sub_distrib]
  have h1 : ∑ i,x (f i)*140*y (f i) = 140 * ∑ i,x (f i)*y (f i) := by
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  rw [h1,h,← Finset.sum_mul,← Finset.sum_mul,d.all_sum]
  ring

theorem orthogonal {X : Matrix P P ℤ} (hg : X * Xᵀ = blocks ℤ f)
    (x y : J → F) (hx : (mod5 X)ᵀ *ᵥ (x ∘ f) = 0) (hy : (mod5 X)ᵀ *ᵥ (y ∘ f) = 0)
    (sx : ∑ j,x j = 0) (sy : ∑ j,y j = 0) :
    x ⬝ᵥ y = 0 := by
  have hi : (25:ℤ) ∣ (Xᵀ *ᵥ (lift5 x ∘ f)) ⬝ᵥ (Xᵀ *ᵥ (lift5 y ∘ f)) := by
    apply Finset.dvd_sum
    intro i _
    exact mul_dvd_mul (div_image X x hx i) (div_image X y hy i)
  rw [d.pairing hg] at hi
  have hj : (25:ℤ) ∣ 169 * (∑ j,lift5 x j) * (∑ j,lift5 y j) :=
    mul_dvd_mul (dvd_mul_of_dvd_right (div_sum x sx) _) (div_sum y sy)
  have h : (5:ℤ) ∣ lift5 x ⬝ᵥ lift5 y := by omega
  have h' := (ZMod.intCast_zmod_eq_zero_iff_dvd (lift5 x ⬝ᵥ lift5 y) 5).mpr h
  simpa [dotProduct,lift5,F] using h'

theorem impossible (X : Matrix P P ℤ) (hg : X * Xᵀ = blocks ℤ f) : False := by
  obtain ⟨x,hx,hk,hs⟩ := d.triple (map_base hg)
  exact no_three d.card x hx (fun i j => d.orthogonal hg _ _ (hk i) (hk j) (hs i) (hs j)) hs

end Classes

end LeapsInBounds.Proofs.OutsideBlock
