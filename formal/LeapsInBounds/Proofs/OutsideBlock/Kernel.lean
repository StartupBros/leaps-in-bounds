module
public import LeapsInBounds.Proofs.OutsideBlock.Classes

/-!
In characteristic five any integral factor would have at least three
independent kernel vectors. All are constant on the seven classes.
-/
@[expose] public section
noncomputable section
namespace LeapsInBounds.Proofs.OutsideBlock
open LeapsInBounds.Proofs.Third Matrix Finset

set_option maxHeartbeats 1500000

attribute [local instance] prime5
variable {J : Type} [Fintype J] [DecidableEq J]


variable {f : P → J}

omit [Fintype J] in
theorem kernel_constant {w : P → F} (hw : blocks F f *ᵥ w = 0)
    {i j : P} (he : f i = f j) : w i = w j := by
  have h : (blocks F f *ᵥ w) i = (blocks F f *ᵥ w) j := by rw [hw]; rfl
  rw [blockAction,blockAction,he] at h
  have h' := add_right_cancel (sub_left_inj.mp h)
  exact mul_left_cancel₀ (by decide : (88:F) ≠ 0) h'

namespace Classes
variable (d : Classes f)
include d

theorem reduce {M : Matrix P P F} (hg : M * Mᵀ = blocks F f)
    (v : P → F) (hv : Mᵀ *ᵥ v = 0) :
    ∃ x : J → F, v = x ∘ f ∧ ∑ j,x j = 0 := by
  have hw : blocks F f *ᵥ v = 0 := by
    rw [← hg,← mulVec_mulVec,hv,mulVec_zero]
  choose r hr using d.onto
  let x := v ∘ r
  have he : v = x ∘ f := by
    ext i
    exact kernel_constant hw (hr (f i)).symm
  refine ⟨x,he,?_⟩
  rw [he] at hw
  have ha := congrFun hw (0 : P)
  rw [d.compressed,show (140:F)=0 by decide,zero_mul,zero_sub,Pi.zero_apply,neg_eq_zero] at ha
  exact (mul_eq_zero.mp ha).resolve_left (by decide)

theorem triple {M : Matrix P P F} (hg : M * Mᵀ = blocks F f) :
    ∃ x : Fin 3 → J → F, LinearIndependent F x ∧
      (∀ i, Mᵀ *ᵥ (x i ∘ f) = 0) ∧ ∀ i, ∑ j,x i j = 0 := by
  let K := Mᵀ.mulVecLin.ker
  have hr : 3 ≤ Module.finrank F K := by
    have ht := Matrix.rank_mul_ge M Mᵀ
    have hd : Mᵀ.rank + Module.finrank F K = Fintype.card P := by
      simpa only [Matrix.finrank_range_mulVecLin,K,Module.finrank_fintype_fun_eq_card] using
        Mᵀ.mulVecLin.finrank_range_add_finrank_ker
    rw [show Fintype.card P = 91 by simp [P],Matrix.rank_transpose] at ht hd
    rw [hg] at ht
    have := d.small_rank
    omega
  obtain ⟨b,hb⟩ := exists_linearIndependent_of_le_finrank hr
  have hc := hb.map' K.subtype (LinearMap.ker_eq_bot.mpr K.subtype_injective)
  have hv (i : Fin 3) : Mᵀ *ᵥ (b i).val = 0 := (b i).property
  choose x hx hz using fun i => d.reduce hg (b i).val (hv i)
  refine ⟨x,?_,?_,hz⟩
  · apply LinearIndependent.of_comp (repeatMat F f).mulVecLin
    have e : ⇑(repeatMat F f).mulVecLin ∘ x = ⇑K.subtype ∘ b := by
      funext i
      exact (repeatVec f (x i)).trans (hx i).symm
    rw [e]
    exact hc
  · intro i
    rw [← hx]
    exact hv i

end Classes

end LeapsInBounds.Proofs.OutsideBlock
