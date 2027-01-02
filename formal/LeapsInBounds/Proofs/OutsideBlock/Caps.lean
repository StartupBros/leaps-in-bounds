module
public import LeapsInBounds.Proofs.OutsideBlock.Updates

/-!
A border has the stated ceiling even if its positive definiteness was not known
in advance. This gives an upper bound on every allowed one-row change.
-/
@[expose] public section
noncomputable section
namespace LeapsInBounds.Proofs.OutsideBlock
open LeapsInBounds.Proofs.Third Matrix Finset

set_option maxHeartbeats 1500000

variable {I : Type} [Fintype I] [DecidableEq I] {n u : ℝ} {S : Set ℝ} {G : Matrix I I ℝ}


def Roof (n : ℝ) (m : ℕ) (V : ℝ) : Prop :=
  ∀ {J : Type} [Fintype J] [DecidableEq J] {A : Matrix J J ℝ} {T : Set ℝ},
    Fintype.card J = m → Good n T A → A.det ≤ V

theorem roof_of_test {n m V : ℕ} (hn : 23 ≤ n) (hm : 0 < m) (hs : m ≤ n+1)
    (hc : ceilingTest n m V = true) : Roof n m V := by
  intro J _ _ A T hj h
  exact cap hn hm hs hc hj h

variable {m : ℕ} {V : ℝ}

theorem edgeCap (hv : 0 ≤ V) (hr : Roof n m V) (hd : Fintype.card I + 1 = m)
    (h : Good n S G) (v : I → ℝ) (hw : ∀ i, allowed (v i)) :
    (border n G v).det ≤ V := by
  by_cases he : (border n G v).det ≤ 0
  · exact he.trans hv
  have hp : 0 < (border n G v).det := lt_of_not_ge he
  have ha : (border n G v).PosSemidef := by
    let _ := h.pd.isUnit.invertible
    have hwid : 0 < width n G v := by
      rw [det_border h.pd] at hp
      exact pos_of_mul_pos_right hp h.pd.det_pos.le
    have e : of (fun (_ _ : Unit) => n) - oneRow v * G⁻¹ * (oneRow v)ᴴ =
        diagonal (fun _ => width n G v) := by
      ext i j
      rw [Matrix.sub_apply,prod_entry]
      simp [oneRow,width,Subsingleton.elim i j]
      rfl
    rw [border,h.pd.fromBlocks₂₂,e,posSemidef_diagonal_iff]
    exact fun _ => hwid.le
  have hg : Good n Set.univ (border n G v) := by
    refine ⟨ha.posDef_iff_det_ne_zero.mpr hp.ne',?_,?_⟩
    · rintro (_|i)
      · rfl
      · exact h.diag i
    rintro (_|i) (_|j) hne <;> refine ⟨Set.mem_univ _,?_⟩
    · exact (hne rfl).elim
    · exact hw j
    · simpa [border,Function.swap,oneRow] using hw i
    · exact (h.entry i j (fun he => hne (congrArg Sum.inr he))).2
  exact hr (by rw [Fintype.card_sum,Fintype.card_unit]; omega) hg

theorem changeCap (hv : 0 ≤ V) (hr : Roof n (Fintype.card I) V)
    (h : Good n S G) (j : I) (w : I → ℝ) (hj : w j = 0)
    (hw : ∀ k, k ≠ j → allowed (G j k + w k)) :
    (change G j w).det ≤ V := by
  let e := pivot j
  let B := G.submatrix (fun k : {k // k ≠ j} => k.val) (fun k : {k // k ≠ j} => k.val)
  let v : {k // k ≠ j} → ℝ := fun k => G j k.val + w k.val
  have hb : Good n S B := h.sub Subtype.val_injective
  have he : (change G j w).submatrix e e = border n B v := by
    have pv (x : Unit) : e (.inl x) = j := rfl
    have pr (x : {k // k ≠ j}) : e (.inr x) = x.val := rfl
    ext (_|k) (_|l)
    · simp [pv,change_apply,border,h.diag,hj]
    · simp [pv,pr,change_apply,border,oneRow,l.property,v]
    · simp [pv,pr,change_apply,border,oneRow,Function.swap,k.property,v,h.symm j k.val]
    · simp [pr,change_apply,border,k.property,l.property,B]
  have hd := Fintype.card_congr e
  rw [Fintype.card_sum,Fintype.card_unit] at hd
  rw [← det_submatrix_equiv_self e,he]
  exact edgeCap hv hr (by omega) hb v (fun k => hw _ k.property)

theorem rowGain {C u : ℝ} (h : Good n S G) (hv : 0 ≤ V)
    (hr : Roof n (Fintype.card I) V) (ht : u^2 * V ≤ (u^2+C) * G.det)
    (j : I) (w : I → ℝ) (hj : w j = 0)
    (hw : ∀ k, k ≠ j → allowed (G j k + w k)) :
    u^2 * (2 * innerB G (basis j) w - innerB G (basis j) (basis j) * innerB G w w) ≤ C := by
  have ha := changeCap hv hr h j w hj hw
  rw [det_change h.pd] at ha
  have hb := (mul_le_mul_of_nonneg_left ha (sq_nonneg u)).trans ht
  have he := mul_nonneg (sq_nonneg (u * innerB G (basis j) w)) h.pd.det_pos.le
  apply le_of_mul_le_mul_right _ h.pd.det_pos
  linarith only [hb, he]

end LeapsInBounds.Proofs.OutsideBlock
