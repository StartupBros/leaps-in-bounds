module
public import LeapsInBounds.Proofs.OutsideBlock.Rigidity

/-!
Integer certificates for the inverse-Gram inequalities.
All five auxiliary constants are in units of 1/10000.
-/
@[expose] public section
noncomputable section
namespace LeapsInBounds.Proofs.OutsideBlock
open LeapsInBounds.Proofs.Third Matrix Finset

set_option maxHeartbeats 1500000


def audit (u W U A B l h c e z : ℕ) : Bool :=
  decide (20 ≤ u ∧ 10000 ≤ l ∧ l ≤ u*10000 ∧ 2*h ≤ 30000 ∧ c ≤ 10000 ∧
    10000*u ≤ u*z+l ∧ z ≤ 10000 ∧ 10000*c ≤ l*e ∧ e ≤ 5210 ∧
    10000*c+80000*h+80000*e+24*1450^2+16*z^2 < 32*10000^2 ∧
    10000*u^2*A + l*W ≤ (10000*u)*W ∧ 10000*B ≤ (10000*u+h)*W ∧
    10000*u^2*U ≤ (10000*u^2+c)*W)

variable {n u W U A B l h c e z : ℕ}

theorem audit_sound (ha : audit u W U A B l h c e z = true) :
    let v := (u:ℝ)
    let L := (l:ℝ)/10000
    let H := (h:ℝ)/10000
    let C := (c:ℝ)/10000
    let E := (e:ℝ)/10000
    let Z := (z:ℝ)/10000
    Limits v L H C E Z ∧ L ≤ v ∧
      v^2*A ≤ (v-L)*W ∧ (B:ℝ) ≤ (v+H)*W ∧ v^2*U ≤ (v^2+C)*W := by
  simp only [audit,decide_eq_true_eq] at ha
  rcases ha with ⟨hu,hl,hl',hh,hc,hz,hz',he,he',hd,ht,hb,hg⟩
  dsimp only
  have h0 : 10000 ≤ (l:ℝ) := by exact_mod_cast hl
  have h1 : (l:ℝ) ≤ u*10000 := by exact_mod_cast hl'
  have h2 : 2*(h:ℝ) ≤ 30000 := by exact_mod_cast hh
  have h3 : (c:ℝ) ≤ 10000 := by exact_mod_cast hc
  have h4 : 10000*(u:ℝ) ≤ u*z+l := by exact_mod_cast hz
  have h5 : (z:ℝ) ≤ 10000 := by exact_mod_cast hz'
  have h6 : 10000*(c:ℝ) ≤ l*e := by exact_mod_cast he
  have h7 : (e:ℝ) ≤ 5210 := by exact_mod_cast he'
  have h8 : 10000*(c:ℝ)+80000*h+80000*e+24*1450^2+16*(z:ℝ)^2 < 32*10000^2 := by
    exact_mod_cast hd
  have h9 : 10000*(u:ℝ)^2*A + l*W ≤ (10000*(u:ℝ))*W := by exact_mod_cast ht
  have h10 : 10000*(B:ℝ) ≤ (10000*(u:ℝ)+h)*W := by exact_mod_cast hb
  have h11 : 10000*(u:ℝ)^2*U ≤ (10000*(u:ℝ)^2+c)*W := by exact_mod_cast hg
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩
  · exact_mod_cast hu
  · linarith only [h0]
  · linarith only [h2]
  · linarith only [h3]
  · linarith only [h4]
  · linarith only [h5]
  · linarith only [h6]
  · linarith only [h7]
  · linarith only [h8]
  · linarith only [h1]
  · linarith only [h9]
  · linarith only [h10]
  · linarith only [h11]

theorem structure_of_large {I : Type} [Fintype I] [DecidableEq I] {G : Matrix I I ℝ}
    (hn : 23 ≤ n) (hA : ceilingTest n (n-1) A = true) (hU : ceilingTest n n U = true)
    (hB : ceilingTest n (n+1) B = true) (ha : audit (n-3) W U A B l h c e z = true)
    (hd : Fintype.card I = n) (hg : Good n Set.univ G) (hl : (W:ℝ) ≤ G.det) :
    Pattern (n:ℝ) G := by
  let v : ℝ := (↑(n-3:ℕ):ℝ)
  have hv : v = (n:ℝ)-3 := by unfold v; rw [Nat.cast_sub (by omega)]; norm_num
  have hv' : v+3 = (n:ℝ) := by linarith
  have ra : Roof n (Fintype.card I - 1) A := by
    rw [hd]
    exact roof_of_test hn (by omega) (by omega) hA
  have ru : Roof n (Fintype.card I) U := by
    rw [hd]
    exact roof_of_test hn (by omega) (by omega) hU
  have rb : Roof n (Fintype.card I + 1) B := by
    rw [hd]
    exact roof_of_test hn (by omega) (by omega) hB
  obtain ⟨ht,hm,ha',hb',hu'⟩ := audit_sound ha
  have hr : Ready G v (l/10000) (h/10000) (c/10000) (e/10000) (z/10000) := by
    refine ⟨ht,hv'.symm ▸ hg,?_,?_,?_⟩
    · exact diag_lower hg ra (ha'.trans (mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hm)))
    · exact diag_upper hg hv (by positivity) rb
        (hb'.trans (mul_le_mul_of_nonneg_left hl (by positivity)))
    · exact rowGain hg (by positivity) ru
        (hu'.trans (mul_le_mul_of_nonneg_left hl (by positivity)))
  rw [← hv']
  exact hr.rigid

end LeapsInBounds.Proofs.OutsideBlock
