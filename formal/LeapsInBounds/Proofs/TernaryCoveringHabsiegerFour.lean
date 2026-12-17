module

public import LeapsInBounds.Proofs.TernaryCoveringShellCG
import Mathlib.Data.List.GetD
import Mathlib.Tactic

/-! Higher-radius ternary covering inequalities, following L. Habsieger,
*Some new lower bounds for ternary covering codes* (1996). We check the
integer coefficients using the shell intersection volumes already in the
registry and sum the resulting pointwise inequalities. -/
namespace LeapsInBounds.Proofs.TernaryCoveringHabsiegerFour
open Finset TernaryCoveringShellCG CoveringCode
private def coef (L : List ℕ) (i : ℕ) := L.getD i 0
private def dot (n : ℕ) (L : List ℕ) (X : ℕ → ℕ) := ∑ i ∈ range (n+1), coef L i * X i
private def Valid {n : ℕ} (C : Finset (Word3 n)) (L : List ℕ) (β : ℕ) : Prop :=
  ∀ x, β ≤ dot n L (sphereCount3 C x)
private def conv (n r : ℕ) (L : List ℕ) (i : ℕ) :=
  ∑ j ∈ range L.length, coef L j * shellInterVol3 n i r j

private theorem covering_row {n R : ℕ} (C : Finset (Word3 n)) (hc : IsCovering R C)
    (L : List ℕ) (on_ball : ∀ i : Fin (R+1), coef L i = 1) : Valid C L 1 := by
  intro x
  obtain ⟨c,mc,hd⟩ := hc x
  have hn : hammingDist x c ≤ n := by simpa using hammingDist_le_card_fintype (x:=x) (y:=c)
  have hits : 1 ≤ sphereCount3 C x (hammingDist x c) :=
    card_pos.mpr ⟨c,mem_filter.mpr ⟨mc,rfl⟩⟩
  have local_hit : 1 ≤ coef L (hammingDist x c) * sphereCount3 C x (hammingDist x c) := by
    rw [on_ball ⟨_,by omega⟩,one_mul]; exact hits
  exact local_hit.trans (single_le_sum (f:=fun i => coef L i * sphereCount3 C x i)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega)))

/-- Sum a local inequality over a sphere of radius r and read off its new
coefficient list. Zero padding outside the original list contributes nothing. -/
private theorem apply_shell {n : ℕ} (C : Finset (Word3 n)) {L : List ℕ} {β : ℕ}
    (valid : Valid C L β) (r : ℕ) (out : List ℕ) (γ : ℕ) (length_ok : L.length ≤ n+1)
    (new_rhs : β*sphereVol3 n r = γ)
    (new_row : ∀ i : Fin (n+1), conv n r L i = coef out i) : Valid C out γ := by
  let w (k : ℕ) : ℕ := if k = r then 1 else 0
  have rhs : shellConvRHS3 n r w β = γ := by simp [shellConvRHS3,w,ite_mul,new_rhs]
  have entry (i : Fin (n+1)) : shellConvCoeff3 n r w (coef L) i = coef out i := by
    rw [← new_row i]
    simp only [shellConvCoeff3,w,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_range,Nat.lt_succ_self,ite_true,conv]
    symm
    apply sum_subset (range_mono length_ok)
    intro j _ hj
    have H : L.length ≤ j := by simpa using hj
    rw [coef,List.getD_eq_default L 0 H,zero_mul]
  intro x
  have h := shell_convolution_cg_step3 (s:=r) C w (coef L) β (D:=1) (by decide) valid x
  simp only [ceilDiv,Nat.add_sub_cancel,Nat.div_one,rhs] at h
  refine h.trans_eq (sum_congr rfl fun i hi => ?_)
  rw [entry ⟨i,mem_range.mp hi⟩]

private theorem finish {n R k : ℕ} (L : List ℕ) (β : ℕ)
    (valid : ∀ C : Finset (Word3 n), IsCovering R C → Valid C L β)
    (strict : (k-1)*dot n L (sphereVol3 n) < β*3^n) : LowerBound 3 n R k := by
  intro C hc
  have H := card_mul_ge_of_linear_ineq3 C (coef L) β (valid C hc)
  change β*3^n ≤ C.card * dot n L (sphereVol3 n) at H
  by_contra! less
  have h := Nat.mul_le_mul_right (dot n L (sphereVol3 n)) (show C.card ≤ k-1 by omega)
  omega

/-- Habsieger's fourteen-coordinate covering bound of 255 at radius four
(Theorem 17). The second shell first gives a nonnegative integer cut.
Taking its first shell supplies the final residue condition modulo 35. -/
public theorem lower_14_4 : LowerBound 3 14 4 255 := by
  let L : List ℕ := [1,1,1,1,1]
  let S : List ℕ := [28,28,28,28,8,5]
  let T : List ℕ := [364,364,364,144,104,30,15]
  let A : List ℕ := [25,25,25,10,7,2,1]
  let B : List ℕ := [700,700,340,259,108,63,18,7]
  let U : List ℕ := [112,112,60,42,19,10,3,1]
  apply finish U 112 _ (by decide +kernel)
  intro C hc
  have base := covering_row C hc L (by decide +kernel)
  have s := apply_shell C base 1 S 28 (by decide) (by decide) (by decide +kernel)
  have t := apply_shell C base 2 T 364 (by decide) (by decide) (by decide +kernel)
  have first (X : ℕ → ℕ) (b : 1 ≤ dot 14 L X) (t : 364 ≤ dot 14 T X) :
      25 ≤ dot 14 A X := by
    norm_num [dot,L,T,A,coef,sum_range_succ] at b t ⊢
    omega
  have a : Valid C A 25 := fun x => first _ (base x) (t x)
  have z := apply_shell C a 1 B 700 (by decide) (by decide) (by decide +kernel)
  have final_cut (X : ℕ → ℕ) (b : 1 ≤ dot 14 L X) (s : 28 ≤ dot 14 S X)
      (a : 25 ≤ dot 14 A X) (z : 700 ≤ dot 14 B X) : 112 ≤ dot 14 U X := by
    norm_num [dot,L,S,A,B,U,coef,sum_range_succ] at b s a z ⊢
    by_cases h : 2 ≤ X 2 + X 3 <;> omega
  exact fun x => final_cut _ (base x) (s x) (a x) (z x)

end LeapsInBounds.Proofs.TernaryCoveringHabsiegerFour
