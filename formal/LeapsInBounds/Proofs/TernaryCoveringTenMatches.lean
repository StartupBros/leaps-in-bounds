module

public import LeapsInBounds.Proofs.TernaryCoveringHabsieger
import LeapsInBounds.Proofs.TernaryCoveringShellCG
import Mathlib.Tactic

/-! A four-coordinate projection of the radius-one covering inequalities.
A nonnegative radial combination bounds the multiplicity of each prefix,
giving Habsieger's 1994 ten-match bound. -/
namespace LeapsInBounds.Proofs.TernaryCoveringTenMatches
open Finset CoveringCode TernaryCoveringSphere TernaryCoveringShellCG TernaryCoveringHabsieger
private abbrev P := Fin 4 → Fin 3
private def a : ℕ → ℕ
  | 0 => 422 | 2 => 34 | 3 => 29 | 4 => 30 | _ => 0
private def wt (x z : P) := a (hammingDist z x)
private def kernel (z y : P) : ℕ :=
  if hammingDist z y = 0 then 13 else if hammingDist z y = 1 then 1 else 0
private theorem sum_weight (S : Finset P) (x : P) :
    ∑ z ∈ S, wt x z = ∑ j ∈ range 5, a j * (S ∩ sphere3 x j).card := by
  have split (z : P) : wt x z = ∑ j ∈ range 5, if j = hammingDist z x then a j else 0 := by
    have d : hammingDist z x ≤ 4 := by simpa using hammingDist_le_card_fintype (x:=z) (y:=x)
    simp [wt,show hammingDist z x < 5 by omega]
  simp_rw [split]; rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  have h : S ∩ sphere3 x j = S.filter fun z => hammingDist z x = j := by ext; simp [mem_sphere3]
  rw [h,card_filter,mul_sum]
  refine sum_congr rfl fun z _ => ?_
  by_cases hd : hammingDist z x = j
  · simp [hd]
  · simp [hd,Ne.symm hd]
private theorem total_weight (x : P) : ∑ z, wt x z = 2646 := by
  rw [sum_weight]; simp only [univ_inter,card_sphere3]
  decide
private theorem column (x y : P) :
    ∑ z, wt x z * kernel z y = 626 + if y=x then 4860 else 0 := by
  have K (z : P) : kernel z y = (if z=y then 13 else 0) + (if hammingDist z y=1 then 1 else 0) := by
    by_cases h : z=y
    · subst z; simp [kernel]
    · simp [kernel,hammingDist_eq_zero,h]
  simp_rw [K,mul_add]; rw [sum_add_distrib]
  have first : (∑ z, wt x z * (if z=y then 13 else 0)) = wt x y * 13 := by simp [mul_ite]
  have second : (∑ z, wt x z * (if hammingDist z y = 1 then 1 else 0)) =
      ∑ z ∈ sphere3 y 1, wt x z := by simp [sphere3,sum_filter,mul_ite]
  rw [first,second,sum_weight]
  simp only [card_sphere3_inter,wt]
  have tab : ∀ i : Fin 5, a i*13 + ∑ j ∈ range 5, a j*shellInterVol3 4 i 1 j =
      626 + if i.val=0 then 4860 else 0 := by decide +kernel
  have dn : hammingDist y x ≤ 4 := by simpa using hammingDist_le_card_fintype (x:=y) (y:=x)
  simpa only [hammingDist_eq_zero] using tab ⟨hammingDist y x,by omega⟩

/-- Every length-ten radius-one ternary covering contains at least 2818
centres. A smaller covering would require at least 35 centres in each of
the 81 four-coordinate fibres. -/
public theorem lower_10_1 : LowerBound 3 10 1 2818 := by
  intro C hc
  by_contra! hsmall
  let pre := fun i : C => (fun j : Fin 4 => i.val (Fin.castAdd 6 j) : P)
  let N := fun x : P => ∑ i : C, if pre i = x then 1 else 0
  have card : ∑ x, N x = C.card := by dsimp [N]; rw [sum_comm]; simp
  have cov (z : P) : 729 ≤ ∑ i : C, kernel z (pre i) := by
    have h := indexed_slice_capacity (m:=4) (k:=6) (fun i : C => i.val)
      (fun w => by obtain ⟨c,mc,cd⟩ := hc w; exact ⟨⟨c,mc⟩,cd⟩) z
    simpa only [show volume 6 1 = 13 by decide,show (3:ℕ)^6=729 by decide,kernel,pre] using h
  have low (x : P) : 35 ≤ N x := by
    have b : 2646*729 ≤ ∑ z, wt x z * ∑ i : C, kernel z (pre i) := by
      rw [← total_weight x,sum_mul]; exact sum_le_sum fun z _ => Nat.mul_le_mul_left _ (cov z)
    simp_rw [mul_sum] at b
    rw [sum_comm] at b
    simp_rw [column, sum_add_distrib] at b
    have h : ∑ i : C, (if pre i = x then 4860 else 0) = 4860*N x := by
      unfold N; rw [mul_sum]; exact sum_congr rfl fun i _ => by split <;> simp
    rw [h] at b; simp only [sum_const,card_univ,Fintype.card_coe,smul_eq_mul] at b
    omega
  have h := sum_le_sum (s:=univ) (fun x _ => low x)
  rw [card] at h; simp at h; omega

end LeapsInBounds.Proofs.TernaryCoveringTenMatches
