module

public import LeapsInBounds.Proofs.TernaryCoveringHabsieger
import Mathlib.Tactic

/-! A three-coordinate projection proof of the historical lower bound
K₃(13,3) ≥ 611 (Habsieger, 1996). We use the radius-three capacities of
the remaining ten coordinates and the 27-point obstruction for radius one. -/
namespace LeapsInBounds.Proofs.TernaryCoveringHigherRadius
open Finset CoveringCode TernaryCoveringSphere TernaryCoveringHabsieger
private abbrev P := Fin 3 × Fin 3 × Fin 3
private def byShell (a : Fin 4 → ℕ) (x y : P) :=
  a (Fin.ofNat 4 (prefixDistance x y))
private abbrev cap := byShell ![1161,201,21,1]
private abbrev weight := byShell ![848521,0,139231,110334]
private def near (x y : P) := if prefixDistance x y = 0 then 6 else if prefixDistance x y = 1 then 1 else 0
private def totalAt (w : P → P → ℕ) (N : P → ℕ) (x : P) := ∑ y, w x y * N y

private theorem twenty_two (N : P → ℕ) (small : ∑ x, N x ≤ 610)
    (covers : ∀ x, 59049 ≤ totalAt cap N x) (x : P) : 22 ≤ N x := by
  have wt : ∀ x, ∑ y, weight x y = 3401965 := by decide +kernel
  have coeff : ∀ x y, (∑ z, weight x z * cap z y) =
      304456165 + (if x = y then 716645600 else 0) := by decide +kernel
  have lower : 3401965*59049 ≤ ∑ z, weight x z * totalAt cap N z := by
    rw [← wt x,sum_mul]; exact sum_le_sum fun z _ => Nat.mul_le_mul_left _ (covers z)
  have rearrange : (∑ z, weight x z * totalAt cap N z) =
      ∑ y, (∑ z, weight x z * cap z y)*N y := by
    unfold totalAt; simp_rw [mul_sum,← Nat.mul_assoc]; rw [sum_comm]; simp_rw [sum_mul]
  simp only [rearrange,coeff,add_mul,sum_add_distrib,← mul_sum,ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true] at lower
  omega

/-- After removing 22 centers per triple, at most 16 units remain. Every
unoccupied triple must receive at least six units from its neighbors. -/
public theorem lower_13_3 : LowerBound 3 13 3 611 := by
  intro C hc
  by_contra! hsmall
  obtain ⟨N,card,capacity⟩ := three_coordinate_ball_counts (k := 10) (R := 3) C hc
  have ck : ∀ x y : P, (if prefixDistance x y ≤ 3 then volume 10 (3-prefixDistance x y) else 0) =
      cap x y := by decide +kernel
  have cover (x : P) : 59049 ≤ totalAt cap N x := by
    have h := capacity x
    simp only [ck] at h
    exact h
  let d (x : P) := N x - 22
  have decomp (x : P) : N x = 22+d x := by
    have := twenty_two N (card.trans_le (show C.card ≤ 610 by omega)) cover x; dsimp [d]; omega
  have size : (∑ x, d x) ≤ 16 := by
    have hh : 594 + (∑ x : P, d x) = C.card := by
      simpa only [decomp,sum_add_distrib,sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,smul_eq_mul] using card
    omega
  apply no_small_residual_cover d (size.trans (by decide))
  intro x
  change 6 ≤ totalAt near d x
  by_cases positive : 1 ≤ d x
  · have own : near x x * d x ≤ totalAt near d x := single_le_sum (f:=fun y => near x y*d y) (fun _ _ => Nat.zero_le _) (mem_univ x)
    have diag : ∀ x, near x x = 6 := by decide +kernel
    rw [diag] at own; omega
  · have zero : d x = 0 := by omega
    have parts : ∀ x, ∑ y, cap x y = 2627 := by decide +kernel
    have need := cover x
    simp only [totalAt,decomp,mul_add,sum_add_distrib,← sum_mul,parts] at need
    have coeff : ∀ x y, cap x y ≤ 21+180*near x y+(if x = y then 60 else 0) := by decide +kernel
    have bound := sum_le_sum (s:= (univ : Finset P)) fun y _ => Nat.mul_le_mul_right (d y) (coeff x y)
    simp only [add_mul,sum_add_distrib,Nat.mul_assoc,← mul_sum,ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true,zero,mul_zero,add_zero] at bound
    unfold totalAt; omega

end LeapsInBounds.Proofs.TernaryCoveringHigherRadius
