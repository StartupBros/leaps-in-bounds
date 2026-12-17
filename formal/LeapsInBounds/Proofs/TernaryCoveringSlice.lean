module

public import LeapsInBounds.Proofs.TernaryCoveringSphere
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic

/-! Lower bounds on ternary covering codes by counting words with a fixed first symbol. -/

namespace LeapsInBounds.Proofs.TernaryCoveringSlice

open Finset CoveringCode TernaryCoveringSphere

/-- In the slice with first symbol `a`, a center that disagrees at the first
coordinate covers a radius-`R` ball in the tail. A center that agrees can
also cover the shell at distance `R+1`. -/
public theorem slice_bound {n R : ℕ} (C : Finset (Fin (n+1) → Fin 3))
    (hC : IsCovering (R+1) C) (a : Fin 3) :
    3^n ≤ C.card * volume n R +
      (C.filter (fun c => c 0 = a)).card * (n.choose (R+1) * 2^(R+1)) := by
  let rad (c : Fin (n+1) → Fin 3) := if c 0 = a then R+1 else R
  have covers : (univ : Finset (Fin n → Fin 3)) ⊆
      C.biUnion (fun c => ball (Fin.tail c) (rad c)) := by
    intro x _
    obtain ⟨c, hc, hd⟩ := hC (Fin.cons a x)
    refine mem_biUnion.mpr ⟨c, hc, (mem_ball _ _ _).mpr ?_⟩
    rw [hammingDist_eq_tail, Fin.cons_zero, Fin.tail_cons] at hd
    by_cases h : c 0 = a
    · simpa [rad, h] using hd
    · simp [Ne.symm h] at hd
      simp [rad, h]
      omega
  have vol : volume n (R+1) = volume n R + n.choose (R+1) * 2^(R+1) := by
    unfold volume
    rw [sum_range_succ]
  have contribution (c : Fin (n+1) → Fin 3) :
      volume n (rad c) = volume n R + (if c 0 = a then n.choose (R+1) * 2^(R+1) else 0) := by
    by_cases h : c 0 = a <;> simp [rad, h, vol]
  calc
    3^n = (univ : Finset (Fin n → Fin 3)).card := by simp
    _ ≤ (C.biUnion (fun c => ball (Fin.tail c) (rad c))).card := card_le_card covers
    _ ≤ ∑ c ∈ C, (ball (Fin.tail c) (rad c)).card := card_biUnion_le
    _ = _ := by
      simp_rw [card_ball, contribution]
      rw [sum_add_distrib, ← sum_filter]
      simp

/-- Some first-coordinate slice has at most `⌊m / 3⌋` matching centers
when the entire code has at most `m` centers. -/
public theorem lower_of_slice {n R m : ℕ}
    (cut : m * volume n R + (m/3) * (n.choose (R+1) * 2^(R+1)) < 3^n) :
    LowerBound 3 (n+1) (R+1) (m+1) := by
  intro C hC
  by_contra! h
  have hm : C.card ≤ m := by omega
  have count : C.card < (univ : Finset (Fin 3)).card * (m/3+1) := by
    simp
    omega
  obtain ⟨a, _, ha⟩ := exists_card_fiber_lt_of_card_lt_mul (f := fun c => c 0) count
  have small : (C.filter (fun c => c 0 = a)).card ≤ m/3 := by omega
  have hbound := (slice_bound C hC a).trans
    (Nat.add_le_add (Nat.mul_le_mul_right _ hm) (Nat.mul_le_mul_right _ small))
  exact (Nat.not_lt_of_ge hbound) cut

public theorem lower_5_2 : LowerBound 3 5 2 6 := lower_of_slice (by decide)

public theorem lower_6_2 : LowerBound 3 6 2 12 := lower_of_slice (by decide)

public theorem lower_7_1 : LowerBound 3 7 1 147 := lower_of_slice (by decide)

public theorem lower_10_1 : LowerBound 3 10 1 2814 := lower_of_slice (by decide)

public theorem lower_13_3 : LowerBound 3 13 3 609 := lower_of_slice (by decide)

public theorem lower_13_6 : LowerBound 3 13 6 11 := lower_of_slice (by decide)

end LeapsInBounds.Proofs.TernaryCoveringSlice
