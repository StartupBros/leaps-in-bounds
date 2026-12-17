module

public import Mathlib.InformationTheory.Hamming

/-!
# Covering codes

Formal statements of bounds on `K_q(n, R)`: the fewest words of length `n`
over the alphabet `{0, …, q - 1}` such that every word of length `n` is
within Hamming distance `R` of one of them, differing from it in at most `R`
coordinates.

A certificate for `covering-code-{q}-{n}-{R}` with lower bound `k` must
prove `LowerBound q n R k`, and one with upper bound `k` must prove
`UpperBound q n R k`.

This file is trusted: changing it changes what every certificate means.
-/

@[expose] public section

namespace LeapsInBounds.CoveringCode

/-- `C` is a `q`-ary code of length `n` with covering radius at most `R`:
every word is within Hamming distance `R` of some word of `C`. -/
def IsCovering {q n : ℕ} (R : ℕ) (C : Finset (Fin n → Fin q)) : Prop :=
  ∀ x : Fin n → Fin q, ∃ c ∈ C, hammingDist x c ≤ R

/-- `K_q(n, R) ≥ k`: every `q`-ary code of length `n` and covering radius at
most `R` has at least `k` words. -/
def LowerBound (q n R k : ℕ) : Prop :=
  ∀ C : Finset (Fin n → Fin q), IsCovering R C → k ≤ C.card

/-- `K_q(n, R) ≤ k`: some `q`-ary code of length `n` and covering radius at
most `R` has at most `k` words. -/
def UpperBound (q n R k : ℕ) : Prop :=
  ∃ C : Finset (Fin n → Fin q), IsCovering R C ∧ C.card ≤ k

/-- Sanity check on the definitions: a lower bound never exceeds an upper bound. -/
theorem LowerBound.le_of_upperBound {q n R k l : ℕ} (hl : LowerBound q n R k)
    (hu : UpperBound q n R l) : k ≤ l := by
  obtain ⟨C, hC, hl'⟩ := hu
  exact (hl C hC).trans hl'

end LeapsInBounds.CoveringCode
