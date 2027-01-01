import LeapsInBounds.Proofs.SchurFourSearch

/-!
# The fourth Schur number is at most 44

Every coloring of `1, …, 45` with four colors has `x + y = z` in one color, with the checker of
`SchurFourCheck`.
-/

namespace LeapsInBounds.Proofs.SchurFour.Strict

set_option Elab.async false in
schur4_cases% 1 45 4 0 6

/-- `S(4) ≤ 44`. -/
theorem upper_4_44 : Schur.UpperBound 4 44 := by
  refine upperBound (cover (n := 4) (by decide) fun q hq => ?_)
  rw [show cubes true 46 4 = l from by decide +kernel] at hq
  exact ok q hq

end LeapsInBounds.Proofs.SchurFour.Strict
