import LeapsInBounds.Proofs.SchurFourCases06
import LeapsInBounds.Proofs.SchurFourCases10
import LeapsInBounds.Proofs.SchurFourCases16
import LeapsInBounds.Proofs.SchurFourCases01
import LeapsInBounds.Proofs.SchurFourCases02
import LeapsInBounds.Proofs.SchurFourCases09
import LeapsInBounds.Proofs.SchurFourCases14
import LeapsInBounds.Proofs.SchurFourCases20
import LeapsInBounds.Proofs.SchurFourCases17
import LeapsInBounds.Proofs.SchurFourCases13
import LeapsInBounds.Proofs.SchurFourCases05
import LeapsInBounds.Proofs.SchurFourCases15
import LeapsInBounds.Proofs.SchurFourCases19
import LeapsInBounds.Proofs.SchurFourCases03
import LeapsInBounds.Proofs.SchurFourCases18
import LeapsInBounds.Proofs.SchurFourCases04
import LeapsInBounds.Proofs.SchurFourCases12
import LeapsInBounds.Proofs.SchurFourCases11
import LeapsInBounds.Proofs.SchurFourCases08
import LeapsInBounds.Proofs.SchurFourCases07

/-!
# The fourth weak Schur number is at most 66

Every coloring of `1, …, 67` with four colors has `x + y = z` in one color with `x ≠ y`. The starts
of length 7 up to the names of the colors are refuted by certificates that the kernel checks
(`SchurFourCheck`), 20 files of them.
-/

namespace LeapsInBounds.Proofs.SchurFour

theorem starts_eq : cubes false 68 7 =
    C01.l ++
    C02.l ++
    C03.l ++
    C04.l ++
    C05.l ++
    C06.l ++
    C07.l ++
    C08.l ++
    C09.l ++
    C10.l ++
    C11.l ++
    C12.l ++
    C13.l ++
    C14.l ++
    C15.l ++
    C16.l ++
    C17.l ++
    C18.l ++
    C19.l ++
    C20.l := by decide +kernel

/-- `WS(4) ≤ 66`. -/
theorem weakUpper_4_66 : Schur.WeakUpperBound 4 66 := by
  refine weakUpperBound (cover (n := 7) (by decide) fun q hq => ?_)
  rw [starts_eq] at hq
  simp only [List.mem_append, or_assoc] at hq
  rcases hq with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact C01.ok q h
  · exact C02.ok q h
  · exact C03.ok q h
  · exact C04.ok q h
  · exact C05.ok q h
  · exact C06.ok q h
  · exact C07.ok q h
  · exact C08.ok q h
  · exact C09.ok q h
  · exact C10.ok q h
  · exact C11.ok q h
  · exact C12.ok q h
  · exact C13.ok q h
  · exact C14.ok q h
  · exact C15.ok q h
  · exact C16.ok q h
  · exact C17.ok q h
  · exact C18.ok q h
  · exact C19.ok q h
  · exact C20.ok q h

end LeapsInBounds.Proofs.SchurFour
