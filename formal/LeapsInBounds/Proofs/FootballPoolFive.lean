module

public import LeapsInBounds.Proofs.FootballFibers
public import LeapsInBounds.Proofs.FootballHierarchy
public import LeapsInBounds.Proofs.FootballPoolSearch

/-!
# Why 26 tickets cannot cover the five-match football pool

Kamps and van Lint proved the optimum in 1967. This proof uses the
prefix-count inequalities of Östergård and Weakley and a finite refutation
at size 26. The search checks occupancies through four coordinates.
-/

public section

namespace LeapsInBounds.Proofs.FootballPoolFive

open LeapsInBounds.CoveringCode FootballFibers TernaryPoolSearch

theorem lower : LowerBound 3 5 1 27 := by
  intro C hc
  by_contra hsmall
  obtain ⟨D, _, hcover, hsize⟩ := pad C hc (by omega)
  obtain ⟨q, hTotal, hSplit, hCap, hCover⟩ :=
    hierarchy (numeric D) ((numTotal D).trans hsize) (numCap D) (numCover D hcover)
  exact impossible q hTotal hSplit hCap hCover

end LeapsInBounds.Proofs.FootballPoolFive
