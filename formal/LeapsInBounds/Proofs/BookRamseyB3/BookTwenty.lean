module

public import LeapsInBounds.Proofs.BookRamseyB3.Forced43
public import LeapsInBounds.Proofs.BookRamseyB3.NoTile43

@[expose] public section

/-! The degree and triangle inequalities force a tile. The link argument
excludes every tile without a SAT solver. -/
namespace LeapsInBounds.Proofs.BookRamseyB3.At43
open LeapsInBounds.BookRamsey
open LeapsInBounds.Proofs.BookRamseyWeighted

theorem no43 (A : Mat) (h : Avoiding 2 19 A) : False := by
  obtain ⟨_,_,_,f⟩ := forced A h
  exact no_tile h f

theorem upper20 : UpperBound 3 20 43 :=
  upperBound_of_no_avoiding (r := 2) (b := 19) (by decide) (by decide) no43

end LeapsInBounds.Proofs.BookRamseyB3.At43
