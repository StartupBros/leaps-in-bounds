module

public import LeapsInBounds.Proofs.BookRamseyMore.Atlas2L6Part0
public import LeapsInBounds.Proofs.BookRamseyMore.Atlas2L6Part1
public import LeapsInBounds.Proofs.BookRamseyMore.Atlas2L6Part2
public import LeapsInBounds.Proofs.BookRamseyMore.Atlas2L5

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

theorem V2_6 : valid 6 1 S2_6 S2_7 E2_6 := by
  intro i hi x hx
  have hn : S2_6.length = 69 := by decide
  rw [hn] at hi
  by_cases cut0 : i < 24
  · exact levelCheck_use V2_6_0 (by omega) (by omega) hx
  by_cases cut1 : i < 48
  · exact levelCheck_use V2_6_1 (by omega) (by omega) hx
  exact levelCheck_use V2_6_2 (by omega) (by omega) hx

theorem witnessed2_7 {N : ℕ} {b : ℤ} {A : Mat N} (h : Avoiding 1 b A) (lt : 7 ≤ N) :
    ∃ i, i < S2_7.length ∧ 0 < count A (matrix 7 (get S2_7 i)) :=
  exists_next h V2_6 (by omega)
    (witnessed2_6 h (by omega))

end LeapsInBounds.Proofs.BookRamseyMore.Flags
