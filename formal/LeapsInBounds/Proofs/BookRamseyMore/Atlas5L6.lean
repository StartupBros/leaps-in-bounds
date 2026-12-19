module

public import LeapsInBounds.Proofs.BookRamseyMore.Atlas5L6Part0
public import LeapsInBounds.Proofs.BookRamseyMore.Atlas5L6Part1
public import LeapsInBounds.Proofs.BookRamseyMore.Atlas5L6Part2
public import LeapsInBounds.Proofs.BookRamseyMore.Atlas5L6Part3
public import LeapsInBounds.Proofs.BookRamseyMore.Atlas5L6Part4
public import LeapsInBounds.Proofs.BookRamseyMore.Atlas5L6Part5
public import LeapsInBounds.Proofs.BookRamseyMore.Atlas5L6Part6
public import LeapsInBounds.Proofs.BookRamseyMore.Atlas5L5

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

theorem V5_6 : valid 6 4 S5_6 S5_7 E5_6 := by
  intro i hi x hx
  have hn : S5_6.length = 156 := by decide
  rw [hn] at hi
  by_cases cut0 : i < 24
  · exact levelCheck_use V5_6_0 (by omega) (by omega) hx
  by_cases cut1 : i < 48
  · exact levelCheck_use V5_6_1 (by omega) (by omega) hx
  by_cases cut2 : i < 72
  · exact levelCheck_use V5_6_2 (by omega) (by omega) hx
  by_cases cut3 : i < 96
  · exact levelCheck_use V5_6_3 (by omega) (by omega) hx
  by_cases cut4 : i < 120
  · exact levelCheck_use V5_6_4 (by omega) (by omega) hx
  by_cases cut5 : i < 144
  · exact levelCheck_use V5_6_5 (by omega) (by omega) hx
  exact levelCheck_use V5_6_6 (by omega) (by omega) hx

theorem witnessed5_7 {N : ℕ} {b : ℤ} {A : Mat N} (h : Avoiding 4 b A) (lt : 7 ≤ N) :
    ∃ i, i < S5_7.length ∧ 0 < count A (matrix 7 (get S5_7 i)) :=
  exists_next h V5_6 (by omega)
    (witnessed5_6 h (by omega))

end LeapsInBounds.Proofs.BookRamseyMore.Flags
