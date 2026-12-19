module

public import LeapsInBounds.Proofs.BookRamseyMore.Atlas2L7Part0
public import LeapsInBounds.Proofs.BookRamseyMore.Atlas2L7Part1
public import LeapsInBounds.Proofs.BookRamseyMore.Atlas2L7Part2
public import LeapsInBounds.Proofs.BookRamseyMore.Atlas2L7Part3
public import LeapsInBounds.Proofs.BookRamseyMore.Atlas2L7Part4
public import LeapsInBounds.Proofs.BookRamseyMore.Atlas2L7Part5
public import LeapsInBounds.Proofs.BookRamseyMore.Atlas2L7Part6
public import LeapsInBounds.Proofs.BookRamseyMore.Atlas2L7Part7
public import LeapsInBounds.Proofs.BookRamseyMore.Atlas2L7Part8
public import LeapsInBounds.Proofs.BookRamseyMore.Atlas2L7Part9
public import LeapsInBounds.Proofs.BookRamseyMore.Atlas2L7Part10
public import LeapsInBounds.Proofs.BookRamseyMore.Atlas2L7Part11
public import LeapsInBounds.Proofs.BookRamseyMore.Atlas2L7Part12
public import LeapsInBounds.Proofs.BookRamseyMore.Atlas2L7Part13
public import LeapsInBounds.Proofs.BookRamseyMore.Atlas2L7Part14
public import LeapsInBounds.Proofs.BookRamseyMore.Atlas2L7Part15
public import LeapsInBounds.Proofs.BookRamseyMore.Atlas2L6

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

theorem V2_7 : valid 7 1 S2_7 S2_8 E2_7 := by
  intro i hi x hx
  have hn : S2_7.length = 255 := by decide
  rw [hn] at hi
  by_cases cut0 : i < 16
  · exact levelCheck_use V2_7_0 (by omega) (by omega) hx
  by_cases cut1 : i < 32
  · exact levelCheck_use V2_7_1 (by omega) (by omega) hx
  by_cases cut2 : i < 48
  · exact levelCheck_use V2_7_2 (by omega) (by omega) hx
  by_cases cut3 : i < 64
  · exact levelCheck_use V2_7_3 (by omega) (by omega) hx
  by_cases cut4 : i < 80
  · exact levelCheck_use V2_7_4 (by omega) (by omega) hx
  by_cases cut5 : i < 96
  · exact levelCheck_use V2_7_5 (by omega) (by omega) hx
  by_cases cut6 : i < 112
  · exact levelCheck_use V2_7_6 (by omega) (by omega) hx
  by_cases cut7 : i < 128
  · exact levelCheck_use V2_7_7 (by omega) (by omega) hx
  by_cases cut8 : i < 144
  · exact levelCheck_use V2_7_8 (by omega) (by omega) hx
  by_cases cut9 : i < 160
  · exact levelCheck_use V2_7_9 (by omega) (by omega) hx
  by_cases cut10 : i < 176
  · exact levelCheck_use V2_7_10 (by omega) (by omega) hx
  by_cases cut11 : i < 192
  · exact levelCheck_use V2_7_11 (by omega) (by omega) hx
  by_cases cut12 : i < 208
  · exact levelCheck_use V2_7_12 (by omega) (by omega) hx
  by_cases cut13 : i < 224
  · exact levelCheck_use V2_7_13 (by omega) (by omega) hx
  by_cases cut14 : i < 240
  · exact levelCheck_use V2_7_14 (by omega) (by omega) hx
  exact levelCheck_use V2_7_15 (by omega) (by omega) hx

theorem witnessed2_8 {N : ℕ} {b : ℤ} {A : Mat N} (h : Avoiding 1 b A) (lt : 8 ≤ N) :
    ∃ i, i < S2_8.length ∧ 0 < count A (matrix 8 (get S2_8 i)) :=
  exists_next h V2_7 (by omega)
    (witnessed2_7 h (by omega))

end LeapsInBounds.Proofs.BookRamseyMore.Flags
