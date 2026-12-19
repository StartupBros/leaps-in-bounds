module

public import LeapsInBounds.Proofs.BookRamseyMore.Atlas6L6Part0
public import LeapsInBounds.Proofs.BookRamseyMore.Atlas6L6Part1
public import LeapsInBounds.Proofs.BookRamseyMore.Atlas6L6Part2
public import LeapsInBounds.Proofs.BookRamseyMore.Atlas6L6Part3
public import LeapsInBounds.Proofs.BookRamseyMore.Atlas6L6Part4
public import LeapsInBounds.Proofs.BookRamseyMore.Atlas6L6Part5
public import LeapsInBounds.Proofs.BookRamseyMore.Atlas6L6Part6
public import LeapsInBounds.Proofs.BookRamseyMore.Atlas6L5

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

theorem V6_6 {r : ℤ} : valid 6 r S6_6 S6_7 E6_6 := by
  intro i hi x hx
  have hn : S6_6.length = 156 := by decide
  rw [hn] at hi
  by_cases cut0 : i < 24
  · exact fullCheck_use V6_6_0 (by omega) (by omega) hx
  by_cases cut1 : i < 48
  · exact fullCheck_use V6_6_1 (by omega) (by omega) hx
  by_cases cut2 : i < 72
  · exact fullCheck_use V6_6_2 (by omega) (by omega) hx
  by_cases cut3 : i < 96
  · exact fullCheck_use V6_6_3 (by omega) (by omega) hx
  by_cases cut4 : i < 120
  · exact fullCheck_use V6_6_4 (by omega) (by omega) hx
  by_cases cut5 : i < 144
  · exact fullCheck_use V6_6_5 (by omega) (by omega) hx
  exact fullCheck_use V6_6_6 (by omega) (by omega) hx

theorem witnessed6_7 {N : ℕ} {r : ℤ} {b : ℤ} {A : Mat N} (h : Avoiding r b A) (lt : 7 ≤ N) :
    ∃ i, i < S6_7.length ∧ 0 < count A (matrix 7 (get S6_7 i)) :=
  exists_next h V6_6 (by omega)
    (witnessed6_6 h (by omega))

end LeapsInBounds.Proofs.BookRamseyMore.Flags
