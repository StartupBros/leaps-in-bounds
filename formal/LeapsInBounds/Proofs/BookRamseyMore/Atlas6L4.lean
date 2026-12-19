module

public import LeapsInBounds.Proofs.BookRamseyMore.Atlas6L4Part0
public import LeapsInBounds.Proofs.BookRamseyMore.Atlas6L3

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

theorem V6_4 {r : ℤ} : valid 4 r S6_4 S6_5 E6_4 := by
  intro i hi x hx
  have hn : S6_4.length = 11 := by decide
  rw [hn] at hi
  exact fullCheck_use V6_4_0 (by omega) (by omega) hx

theorem witnessed6_5 {N : ℕ} {r : ℤ} {b : ℤ} {A : Mat N} (h : Avoiding r b A) (lt : 5 ≤ N) :
    ∃ i, i < S6_5.length ∧ 0 < count A (matrix 5 (get S6_5 i)) :=
  exists_next h V6_4 (by omega)
    (witnessed6_4 h (by omega))

end LeapsInBounds.Proofs.BookRamseyMore.Flags
