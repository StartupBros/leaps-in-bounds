module

public import LeapsInBounds.Proofs.BookRamseyMore.Atlas6L3Part0
public import LeapsInBounds.Proofs.BookRamseyMore.Atlas6L2

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

theorem V6_3 {r : ℤ} : valid 3 r S6_3 S6_4 E6_3 := by
  intro i hi x hx
  have hn : S6_3.length = 4 := by decide
  rw [hn] at hi
  exact fullCheck_use V6_3_0 (by omega) (by omega) hx

theorem witnessed6_4 {N : ℕ} {r : ℤ} {b : ℤ} {A : Mat N} (h : Avoiding r b A) (lt : 4 ≤ N) :
    ∃ i, i < S6_4.length ∧ 0 < count A (matrix 4 (get S6_4 i)) :=
  exists_next h V6_3 (by omega)
    (witnessed6_3 h (by omega))

end LeapsInBounds.Proofs.BookRamseyMore.Flags
