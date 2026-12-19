module

public import LeapsInBounds.Proofs.BookRamseyMore.Atlas6L5Part0
public import LeapsInBounds.Proofs.BookRamseyMore.Atlas6L4

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

theorem V6_5 {r : ℤ} : valid 5 r S6_5 S6_6 E6_5 := by
  intro i hi x hx
  have hn : S6_5.length = 34 := by decide
  rw [hn] at hi
  exact fullCheck_use V6_5_0 (by omega) (by omega) hx

theorem witnessed6_6 {N : ℕ} {r : ℤ} {b : ℤ} {A : Mat N} (h : Avoiding r b A) (lt : 6 ≤ N) :
    ∃ i, i < S6_6.length ∧ 0 < count A (matrix 6 (get S6_6 i)) :=
  exists_next h V6_5 (by omega)
    (witnessed6_5 h (by omega))

end LeapsInBounds.Proofs.BookRamseyMore.Flags
