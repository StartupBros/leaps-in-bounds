module

public import LeapsInBounds.Proofs.BookRamseyMore.Atlas6L2Part0
public import LeapsInBounds.Proofs.BookRamseyMore.Atlas6L1

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

theorem V6_2 {r : ℤ} : valid 2 r S6_2 S6_3 E6_2 := by
  intro i hi x hx
  have hn : S6_2.length = 2 := by decide
  rw [hn] at hi
  exact fullCheck_use V6_2_0 (by omega) (by omega) hx

theorem witnessed6_3 {N : ℕ} {r : ℤ} {b : ℤ} {A : Mat N} (h : Avoiding r b A) (lt : 3 ≤ N) :
    ∃ i, i < S6_3.length ∧ 0 < count A (matrix 3 (get S6_3 i)) :=
  exists_next h V6_2 (by omega)
    (witnessed6_2 h (by omega))

end LeapsInBounds.Proofs.BookRamseyMore.Flags
