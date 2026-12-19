module

public import LeapsInBounds.Proofs.BookRamseyMore.Atlas2L4Part0
public import LeapsInBounds.Proofs.BookRamseyMore.Atlas2L3

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

theorem V2_4 : valid 4 1 S2_4 S2_5 E2_4 := by
  intro i hi x hx
  have hn : S2_4.length = 9 := by decide
  rw [hn] at hi
  exact levelCheck_use V2_4_0 (by omega) (by omega) hx

theorem witnessed2_5 {N : ℕ} {b : ℤ} {A : Mat N} (h : Avoiding 1 b A) (lt : 5 ≤ N) :
    ∃ i, i < S2_5.length ∧ 0 < count A (matrix 5 (get S2_5 i)) :=
  exists_next h V2_4 (by omega)
    (witnessed2_4 h (by omega))

end LeapsInBounds.Proofs.BookRamseyMore.Flags
