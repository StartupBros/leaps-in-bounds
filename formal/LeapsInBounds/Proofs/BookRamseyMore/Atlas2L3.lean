module

public import LeapsInBounds.Proofs.BookRamseyMore.Atlas2L3Part0
public import LeapsInBounds.Proofs.BookRamseyMore.Atlas2L2

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

theorem V2_3 : valid 3 1 S2_3 S2_4 E2_3 := by
  intro i hi x hx
  have hn : S2_3.length = 4 := by decide
  rw [hn] at hi
  exact levelCheck_use V2_3_0 (by omega) (by omega) hx

theorem witnessed2_4 {N : ℕ} {b : ℤ} {A : Mat N} (h : Avoiding 1 b A) (lt : 4 ≤ N) :
    ∃ i, i < S2_4.length ∧ 0 < count A (matrix 4 (get S2_4 i)) :=
  exists_next h V2_3 (by omega)
    (witnessed2_3 h (by omega))

end LeapsInBounds.Proofs.BookRamseyMore.Flags
