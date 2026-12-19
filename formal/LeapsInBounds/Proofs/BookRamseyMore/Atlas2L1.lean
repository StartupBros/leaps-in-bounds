module

public import LeapsInBounds.Proofs.BookRamseyMore.Atlas2L1Part0
public import LeapsInBounds.Proofs.BookRamseyMore.Atlas2L0

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

theorem V2_1 : valid 1 1 S2_1 S2_2 E2_1 := by
  intro i hi x hx
  have hn : S2_1.length = 1 := by decide
  rw [hn] at hi
  exact levelCheck_use V2_1_0 (by omega) (by omega) hx

theorem witnessed2_2 {N : ℕ} {b : ℤ} {A : Mat N} (h : Avoiding 1 b A) (lt : 2 ≤ N) :
    ∃ i, i < S2_2.length ∧ 0 < count A (matrix 2 (get S2_2 i)) :=
  exists_next h V2_1 (by omega)
    (witnessed2_1 h (by omega))

end LeapsInBounds.Proofs.BookRamseyMore.Flags
