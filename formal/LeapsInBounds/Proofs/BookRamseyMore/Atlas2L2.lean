module

public import LeapsInBounds.Proofs.BookRamseyMore.Atlas2L2Part0
public import LeapsInBounds.Proofs.BookRamseyMore.Atlas2L1

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

theorem V2_2 : valid 2 1 S2_2 S2_3 E2_2 := by
  intro i hi x hx
  have hn : S2_2.length = 2 := by decide
  rw [hn] at hi
  exact levelCheck_use V2_2_0 (by omega) (by omega) hx

theorem witnessed2_3 {N : ℕ} {b : ℤ} {A : Mat N} (h : Avoiding 1 b A) (lt : 3 ≤ N) :
    ∃ i, i < S2_3.length ∧ 0 < count A (matrix 3 (get S2_3 i)) :=
  exists_next h V2_2 (by omega)
    (witnessed2_2 h (by omega))

end LeapsInBounds.Proofs.BookRamseyMore.Flags
