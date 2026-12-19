module

public import LeapsInBounds.Proofs.BookRamseyMore.Atlas2L5Part0
public import LeapsInBounds.Proofs.BookRamseyMore.Atlas2L4

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

theorem V2_5 : valid 5 1 S2_5 S2_6 E2_5 := by
  intro i hi x hx
  have hn : S2_5.length = 22 := by decide
  rw [hn] at hi
  exact levelCheck_use V2_5_0 (by omega) (by omega) hx

theorem witnessed2_6 {N : ℕ} {b : ℤ} {A : Mat N} (h : Avoiding 1 b A) (lt : 6 ≤ N) :
    ∃ i, i < S2_6.length ∧ 0 < count A (matrix 6 (get S2_6 i)) :=
  exists_next h V2_5 (by omega)
    (witnessed2_5 h (by omega))

end LeapsInBounds.Proofs.BookRamseyMore.Flags
