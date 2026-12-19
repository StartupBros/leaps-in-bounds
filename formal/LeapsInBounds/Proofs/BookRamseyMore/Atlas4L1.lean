module

public import LeapsInBounds.Proofs.BookRamseyMore.Atlas4L1Part0
public import LeapsInBounds.Proofs.BookRamseyMore.Atlas4L0

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

theorem V4_1 : valid 1 3 S4_1 S4_2 E4_1 := by
  intro i hi x hx
  have hn : S4_1.length = 1 := by decide
  rw [hn] at hi
  exact levelCheck_use V4_1_0 (by omega) (by omega) hx

theorem witnessed4_2 {N : ℕ} {b : ℤ} {A : Mat N} (h : Avoiding 3 b A) (lt : 2 ≤ N) :
    ∃ i, i < S4_2.length ∧ 0 < count A (matrix 2 (get S4_2 i)) :=
  exists_next h V4_1 (by omega)
    (witnessed4_1 h (by omega))

end LeapsInBounds.Proofs.BookRamseyMore.Flags
