module

public import LeapsInBounds.Proofs.BookRamseyMore.Atlas4L2Part0
public import LeapsInBounds.Proofs.BookRamseyMore.Atlas4L1

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

theorem V4_2 : valid 2 3 S4_2 S4_3 E4_2 := by
  intro i hi x hx
  have hn : S4_2.length = 2 := by decide
  rw [hn] at hi
  exact levelCheck_use V4_2_0 (by omega) (by omega) hx

theorem witnessed4_3 {N : ℕ} {b : ℤ} {A : Mat N} (h : Avoiding 3 b A) (lt : 3 ≤ N) :
    ∃ i, i < S4_3.length ∧ 0 < count A (matrix 3 (get S4_3 i)) :=
  exists_next h V4_2 (by omega)
    (witnessed4_2 h (by omega))

end LeapsInBounds.Proofs.BookRamseyMore.Flags
