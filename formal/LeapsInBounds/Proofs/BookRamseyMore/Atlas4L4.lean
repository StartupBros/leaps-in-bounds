module

public import LeapsInBounds.Proofs.BookRamseyMore.Atlas4L4Part0
public import LeapsInBounds.Proofs.BookRamseyMore.Atlas4L3

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

theorem V4_4 : valid 4 3 S4_4 S4_5 E4_4 := by
  intro i hi x hx
  have hn : S4_4.length = 11 := by decide
  rw [hn] at hi
  exact levelCheck_use V4_4_0 (by omega) (by omega) hx

theorem witnessed4_5 {N : ℕ} {b : ℤ} {A : Mat N} (h : Avoiding 3 b A) (lt : 5 ≤ N) :
    ∃ i, i < S4_5.length ∧ 0 < count A (matrix 5 (get S4_5 i)) :=
  exists_next h V4_4 (by omega)
    (witnessed4_4 h (by omega))

end LeapsInBounds.Proofs.BookRamseyMore.Flags
