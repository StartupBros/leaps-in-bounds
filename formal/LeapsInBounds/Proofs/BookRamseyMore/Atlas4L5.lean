module

public import LeapsInBounds.Proofs.BookRamseyMore.Atlas4L5Part0
public import LeapsInBounds.Proofs.BookRamseyMore.Atlas4L4

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

theorem V4_5 : valid 5 3 S4_5 S4_6 E4_5 := by
  intro i hi x hx
  have hn : S4_5.length = 34 := by decide
  rw [hn] at hi
  exact levelCheck_use V4_5_0 (by omega) (by omega) hx

theorem witnessed4_6 {N : ℕ} {b : ℤ} {A : Mat N} (h : Avoiding 3 b A) (lt : 6 ≤ N) :
    ∃ i, i < S4_6.length ∧ 0 < count A (matrix 6 (get S4_6 i)) :=
  exists_next h V4_5 (by omega)
    (witnessed4_5 h (by omega))

end LeapsInBounds.Proofs.BookRamseyMore.Flags
