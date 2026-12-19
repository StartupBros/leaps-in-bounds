module

public import LeapsInBounds.Proofs.BookRamseyMore.Atlas4L3Part0
public import LeapsInBounds.Proofs.BookRamseyMore.Atlas4L2

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

theorem V4_3 : valid 3 3 S4_3 S4_4 E4_3 := by
  intro i hi x hx
  have hn : S4_3.length = 4 := by decide
  rw [hn] at hi
  exact levelCheck_use V4_3_0 (by omega) (by omega) hx

theorem witnessed4_4 {N : ℕ} {b : ℤ} {A : Mat N} (h : Avoiding 3 b A) (lt : 4 ≤ N) :
    ∃ i, i < S4_4.length ∧ 0 < count A (matrix 4 (get S4_4 i)) :=
  exists_next h V4_3 (by omega)
    (witnessed4_3 h (by omega))

end LeapsInBounds.Proofs.BookRamseyMore.Flags
