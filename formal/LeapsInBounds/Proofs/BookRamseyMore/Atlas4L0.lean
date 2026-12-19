module

public import LeapsInBounds.Proofs.BookRamseyMore.Atlas4L0Part0

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

theorem V4_0 : valid 0 3 S4_0 S4_1 E4_0 := by
  intro i hi x hx
  have hn : S4_0.length = 1 := by decide
  rw [hn] at hi
  exact levelCheck_use V4_0_0 (by omega) (by omega) hx

theorem witnessed4_1 {N : ℕ} {b : ℤ} {A : Mat N} (h : Avoiding 3 b A) (lt : 1 ≤ N) :
    ∃ i, i < S4_1.length ∧ 0 < count A (matrix 1 (get S4_1 i)) :=
  exists_next h V4_0 (by omega)
    ⟨0,by decide,by rw [count_empty]; decide⟩

end LeapsInBounds.Proofs.BookRamseyMore.Flags
