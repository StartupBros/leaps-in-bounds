module

public import LeapsInBounds.Proofs.BookRamseyMore.Atlas6L0Part0

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

theorem V6_0 {r : ℤ} : valid 0 r S6_0 S6_1 E6_0 := by
  intro i hi x hx
  have hn : S6_0.length = 1 := by decide
  rw [hn] at hi
  exact fullCheck_use V6_0_0 (by omega) (by omega) hx

theorem witnessed6_1 {N : ℕ} {r : ℤ} {b : ℤ} {A : Mat N} (h : Avoiding r b A) (lt : 1 ≤ N) :
    ∃ i, i < S6_1.length ∧ 0 < count A (matrix 1 (get S6_1 i)) :=
  exists_next h V6_0 (by omega)
    ⟨0,by decide,by rw [count_empty]; decide⟩

end LeapsInBounds.Proofs.BookRamseyMore.Flags
