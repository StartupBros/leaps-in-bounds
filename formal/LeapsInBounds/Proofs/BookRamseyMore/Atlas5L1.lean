module

public import LeapsInBounds.Proofs.BookRamseyMore.Atlas5L1Part0
public import LeapsInBounds.Proofs.BookRamseyMore.Atlas5L0

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

theorem V5_1 {r : ℤ} : valid 1 r S5_1 S5_2 E5_1 := by
  intro i hi x hx
  have hn : S5_1.length = 1 := by decide
  rw [hn] at hi
  exact fullCheck_use V5_1_0 (by omega) (by omega) hx

theorem witnessed5_2 {N : ℕ} {r : ℤ} {b : ℤ} {A : Mat N} (h : Avoiding r b A) (lt : 2 ≤ N) :
    ∃ i, i < S5_2.length ∧ 0 < count A (matrix 2 (get S5_2 i)) :=
  exists_next h V5_1 (by omega)
    (witnessed5_1 h (by omega))

end LeapsInBounds.Proofs.BookRamseyMore.Flags
