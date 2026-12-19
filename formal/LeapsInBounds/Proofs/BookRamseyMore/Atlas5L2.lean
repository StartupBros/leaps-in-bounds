module

public import LeapsInBounds.Proofs.BookRamseyMore.Atlas5L2Part0
public import LeapsInBounds.Proofs.BookRamseyMore.Atlas5L1

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

theorem V5_2 {r : ℤ} : valid 2 r S5_2 S5_3 E5_2 := by
  intro i hi x hx
  have hn : S5_2.length = 2 := by decide
  rw [hn] at hi
  exact fullCheck_use V5_2_0 (by omega) (by omega) hx

theorem witnessed5_3 {N : ℕ} {r : ℤ} {b : ℤ} {A : Mat N} (h : Avoiding r b A) (lt : 3 ≤ N) :
    ∃ i, i < S5_3.length ∧ 0 < count A (matrix 3 (get S5_3 i)) :=
  exists_next h V5_2 (by omega)
    (witnessed5_2 h (by omega))

end LeapsInBounds.Proofs.BookRamseyMore.Flags
