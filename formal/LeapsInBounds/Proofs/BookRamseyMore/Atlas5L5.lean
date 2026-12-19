module

public import LeapsInBounds.Proofs.BookRamseyMore.Atlas5L5Part0
public import LeapsInBounds.Proofs.BookRamseyMore.Atlas5L4

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

theorem V5_5 {r : ℤ} : valid 5 r S5_5 S5_6 E5_5 := by
  intro i hi x hx
  have hn : S5_5.length = 34 := by decide
  rw [hn] at hi
  exact fullCheck_use V5_5_0 (by omega) (by omega) hx

theorem witnessed5_6 {N : ℕ} {r : ℤ} {b : ℤ} {A : Mat N} (h : Avoiding r b A) (lt : 6 ≤ N) :
    ∃ i, i < S5_6.length ∧ 0 < count A (matrix 6 (get S5_6 i)) :=
  exists_next h V5_5 (by omega)
    (witnessed5_5 h (by omega))

end LeapsInBounds.Proofs.BookRamseyMore.Flags
