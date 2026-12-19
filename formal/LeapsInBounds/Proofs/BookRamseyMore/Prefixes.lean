module

public import LeapsInBounds.Proofs.BookRamseyMore.Extra

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyMore.Flags

theorem startPack (f : ℕ → Packet) : combine f 0 = blank := rfl
theorem appendPack {f : ℕ → Packet} {n : ℕ} {p q : Packet}
    (a : combine f n = p) (b : f n = q) : combine f (n+1) = plus p q := by
  rw [combine,a,b]

end LeapsInBounds.Proofs.BookRamseyMore.Flags
