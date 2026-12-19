module

public import LeapsInBounds.Proofs.BookRamseyMore.Packets

@[expose] public section

/-! Store each subtotal as two integers computed by Mathlib's eval% during
elaboration. In the proof that uses it, decide +kernel checks equality
with the full expression. The evaluation only supplies a candidate. -/
namespace LeapsInBounds.Proofs.BookRamseyMore.Flags

def toPair (p : Packet) : ℤ × ℕ := (p.data,p.mass)
def fromPair (p : ℤ × ℕ) : Packet := ⟨p.1,p.2⟩

end LeapsInBounds.Proofs.BookRamseyMore.Flags
