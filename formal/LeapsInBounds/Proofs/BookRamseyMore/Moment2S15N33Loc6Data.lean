module

public import LeapsInBounds.Proofs.BookRamseyMore.Prefixes
public import LeapsInBounds.Proofs.BookRamseyMore.Atlas2L6

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def rowM2S15N33Loc6 : List (Cap × ℕ) := [
  (⟨2, 3, 1⟩, 0x8000800080007fd880007ace7ace8bb88000800080007f7f8000838d838d8645),
  (⟨2, 3, 1880195⟩, 0x800080008000744880007ed67ed68907800080008000773f800088f688f6841a),
  (⟨2, 3, 453443⟩, 0x80008000800089f680008bb88bb874958000800080007db7800076b776b77693)]

def chunkM2S15N33Loc6 : ℕ → Packet :=
  thirdLine 4 E2_5 E2_6 (E2_4[6]?.getD []) (localSum 33 4 1 14 (get S2_4 6) rowM2S15N33Loc6)

end LeapsInBounds.Proofs.BookRamseyMore.Flags
