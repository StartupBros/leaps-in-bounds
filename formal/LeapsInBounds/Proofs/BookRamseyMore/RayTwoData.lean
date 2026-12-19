module

public import LeapsInBounds.Proofs.BookRamseyMore.Rays
public import LeapsInBounds.Proofs.BookRamseyMore.Atlas5L5

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

def rayTwo : Ray := ⟨41, 1, 18, 2, 0, 1⟩

end LeapsInBounds.Proofs.BookRamseyMore.Flags
