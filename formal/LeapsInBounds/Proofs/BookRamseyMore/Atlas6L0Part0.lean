module

public import LeapsInBounds.Proofs.BookRamseyMore.Atlas6L0Data

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

theorem V6_0_0 : fullCheck 0 S6_0 S6_1 E6_0 0 1 = true := by decide +kernel

end LeapsInBounds.Proofs.BookRamseyMore.Flags
