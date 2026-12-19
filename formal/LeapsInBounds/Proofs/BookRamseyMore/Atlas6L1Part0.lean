module

public import LeapsInBounds.Proofs.BookRamseyMore.Atlas6L1Data
public import LeapsInBounds.Proofs.BookRamseyMore.Atlas6L0Data

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

theorem V6_1_0 : fullCheck 1 S6_1 S6_2 E6_1 0 1 = true := by decide +kernel

end LeapsInBounds.Proofs.BookRamseyMore.Flags
