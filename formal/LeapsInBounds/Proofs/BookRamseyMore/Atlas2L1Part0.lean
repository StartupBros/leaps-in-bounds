module

public import LeapsInBounds.Proofs.BookRamseyMore.Atlas2L1Data
public import LeapsInBounds.Proofs.BookRamseyMore.Atlas2L0Data

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

theorem V2_1_0 : levelCheck 1 1 S2_1 S2_2 E2_1 0 1 = true := by decide +kernel

end LeapsInBounds.Proofs.BookRamseyMore.Flags
