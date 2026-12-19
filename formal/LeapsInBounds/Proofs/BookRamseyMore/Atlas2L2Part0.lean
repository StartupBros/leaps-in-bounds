module

public import LeapsInBounds.Proofs.BookRamseyMore.Atlas2L2Data
public import LeapsInBounds.Proofs.BookRamseyMore.Atlas2L1Data

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

theorem V2_2_0 : levelCheck 2 1 S2_2 S2_3 E2_2 0 2 = true := by decide +kernel

end LeapsInBounds.Proofs.BookRamseyMore.Flags
