module

public import LeapsInBounds.Proofs.BookRamseyMore.Atlas2L3Data
public import LeapsInBounds.Proofs.BookRamseyMore.Atlas2L2Data

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

theorem V2_3_0 : levelCheck 3 1 S2_3 S2_4 E2_3 0 4 = true := by decide +kernel

end LeapsInBounds.Proofs.BookRamseyMore.Flags
