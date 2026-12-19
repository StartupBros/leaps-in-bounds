module

public import LeapsInBounds.Proofs.BookRamseyMore.Atlas5L2Data
public import LeapsInBounds.Proofs.BookRamseyMore.Atlas5L1Data

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

theorem V5_2_0 : fullCheck 2 S5_2 S5_3 E5_2 0 2 = true := by decide +kernel

end LeapsInBounds.Proofs.BookRamseyMore.Flags
