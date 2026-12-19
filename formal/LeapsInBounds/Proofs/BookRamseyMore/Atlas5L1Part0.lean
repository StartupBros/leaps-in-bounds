module

public import LeapsInBounds.Proofs.BookRamseyMore.Atlas5L1Data
public import LeapsInBounds.Proofs.BookRamseyMore.Atlas5L0Data

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

theorem V5_1_0 : fullCheck 1 S5_1 S5_2 E5_1 0 1 = true := by decide +kernel

end LeapsInBounds.Proofs.BookRamseyMore.Flags
