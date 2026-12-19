module

public import LeapsInBounds.Proofs.BookRamseyMore.Atlas5L3Data
public import LeapsInBounds.Proofs.BookRamseyMore.Atlas5L2Data

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

theorem V5_3_0 : fullCheck 3 S5_3 S5_4 E5_3 0 4 = true := by decide +kernel

end LeapsInBounds.Proofs.BookRamseyMore.Flags
