module

public import LeapsInBounds.Proofs.BookRamseyMore.Atlas4L2Data
public import LeapsInBounds.Proofs.BookRamseyMore.Atlas4L1Data

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

theorem V4_2_0 : levelCheck 2 3 S4_2 S4_3 E4_2 0 2 = true := by decide +kernel

end LeapsInBounds.Proofs.BookRamseyMore.Flags
