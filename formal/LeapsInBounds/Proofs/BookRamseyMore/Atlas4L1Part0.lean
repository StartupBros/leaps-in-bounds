module

public import LeapsInBounds.Proofs.BookRamseyMore.Atlas4L1Data
public import LeapsInBounds.Proofs.BookRamseyMore.Atlas4L0Data

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

theorem V4_1_0 : levelCheck 1 3 S4_1 S4_2 E4_1 0 1 = true := by decide +kernel

end LeapsInBounds.Proofs.BookRamseyMore.Flags
