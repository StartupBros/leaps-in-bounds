module

public import LeapsInBounds.Proofs.BookRamseyMore.Atlas4L0Data

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

theorem V4_0_0 : levelCheck 0 3 S4_0 S4_1 E4_0 0 1 = true := by decide +kernel

end LeapsInBounds.Proofs.BookRamseyMore.Flags
