module

public import LeapsInBounds.Proofs.BookRamseyMore.Atlas4L5Data
public import LeapsInBounds.Proofs.BookRamseyMore.Atlas4L4Data

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

theorem V4_5_0 : levelCheck 5 3 S4_5 S4_6 E4_5 0 34 = true := by decide +kernel

end LeapsInBounds.Proofs.BookRamseyMore.Flags
