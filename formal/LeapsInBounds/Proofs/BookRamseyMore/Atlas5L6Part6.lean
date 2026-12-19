module

public import LeapsInBounds.Proofs.BookRamseyMore.Atlas5L6Data
public import LeapsInBounds.Proofs.BookRamseyMore.Atlas5L5Data

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

theorem V5_6_6 : levelCheck 6 4 S5_6 S5_7 E5_6 144 12 = true := by decide +kernel

end LeapsInBounds.Proofs.BookRamseyMore.Flags
