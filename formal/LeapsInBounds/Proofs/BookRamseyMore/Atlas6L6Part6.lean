module

public import LeapsInBounds.Proofs.BookRamseyMore.Atlas6L6Data
public import LeapsInBounds.Proofs.BookRamseyMore.Atlas6L5Data

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

theorem V6_6_6 : fullCheck 6 S6_6 S6_7 E6_6 144 12 = true := by decide +kernel

end LeapsInBounds.Proofs.BookRamseyMore.Flags
