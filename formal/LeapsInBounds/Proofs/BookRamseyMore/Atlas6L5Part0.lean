module

public import LeapsInBounds.Proofs.BookRamseyMore.Atlas6L5Data
public import LeapsInBounds.Proofs.BookRamseyMore.Atlas6L4Data

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

theorem V6_5_0 : fullCheck 5 S6_5 S6_6 E6_5 0 34 = true := by decide +kernel

end LeapsInBounds.Proofs.BookRamseyMore.Flags
