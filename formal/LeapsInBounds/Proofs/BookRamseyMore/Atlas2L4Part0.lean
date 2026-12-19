module

public import LeapsInBounds.Proofs.BookRamseyMore.Atlas2L4Data
public import LeapsInBounds.Proofs.BookRamseyMore.Atlas2L3Data

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

theorem V2_4_0 : levelCheck 4 1 S2_4 S2_5 E2_4 0 9 = true := by decide +kernel

end LeapsInBounds.Proofs.BookRamseyMore.Flags
