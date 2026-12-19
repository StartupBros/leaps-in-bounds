module

public import LeapsInBounds.Proofs.BookRamseyMore.Atlas2L7Data
public import LeapsInBounds.Proofs.BookRamseyMore.Atlas2L6Data

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

theorem V2_7_11 : levelCheck 7 1 S2_7 S2_8 E2_7 176 16 = true := by decide +kernel

end LeapsInBounds.Proofs.BookRamseyMore.Flags
