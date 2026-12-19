module

public import LeapsInBounds.Proofs.BookRamseyMore.Full

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

def S5_2 : List ℕ := [0, 6]

def E5_1 : List (List ℕ) := [
  [1048577, 1048578]]

end LeapsInBounds.Proofs.BookRamseyMore.Flags
