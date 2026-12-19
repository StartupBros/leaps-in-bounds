module

public import LeapsInBounds.Proofs.BookRamseyMore.Atlas

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

def S4_3 : List ℕ := [0, 10, 78, 238]

def E4_2 : List (List ℕ) := [
  [34603009, 34603010, 18874370, 34603011],
  [2162690, 33619971, 16908291, 34603012]]

end LeapsInBounds.Proofs.BookRamseyMore.Flags
