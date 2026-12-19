module

public import LeapsInBounds.Proofs.BookRamseyMore.Atlas

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

def S2_4 : List ℕ := [0, 18, 278, 4382, 18450, 8598, 854, 4958, 27030]

def E2_3 : List (List ℕ) := [
  [839909377, 839909378, 824180738, 839909379, 556793858, 588251139, 320864259, 839909380],
  [807469058, 838926339, 822214659, 839909383, 807469061, 838926342, 822214662, 839909384],
  [52494339, 838926340, 806486022, 838926344, 538116102, 587268104, 822214665, 65536],
  [52494343, 52494344, 51511304, 1179648, 34799624, 1245184, 2293760, 2293760]]

end LeapsInBounds.Proofs.BookRamseyMore.Flags
