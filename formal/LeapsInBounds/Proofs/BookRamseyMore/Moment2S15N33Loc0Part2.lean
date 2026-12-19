module

public import LeapsInBounds.Proofs.BookRamseyMore.Moment2S15N33Loc0Data
public import LeapsInBounds.Proofs.BookRamseyMore.Subtotals
import Mathlib.Tactic.Eval
meta import LeapsInBounds.Proofs.BookRamseyMore.Moment2S15N33Loc0Data
meta import LeapsInBounds.Proofs.BookRamseyMore.Subtotals

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def pieceM2S15N33Loc0_14 : Packet := fromPair (eval% toPair (chunkM2S15N33Loc0 14))

theorem eqM2S15N33Loc0_14 : chunkM2S15N33Loc0 14 = pieceM2S15N33Loc0_14 := by decide +kernel

def pieceM2S15N33Loc0_15 : Packet := fromPair (eval% toPair (chunkM2S15N33Loc0 15))

theorem eqM2S15N33Loc0_15 : chunkM2S15N33Loc0 15 = pieceM2S15N33Loc0_15 := by decide +kernel

end LeapsInBounds.Proofs.BookRamseyMore.Flags
