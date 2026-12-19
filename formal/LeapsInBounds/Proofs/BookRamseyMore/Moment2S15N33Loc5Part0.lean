module

public import LeapsInBounds.Proofs.BookRamseyMore.Moment2S15N33Loc5Data
public import LeapsInBounds.Proofs.BookRamseyMore.Subtotals
import Mathlib.Tactic.Eval
meta import LeapsInBounds.Proofs.BookRamseyMore.Moment2S15N33Loc5Data
meta import LeapsInBounds.Proofs.BookRamseyMore.Subtotals

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def pieceM2S15N33Loc5_0 : Packet := fromPair (eval% toPair (chunkM2S15N33Loc5 0))

theorem eqM2S15N33Loc5_0 : chunkM2S15N33Loc5 0 = pieceM2S15N33Loc5_0 := by decide +kernel

def pieceM2S15N33Loc5_1 : Packet := fromPair (eval% toPair (chunkM2S15N33Loc5 1))

theorem eqM2S15N33Loc5_1 : chunkM2S15N33Loc5 1 = pieceM2S15N33Loc5_1 := by decide +kernel

end LeapsInBounds.Proofs.BookRamseyMore.Flags
