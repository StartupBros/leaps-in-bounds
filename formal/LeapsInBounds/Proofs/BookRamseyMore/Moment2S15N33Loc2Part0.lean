module

public import LeapsInBounds.Proofs.BookRamseyMore.Moment2S15N33Loc2Data
public import LeapsInBounds.Proofs.BookRamseyMore.Subtotals
import Mathlib.Tactic.Eval
meta import LeapsInBounds.Proofs.BookRamseyMore.Moment2S15N33Loc2Data
meta import LeapsInBounds.Proofs.BookRamseyMore.Subtotals

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def pieceM2S15N33Loc2_0 : Packet := fromPair (eval% toPair (chunkM2S15N33Loc2 0))

theorem eqM2S15N33Loc2_0 : chunkM2S15N33Loc2 0 = pieceM2S15N33Loc2_0 := by decide +kernel

def pieceM2S15N33Loc2_1 : Packet := fromPair (eval% toPair (chunkM2S15N33Loc2 1))

theorem eqM2S15N33Loc2_1 : chunkM2S15N33Loc2 1 = pieceM2S15N33Loc2_1 := by decide +kernel

def pieceM2S15N33Loc2_2 : Packet := fromPair (eval% toPair (chunkM2S15N33Loc2 2))

theorem eqM2S15N33Loc2_2 : chunkM2S15N33Loc2 2 = pieceM2S15N33Loc2_2 := by decide +kernel

end LeapsInBounds.Proofs.BookRamseyMore.Flags
