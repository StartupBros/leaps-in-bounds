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

def pieceM2S15N33Loc2_12 : Packet := fromPair (eval% toPair (chunkM2S15N33Loc2 12))

theorem eqM2S15N33Loc2_12 : chunkM2S15N33Loc2 12 = pieceM2S15N33Loc2_12 := by decide +kernel

def pieceM2S15N33Loc2_13 : Packet := fromPair (eval% toPair (chunkM2S15N33Loc2 13))

theorem eqM2S15N33Loc2_13 : chunkM2S15N33Loc2 13 = pieceM2S15N33Loc2_13 := by decide +kernel

def pieceM2S15N33Loc2_14 : Packet := fromPair (eval% toPair (chunkM2S15N33Loc2 14))

theorem eqM2S15N33Loc2_14 : chunkM2S15N33Loc2 14 = pieceM2S15N33Loc2_14 := by decide +kernel

def pieceM2S15N33Loc2_15 : Packet := fromPair (eval% toPair (chunkM2S15N33Loc2 15))

theorem eqM2S15N33Loc2_15 : chunkM2S15N33Loc2 15 = pieceM2S15N33Loc2_15 := by decide +kernel

end LeapsInBounds.Proofs.BookRamseyMore.Flags
