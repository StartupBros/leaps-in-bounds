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

def pieceM2S15N33Loc2_8 : Packet := fromPair (eval% toPair (chunkM2S15N33Loc2 8))

theorem eqM2S15N33Loc2_8 : chunkM2S15N33Loc2 8 = pieceM2S15N33Loc2_8 := by decide +kernel

def pieceM2S15N33Loc2_9 : Packet := fromPair (eval% toPair (chunkM2S15N33Loc2 9))

theorem eqM2S15N33Loc2_9 : chunkM2S15N33Loc2 9 = pieceM2S15N33Loc2_9 := by decide +kernel

def pieceM2S15N33Loc2_10 : Packet := fromPair (eval% toPair (chunkM2S15N33Loc2 10))

theorem eqM2S15N33Loc2_10 : chunkM2S15N33Loc2 10 = pieceM2S15N33Loc2_10 := by decide +kernel

def pieceM2S15N33Loc2_11 : Packet := fromPair (eval% toPair (chunkM2S15N33Loc2 11))

theorem eqM2S15N33Loc2_11 : chunkM2S15N33Loc2 11 = pieceM2S15N33Loc2_11 := by decide +kernel

end LeapsInBounds.Proofs.BookRamseyMore.Flags
