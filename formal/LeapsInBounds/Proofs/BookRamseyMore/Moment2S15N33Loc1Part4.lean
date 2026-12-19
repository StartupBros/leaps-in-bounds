module

public import LeapsInBounds.Proofs.BookRamseyMore.Moment2S15N33Loc1Data
public import LeapsInBounds.Proofs.BookRamseyMore.Subtotals
import Mathlib.Tactic.Eval
meta import LeapsInBounds.Proofs.BookRamseyMore.Moment2S15N33Loc1Data
meta import LeapsInBounds.Proofs.BookRamseyMore.Subtotals

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def pieceM2S15N33Loc1_11 : Packet := fromPair (eval% toPair (chunkM2S15N33Loc1 11))

theorem eqM2S15N33Loc1_11 : chunkM2S15N33Loc1 11 = pieceM2S15N33Loc1_11 := by decide +kernel

def pieceM2S15N33Loc1_12 : Packet := fromPair (eval% toPair (chunkM2S15N33Loc1 12))

theorem eqM2S15N33Loc1_12 : chunkM2S15N33Loc1 12 = pieceM2S15N33Loc1_12 := by decide +kernel

def pieceM2S15N33Loc1_13 : Packet := fromPair (eval% toPair (chunkM2S15N33Loc1 13))

theorem eqM2S15N33Loc1_13 : chunkM2S15N33Loc1 13 = pieceM2S15N33Loc1_13 := by decide +kernel

def pieceM2S15N33Loc1_14 : Packet := fromPair (eval% toPair (chunkM2S15N33Loc1 14))

theorem eqM2S15N33Loc1_14 : chunkM2S15N33Loc1 14 = pieceM2S15N33Loc1_14 := by decide +kernel

end LeapsInBounds.Proofs.BookRamseyMore.Flags
