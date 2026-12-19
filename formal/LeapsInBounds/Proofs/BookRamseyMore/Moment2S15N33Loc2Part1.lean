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

def pieceM2S15N33Loc2_3 : Packet := fromPair (eval% toPair (chunkM2S15N33Loc2 3))

theorem eqM2S15N33Loc2_3 : chunkM2S15N33Loc2 3 = pieceM2S15N33Loc2_3 := by decide +kernel

def pieceM2S15N33Loc2_4 : Packet := fromPair (eval% toPair (chunkM2S15N33Loc2 4))

theorem eqM2S15N33Loc2_4 : chunkM2S15N33Loc2 4 = pieceM2S15N33Loc2_4 := by decide +kernel

def pieceM2S15N33Loc2_5 : Packet := fromPair (eval% toPair (chunkM2S15N33Loc2 5))

theorem eqM2S15N33Loc2_5 : chunkM2S15N33Loc2 5 = pieceM2S15N33Loc2_5 := by decide +kernel

def pieceM2S15N33Loc2_6 : Packet := fromPair (eval% toPair (chunkM2S15N33Loc2 6))

theorem eqM2S15N33Loc2_6 : chunkM2S15N33Loc2 6 = pieceM2S15N33Loc2_6 := by decide +kernel

def pieceM2S15N33Loc2_7 : Packet := fromPair (eval% toPair (chunkM2S15N33Loc2 7))

theorem eqM2S15N33Loc2_7 : chunkM2S15N33Loc2 7 = pieceM2S15N33Loc2_7 := by decide +kernel

end LeapsInBounds.Proofs.BookRamseyMore.Flags
