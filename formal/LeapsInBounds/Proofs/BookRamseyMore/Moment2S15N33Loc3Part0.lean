module

public import LeapsInBounds.Proofs.BookRamseyMore.Moment2S15N33Loc3Data
public import LeapsInBounds.Proofs.BookRamseyMore.Subtotals
import Mathlib.Tactic.Eval
meta import LeapsInBounds.Proofs.BookRamseyMore.Moment2S15N33Loc3Data
meta import LeapsInBounds.Proofs.BookRamseyMore.Subtotals

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def pieceM2S15N33Loc3_0 : Packet := fromPair (eval% toPair (chunkM2S15N33Loc3 0))

theorem eqM2S15N33Loc3_0 : chunkM2S15N33Loc3 0 = pieceM2S15N33Loc3_0 := by decide +kernel

def pieceM2S15N33Loc3_1 : Packet := fromPair (eval% toPair (chunkM2S15N33Loc3 1))

theorem eqM2S15N33Loc3_1 : chunkM2S15N33Loc3 1 = pieceM2S15N33Loc3_1 := by decide +kernel

def pieceM2S15N33Loc3_2 : Packet := fromPair (eval% toPair (chunkM2S15N33Loc3 2))

theorem eqM2S15N33Loc3_2 : chunkM2S15N33Loc3 2 = pieceM2S15N33Loc3_2 := by decide +kernel

def pieceM2S15N33Loc3_3 : Packet := fromPair (eval% toPair (chunkM2S15N33Loc3 3))

theorem eqM2S15N33Loc3_3 : chunkM2S15N33Loc3 3 = pieceM2S15N33Loc3_3 := by decide +kernel

def pieceM2S15N33Loc3_4 : Packet := fromPair (eval% toPair (chunkM2S15N33Loc3 4))

theorem eqM2S15N33Loc3_4 : chunkM2S15N33Loc3 4 = pieceM2S15N33Loc3_4 := by decide +kernel

def pieceM2S15N33Loc3_5 : Packet := fromPair (eval% toPair (chunkM2S15N33Loc3 5))

theorem eqM2S15N33Loc3_5 : chunkM2S15N33Loc3 5 = pieceM2S15N33Loc3_5 := by decide +kernel

end LeapsInBounds.Proofs.BookRamseyMore.Flags
