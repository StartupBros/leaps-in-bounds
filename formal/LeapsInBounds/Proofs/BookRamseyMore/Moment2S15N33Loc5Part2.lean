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

def pieceM2S15N33Loc5_5 : Packet := fromPair (eval% toPair (chunkM2S15N33Loc5 5))

theorem eqM2S15N33Loc5_5 : chunkM2S15N33Loc5 5 = pieceM2S15N33Loc5_5 := by decide +kernel

def pieceM2S15N33Loc5_6 : Packet := fromPair (eval% toPair (chunkM2S15N33Loc5 6))

theorem eqM2S15N33Loc5_6 : chunkM2S15N33Loc5 6 = pieceM2S15N33Loc5_6 := by decide +kernel

def pieceM2S15N33Loc5_7 : Packet := fromPair (eval% toPair (chunkM2S15N33Loc5 7))

theorem eqM2S15N33Loc5_7 : chunkM2S15N33Loc5 7 = pieceM2S15N33Loc5_7 := by decide +kernel

def pieceM2S15N33Loc5_8 : Packet := fromPair (eval% toPair (chunkM2S15N33Loc5 8))

theorem eqM2S15N33Loc5_8 : chunkM2S15N33Loc5 8 = pieceM2S15N33Loc5_8 := by decide +kernel

end LeapsInBounds.Proofs.BookRamseyMore.Flags
