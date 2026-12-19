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

def pieceM2S15N33Loc1_5 : Packet := fromPair (eval% toPair (chunkM2S15N33Loc1 5))

theorem eqM2S15N33Loc1_5 : chunkM2S15N33Loc1 5 = pieceM2S15N33Loc1_5 := by decide +kernel

def pieceM2S15N33Loc1_6 : Packet := fromPair (eval% toPair (chunkM2S15N33Loc1 6))

theorem eqM2S15N33Loc1_6 : chunkM2S15N33Loc1 6 = pieceM2S15N33Loc1_6 := by decide +kernel

def pieceM2S15N33Loc1_7 : Packet := fromPair (eval% toPair (chunkM2S15N33Loc1 7))

theorem eqM2S15N33Loc1_7 : chunkM2S15N33Loc1 7 = pieceM2S15N33Loc1_7 := by decide +kernel

end LeapsInBounds.Proofs.BookRamseyMore.Flags
