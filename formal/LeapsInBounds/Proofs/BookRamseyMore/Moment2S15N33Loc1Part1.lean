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

def pieceM2S15N33Loc1_2 : Packet := fromPair (eval% toPair (chunkM2S15N33Loc1 2))

theorem eqM2S15N33Loc1_2 : chunkM2S15N33Loc1 2 = pieceM2S15N33Loc1_2 := by decide +kernel

def pieceM2S15N33Loc1_3 : Packet := fromPair (eval% toPair (chunkM2S15N33Loc1 3))

theorem eqM2S15N33Loc1_3 : chunkM2S15N33Loc1 3 = pieceM2S15N33Loc1_3 := by decide +kernel

def pieceM2S15N33Loc1_4 : Packet := fromPair (eval% toPair (chunkM2S15N33Loc1 4))

theorem eqM2S15N33Loc1_4 : chunkM2S15N33Loc1 4 = pieceM2S15N33Loc1_4 := by decide +kernel

end LeapsInBounds.Proofs.BookRamseyMore.Flags
