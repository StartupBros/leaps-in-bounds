module

public import LeapsInBounds.Proofs.BookRamseyMore.Moment2S15N33Pair3Data
public import LeapsInBounds.Proofs.BookRamseyMore.Subtotals
import Mathlib.Tactic.Eval
meta import LeapsInBounds.Proofs.BookRamseyMore.Moment2S15N33Pair3Data
meta import LeapsInBounds.Proofs.BookRamseyMore.Subtotals

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def pieceM2S15N33Pair3_4 : Packet := fromPair (eval% toPair (chunkM2S15N33Pair3 4))

theorem eqM2S15N33Pair3_4 : chunkM2S15N33Pair3 4 = pieceM2S15N33Pair3_4 := by decide +kernel

def pieceM2S15N33Pair3_5 : Packet := fromPair (eval% toPair (chunkM2S15N33Pair3 5))

theorem eqM2S15N33Pair3_5 : chunkM2S15N33Pair3 5 = pieceM2S15N33Pair3_5 := by decide +kernel

def pieceM2S15N33Pair3_6 : Packet := fromPair (eval% toPair (chunkM2S15N33Pair3 6))

theorem eqM2S15N33Pair3_6 : chunkM2S15N33Pair3 6 = pieceM2S15N33Pair3_6 := by decide +kernel

def pieceM2S15N33Pair3_7 : Packet := fromPair (eval% toPair (chunkM2S15N33Pair3 7))

theorem eqM2S15N33Pair3_7 : chunkM2S15N33Pair3 7 = pieceM2S15N33Pair3_7 := by decide +kernel

end LeapsInBounds.Proofs.BookRamseyMore.Flags
