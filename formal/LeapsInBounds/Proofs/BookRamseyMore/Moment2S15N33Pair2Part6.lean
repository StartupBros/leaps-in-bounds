module

public import LeapsInBounds.Proofs.BookRamseyMore.Moment2S15N33Pair2Data
public import LeapsInBounds.Proofs.BookRamseyMore.Subtotals
import Mathlib.Tactic.Eval
meta import LeapsInBounds.Proofs.BookRamseyMore.Moment2S15N33Pair2Data
meta import LeapsInBounds.Proofs.BookRamseyMore.Subtotals

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def pieceM2S15N33Pair2_6 : Packet := fromPair (eval% toPair (chunkM2S15N33Pair2 6))

theorem eqM2S15N33Pair2_6 : chunkM2S15N33Pair2 6 = pieceM2S15N33Pair2_6 := by decide +kernel

def pieceM2S15N33Pair2_7 : Packet := fromPair (eval% toPair (chunkM2S15N33Pair2 7))

theorem eqM2S15N33Pair2_7 : chunkM2S15N33Pair2 7 = pieceM2S15N33Pair2_7 := by decide +kernel

end LeapsInBounds.Proofs.BookRamseyMore.Flags
