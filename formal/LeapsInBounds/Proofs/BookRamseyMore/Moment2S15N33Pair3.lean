module

public import LeapsInBounds.Proofs.BookRamseyMore.Moment2S15N33Pair3Part0
public import LeapsInBounds.Proofs.BookRamseyMore.Moment2S15N33Pair3Part1
public import LeapsInBounds.Proofs.BookRamseyMore.Moment2S15N33Pair3Part2
public import LeapsInBounds.Proofs.BookRamseyMore.Moment2S15N33Pair3Part3

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def allM2S15N33Pair3 : Packet := (plus (plus (plus (plus (plus (plus (plus (plus blank pieceM2S15N33Pair3_0) pieceM2S15N33Pair3_1) pieceM2S15N33Pair3_2) pieceM2S15N33Pair3_3) pieceM2S15N33Pair3_4) pieceM2S15N33Pair3_5) pieceM2S15N33Pair3_6) pieceM2S15N33Pair3_7)

theorem paidM2S15N33Pair3 {A : Mat 33} (h : Avoiding 1 14 A) :
    Nonpos (freq A 7 S2_7) allM2S15N33Pair3 := by
  have eq : combine chunkM2S15N33Pair3 8 = allM2S15N33Pair3 := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkM2S15N33Pair3) eqM2S15N33Pair3_0) eqM2S15N33Pair3_1) eqM2S15N33Pair3_2) eqM2S15N33Pair3_3) eqM2S15N33Pair3_4) eqM2S15N33Pair3_5) eqM2S15N33Pair3_6) eqM2S15N33Pair3_7)
  rw [←eq]
  exact pairs_ok h (by decide) (by decide) V2_3 V2_4 V2_5 V2_6 (i:=3) (by decide) rowM2S15N33Pair3

end LeapsInBounds.Proofs.BookRamseyMore.Flags
