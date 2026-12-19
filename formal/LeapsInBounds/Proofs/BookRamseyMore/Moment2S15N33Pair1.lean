module

public import LeapsInBounds.Proofs.BookRamseyMore.Moment2S15N33Pair1Part0
public import LeapsInBounds.Proofs.BookRamseyMore.Moment2S15N33Pair1Part1
public import LeapsInBounds.Proofs.BookRamseyMore.Moment2S15N33Pair1Part2
public import LeapsInBounds.Proofs.BookRamseyMore.Moment2S15N33Pair1Part3
public import LeapsInBounds.Proofs.BookRamseyMore.Moment2S15N33Pair1Part4
public import LeapsInBounds.Proofs.BookRamseyMore.Moment2S15N33Pair1Part5
public import LeapsInBounds.Proofs.BookRamseyMore.Moment2S15N33Pair1Part6
public import LeapsInBounds.Proofs.BookRamseyMore.Moment2S15N33Pair1Part7

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def allM2S15N33Pair1 : Packet := (plus (plus (plus (plus (plus (plus (plus (plus blank pieceM2S15N33Pair1_0) pieceM2S15N33Pair1_1) pieceM2S15N33Pair1_2) pieceM2S15N33Pair1_3) pieceM2S15N33Pair1_4) pieceM2S15N33Pair1_5) pieceM2S15N33Pair1_6) pieceM2S15N33Pair1_7)

theorem paidM2S15N33Pair1 {A : Mat 33} (h : Avoiding 1 14 A) :
    Nonpos (freq A 7 S2_7) allM2S15N33Pair1 := by
  have eq : combine chunkM2S15N33Pair1 8 = allM2S15N33Pair1 := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkM2S15N33Pair1) eqM2S15N33Pair1_0) eqM2S15N33Pair1_1) eqM2S15N33Pair1_2) eqM2S15N33Pair1_3) eqM2S15N33Pair1_4) eqM2S15N33Pair1_5) eqM2S15N33Pair1_6) eqM2S15N33Pair1_7)
  rw [←eq]
  exact pairs_ok h (by decide) (by decide) V2_3 V2_4 V2_5 V2_6 (i:=1) (by decide) rowM2S15N33Pair1

end LeapsInBounds.Proofs.BookRamseyMore.Flags
