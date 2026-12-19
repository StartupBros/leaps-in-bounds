module

public import LeapsInBounds.Proofs.BookRamseyMore.Moment2S15N33Loc4Part0
public import LeapsInBounds.Proofs.BookRamseyMore.Moment2S15N33Loc4Part1
public import LeapsInBounds.Proofs.BookRamseyMore.Moment2S15N33Loc4Part2
public import LeapsInBounds.Proofs.BookRamseyMore.Moment2S15N33Loc4Part3
public import LeapsInBounds.Proofs.BookRamseyMore.Moment2S15N33Loc4Part4

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def allM2S15N33Loc4 : Packet := (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus blank pieceM2S15N33Loc4_0) pieceM2S15N33Loc4_1) pieceM2S15N33Loc4_2) pieceM2S15N33Loc4_3) pieceM2S15N33Loc4_4) pieceM2S15N33Loc4_5) pieceM2S15N33Loc4_6) pieceM2S15N33Loc4_7) pieceM2S15N33Loc4_8) pieceM2S15N33Loc4_9) pieceM2S15N33Loc4_10) pieceM2S15N33Loc4_11) pieceM2S15N33Loc4_12) pieceM2S15N33Loc4_13) pieceM2S15N33Loc4_14) pieceM2S15N33Loc4_15)

theorem paidM2S15N33Loc4 {A : Mat 33} (h : Avoiding 1 14 A) :
    Nonpos (freq A 7 S2_7) allM2S15N33Loc4 := by
  have eq : combine chunkM2S15N33Loc4 16 = allM2S15N33Loc4 := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkM2S15N33Loc4) eqM2S15N33Loc4_0) eqM2S15N33Loc4_1) eqM2S15N33Loc4_2) eqM2S15N33Loc4_3) eqM2S15N33Loc4_4) eqM2S15N33Loc4_5) eqM2S15N33Loc4_6) eqM2S15N33Loc4_7) eqM2S15N33Loc4_8) eqM2S15N33Loc4_9) eqM2S15N33Loc4_10) eqM2S15N33Loc4_11) eqM2S15N33Loc4_12) eqM2S15N33Loc4_13) eqM2S15N33Loc4_14) eqM2S15N33Loc4_15)
  rw [←eq]
  exact local_ok h (by decide) (by decide) V2_4 V2_5 V2_6 (i:=4) (by decide) (l:=rowM2S15N33Loc4) (by decide)

end LeapsInBounds.Proofs.BookRamseyMore.Flags
