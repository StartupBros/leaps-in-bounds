module

public import LeapsInBounds.Proofs.BookRamseyMore.Moment2S15N33Loc3Part0
public import LeapsInBounds.Proofs.BookRamseyMore.Moment2S15N33Loc3Part1

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def allM2S15N33Loc3 : Packet := (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus blank pieceM2S15N33Loc3_0) pieceM2S15N33Loc3_1) pieceM2S15N33Loc3_2) pieceM2S15N33Loc3_3) pieceM2S15N33Loc3_4) pieceM2S15N33Loc3_5) pieceM2S15N33Loc3_6) pieceM2S15N33Loc3_7) pieceM2S15N33Loc3_8) pieceM2S15N33Loc3_9) pieceM2S15N33Loc3_10) pieceM2S15N33Loc3_11) pieceM2S15N33Loc3_12) pieceM2S15N33Loc3_13) pieceM2S15N33Loc3_14) pieceM2S15N33Loc3_15)

theorem paidM2S15N33Loc3 {A : Mat 33} (h : Avoiding 1 14 A) :
    Nonpos (freq A 7 S2_7) allM2S15N33Loc3 := by
  have eq : combine chunkM2S15N33Loc3 16 = allM2S15N33Loc3 := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkM2S15N33Loc3) eqM2S15N33Loc3_0) eqM2S15N33Loc3_1) eqM2S15N33Loc3_2) eqM2S15N33Loc3_3) eqM2S15N33Loc3_4) eqM2S15N33Loc3_5) eqM2S15N33Loc3_6) eqM2S15N33Loc3_7) eqM2S15N33Loc3_8) eqM2S15N33Loc3_9) eqM2S15N33Loc3_10) eqM2S15N33Loc3_11) eqM2S15N33Loc3_12) eqM2S15N33Loc3_13) eqM2S15N33Loc3_14) eqM2S15N33Loc3_15)
  rw [←eq]
  exact local_ok h (by decide) (by decide) V2_4 V2_5 V2_6 (i:=3) (by decide) (l:=rowM2S15N33Loc3) (by decide)

end LeapsInBounds.Proofs.BookRamseyMore.Flags
