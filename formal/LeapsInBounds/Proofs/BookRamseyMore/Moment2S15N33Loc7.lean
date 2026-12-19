module

public import LeapsInBounds.Proofs.BookRamseyMore.Moment2S15N33Loc7Part0

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def allM2S15N33Loc7 : Packet := (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus blank pieceM2S15N33Loc7_0) pieceM2S15N33Loc7_1) pieceM2S15N33Loc7_2) pieceM2S15N33Loc7_3) pieceM2S15N33Loc7_4) pieceM2S15N33Loc7_5) pieceM2S15N33Loc7_6) pieceM2S15N33Loc7_7) pieceM2S15N33Loc7_8) pieceM2S15N33Loc7_9) pieceM2S15N33Loc7_10) pieceM2S15N33Loc7_11) pieceM2S15N33Loc7_12) pieceM2S15N33Loc7_13) pieceM2S15N33Loc7_14) pieceM2S15N33Loc7_15)

theorem paidM2S15N33Loc7 {A : Mat 33} (h : Avoiding 1 14 A) :
    Nonpos (freq A 7 S2_7) allM2S15N33Loc7 := by
  have eq : combine chunkM2S15N33Loc7 16 = allM2S15N33Loc7 := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkM2S15N33Loc7) eqM2S15N33Loc7_0) eqM2S15N33Loc7_1) eqM2S15N33Loc7_2) eqM2S15N33Loc7_3) eqM2S15N33Loc7_4) eqM2S15N33Loc7_5) eqM2S15N33Loc7_6) eqM2S15N33Loc7_7) eqM2S15N33Loc7_8) eqM2S15N33Loc7_9) eqM2S15N33Loc7_10) eqM2S15N33Loc7_11) eqM2S15N33Loc7_12) eqM2S15N33Loc7_13) eqM2S15N33Loc7_14) eqM2S15N33Loc7_15)
  rw [←eq]
  exact local_ok h (by decide) (by decide) V2_4 V2_5 V2_6 (i:=7) (by decide) (l:=rowM2S15N33Loc7) (by decide)

end LeapsInBounds.Proofs.BookRamseyMore.Flags
