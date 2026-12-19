module

public import LeapsInBounds.Proofs.BookRamseyMore.Moment2S15N33Loc6Part0

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def allM2S15N33Loc6 : Packet := (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus blank pieceM2S15N33Loc6_0) pieceM2S15N33Loc6_1) pieceM2S15N33Loc6_2) pieceM2S15N33Loc6_3) pieceM2S15N33Loc6_4) pieceM2S15N33Loc6_5) pieceM2S15N33Loc6_6) pieceM2S15N33Loc6_7) pieceM2S15N33Loc6_8) pieceM2S15N33Loc6_9) pieceM2S15N33Loc6_10) pieceM2S15N33Loc6_11) pieceM2S15N33Loc6_12) pieceM2S15N33Loc6_13) pieceM2S15N33Loc6_14) pieceM2S15N33Loc6_15)

theorem paidM2S15N33Loc6 {A : Mat 33} (h : Avoiding 1 14 A) :
    Nonpos (freq A 7 S2_7) allM2S15N33Loc6 := by
  have eq : combine chunkM2S15N33Loc6 16 = allM2S15N33Loc6 := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkM2S15N33Loc6) eqM2S15N33Loc6_0) eqM2S15N33Loc6_1) eqM2S15N33Loc6_2) eqM2S15N33Loc6_3) eqM2S15N33Loc6_4) eqM2S15N33Loc6_5) eqM2S15N33Loc6_6) eqM2S15N33Loc6_7) eqM2S15N33Loc6_8) eqM2S15N33Loc6_9) eqM2S15N33Loc6_10) eqM2S15N33Loc6_11) eqM2S15N33Loc6_12) eqM2S15N33Loc6_13) eqM2S15N33Loc6_14) eqM2S15N33Loc6_15)
  rw [←eq]
  exact local_ok h (by decide) (by decide) V2_4 V2_5 V2_6 (i:=6) (by decide) (l:=rowM2S15N33Loc6) (by decide)

end LeapsInBounds.Proofs.BookRamseyMore.Flags
