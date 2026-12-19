module

public import LeapsInBounds.Proofs.BookRamseyMore.Moment2S15N33Loc0Part0
public import LeapsInBounds.Proofs.BookRamseyMore.Moment2S15N33Loc0Part1
public import LeapsInBounds.Proofs.BookRamseyMore.Moment2S15N33Loc0Part2

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def allM2S15N33Loc0 : Packet := (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus blank pieceM2S15N33Loc0_0) pieceM2S15N33Loc0_1) pieceM2S15N33Loc0_2) pieceM2S15N33Loc0_3) pieceM2S15N33Loc0_4) pieceM2S15N33Loc0_5) pieceM2S15N33Loc0_6) pieceM2S15N33Loc0_7) pieceM2S15N33Loc0_8) pieceM2S15N33Loc0_9) pieceM2S15N33Loc0_10) pieceM2S15N33Loc0_11) pieceM2S15N33Loc0_12) pieceM2S15N33Loc0_13) pieceM2S15N33Loc0_14) pieceM2S15N33Loc0_15)

theorem paidM2S15N33Loc0 {A : Mat 33} (h : Avoiding 1 14 A) :
    Nonpos (freq A 7 S2_7) allM2S15N33Loc0 := by
  have eq : combine chunkM2S15N33Loc0 16 = allM2S15N33Loc0 := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkM2S15N33Loc0) eqM2S15N33Loc0_0) eqM2S15N33Loc0_1) eqM2S15N33Loc0_2) eqM2S15N33Loc0_3) eqM2S15N33Loc0_4) eqM2S15N33Loc0_5) eqM2S15N33Loc0_6) eqM2S15N33Loc0_7) eqM2S15N33Loc0_8) eqM2S15N33Loc0_9) eqM2S15N33Loc0_10) eqM2S15N33Loc0_11) eqM2S15N33Loc0_12) eqM2S15N33Loc0_13) eqM2S15N33Loc0_14) eqM2S15N33Loc0_15)
  rw [←eq]
  exact local_ok h (by decide) (by decide) V2_4 V2_5 V2_6 (i:=0) (by decide) (l:=rowM2S15N33Loc0) (by decide)

end LeapsInBounds.Proofs.BookRamseyMore.Flags
