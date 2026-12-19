module

public import LeapsInBounds.Proofs.BookRamseyMore.Moment2S15N33Loc5Part0
public import LeapsInBounds.Proofs.BookRamseyMore.Moment2S15N33Loc5Part1
public import LeapsInBounds.Proofs.BookRamseyMore.Moment2S15N33Loc5Part2
public import LeapsInBounds.Proofs.BookRamseyMore.Moment2S15N33Loc5Part3

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def allM2S15N33Loc5 : Packet := (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus blank pieceM2S15N33Loc5_0) pieceM2S15N33Loc5_1) pieceM2S15N33Loc5_2) pieceM2S15N33Loc5_3) pieceM2S15N33Loc5_4) pieceM2S15N33Loc5_5) pieceM2S15N33Loc5_6) pieceM2S15N33Loc5_7) pieceM2S15N33Loc5_8) pieceM2S15N33Loc5_9) pieceM2S15N33Loc5_10) pieceM2S15N33Loc5_11) pieceM2S15N33Loc5_12) pieceM2S15N33Loc5_13) pieceM2S15N33Loc5_14) pieceM2S15N33Loc5_15)

theorem paidM2S15N33Loc5 {A : Mat 33} (h : Avoiding 1 14 A) :
    Nonpos (freq A 7 S2_7) allM2S15N33Loc5 := by
  have eq : combine chunkM2S15N33Loc5 16 = allM2S15N33Loc5 := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkM2S15N33Loc5) eqM2S15N33Loc5_0) eqM2S15N33Loc5_1) eqM2S15N33Loc5_2) eqM2S15N33Loc5_3) eqM2S15N33Loc5_4) eqM2S15N33Loc5_5) eqM2S15N33Loc5_6) eqM2S15N33Loc5_7) eqM2S15N33Loc5_8) eqM2S15N33Loc5_9) eqM2S15N33Loc5_10) eqM2S15N33Loc5_11) eqM2S15N33Loc5_12) eqM2S15N33Loc5_13) eqM2S15N33Loc5_14) eqM2S15N33Loc5_15)
  rw [←eq]
  exact local_ok h (by decide) (by decide) V2_4 V2_5 V2_6 (i:=5) (by decide) (l:=rowM2S15N33Loc5) (by decide)

end LeapsInBounds.Proofs.BookRamseyMore.Flags
