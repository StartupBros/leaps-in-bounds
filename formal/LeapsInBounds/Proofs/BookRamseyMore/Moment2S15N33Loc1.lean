module

public import LeapsInBounds.Proofs.BookRamseyMore.Moment2S15N33Loc1Part0
public import LeapsInBounds.Proofs.BookRamseyMore.Moment2S15N33Loc1Part1
public import LeapsInBounds.Proofs.BookRamseyMore.Moment2S15N33Loc1Part2
public import LeapsInBounds.Proofs.BookRamseyMore.Moment2S15N33Loc1Part3
public import LeapsInBounds.Proofs.BookRamseyMore.Moment2S15N33Loc1Part4
public import LeapsInBounds.Proofs.BookRamseyMore.Moment2S15N33Loc1Part5

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def allM2S15N33Loc1 : Packet := (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus blank pieceM2S15N33Loc1_0) pieceM2S15N33Loc1_1) pieceM2S15N33Loc1_2) pieceM2S15N33Loc1_3) pieceM2S15N33Loc1_4) pieceM2S15N33Loc1_5) pieceM2S15N33Loc1_6) pieceM2S15N33Loc1_7) pieceM2S15N33Loc1_8) pieceM2S15N33Loc1_9) pieceM2S15N33Loc1_10) pieceM2S15N33Loc1_11) pieceM2S15N33Loc1_12) pieceM2S15N33Loc1_13) pieceM2S15N33Loc1_14) pieceM2S15N33Loc1_15)

theorem paidM2S15N33Loc1 {A : Mat 33} (h : Avoiding 1 14 A) :
    Nonpos (freq A 7 S2_7) allM2S15N33Loc1 := by
  have eq : combine chunkM2S15N33Loc1 16 = allM2S15N33Loc1 := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkM2S15N33Loc1) eqM2S15N33Loc1_0) eqM2S15N33Loc1_1) eqM2S15N33Loc1_2) eqM2S15N33Loc1_3) eqM2S15N33Loc1_4) eqM2S15N33Loc1_5) eqM2S15N33Loc1_6) eqM2S15N33Loc1_7) eqM2S15N33Loc1_8) eqM2S15N33Loc1_9) eqM2S15N33Loc1_10) eqM2S15N33Loc1_11) eqM2S15N33Loc1_12) eqM2S15N33Loc1_13) eqM2S15N33Loc1_14) eqM2S15N33Loc1_15)
  rw [←eq]
  exact local_ok h (by decide) (by decide) V2_4 V2_5 V2_6 (i:=1) (by decide) (l:=rowM2S15N33Loc1) (by decide)

end LeapsInBounds.Proofs.BookRamseyMore.Flags
