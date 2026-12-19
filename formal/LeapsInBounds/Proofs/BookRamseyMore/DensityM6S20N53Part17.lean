module

public import LeapsInBounds.Proofs.BookRamseyMore.Blocks
public import LeapsInBounds.Proofs.BookRamseyMore.Atlas6L6
public import LeapsInBounds.Proofs.BookRamseyMore.Subtotals
import Mathlib.Tactic.Eval
meta import LeapsInBounds.Proofs.BookRamseyMore.Blocks
meta import LeapsInBounds.Proofs.BookRamseyMore.Atlas6L6
meta import LeapsInBounds.Proofs.BookRamseyMore.Subtotals

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

def wM6S20N53_24 : List (ℕ × ℕ) := [
    (303602, 0x800085697a978000800083c97c3780008000809c8008809783337b6d7f90841980007ff87f647f697ccd807084937be78000783087d08000800082887d788000),
    (180677, 0x800086ab79558000800087d078308000800079377f458149849e7ba581478117800080bb86c97eb77b627eb9845b7ee980007b5b84a58000800082d07d308000),
    (1857273, 0x800087d078308000800082d57d2b80008000811b80667fcf84257b9480ce7efb80007f9a7ee580317bdb7f32846c810580007bd3842d8000800081267eda8000),
    (444646, 0x80007d847d84811e7d4382f082f087d080007d41805c7ddf818a7f9a82c786d28000805c7d417ddf818a82c77f9a86d280007a0f7a0f7e197f597d9e7d9e81ee),
    (10060694, 0x80007e1b81e5800080007eca813680007830812e808780737f0a812f80047f0487d07f797ed27f8d80f67ffc7ed180fc800081cf7e318000800080277fd98000),
    (82675276, 0x87d0801280127ff57f53800780077f557fe67ff08002800a7fdc8004800a80177fe680027ff0800a7fdc800a800480177f837fb97fb9801280597fea7fea7ff0),
    (4063237, 0x8341801e801e80587aad7d457d457da37b7482507fcf80727f4e7fcf7f9c7fba7b747fcf825080727f4e7f9c7fcf7fba87d0816381637fe28085803e803e7fd2)]

def wM6S20N53_25 : List (ℕ × ℕ) := [
    (380663, 0x800080007948808486b87f7c800080008000800078307fb187d0804f8000800080008000834685097cba7af78000800080008000818e80407e727fc080008000),
    (562219, 0x8000800086f27f1a86f27f1a7ec27d3680007e2f7d717d3a7d717d3a800080008000800084c084d484c084d4821d83a880007e107e3981767e3981767f6787d0),
    (939922, 0x79ee7be97f50802b7f50802b8029804e7bfe801e805d7fe4805d7fe47d527e9787d07eab80147faf80147faf7ffe80148157802a7f91800d7f91800d80188077),
    (1807572, 0x83c17e907f247fe07f247fe07f717fea78f2800380897ee780897ee77a97824a87d085f37fba7f5d7fba7f5d7f917ffe816e822c80c280a080c280a07ff68010)]

def raw_packetM6S20N53_17 : Packet := (plus (sqBlock 53 5 E6_6 (E6_5[24]?.getD []) wM6S20N53_24) (sqBlock 53 5 E6_6 (E6_5[25]?.getD []) wM6S20N53_25))

def packetM6S20N53_17 : Packet := fromPair (eval% toPair (raw_packetM6S20N53_17))

theorem negM6S20N53_17 {A : Mat 53} (h : Avoiding 5 19 A) :
    Nonpos (freq A 7 S6_7) packetM6S20N53_17 := by
  have eq : raw_packetM6S20N53_17 = packetM6S20N53_17 := by decide +kernel
  rw [←eq]
  exact (Nonpos.plus (squares_ok h V6_5 V6_6 (i:=24) (by decide) (by decide) wM6S20N53_24)
    (squares_ok h V6_5 V6_6 (i:=25) (by decide) (by decide) wM6S20N53_25))

end LeapsInBounds.Proofs.BookRamseyMore.Flags
