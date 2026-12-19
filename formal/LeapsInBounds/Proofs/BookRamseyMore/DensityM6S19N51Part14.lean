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

def wM6S19N51_17 : List (ℕ × ℕ) := [
    (394522, 0x80007f4278c17f1c8000814a80897e308000814a80897e307d7a7fdc81ef84dd800087d0822b80ec80007d757f88818880007d757f8881888376808a7ed27af2),
    (94521, 0x800081ea834a7de780007f3181297fac80007f3181297fac7a9f82ae86a5783080007a2484d37d4680007dcd84977c5f80007dcd84977c5f7dbd7e6f831483b2),
    (3110876, 0x80007dce83e77f7680007f158052824f80007f158052824f800b81697f1f80cd800081fa783080a78000822b800b7ea28000822b800b7ea27fde7f49807c7d30),
    (2247988, 0x800083e187d07e9380007e987f467e0a80007e987f467e0a842b7f037d1e79f480008533829881d7800082a180457ffb800082a180457ffb81af809a7f17848d),
    (506187, 0x800080008000800080007d9578307e3d8000826b87d081c3800080008000800080008000800080008000837e7e5684a880007c8281aa7b588000800080008000),
    (62354, 0x80007f227edf800380007fe680167fa780007fe680167fa77f8e7fdf80a47dc2800087d07f89802380008065801c7fe280008065801c7fe2804b80477ff77dd6),
    (499669, 0x8000813f7e967edf80007fd7815e7ce880007fd7815e7ce87d487fda80fd7e28800080b087d080e680007d7180ed80f980007d7180ed80f982a77f4f805082af),
    (1465299, 0x80007ba278da804d800080867ff781d0800080867ff781d07e668219821283ae800078307ace80f980007e0b7f5d806680007e0b7f5d806681087e5d7fa97e86)]

def wM6S19N51_18 : List (ℕ × ℕ) := [
    (96888, 0x80008000800080007e03805d805d808e853c7f0b7f0b7e8984d980a180a17fab7cc18098809880e878307efd7efd808982f7806280627fcc8000800080008000),
    (5452, 0x80008000800080007f3d823d823d7f3e7f5b81e781e77f5b78307d727d7278b081687bdd7bdd81688397812c812c835c84398162816283f48000800080008000),
    (134636, 0x800087d0783080008000861a79e680008000861a79e68000800084a27b5e80008000861a79e68000800084a27b5e8000800084a27b5e8000800083987c688000)]

def raw_packetM6S19N51_14 : Packet := (plus (sqBlock 51 5 E6_6 (E6_5[17]?.getD []) wM6S19N51_17) (sqBlock 51 5 E6_6 (E6_5[18]?.getD []) wM6S19N51_18))

def packetM6S19N51_14 : Packet := fromPair (eval% toPair (raw_packetM6S19N51_14))

theorem negM6S19N51_14 {A : Mat 51} (h : Avoiding 5 18 A) :
    Nonpos (freq A 7 S6_7) packetM6S19N51_14 := by
  have eq : raw_packetM6S19N51_14 = packetM6S19N51_14 := by decide +kernel
  rw [←eq]
  exact (Nonpos.plus (squares_ok h V6_5 V6_6 (i:=17) (by decide) (by decide) wM6S19N51_17)
    (squares_ok h V6_5 V6_6 (i:=18) (by decide) (by decide) wM6S19N51_18))

end LeapsInBounds.Proofs.BookRamseyMore.Flags
