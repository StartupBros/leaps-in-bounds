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

def wM6S20N53_6 : List (ℕ × ℕ) := [
    (328534, 0x8000800080008000800080008000800079b278307b767de17b767de185f67d57864e87d0848a821f848a821f7a0a82a980008000800080008000800080008000),
    (174264, 0x82947dec87d080ea87d080ea80007e8f809180007e1f7f567e1f7f56800081c8809180007e1f7f567e1f7f56800081c879f580008009804b8009804b80a97fb4),
    (135148, 0x800080008000800080008000800080007830800084b27c9784b27c978000820087d080007b4e83697b4e836980007e0080008000800080008000800080008000),
    (34011, 0x821a80b587d081d387d081d38000823f7eff80007d417edb7d417edb8000800d7eff80007d417edb7d417edb8000800d7b0280007ffb84327ffb84327d0f8263),
    (250339, 0x800b80008015800d8015800d78307f9f7fff7ab57ffc7ff77ffc7ff7838f7ff57fff7ab57ffc7ff77ffc7ff7838f7ff580427fba80067ffe80067ffe7ff98009),
    (105321, 0x807c7ff27e06809f7e06809f812c7ea17f9f87d07ff07f8a7ff07f8a7ec6803d7f9f87d07ff07f8a7ff07f8a7ec6803d8117810d804c7ee4804c7ee4802d7fae)]

def wM6S20N53_7 : List (ℕ × ℕ) := [
    (283151, 0x7ec57f877f877cdd7f9b81877ffe7d977f9b7ffe81877d977fb37e637e637e9078308113811381008317827d8236800383178236827d8003824a7f057f058110)]

def raw_packetM6S20N53_8 : Packet := (plus (sqBlock 53 5 E6_6 (E6_5[6]?.getD []) wM6S20N53_6) (sqBlock 53 5 E6_6 (E6_5[7]?.getD []) wM6S20N53_7))

def packetM6S20N53_8 : Packet := fromPair (eval% toPair (raw_packetM6S20N53_8))

theorem negM6S20N53_8 {A : Mat 53} (h : Avoiding 5 19 A) :
    Nonpos (freq A 7 S6_7) packetM6S20N53_8 := by
  have eq : raw_packetM6S20N53_8 = packetM6S20N53_8 := by decide +kernel
  rw [←eq]
  exact (Nonpos.plus (squares_ok h V6_5 V6_6 (i:=6) (by decide) (by decide) wM6S20N53_6)
    (squares_ok h V6_5 V6_6 (i:=7) (by decide) (by decide) wM6S20N53_7))

end LeapsInBounds.Proofs.BookRamseyMore.Flags
