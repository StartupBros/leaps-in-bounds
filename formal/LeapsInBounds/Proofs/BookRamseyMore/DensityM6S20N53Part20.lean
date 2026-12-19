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

def wM6S20N53_31 : List (ℕ × ℕ) := [
    (2032088, 0x800080008000800080008000800080598000800080007edc800080007e5c7bda800080008000800080008124831787d080007fa77ce9783081a4842680008000),
    (169695, 0x8000800080008000800080008000783080008000800087d080008000800080008000800080008000800087d08000800080007830800080008000800080008000),
    (6681860, 0x80008000800080008000800080008393800080008000783080008000804b803e8000800080008000800087d07f367f5a80007c6d80ca80a67fb57fc280008000),
    (1038773, 0x80008000800087d0800087d080007fab800087d080007fab800080b880427d0f800087d0800080b880007fab80427d0f80007fab80427d0f80427d0f7fae8000),
    (2563457, 0x800080008000783080007830800080168000783080008016800083da7cd680c980007830800083da800080167cd680c9800080167cd680c97cd680c97d3c8000),
    (393459, 0x8000800081da78307e2687d0800080007e2687d080008000801981037f6d7a5481da78307fe77efd80008000809385ac80008000809385ac7f6d7a5480008000)]

def raw_packetM6S20N53_20 : Packet := (sqBlock 53 5 E6_6 (E6_5[31]?.getD []) wM6S20N53_31)

def packetM6S20N53_20 : Packet := fromPair (eval% toPair (raw_packetM6S20N53_20))

theorem negM6S20N53_20 {A : Mat 53} (h : Avoiding 5 19 A) :
    Nonpos (freq A 7 S6_7) packetM6S20N53_20 := by
  have eq : raw_packetM6S20N53_20 = packetM6S20N53_20 := by decide +kernel
  rw [←eq]
  exact (squares_ok h V6_5 V6_6 (i:=31) (by decide) (by decide) wM6S20N53_31)

end LeapsInBounds.Proofs.BookRamseyMore.Flags
