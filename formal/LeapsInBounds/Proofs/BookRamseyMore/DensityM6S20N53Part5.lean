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

def wM6S20N53_0 : List (ℕ × ℕ) := [
    (22123, 0x80007e57842883917cfa7950819d7f4d7f367c8184cf82447a8e78be80747e3f81517f8387d0850f7d907b88833f810d80c17e80863684087cb07a7682368000)]

def wM6S20N53_1 : List (ℕ × ℕ) := [
    (125743, 0x80008000800080007830798979897da9878e8640864082437fc07fdd7fdd8000804280378037801478ae7c067c067fff8792841d841d80018000800080008000),
    (29189, 0x8141815e815e7f297f757faa7faa807d7f757faa7faa807d7ede7efa7efa80777f757faa7faa807d7ede7efa7efa80777ede7efa7efa807778307fbb7fbb8201),
    (1547, 0x84f082b282b287d07c0d80d880d880c07c0d80d880d880c07dd97f637f637ca37c0d80d880d880c07dd97f637f637ca37dd97f637f637ca37b8d7cfc7cfc8521),
    (19623, 0x800087d0783080008000875278ae80008000875278ae8000800085287ad880008000875278ae8000800085287ad88000800085287ad880008000844b7bb58000),
    (41299, 0x800080008000800084c98630863086267bed7abc7abc7ac4812980cb80cb812a7f4a7f147f147f1686a5848c848c86a678327aa97aa978308000800080008000)]

def raw_packetM6S20N53_5 : Packet := (plus (sqBlock 53 5 E6_6 (E6_5[0]?.getD []) wM6S20N53_0) (sqBlock 53 5 E6_6 (E6_5[1]?.getD []) wM6S20N53_1))

def packetM6S20N53_5 : Packet := fromPair (eval% toPair (raw_packetM6S20N53_5))

theorem negM6S20N53_5 {A : Mat 53} (h : Avoiding 5 19 A) :
    Nonpos (freq A 7 S6_7) packetM6S20N53_5 := by
  have eq : raw_packetM6S20N53_5 = packetM6S20N53_5 := by decide +kernel
  rw [←eq]
  exact (Nonpos.plus (squares_ok h V6_5 V6_6 (i:=0) (by decide) (by decide) wM6S20N53_0)
    (squares_ok h V6_5 V6_6 (i:=1) (by decide) (by decide) wM6S20N53_1))

end LeapsInBounds.Proofs.BookRamseyMore.Flags
