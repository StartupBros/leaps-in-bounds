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

def wM6S20N53_20 : List (ℕ × ℕ) := [
    (364366, 0x80007c267c0a7f8b87d0803c803a800080007f357f2f7e06819c810080f9800080007f357f2f7e06819c810080f980008000830e83247d8779cd814181388000)]

def wM6S20N53_21 : List (ℕ × ℕ) := [
    (19459, 0x80008000844d81237bb37edd80008000800080007d27807882d97f88800080008000800087d07ee7783081198000800080008000798382a4867d7d5c80008000),
    (117502, 0x80007d2181a6868781a68687800080008000860c7f557ec57f557ec57e1a8000800082aa8428801f8428801f7aaa865880008000783080bd783080bd841f7b6c),
    (1212075, 0x800080007ee47dfd811c8203800080008000800080227fc07fde804080008000800080007f47802b80b97fd5800080008000800087d07fda7830802680008000)]

def raw_packetM6S20N53_15 : Packet := (plus (sqBlock 53 5 E6_6 (E6_5[20]?.getD []) wM6S20N53_20) (sqBlock 53 5 E6_6 (E6_5[21]?.getD []) wM6S20N53_21))

def packetM6S20N53_15 : Packet := fromPair (eval% toPair (raw_packetM6S20N53_15))

theorem negM6S20N53_15 {A : Mat 53} (h : Avoiding 5 19 A) :
    Nonpos (freq A 7 S6_7) packetM6S20N53_15 := by
  have eq : raw_packetM6S20N53_15 = packetM6S20N53_15 := by decide +kernel
  rw [←eq]
  exact (Nonpos.plus (squares_ok h V6_5 V6_6 (i:=20) (by decide) (by decide) wM6S20N53_20)
    (squares_ok h V6_5 V6_6 (i:=21) (by decide) (by decide) wM6S20N53_21))

end LeapsInBounds.Proofs.BookRamseyMore.Flags
