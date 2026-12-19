module

public import LeapsInBounds.Proofs.BookRamseyMore.Blocks
public import LeapsInBounds.Proofs.BookRamseyMore.Atlas5L6
public import LeapsInBounds.Proofs.BookRamseyMore.Subtotals
import Mathlib.Tactic.Eval
meta import LeapsInBounds.Proofs.BookRamseyMore.Blocks
meta import LeapsInBounds.Proofs.BookRamseyMore.Atlas5L6
meta import LeapsInBounds.Proofs.BookRamseyMore.Subtotals

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

def wM5S14N39_4 : List (ℕ × ℕ) := [
    (38898, 0x8000800080008003801180ca7e9c7c777ff17f4f812c82fc7fd47f907f757ee57ffe7fe3802c80707ed47d047ca6792b8164838983d587d08010802180008000),
    (13502, 0x800080007f207fc17b387ea77c5080a37dd87f647e0680577b7a80c87e0d840a87d0823484867f3881fa7fa9808a7ee383b07f5d81327d8780387f8c80008000),
    (15760, 0x78307db27d037fef7d037fef8007803c7d037fef8007803c8007803c829f7ebd7d037fef8007803c8007803c829f7ebd8007803c829f7ebd829f7ebd841b7b5b),
    (41453, 0x7830813e7a9180f17a9180f17c6180c17a9180f17c6180c17c6180c17f0680f67a9180f17c6180c17c6180c17f0680f67c6180c17f0680f67f0680f6823e8102)]

def wM5S14N39_5 : List (ℕ × ℕ) := [
    (36368, 0x80007c1383ed8000797d78307e107b3b868381f087d084c580007d2082e0800080007cad835380007a7c7b437ed37ff08584812d84bd801080007ff6800a8000),
    (204786, 0x813280098009831480098049804981698009804980498169831481698169832e7eea7dc47dc478307dc47e6b7e6b80057dc47e6b7e6b800578308005800581a1),
    (10135, 0x8000831a7ce680007cba7fca78307a83834687d08036857d800085337acd8000800080787f8880007f817feb7ce07d4f807f8320801582b18000828d7d738000),
    (7726, 0x8000800080008000800087d0783080008000783087d0800080008000800080008000800080008000800087aa785680008000785687aa80008000800080008000)]

def raw_packetM5S14N39_7 : Packet := (plus (sqBlock 39 5 E5_6 (E5_5[4]?.getD []) wM5S14N39_4) (sqBlock 39 5 E5_6 (E5_5[5]?.getD []) wM5S14N39_5))

def packetM5S14N39_7 : Packet := fromPair (eval% toPair (raw_packetM5S14N39_7))

theorem negM5S14N39_7 {A : Mat 39} (h : Avoiding 4 13 A) :
    Nonpos (freq A 7 S5_7) packetM5S14N39_7 := by
  have eq : raw_packetM5S14N39_7 = packetM5S14N39_7 := by decide +kernel
  rw [←eq]
  exact (Nonpos.plus (squares_ok h V5_5 V5_6 (i:=4) (by decide) (by decide) wM5S14N39_4)
    (squares_ok h V5_5 V5_6 (i:=5) (by decide) (by decide) wM5S14N39_5))

end LeapsInBounds.Proofs.BookRamseyMore.Flags
