module

public import LeapsInBounds.Proofs.BookRamseyMore.Blocks
public import LeapsInBounds.Proofs.BookRamseyMore.Atlas2L7
public import LeapsInBounds.Proofs.BookRamseyMore.Subtotals
import Mathlib.Tactic.Eval
meta import LeapsInBounds.Proofs.BookRamseyMore.Blocks
meta import LeapsInBounds.Proofs.BookRamseyMore.Atlas2L7
meta import LeapsInBounds.Proofs.BookRamseyMore.Subtotals

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

def w35_68 : List (ℕ × ℕ) := [
    (87993, 0x8000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080007dfe80007fdb7fdb81bd800080008000800080008000800080008000800080007fdb80007dfe7fdb81bd8000800080007fdb80007fdb7dfe81bd80008000800081bd800081bd81bd83e8)]

def raw_packet35_37 : Packet := (sqBlock 35 6 E2_7 (E2_6[68]?.getD []) w35_68)

def packet35_37 : Packet := fromPair (eval% toPair (raw_packet35_37))

theorem neg35_37 {A : Mat 35} (h : Avoiding 1 15 A) :
    Nonpos (freq A 8 S2_8) packet35_37 := by
  have eq : raw_packet35_37 = packet35_37 := by decide +kernel
  rw [←eq]
  exact (squares_ok h V2_6 V2_7 (i:=68) (by decide) (by decide) w35_68)

end LeapsInBounds.Proofs.BookRamseyMore.Flags
