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

def w35_5 : List (ℕ × ℕ) := [
    (59, 0x80007ff180007e9b80007e9b80007d8080007e9b80007d8080007d808000807880007e9b80007d8080007d808000807880007d8080008078800080787f9a83c680007e9b80007d8080007d808000807880007d8080008078800080787f9a83c680007d8080008078800080787f9a83c6800080787f9a83c67f9a83c6819c7c18),
    (3185, 0x8000821f800080018000800180007f5a8000800180007f5a80007f5a800081038000800180007f5a80007f5a8000810380007f5a80008103800081037e8a81bb8000800180007f5a80007f5a8000810380007f5a80008103800081037e8a81bb80007f5a80008103800081037e8a81bb800081037e8a81bb7e8a81bb7faa7c18)]

def raw_packet35_11 : Packet := (sqBlock 35 6 E2_7 (E2_6[5]?.getD []) w35_5)

def packet35_11 : Packet := fromPair (eval% toPair (raw_packet35_11))

theorem neg35_11 {A : Mat 35} (h : Avoiding 1 15 A) :
    Nonpos (freq A 8 S2_8) packet35_11 := by
  have eq : raw_packet35_11 = packet35_11 := by decide +kernel
  rw [←eq]
  exact (squares_ok h V2_6 V2_7 (i:=5) (by decide) (by decide) w35_5)

end LeapsInBounds.Proofs.BookRamseyMore.Flags
