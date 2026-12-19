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

def wM5S14N39_30 : List (ℕ × ℕ) := [
    (2008784, 0x80008000800080008000800080008000800080008000800080007def82118000800080008000800080007aed8513800080007aed851380008000783087d08000),
    (6194039, 0x80008000800080008000800080007aea80008000800085168000800080008000800080008000800080007f8c7f8c783080008074807487d08000800080008000),
    (3066633, 0x80008000800080008000800080007f9c8000800080007f9c87d0803b803b8000800080008000817e800080f180f17d97800080f180f17d97809e802780278000),
    (911116, 0x8000800080008000800087d087d07bf080007830783084108000800080008000800080008000800080007f607f6080e5800080a080a07f1b8000800080008000),
    (5484432, 0x800080008000800080007c1383ed800080007c1383ed80008000783087d0800080008000800080008000804a7fb680008000804a7fb6800080007fe080208000)]

def raw_packetM5S14N39_20 : Packet := (sqBlock 39 5 E5_6 (E5_5[30]?.getD []) wM5S14N39_30)

def packetM5S14N39_20 : Packet := fromPair (eval% toPair (raw_packetM5S14N39_20))

theorem negM5S14N39_20 {A : Mat 39} (h : Avoiding 4 13 A) :
    Nonpos (freq A 7 S5_7) packetM5S14N39_20 := by
  have eq : raw_packetM5S14N39_20 = packetM5S14N39_20 := by decide +kernel
  rw [←eq]
  exact (squares_ok h V5_5 V5_6 (i:=30) (by decide) (by decide) wM5S14N39_30)

end LeapsInBounds.Proofs.BookRamseyMore.Flags
