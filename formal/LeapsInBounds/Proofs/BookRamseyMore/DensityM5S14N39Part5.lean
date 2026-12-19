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

def wM5S14N39_0 : List (ℕ × ℕ) := [
    (22365, 0x80007f937f977e4c7f5d7dd87ddf7b5781ea8307830e8369829982b382be81cd7f8f7e3d7e447bf57dcf7b3f7b4a783082ff8351835c829982a681ae81bc8000)]

def wM5S14N39_1 : List (ℕ × ℕ) := [
    (94180, 0x8000800080008000831e82b682b68525819e8168816882ab818f837d837d85717b447be37be378307f787ecf7ecf7e247ef97db47db47c6b8000800080008000),
    (70325, 0x8000800080008000873e87418741867f78347830783079017fbb7fb57fb57fd4808e808f808f808083c5841b841b826f7c807c307c307dbd8000800080008000),
    (13849, 0x8000867a798680008000871278ee80008000871278ee80008000875a78a680008000871278ee80008000875a78a680008000875a78a68000800087d078308000),
    (13557, 0x80008000800080007f65808480847f6e80b77f657f6580ab80fe81128112812b7fe5801780177fe6795c78d478d4783085a58619861986a58000800080008000)]

def raw_packetM5S14N39_5 : Packet := (plus (sqBlock 39 5 E5_6 (E5_5[0]?.getD []) wM5S14N39_0) (sqBlock 39 5 E5_6 (E5_5[1]?.getD []) wM5S14N39_1))

def packetM5S14N39_5 : Packet := fromPair (eval% toPair (raw_packetM5S14N39_5))

theorem negM5S14N39_5 {A : Mat 39} (h : Avoiding 4 13 A) :
    Nonpos (freq A 7 S5_7) packetM5S14N39_5 := by
  have eq : raw_packetM5S14N39_5 = packetM5S14N39_5 := by decide +kernel
  rw [←eq]
  exact (Nonpos.plus (squares_ok h V5_5 V5_6 (i:=0) (by decide) (by decide) wM5S14N39_0)
    (squares_ok h V5_5 V5_6 (i:=1) (by decide) (by decide) wM5S14N39_1))

end LeapsInBounds.Proofs.BookRamseyMore.Flags
