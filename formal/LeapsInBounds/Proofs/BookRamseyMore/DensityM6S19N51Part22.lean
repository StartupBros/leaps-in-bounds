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

def wM6S19N51_32 : List (ℕ × ℕ) := [
    (23, 0x8000800080008000800080008000800087d07ffa7ffa80017ffa800180017ff47830800680067fff80067fff7fff800c80008000800080008000800080008000)]

def raw_packetM6S19N51_22 : Packet := (sqBlock 51 5 E6_6 (E6_5[32]?.getD []) wM6S19N51_32)

def packetM6S19N51_22 : Packet := fromPair (eval% toPair (raw_packetM6S19N51_22))

theorem negM6S19N51_22 {A : Mat 51} (h : Avoiding 5 18 A) :
    Nonpos (freq A 7 S6_7) packetM6S19N51_22 := by
  have eq : raw_packetM6S19N51_22 = packetM6S19N51_22 := by decide +kernel
  rw [←eq]
  exact (squares_ok h V6_5 V6_6 (i:=32) (by decide) (by decide) wM6S19N51_32)

end LeapsInBounds.Proofs.BookRamseyMore.Flags
