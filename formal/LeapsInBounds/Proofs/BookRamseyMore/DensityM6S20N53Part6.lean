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

def wM6S20N53_2 : List (ℕ × ℕ) := [
    (170027, 0x8000800080008000800080008000800083ea87d085ec84da85ec84da82af83d27c1678307a147b267a147b267d517c2e80008000800080008000800080008000),
    (175927, 0x7e7c7e3780a67ef980a67ef981d081bc7e537e6980b17ea680b17ea6820f7f2d7e537e6980b17ea680b17ea6820f7f2d78307e9681cd7f7081cd7f708278808d)]

def wM6S20N53_3 : List (ℕ × ℕ) := [
    (105940, 0x8000800080238021783078b87d4c794987ad872782c086d67ff47fe180008000800080007fee8020841278da86ff7c247c01870578e183ee80207fee80008000),
    (418342, 0x8000800080798096824982d67f0180067d3d7c9380d47ffb802c7fff8000800080008000815780898679829581837ee778307ce17ebf80e97fbe803080008000),
    (401523, 0x7fcf80e37f1c7f197f1c7f197fa47fa47f1c7f197fa47fa47fa47fa482477fed7830818280548000805480007f527f37805480007f527f377f527f378109806e),
    (861463, 0x7cc880177f8e81567f8e8156817781ca7f8e8156817781ca817781ca817f82f078307e567b267e6a7b267e6a7f6f7f577b267e6a7f6f7f577f6f7f57805b7f40),
    (102848, 0x800080007e857f5685bc8290847b827d7bbf7e1979f57ca4819080de80008000800080007ebb7e1684eb876985c585cb7c5a7a82783878308203820580008000)]

def raw_packetM6S20N53_6 : Packet := (plus (sqBlock 53 5 E6_6 (E6_5[2]?.getD []) wM6S20N53_2) (sqBlock 53 5 E6_6 (E6_5[3]?.getD []) wM6S20N53_3))

def packetM6S20N53_6 : Packet := fromPair (eval% toPair (raw_packetM6S20N53_6))

theorem negM6S20N53_6 {A : Mat 53} (h : Avoiding 5 19 A) :
    Nonpos (freq A 7 S6_7) packetM6S20N53_6 := by
  have eq : raw_packetM6S20N53_6 = packetM6S20N53_6 := by decide +kernel
  rw [←eq]
  exact (Nonpos.plus (squares_ok h V6_5 V6_6 (i:=2) (by decide) (by decide) wM6S20N53_2)
    (squares_ok h V6_5 V6_6 (i:=3) (by decide) (by decide) wM6S20N53_3))

end LeapsInBounds.Proofs.BookRamseyMore.Flags
