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

def wM5S14N39_10 : List (ℕ × ℕ) := [
    (1034681, 0x853b800a801a81c9801a81c97f3e7f4286587d428035818080358180820e783080007909814c80f8814c80f88040820c800079767c567d367c567d36812f7fee),
    (445915, 0x87d07fbb801d7f63801d7f638006861481de80ef7fd680d27fd680d2803f785a80007e978015801a8015801a8010802b8000825c80017fea80017fea80177f6e),
    (1913150, 0x800080007f237f9d80dd8063800080008000800080c280ed7f3e7f13800080008000800087d07f2c783080d480008000800080007f8f812780717ed980008000)]

def wM5S14N39_11 : List (ℕ × ℕ) := [
    (81002, 0x854a7f7e7ef27fb57ef27fb580ad7ff387d0803d7fe2800a7fe2800a811f7f2887d0803d7fe2800a7fe2800a811f7f28863480e77ffb7fb47ffb7fb481157e77),
    (20295, 0x8000800087d0877778307889800080008000800082a2824c7d5e7db4800080008000800082a2824c7d5e7db480008000800080007cd27d81832e827f80008000),
    (3163212, 0x7830802281d9806381d9806380e47fd980977fd77fe97f9e7fe97f9e7fee7fea80977fd77fe97f9e7fe97f9e7fee7fea80bd7f9b7eec80977eec80977fdf80c5),
    (362, 0x7b7f7fa47eb47fe57eb47fe5805580537b537f187eb180567eb18056815e81207b537f187eb180567eb18056815e812078307d9f7e1e7f537e1e7f5381d68176),
    (231755, 0x80008000800080008000800080008000805682058374845a8374845a830687d07faa7dfb7c8c7ba67c8c7ba67cfa783080008000800080008000800080008000),
    (39077, 0x800080007e50783081b087d080008000800080007f7b786f8085879180008000800080007f7b786f808587918000800080008000809e78a87f62875880008000)]

def raw_packetM5S14N39_10 : Packet := (plus (sqBlock 39 5 E5_6 (E5_5[10]?.getD []) wM5S14N39_10) (sqBlock 39 5 E5_6 (E5_5[11]?.getD []) wM5S14N39_11))

def packetM5S14N39_10 : Packet := fromPair (eval% toPair (raw_packetM5S14N39_10))

theorem negM5S14N39_10 {A : Mat 39} (h : Avoiding 4 13 A) :
    Nonpos (freq A 7 S5_7) packetM5S14N39_10 := by
  have eq : raw_packetM5S14N39_10 = packetM5S14N39_10 := by decide +kernel
  rw [←eq]
  exact (Nonpos.plus (squares_ok h V5_5 V5_6 (i:=10) (by decide) (by decide) wM5S14N39_10)
    (squares_ok h V5_5 V5_6 (i:=11) (by decide) (by decide) wM5S14N39_11))

end LeapsInBounds.Proofs.BookRamseyMore.Flags
