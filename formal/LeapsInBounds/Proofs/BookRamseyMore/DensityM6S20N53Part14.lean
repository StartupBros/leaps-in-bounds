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

def wM6S20N53_18 : List (ℕ × ℕ) := [
    (24503, 0x80007ed67ed67b9b7e187fa87fa87ee67e187fa87fa87ee681517f627f6282ea7e187fa87fa87ee681517f627f6282ea81517f627f6282ea7e8880d080d087d0),
    (4762, 0x784180e780e7818687d07f257f257fb487d07f257f257fb480e77e557e5580d587d07f257f257fb480e77e557e5580d580e77e557e5580d5807780ca80ca807d),
    (915657, 0x87d07f717f717f5e810e7fae7fae806d810e7fae7fae806d80477fe97fe98050810e7fae7fae806d80477fe97fe9805080477fe97fe9805080a87fcf7fcf7ea4),
    (130819, 0x8000800080008000791d84f884f882f587d07a5d7a5d7ca580937fa17fa180337f1380ab80ab80667b25832283227e4e84477d3d7d3d817e8000800080008000),
    (55626, 0x800082cf7d318000800085c07a408000800085c07a408000800087ac78548000800085c07a408000800087ac78548000800087ac78548000800087d078308000)]

def wM6S20N53_19 : List (ℕ × ℕ) := [
    (9845, 0x80008000800082448000783078308322800078307830832280007d457d4583a8800078307830832280007d457d4583a880007d457d4583a882f7816e816e7ebb),
    (19719, 0x800087d087d080aa80007e5a7e5a7fc380007e5a7e5a7fc38000803080307ead80007e5a7e5a7fc38000803080307ead8000803080307ead7b198108810880bc),
    (4052551, 0x80008000800080008000783078307ec2800083228322807f8000802d802d846f800084ae84ae80be8000801e801e82f880007fb57fb5789a8000800080008000),
    (2655458, 0x8000783087d0800080007c888378800080007c888378800080007e2581db800080007c888378800080007e2581db800080007e2581db800080007f4d80b38000),
    (19418563, 0x80008000800080007e017f667f667fdd7a2f7e3f7e3f7f9a86dc7fa07fa0801f87d0825b825b80897ae5804780477fe97e40801880187ff88000800080008000)]

def raw_packetM6S20N53_14 : Packet := (plus (sqBlock 53 5 E6_6 (E6_5[18]?.getD []) wM6S20N53_18) (sqBlock 53 5 E6_6 (E6_5[19]?.getD []) wM6S20N53_19))

def packetM6S20N53_14 : Packet := fromPair (eval% toPair (raw_packetM6S20N53_14))

theorem negM6S20N53_14 {A : Mat 53} (h : Avoiding 5 19 A) :
    Nonpos (freq A 7 S6_7) packetM6S20N53_14 := by
  have eq : raw_packetM6S20N53_14 = packetM6S20N53_14 := by decide +kernel
  rw [←eq]
  exact (Nonpos.plus (squares_ok h V6_5 V6_6 (i:=18) (by decide) (by decide) wM6S20N53_18)
    (squares_ok h V6_5 V6_6 (i:=19) (by decide) (by decide) wM6S20N53_19))

end LeapsInBounds.Proofs.BookRamseyMore.Flags
