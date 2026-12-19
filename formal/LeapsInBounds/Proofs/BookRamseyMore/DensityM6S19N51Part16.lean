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

def wM6S19N51_21 : List (ℕ × ℕ) := [
    (260737, 0x80008000852d87d07ad378308000800080008000800d80c07ff37f40800080008000800084d785a47b297a5c80008000800080007cfb7ffc8305800480008000),
    (120043, 0x80007f6e7bda85dc7bda85dc83a085a7800081d082677ecb82677ecb802e83bf80007d537830804578308045857779f380007d557d337f2f7d337f2f7e6c826d),
    (267995, 0x80007f967fcd816d7fcd816d7a197830800080ef80027fb880027fb87fb1849880007f7a7f1e800b7f1e800b804d801a80007fe47ff1801a7ff1801a80367fcb),
    (688264, 0x80007fe87fb7808e7fb7808e87d085cb8000801780078001800780017feb83188000803d807c7ff9807c7ff97ffa7f658000797e7f1480057f1480057ffd801b),
    (3353933, 0x80007fce80a17fbf80a17fbf78307ca0800080a47fce80717fce8071802c824b800080bf7f6a7fc07f6a7fc080767eb1800084417f84805d7f84805d7f8f7fc4),
    (7509106, 0x8000801e80097fc680097fc678307d3180007fa47fed80147fed80147fd17fb08000800c7ff67fff7ff67fff7ff3805a800081c281c87ffa81c87ffa801e7ff2),
    (787084, 0x80007ff97ffa800c7ffa800c7c9e874880007fdc8011801b8011801b7fe280c98000808e7fd27fed7fd27fed800a80308000783080217ff780217ff77fe48043),
    (297644, 0x800080007e37815c81c97ea480008000800080007fc2808f803e7f7180008000800080007bd57dc2842b823e800080008000800078307ee487d0811c80008000)]

def raw_packetM6S19N51_16 : Packet := (sqBlock 51 5 E6_6 (E6_5[21]?.getD []) wM6S19N51_21)

def packetM6S19N51_16 : Packet := fromPair (eval% toPair (raw_packetM6S19N51_16))

theorem negM6S19N51_16 {A : Mat 51} (h : Avoiding 5 18 A) :
    Nonpos (freq A 7 S6_7) packetM6S19N51_16 := by
  have eq : raw_packetM6S19N51_16 = packetM6S19N51_16 := by decide +kernel
  rw [←eq]
  exact (squares_ok h V6_5 V6_6 (i:=21) (by decide) (by decide) wM6S19N51_21)

end LeapsInBounds.Proofs.BookRamseyMore.Flags
