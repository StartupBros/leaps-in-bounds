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

def wM6S20N53_16 : List (ℕ × ℕ) := [
    (482409, 0x800080d880d8821b8000801a801a80008000801a801a800079707fdd7fdd800080008000800081a480007fdd7fdd812680007fdd7fdd812678307fb97fb98000),
    (545343, 0x870880a980a97fdf7ec17ff37ff3833c7ec17ff37ff3833c804a7f437f43820a7830803080307fe5801480458045800880148045804580087ecb801980197bd9),
    (3442879, 0x80007fd780298000800080137fed8000800080137fed8000800080507fb080008000783087d0800080007fd88028800080007fd880288000800080127fee8000)]

def wM6S20N53_17 : List (ℕ × ℕ) := [
    (751885, 0x80008000800080007c777c877fa27c6b83898379805e83958000800080008000800080008000800087d07d6282237d967830829e7ddd826a8000800080008000),
    (4840166, 0x800080cd783080368000806f80037da98000806f80037da97dd27fb483027dc180008398852d803480007e6e800a80fc80007e6e800a80fc81db807c7f0b816a),
    (1018610, 0x8000798178307ff0800080fc81128199800080fc811281997e94807080dc8211800081e87aab7df380007eac801580cf80007eac801580cf807f7f2080b17bce),
    (2184428, 0x800081db7f8d80b9800080057f8b8033800080057f8b80337fcd812683ad7ea6800078307e3481ab80007ef07f637f2980007ef07f637f297e297e4b809b7fad),
    (2276402, 0x80007ee97f29807d80007fcf80957fb580007fcf80957fb583077e48811887d080008122820c7f7a80007f4e7f6c811a80007f4e7f6c811a7db78026806881ae),
    (10344409, 0x79b280207f3f800a87d0803380207fde87d0803380207fde7fe57ffc8005819280667d9780ba7fe27fa77f887fef80257fa77f887fef80257ff4800380087fec)]

def raw_packetM6S20N53_13 : Packet := (plus (sqBlock 53 5 E6_6 (E6_5[16]?.getD []) wM6S20N53_16) (sqBlock 53 5 E6_6 (E6_5[17]?.getD []) wM6S20N53_17))

def packetM6S20N53_13 : Packet := fromPair (eval% toPair (raw_packetM6S20N53_13))

theorem negM6S20N53_13 {A : Mat 53} (h : Avoiding 5 19 A) :
    Nonpos (freq A 7 S6_7) packetM6S20N53_13 := by
  have eq : raw_packetM6S20N53_13 = packetM6S20N53_13 := by decide +kernel
  rw [←eq]
  exact (Nonpos.plus (squares_ok h V6_5 V6_6 (i:=16) (by decide) (by decide) wM6S20N53_16)
    (squares_ok h V6_5 V6_6 (i:=17) (by decide) (by decide) wM6S20N53_17))

end LeapsInBounds.Proofs.BookRamseyMore.Flags
