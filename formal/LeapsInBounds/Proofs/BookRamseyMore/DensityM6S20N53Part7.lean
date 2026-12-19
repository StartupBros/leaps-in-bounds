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

def wM6S20N53_4 : List (ℕ × ℕ) := [
    (353, 0x78ef78307ea97ccd7ea97ccd80647f187ea97ccd80647f1880647f18838d80a17ea97ccd80647f1880647f18838d80a180647f18838d80a1838d80a185468133),
    (367442, 0x80008000824181c9783079d37c4c7c5084278349844584417d907d927fab7f358167811c8270826e7bbb7bbf7f047da983b483b081d984687f777eba80008000)]

def wM6S20N53_5 : List (ℕ × ℕ) := [
    (17945, 0x80007f047f047e8280fc800080007d9780fc800080007d97817e82698269800080008375837578307c8b800080007a0f7c8b800080007a0f87d085f185f18000),
    (9643, 0x7ce982778277800082777f167f167cbf82777f167f167cbf80007cbf7cbf87d082b882e782e7800082e77e8a7e8a7f5082e77e8a7e8a7f5080007f507f5085c8),
    (86669, 0x8000783087d080007a407abf80cd801a85c07f3385417fe6800080247fdc80008000785687aa80007a5c80c67fe281aa85a4801e7f3a7e56800082437dbd8000),
    (79168, 0x8277822f822f8000822f816481648311822f81648164831180008311831180e678307ada7ada80007ada7d2a7d2a7fd77ada7d2a7d2a7fd780007fd77fd781be),
    (87734, 0x80007b1a84e680007d647b4681717eec829c7e8f84ba811480007dfa82068000800078ad875380007c19783082627db683e77d9e87d0824a80007bb4844c8000),
    (294688, 0x80008000800087d08000800080007fe68000800080007fe67830801a801a800080007ff47ff47ee4800c800080007ffd800c800080007ffd811c800380038000)]

def raw_packetM6S20N53_7 : Packet := (plus (sqBlock 53 5 E6_6 (E6_5[4]?.getD []) wM6S20N53_4) (sqBlock 53 5 E6_6 (E6_5[5]?.getD []) wM6S20N53_5))

def packetM6S20N53_7 : Packet := fromPair (eval% toPair (raw_packetM6S20N53_7))

theorem negM6S20N53_7 {A : Mat 53} (h : Avoiding 5 19 A) :
    Nonpos (freq A 7 S6_7) packetM6S20N53_7 := by
  have eq : raw_packetM6S20N53_7 = packetM6S20N53_7 := by decide +kernel
  rw [←eq]
  exact (Nonpos.plus (squares_ok h V6_5 V6_6 (i:=4) (by decide) (by decide) wM6S20N53_4)
    (squares_ok h V6_5 V6_6 (i:=5) (by decide) (by decide) wM6S20N53_5))

end LeapsInBounds.Proofs.BookRamseyMore.Flags
