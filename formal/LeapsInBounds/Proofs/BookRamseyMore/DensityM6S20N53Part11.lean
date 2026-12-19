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

def wM6S20N53_12 : List (ℕ × ℕ) := [
    (205007, 0x78307aa57aa5822c82df830a830a828a7c2680007e667f957f6e80007fc0823a7c267e6680007f957f6e7fc08000823a834681c081c07bcc82107f647f647f87),
    (70832, 0x84f7795979597f2485f77e867e867f5b7bec80007f1481827830800082d386ec7bec7f1480008182783082d3800086ec80b0842c842c7cc67e72810b810b7d9d),
    (628077, 0x7cd4810881087f137f0d833d833d835b79b0800081c67fcc80cd80008285806c79b081c680007fcc80cd82858000806c78307b407b407ea57da47ed97ed97fcd),
    (1692415, 0x829282b082b0808a7e4b80df80df81e7825078307ffc7f00805181127fad801182507ffc78307f0080517fad811280117cee7d0a7d0a7fed7fad80db80db7fdc),
    (40636, 0x8000800d7ff3800080007f76808a800081477fc97f187c7d7e7d783081507da17eb980e88037838381837eb087d0825f800080c87f38800080007de082208000)]

def wM6S20N53_13 : List (ℕ × ℕ) := [
    (15616, 0x87d07f9a7f9a800a7f9a800a814880a87f9a8148800a80a8800a80a880a87c5a800085c285c2802185c280217cd1812a85c27cd18021812a8021812a812a7dc8),
    (271606, 0x8494804280427fca80427fca806b7f9d8042806b7fca7f9d7fca7f9d7f9d783081847f5e7f5e7fdd7f5e7fdd80ef7f947f5e80ef7fdd7f947fdd7f947f948033),
    (640845, 0x7830804780478059804780597f97802880477f978059802880598028802882927e967c787c7880a97c7880a980757f5d7c78807580a97f5d80a97f5d7f5d8121),
    (2974, 0x800081d37e2d80007e2d8000875979d781d378a7800086298000862979d780008000783087d0800087d0800080127e0178307fee800081ff800081ff7e018000)]

def raw_packetM6S20N53_11 : Packet := (plus (sqBlock 53 5 E6_6 (E6_5[12]?.getD []) wM6S20N53_12) (sqBlock 53 5 E6_6 (E6_5[13]?.getD []) wM6S20N53_13))

def packetM6S20N53_11 : Packet := fromPair (eval% toPair (raw_packetM6S20N53_11))

theorem negM6S20N53_11 {A : Mat 53} (h : Avoiding 5 19 A) :
    Nonpos (freq A 7 S6_7) packetM6S20N53_11 := by
  have eq : raw_packetM6S20N53_11 = packetM6S20N53_11 := by decide +kernel
  rw [←eq]
  exact (Nonpos.plus (squares_ok h V6_5 V6_6 (i:=12) (by decide) (by decide) wM6S20N53_12)
    (squares_ok h V6_5 V6_6 (i:=13) (by decide) (by decide) wM6S20N53_13))

end LeapsInBounds.Proofs.BookRamseyMore.Flags
