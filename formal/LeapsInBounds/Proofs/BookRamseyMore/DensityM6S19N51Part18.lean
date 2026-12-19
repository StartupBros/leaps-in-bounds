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

def wM6S19N51_24 : List (ℕ × ℕ) := [
    (12563, 0x800087d087d07a6d86f286238623798e80007b6a82d17f507a3c7fbf81ff861b800082d17b6a7f507a3c81ff7fbf861b8000793679367e0a85ea7fa47fa47abf),
    (219219, 0x8000817781777eee87d081cf81cf810880007b6881a880b57e837e817ee0811f800081a87b6880b57e837ee07e81811f80007f677f677cae84058145814580fc),
    (312646, 0x8000846d7b938000800085c87a38800080007d55815a7e2986a379bf80bb813a80007ea682ab81d7795d7f4586417ec68000783087d080008000819c7e648000),
    (487623, 0x8000793686ca80008000796c86948000800080e3811c7fb58115828a81157c5f80007ee47f1d804b7eeb7eeb7d7683a1800087d07830800080007ed081308000),
    (41963, 0x8000841d7be3800080007b5484ac800080007a5e79077958847c783087097f69800086f985a286a87b8478f787d0809780007f5680aa800080007bc084408000),
    (301287, 0x800087d078308000800081b87e488000800080417e7d815083e97a9b81a481fa800081837fbf7eb07c177e5c85657e0680007d71828f8000800082327dce8000),
    (160170, 0x8000823d823d7fb780167eac7eac7830800085d382cb8000802e81617af5795d800082cb85d38000802e7af58161795d8000865d865d8386848881ca81ca7bdd),
    (231941, 0x80008239823981cc87d083af83af815c800080e37f7280e47ff180d87f437f6380007f7280e380e47ff17f4380d87f6380007fbb7fbb82177a427ec87ec88034),
    (101829, 0x80007c3783c980008000783087d08000800081f67f37807481737d7c81ee7f06800080c97e0a7f8c7e8d7e12828480fa800085cd7a33800080007ea081608000)]

def raw_packetM6S19N51_18 : Packet := (sqBlock 51 5 E6_6 (E6_5[24]?.getD []) wM6S19N51_24)

def packetM6S19N51_18 : Packet := fromPair (eval% toPair (raw_packetM6S19N51_18))

theorem negM6S19N51_18 {A : Mat 51} (h : Avoiding 5 18 A) :
    Nonpos (freq A 7 S6_7) packetM6S19N51_18 := by
  have eq : raw_packetM6S19N51_18 = packetM6S19N51_18 := by decide +kernel
  rw [←eq]
  exact (squares_ok h V6_5 V6_6 (i:=24) (by decide) (by decide) wM6S19N51_24)

end LeapsInBounds.Proofs.BookRamseyMore.Flags
