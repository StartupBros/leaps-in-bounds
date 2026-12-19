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

def wM6S19N51_0 : List (ℕ × ℕ) := [
    (16581, 0x80007a2a80e17963819e7a6083537c3682937ba6849a7d4c85967e2285be7ef880c5793e82327b40832f7c1783b37c8e84757d2c84c87dd6859f7ed387d08000),
    (5308, 0x8000800080007e26800083e179c57c1b800084a18509873c7a8a82d379d5800080007957830d7af287d084a9844a80007bcc7a3b839880007e49800080008000),
    (5221, 0x800081c37fc8826a7d467e7e7b657d4980bc83e780ce85387ce17f777aec7eb580748376805d84937c717ed27a477de781da86c2823787d07c7680a17af48000)]

def wM6S19N51_1 : List (ℕ × ℕ) := [
    (14618, 0x800080008000800087d08768876883927a8c7ad47ad47d828250812c812c7f487da47dc37dc37eec855982b782b77e5778577c1d7c1d82608000800080008000),
    (5426, 0x800087d0783080008000856c7a9480008000856c7a948000800083427cbe80008000856c7a948000800083427cbe8000800083427cbe8000800080a07f608000),
    (4594, 0x7d0283f683f6807b7bb18189818981967bb18189818981967a157f8f7f8f808c7bb18189818981967a157f8f7f8f808c7a157f8f7f8f808c78307edc7edc7f05),
    (23122, 0x80007e1c81e4800080007c0583fb800080007c0583fb800080007a2e85d2800080007c0583fb800080007a2e85d2800080007a2e85d280008000783087d08000),
    (65390, 0x8000800080008000783078867886784e832883058305831c7c9e7c9d7c9d7ccd84a88475847584967db57db47db47dd585ac85af85af855f8000800080008000),
    (34, 0x7df384a384a378308283801780177d248283801780177d247fa47d577d5781cf8283801780177d247fa47d577d5781cf7fa47d577d5781cf835f820382037f33),
    (43832, 0x7e707e6b7e6b7d238147800e800e7db28147800e800e7db283bb80e980e97ec08147800e800e7db283bb80e980e97ec083bb80e980e97ec087d0820482047e2e),
    (30937, 0x800080008000800081637f347f347d227e5780f480f483707eb57f0e7f0e7f9880467fd87fd87f6f87d085b885b88276797b7b3a7b3a7df28000800080008000)]

def raw_packetM6S19N51_5 : Packet := (plus (sqBlock 51 5 E6_6 (E6_5[0]?.getD []) wM6S19N51_0) (sqBlock 51 5 E6_6 (E6_5[1]?.getD []) wM6S19N51_1))

def packetM6S19N51_5 : Packet := fromPair (eval% toPair (raw_packetM6S19N51_5))

theorem negM6S19N51_5 {A : Mat 51} (h : Avoiding 5 18 A) :
    Nonpos (freq A 7 S6_7) packetM6S19N51_5 := by
  have eq : raw_packetM6S19N51_5 = packetM6S19N51_5 := by decide +kernel
  rw [←eq]
  exact (Nonpos.plus (squares_ok h V6_5 V6_6 (i:=0) (by decide) (by decide) wM6S19N51_0)
    (squares_ok h V6_5 V6_6 (i:=1) (by decide) (by decide) wM6S19N51_1))

end LeapsInBounds.Proofs.BookRamseyMore.Flags
