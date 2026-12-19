module

public import LeapsInBounds.Proofs.BookRamseyMore.Blocks
public import LeapsInBounds.Proofs.BookRamseyMore.Atlas2L7
public import LeapsInBounds.Proofs.BookRamseyMore.Subtotals
import Mathlib.Tactic.Eval
meta import LeapsInBounds.Proofs.BookRamseyMore.Blocks
meta import LeapsInBounds.Proofs.BookRamseyMore.Atlas2L7
meta import LeapsInBounds.Proofs.BookRamseyMore.Subtotals

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

def w35_0 : List (ℕ × ℕ) := [
    (2, 0x80007c6e7ecd7e5283687ff180c78039826e7f99806f8062820e7fa17f3e7ff57f187e6c7f4280ed80e1802d7fca8018808980567ff280237f327ff17fd8802d7fd77eb07f8580ce8125800e7faa801080cd80367fd3801b7f137fe97fd080fe7fa080c2805f803f7f9e800d7ff47d577fc780187ffe7c467fcd815083e88000),
    (4, 0x80008071805c80488093805c80547fc68070804f80487fcc805b7fc37fc77fed81c180c680bf7f9580d27f8c7f907fde80c67f927f957fe07f8c7fde7fde83e87c6e7ee67edf80747ef2806b806e80177ee6807080748019806b801780187e157f5c8039803d800b8034800980097f85803a800a800b7f5f80097f9b7f858000),
    (4, 0x80007d8780547f3f810e7f80807d802d7c6e7ddf7edc80ef7f1d80d0805b8032837c805b81587fc881997faa7f347fe67ff8806b7ff680187fd780107ff27eb7812c7f8b8087802980c9800a7f957fff7f2880cc8056803180388029800b7c3081a47fa57f307fe57f117fdd7fbf83e87fd3800f7ff17ed87fe97fa482b58000),
    (7, 0x82a0820e820e822d820e822d822d7cd2820e822d822d7cd2822d7cd27cd27fac820e822d822d7cd2822d7cd27cd27fac822d7cd27cd27fac7cd27fac7fac811d820e822d822d7cd2822d7cd27cd27fac822d7cd27cd27fac7cd27fac7fac811d822d7cd27cd27fac7cd27fac7fac811d7cd27fac7fac811d7fac811d811d7c18),
    (640, 0x800083107cf3800183928256802f7f6a7d99803c7e14806480697f4f804f7ff37ef980b87e90802a80e57f1680157fe57ecb800f810f80257ffa7fde801f802b7fd981067edf800681347ef17ff17fdb7f1a7feb80ea801b7fd67fd4801681207f967fb180b1800d7f9c7fc6800782a18096800680477c18800083577ca58000)]

def raw_packet35_7 : Packet := (sqBlock 35 6 E2_7 (E2_6[0]?.getD []) w35_0)

def packet35_7 : Packet := fromPair (eval% toPair (raw_packet35_7))

theorem neg35_7 {A : Mat 35} (h : Avoiding 1 15 A) :
    Nonpos (freq A 8 S2_8) packet35_7 := by
  have eq : raw_packet35_7 = packet35_7 := by decide +kernel
  rw [←eq]
  exact (squares_ok h V2_6 V2_7 (i:=0) (by decide) (by decide) w35_0)

end LeapsInBounds.Proofs.BookRamseyMore.Flags
