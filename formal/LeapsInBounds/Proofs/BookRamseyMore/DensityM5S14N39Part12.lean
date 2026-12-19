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

def wM5S14N39_14 : List (ℕ × ℕ) := [
    (154328, 0x80008000800080007d1380d478307b3582ed7f2c87d084cb80008000800080008000800080008000810685c27dbc7e367efa7a3e824481ca8000800080008000),
    (18243, 0x78307e4780dc826c814a81237e437db5814a81237e437db57fbf807180b581147f858134812a7f377ff57eb6800380547ff57eb68003805480f57e6c7ef080d5),
    (262061, 0x83ff87757cc67fb07fa07f19809d7c4e7fa07f19809d7c4e80127d2381e47d5f87d08758809382a87ee682367f8481207ee682367f8481207edc7f0e814082f5),
    (11577, 0x7c5a7c3078307e897dbd7eea78a47e127dbd7eea78a47e127fce803b78cf7d378715810e7a05805b834e846a7c8b81cb834e846a7c8b81cb86f8872e7ec9823c)]

def wM5S14N39_15 : List (ℕ × ℕ) := [
    (1619848, 0x800081717e8f8000800080447fbc800087d081207f9a812f7fcd806a7fe4815e783080667ee07ed18033801c7f967ea2800080067ffa800080007f9f80618000),
    (20818, 0x78307d887d887ee17a2e81ec81ec792882be83f782e67dd48103859880727f5882be82e683f77dd48103807285987f587e527f6f7f6f824b81de7ea17ea18159),
    (1049108, 0x800081397ec7800080007e7a8186800087d0812a80ac7f98829881577f9c80e378307f547ed680687d6880647ea97f1d80007f778089800080007fcd80338000),
    (4069828, 0x78847ff37ff37ff97e5c80b880b880b378307f34804e80377e2e80b4812080f67830804e7f3480377e2e812080b480f67b557eef7eef7f307d0c7ff67ff67fed),
    (308644, 0x78307c1b7c1b82187f7c8448844882e878657cd17b8e7eb080e281f480887ed378657b8e7cd17eb080e2808881f47ed37dd37ed17ed17e8a831d818481847ab4),
    (193641, 0x80007a9b856580008000840a7bf680007e137b0d85b77ed48395843c7f1a7fde81ed7a4984f3812c7c6b80e67bc480228000783087d080008000814b7eb58000),
    (262373, 0x80ff7ef27ef281297830811081107a7f816e812881ad7ec17e05860081c57d85816e81ad81287ec17e0581c586007d85793b7d227d227faa83017ec27ec28133),
    (151755, 0x830f8359835979b8859885ef85ef7e9b79c384267d547a9b820387d0819f812e79c37d5484267a9b8203819f87d0812e7de77dbf7dbf787b7b72845a845a7f19)]

def raw_packetM5S14N39_12 : Packet := (plus (sqBlock 39 5 E5_6 (E5_5[14]?.getD []) wM5S14N39_14) (sqBlock 39 5 E5_6 (E5_5[15]?.getD []) wM5S14N39_15))

def packetM5S14N39_12 : Packet := fromPair (eval% toPair (raw_packetM5S14N39_12))

theorem negM5S14N39_12 {A : Mat 39} (h : Avoiding 4 13 A) :
    Nonpos (freq A 7 S5_7) packetM5S14N39_12 := by
  have eq : raw_packetM5S14N39_12 = packetM5S14N39_12 := by decide +kernel
  rw [←eq]
  exact (Nonpos.plus (squares_ok h V5_5 V5_6 (i:=14) (by decide) (by decide) wM5S14N39_14)
    (squares_ok h V5_5 V5_6 (i:=15) (by decide) (by decide) wM5S14N39_15))

end LeapsInBounds.Proofs.BookRamseyMore.Flags
