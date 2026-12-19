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

def wM6S19N51_6 : List (ℕ × ℕ) := [
    (132461, 0x8000800080008000800080008000800083ac87d081af82d881af82d87dff80d77c5478307e517d287e517d2882017f2980008000800080008000800080008000),
    (13817, 0x80008000800080008000800080008000800080007f3a783080c687d0800080008000800080c687d07f3a78308000800080008000800080008000800080008000),
    (236064, 0x803280217a4880267a48802680e37e537f9e87d080517faa80517faa7c2c80637f9e87d080517faa80517faa7c2c8063815a7fec7fd681917fd681917fdc7fe4),
    (9222, 0x8092808a856b7f5e856b7f5e87d082cf803a7e917f6280847f628084846a7fca803a7e917f6280847f628084846a7fca7cb8795c800280ac800280ac7ffd7ffd),
    (114566, 0x800080008000800080008000800080008000783080067ffd80067ffd797d8000800087d07ffa80037ffa80038683800080008000800080008000800080008000),
    (275088, 0x7f857fa37e797f137e797f137a4581cb800a87d0807380af807380af79407f8c800a87d0807380af807380af79407f8c825e81f6801e8129801e81297eaa8006),
    (31651, 0x800080007a4287d085be783080008000800080007f4486d380bc792d80008000800080007f4486d380bc792d80008000800080007ead861d815379e380008000),
    (98251, 0x7e89814f81677f7d81677f7d84b57cf5805f81b78139801e8139801e7fce7f55805f81b78139801e8139801e7fce7f557da287d0806f7f08806f7f08816a7f06),
    (12258, 0x8000800080008000800080008000800080387d467fbf80377fbf80377830801c7fc882ba80417fc980417fc987d07fe480008000800080008000800080008000)]

def wM6S19N51_7 : List (ℕ × ℕ) := [
    (325015, 0x8000800e7ff280007be77d077ff47d078419800c82f982f980007e4581bb800080007d9782698000783078397f1e7bcb87d080e287c7843580007cc1833f8000)]

def raw_packetM6S19N51_8 : Packet := (plus (sqBlock 51 5 E6_6 (E6_5[6]?.getD []) wM6S19N51_6) (sqBlock 51 5 E6_6 (E6_5[7]?.getD []) wM6S19N51_7))

def packetM6S19N51_8 : Packet := fromPair (eval% toPair (raw_packetM6S19N51_8))

theorem negM6S19N51_8 {A : Mat 51} (h : Avoiding 5 18 A) :
    Nonpos (freq A 7 S6_7) packetM6S19N51_8 := by
  have eq : raw_packetM6S19N51_8 = packetM6S19N51_8 := by decide +kernel
  rw [←eq]
  exact (Nonpos.plus (squares_ok h V6_5 V6_6 (i:=6) (by decide) (by decide) wM6S19N51_6)
    (squares_ok h V6_5 V6_6 (i:=7) (by decide) (by decide) wM6S19N51_7))

end LeapsInBounds.Proofs.BookRamseyMore.Flags
