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

def wM6S19N51_10 : List (ℕ × ℕ) := [
    (149932, 0x80007fe180be808780be8087802b793580007c6b7c417cd77c417cd7833c83fe800087d07a3c7ff37a3c7ff37e077fed800085177d6381ea7d6381ea801b8236),
    (231221, 0x80007fed7fd780de7fd780de804283cd80007e7c7ecb7fc37ecb7fc380bc783080007f0e7f3480847f348084803e805480007efd7e5d7fc87e5d7fc8802f80cf),
    (109425, 0x8000809d810b813c810b813c823d85ec80007fd5805481d3805481d3836d7830800080327e1d7e907e1d7e907ba47c408000816e7e0680797e0680797e9e7f16)]

def wM6S19N51_11 : List (ℕ × ℕ) := [
    (8001, 0x800081ad7c6d7dc47c6d7dc479fa7a188000808a7c8d7e557c8d7e558310832b8000808a7c8d7e557c8d7e558310832b80007bb679f0810b79f0810b87d08700),
    (125217, 0x8000825e79c683f179c683f1868686cc80007eb3783081a0783081a07f577f7580007eb3783081a0783081a07f577f758000811a7e507fa97e507fa97f967edc),
    (22, 0x80007f807e487d2a7e487d2a85d07ea980007fcd808281a5808281a5802579fd80007fcd808281a5808281a5802579fd800087d08297811a8297811a7e8c7d36),
    (11876, 0x800080ee81a37faa81a37faa78307e38800081a181997ff181997ff17bb88130800081a181997ff181997ff17bb8813080007fac82e6808282e680827e6f8213)]

def raw_packetM6S19N51_10 : Packet := (plus (sqBlock 51 5 E6_6 (E6_5[10]?.getD []) wM6S19N51_10) (sqBlock 51 5 E6_6 (E6_5[11]?.getD []) wM6S19N51_11))

def packetM6S19N51_10 : Packet := fromPair (eval% toPair (raw_packetM6S19N51_10))

theorem negM6S19N51_10 {A : Mat 51} (h : Avoiding 5 18 A) :
    Nonpos (freq A 7 S6_7) packetM6S19N51_10 := by
  have eq : raw_packetM6S19N51_10 = packetM6S19N51_10 := by decide +kernel
  rw [←eq]
  exact (Nonpos.plus (squares_ok h V6_5 V6_6 (i:=10) (by decide) (by decide) wM6S19N51_10)
    (squares_ok h V6_5 V6_6 (i:=11) (by decide) (by decide) wM6S19N51_11))

end LeapsInBounds.Proofs.BookRamseyMore.Flags
