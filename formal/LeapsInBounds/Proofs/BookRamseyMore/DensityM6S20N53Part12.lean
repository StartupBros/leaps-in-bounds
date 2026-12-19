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

def wM6S20N53_14 : List (ℕ × ℕ) := [
    (6668131, 0x866d82ae805e804880c17e6481da7ff580c17e6481da7ff57fef7f777ea97ffa87d082cd7feb801b80ea7f4780537f8080ea7f4780537f808023808d7f9c807a),
    (282873, 0x78308178844981a17f8d80cc8601814b7f8d80cc8601814b806c811a849a81e97ef47b247e017f647b657d0980027ec57b657d0980027ec5801e7ed67fbb7e6b),
    (126594, 0x80008000800080007a0f815b79cb7e1885f17ea5863581e8800080008000800080008000800080007fea87d080887e63801678307f78819d8000800080008000)]

def wM6S20N53_15 : List (ℕ × ℕ) := [
    (314288, 0x80007ab2854e800080007e6a819680008477807c87d07fd68356841180c381e47b8978307f84802a7caa7f3d7bef7e1c80007d4c82b48000800083737c8d8000),
    (87466, 0x8000783087d080008000874c78b4800080007c777d7a82b379a57e4a81b77a6a8000828683897d4d865b7e4981b685968000834d7cb3800080007ff4800c8000),
    (157256, 0x8000828f7d71800080007c8c837480007e62783b79eb7b8381bc7fdc80a57fe3819e861587c5847d7e447f5b8024801d8000783087d0800080007e93816d8000)]

def raw_packetM6S20N53_12 : Packet := (plus (sqBlock 53 5 E6_6 (E6_5[14]?.getD []) wM6S20N53_14) (sqBlock 53 5 E6_6 (E6_5[15]?.getD []) wM6S20N53_15))

def packetM6S20N53_12 : Packet := fromPair (eval% toPair (raw_packetM6S20N53_12))

theorem negM6S20N53_12 {A : Mat 53} (h : Avoiding 5 19 A) :
    Nonpos (freq A 7 S6_7) packetM6S20N53_12 := by
  have eq : raw_packetM6S20N53_12 = packetM6S20N53_12 := by decide +kernel
  rw [←eq]
  exact (Nonpos.plus (squares_ok h V6_5 V6_6 (i:=14) (by decide) (by decide) wM6S20N53_14)
    (squares_ok h V6_5 V6_6 (i:=15) (by decide) (by decide) wM6S20N53_15))

end LeapsInBounds.Proofs.BookRamseyMore.Flags
