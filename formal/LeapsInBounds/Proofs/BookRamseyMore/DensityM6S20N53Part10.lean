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

def wM6S20N53_10 : List (ℕ × ℕ) := [
    (378339, 0x8000800082ae7f1f7d5280e180008000800080007e7982e381877d1d800080008000800087d07fce783080328000800080008000810a801f7ef67fe180008000),
    (804167, 0x80007fe981007e5b81007e5b817680008000835c7f7483377f748337802880008000783079627fc279627fc27ff77e4e8000819281497fbe81497fbe7f2982be),
    (1012288, 0x80007fea7c3d7ff27c3d7ff280dc800080007f45813a7d7c813a7d7c7fc28000800087d0855b7fe9855b7fe984c07d7e800078f08293814c8293814c7ee6806c),
    (863826, 0x800080f87f82811c7f82811c817280008000831183bb83a683bb83a67f3d8000800078f581387bcd81387bcd82667cdb8000783085897e5885897e5881d27de3),
    (715081, 0x7b22803b7f8d7fee7f8d7fee80e5783083be7f1080138092801380927ff8806786587ff07d3280997d3280997f0a7fe28740806280247fb480247fb47f8d80c4),
    (2039312, 0x800080007f247fa680dc805a80008000800080007ff580f6800b7f0a800080008000800087d07fc47830803c80008000800080007fcc815180347eaf80008000)]

def wM6S20N53_11 : List (ℕ × ℕ) := [
    (198753, 0x80008000783079f787d0860980008000800080007cf97e3b830781c580008000800080007cf97e3b830781c5800080008000800081fd828f7e037d7180008000),
    (377573, 0x800080008000800080008000800080008000800078307c2d87d083d3800080008000800087d083d378307c2d8000800080008000800080008000800080008000)]

def raw_packetM6S20N53_10 : Packet := (plus (sqBlock 53 5 E6_6 (E6_5[10]?.getD []) wM6S20N53_10) (sqBlock 53 5 E6_6 (E6_5[11]?.getD []) wM6S20N53_11))

def packetM6S20N53_10 : Packet := fromPair (eval% toPair (raw_packetM6S20N53_10))

theorem negM6S20N53_10 {A : Mat 53} (h : Avoiding 5 19 A) :
    Nonpos (freq A 7 S6_7) packetM6S20N53_10 := by
  have eq : raw_packetM6S20N53_10 = packetM6S20N53_10 := by decide +kernel
  rw [←eq]
  exact (Nonpos.plus (squares_ok h V6_5 V6_6 (i:=10) (by decide) (by decide) wM6S20N53_10)
    (squares_ok h V6_5 V6_6 (i:=11) (by decide) (by decide) wM6S20N53_11))

end LeapsInBounds.Proofs.BookRamseyMore.Flags
