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

def wM6S20N53_8 : List (ℕ × ℕ) := [
    (447499, 0x8000800080008000800080008000800078ec78307f197c777a627c2c7c567c5c871487d080e78389859e83d483aa83a480008000800080008000800080008000)]

def wM6S20N53_9 : List (ℕ × ℕ) := [
    (127915, 0x80008000800080008000800080008000800078307830798e7830798e798e7913800087d087d0867287d08672867286ed80008000800080008000800080008000),
    (225392, 0x800081d6848f83ae799b7d607ef18000800080fc827186db7c937b1d7e088000800080fc827186db7c937b1d7e08800080008000800087d080007a6e7dc28000),
    (943725, 0x80007b327e6d7f7186608023806c800080007a1d7e137e9a87d08058810e800080007a1d7e137e9a87d08058810e80008000800080007f868000801e805c8000),
    (108747, 0x800079a679a67b5379a67b537b538000800087d087d0836787d0836783678000800087d087d0836787d08367836780008000800080007fbc80007fbc7fbc7e52),
    (356385, 0x8000800080008000800080008000800087d07ff87ff87ffc7ff87ffc7ffc80fc78308008800880048008800480047f0480008000800080008000800080008000)]

def raw_packetM6S20N53_9 : Packet := (plus (sqBlock 53 5 E6_6 (E6_5[8]?.getD []) wM6S20N53_8) (sqBlock 53 5 E6_6 (E6_5[9]?.getD []) wM6S20N53_9))

def packetM6S20N53_9 : Packet := fromPair (eval% toPair (raw_packetM6S20N53_9))

theorem negM6S20N53_9 {A : Mat 53} (h : Avoiding 5 19 A) :
    Nonpos (freq A 7 S6_7) packetM6S20N53_9 := by
  have eq : raw_packetM6S20N53_9 = packetM6S20N53_9 := by decide +kernel
  rw [←eq]
  exact (Nonpos.plus (squares_ok h V6_5 V6_6 (i:=8) (by decide) (by decide) wM6S20N53_8)
    (squares_ok h V6_5 V6_6 (i:=9) (by decide) (by decide) wM6S20N53_9))

end LeapsInBounds.Proofs.BookRamseyMore.Flags
