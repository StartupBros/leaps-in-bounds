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

def wM6S19N51_4 : List (ℕ × ℕ) := [
    (26725, 0x800080007cfa7cb27e417e187b017b927de97db77aa57b407bfc7c70783079e186db877f84048390855b84c0826181de84ff846e81fd818f837282b380008000),
    (18578, 0x8000800081e78098831c80f983227f3d82cd80e182f17f4983b27f1a81e07b7f78307d8e7c4e80e67d0f80b77f54819d7cde80c37f4181cb7f8b811980008000)]

def wM6S19N51_5 : List (ℕ × ℕ) := [
    (199, 0x800d800f800f87d0800f80108010800d800f80108010800d87d0800d800d80037fd97fe47fe4798f7fe47ff27ff27ff77fe47ff27ff27ff7798f7ff77ff78000),
    (4694, 0x800081f47e0c80007f117d87870083bc80ef790082797c448000783087d080008000874778b980007c8581477c62820d837b839e7eb97df380007bb6844a8000),
    (5486, 0x83f97e927e927fe07e927e907e9082bf7e927e907e9082bf7fe082bf82bf86ab8159783078307ecb78307e9b7e9b835278307e9b7e9b83527ecb835283527eda),
    (23760, 0x80007d1882e88000868d830387d0813b797378307cfd7ec580007f74808c800080007ec5813b800082c67f327de97d337d3a821780ce82cd8000813e7ec28000)]

def raw_packetM6S19N51_7 : Packet := (plus (sqBlock 51 5 E6_6 (E6_5[4]?.getD []) wM6S19N51_4) (sqBlock 51 5 E6_6 (E6_5[5]?.getD []) wM6S19N51_5))

def packetM6S19N51_7 : Packet := fromPair (eval% toPair (raw_packetM6S19N51_7))

theorem negM6S19N51_7 {A : Mat 51} (h : Avoiding 5 18 A) :
    Nonpos (freq A 7 S6_7) packetM6S19N51_7 := by
  have eq : raw_packetM6S19N51_7 = packetM6S19N51_7 := by decide +kernel
  rw [←eq]
  exact (Nonpos.plus (squares_ok h V6_5 V6_6 (i:=4) (by decide) (by decide) wM6S19N51_4)
    (squares_ok h V6_5 V6_6 (i:=5) (by decide) (by decide) wM6S19N51_5))

end LeapsInBounds.Proofs.BookRamseyMore.Flags
