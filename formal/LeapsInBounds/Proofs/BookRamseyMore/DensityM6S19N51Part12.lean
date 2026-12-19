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

def wM6S19N51_14 : List (ℕ × ℕ) := [
    (6480, 0x80aa80ee814480947fd28053811080ac7fd28053811080ac7ffd803a81cf813578307ea0806e7ecc7ee87ed480647f3c7ee87ed480647f3c7e8e7e9d81ad805d),
    (2917, 0x87d07fc67cb77e847fb07ec47ed781ce7fb07ec47ed781ce809c7f19808880d17de581867e6481a8829680a37fc97fd9829680a37fc97fd97fd17fc181da7dca),
    (211493, 0x87d0829880777fdc7f117e3f81a87f5f7f117e3f81a87f5f7fef7f9280127db183d0813f813a81467fe182227f857ffe7fe182227f857ffe7f6a81e17f808109),
    (107179, 0x800080008000800085497f7c87d084597ab7808478307ba780008000800080008000800080008000810e7b0f82097fe07ef284f17df780208000800080008000)]

def wM6S19N51_15 : List (ℕ × ℕ) := [
    (17243, 0x80007df67df67efd7943824c824c78308000866782557d547ee386d780f57e028000825586677d547ee380f586d77e028000811881188163819e7f667f667e86),
    (225223, 0x800083c483c47a4683c97b927b927d6380007e9b87d07efb84247c537eca8112800087d07e9b7efb84247eca7c5381128000853485347f6a827a7ea87ea882d9),
    (81470, 0x80007964869c80008000805b7fa5800080007bb885797eb887d087538543866580007a878448814878307abd78ad799b80007b71848f8000800083b27c4e8000),
    (28309, 0x80007fec7fec7c7d80737e137e137d988000808a837f7c22842b7edc7fae7ece8000837f808a7c22842b7fae7edc7ece8000844384437d8a87d080f780f7803c)]

def raw_packetM6S19N51_12 : Packet := (plus (sqBlock 51 5 E6_6 (E6_5[14]?.getD []) wM6S19N51_14) (sqBlock 51 5 E6_6 (E6_5[15]?.getD []) wM6S19N51_15))

def packetM6S19N51_12 : Packet := fromPair (eval% toPair (raw_packetM6S19N51_12))

theorem negM6S19N51_12 {A : Mat 51} (h : Avoiding 5 18 A) :
    Nonpos (freq A 7 S6_7) packetM6S19N51_12 := by
  have eq : raw_packetM6S19N51_12 = packetM6S19N51_12 := by decide +kernel
  rw [←eq]
  exact (Nonpos.plus (squares_ok h V6_5 V6_6 (i:=14) (by decide) (by decide) wM6S19N51_14)
    (squares_ok h V6_5 V6_6 (i:=15) (by decide) (by decide) wM6S19N51_15))

end LeapsInBounds.Proofs.BookRamseyMore.Flags
