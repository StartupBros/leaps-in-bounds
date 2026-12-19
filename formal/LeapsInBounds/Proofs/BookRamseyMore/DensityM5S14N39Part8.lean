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

def wM5S14N39_6 : List (ℕ × ℕ) := [
    (364825, 0x8000800080008000800080008000800087d08501853b8297853b82977f7984ec78307aff7ac57d697ac57d6980877b1480008000800080008000800080008000),
    (21900, 0x7c1287d0828c8559828c8559800082c67b8080007c8281767c82817680007c8d7b8080007c8281767c82817680007c8d78ed80007fe685c67fe685c6795a8076),
    (48334, 0x80e57fde87d07d7a87d07d7a80008123801980007fc382187fc3821880007dc2801980007fc382187fc3821880007dc280bb80007ff981c57ff981c57ebd8091),
    (388869, 0x7ff57d9678307ffa78307ffa800080df806d8000807d7fef807d7fef80007fe9806d8000807d7fef807d7fef80007fe98648800080398031803980317eaa8003),
    (560802, 0x7fc6805583387f8c83387f8c87d080c87ffd809180268038802680387eed7fd37ffd809180268038802680387eed7fd37fc578327fb77f907fb77f90807e8074),
    (209430, 0x8000800085bd84457a437bbb80008000800080007fe886778018798980008000800080007fe88677801879898000800080008000818587d07e7b783080008000)]

def wM5S14N39_7 : List (ℕ × ℕ) := [
    (126765, 0x7c337fd87fd8822980ac8046836182a480ac8361804682a4830283e883e882e37e7379d479d478307fdb7cb67fad7b9b7fdb7fad7cb67b9b8511826c826c7c16),
    (45594, 0x800081407ec080007ce87dc87d197e82831882e78238817e80007e92816e800080007eb1814f8000783079557df47d1187d0820c86ab82ef80007c8f83718000),
    (624343, 0x809580b080b080a97ed67fc97f3a80327ed67f3a7fc98032806c823d823d82d187d080f580f5805d7b657f607de17f837b657de17f607f837d26801380138130)]

def raw_packetM5S14N39_8 : Packet := (plus (sqBlock 39 5 E5_6 (E5_5[6]?.getD []) wM5S14N39_6) (sqBlock 39 5 E5_6 (E5_5[7]?.getD []) wM5S14N39_7))

def packetM5S14N39_8 : Packet := fromPair (eval% toPair (raw_packetM5S14N39_8))

theorem negM5S14N39_8 {A : Mat 39} (h : Avoiding 4 13 A) :
    Nonpos (freq A 7 S5_7) packetM5S14N39_8 := by
  have eq : raw_packetM5S14N39_8 = packetM5S14N39_8 := by decide +kernel
  rw [←eq]
  exact (Nonpos.plus (squares_ok h V5_5 V5_6 (i:=6) (by decide) (by decide) wM5S14N39_6)
    (squares_ok h V5_5 V5_6 (i:=7) (by decide) (by decide) wM5S14N39_7))

end LeapsInBounds.Proofs.BookRamseyMore.Flags
