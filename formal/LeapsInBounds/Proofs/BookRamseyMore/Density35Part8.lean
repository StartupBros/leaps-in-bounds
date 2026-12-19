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

def w35_1 : List (ℕ × ℕ) := [
    (2253, 0x7e808144814482047e13805c805c800f7e13805c805c800f7ebc7ff87ff87fdc7e13805c805c800f7ebc7ff87ff87fdc7ebc7ff87ff87fdc7c1880318031803c7e13805c805c800f7ebc7ff87ff87fdc7ebc7ff87ff87fdc7c1880318031803c7ebc7ff87ff87fdc7c1880318031803c7c1880318031803c7c987ed67ed67fa5),
    (1839, 0x836b7fba7fba80d382ba7f1d7f1d7eaf82ba7f1d7f1d7eaf83e87f607f60805082ba7f1d7f1d7eaf83e87f607f60805083e87f607f608050808480738073815082ba7f1d7f1d7eaf83e87f607f60805083e87f607f608050808480738073815083e87f607f6080508084807380738150808480738073815080427fa57fa57e59),
    (1681, 0x7c18801180117e007c65817f817f81747c65817f817f81747d2e80ca80ca7fe17c65817f817f81747d2e80ca80ca7fe17d2e80ca80ca7fe1802c7f637f637e907c65817f817f81747d2e80ca80ca7fe17d2e80ca80ca7fe1802c7f637f637e907d2e80ca80ca7fe1802c7f637f637e90802c7f637f637e907d4f8095809580d0)]

def raw_packet35_8 : Packet := (sqBlock 35 6 E2_7 (E2_6[1]?.getD []) w35_1)

def packet35_8 : Packet := fromPair (eval% toPair (raw_packet35_8))

theorem neg35_8 {A : Mat 35} (h : Avoiding 1 15 A) :
    Nonpos (freq A 8 S2_8) packet35_8 := by
  have eq : raw_packet35_8 = packet35_8 := by decide +kernel
  rw [←eq]
  exact (squares_ok h V2_6 V2_7 (i:=1) (by decide) (by decide) w35_1)

end LeapsInBounds.Proofs.BookRamseyMore.Flags
