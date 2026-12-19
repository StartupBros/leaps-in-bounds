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

def wM6S19N51_12 : List (ℕ × ℕ) := [
    (25921, 0x800080da7f26800080007f4b80b5800081f987d080767f357f7086787f6181797e077f8a783080cb8090809f79887e87800081ef7e11800080007f5580ab8000),
    (567636, 0x7f887e6e7e6e7fce80b17ef87ef87fa2814b78307fdb7fe5807185657f707f8f814b7fdb78307fe580717f7085657f8f8449820b820b80977fd7806980697ffa),
    (2581, 0x7d3d7ba57ba57ab680ef7ee17ee18638861880cd7ec87d0381c87830831c7fe186187ec880cd7d0381c8831c78307fe1859382b582b581d582bf79bc79bc81cd)]

def wM6S19N51_13 : List (ℕ × ℕ) := [
    (282750, 0x82d07fe47fe47f667fe47f667fe87f357fe47fe87f667f357f667f357f35807b87d083a983a9801683a980167fcc806d83a97fcc8016806d8016806d806d80ad),
    (289016, 0x7d957f717f7180c07f7180c07fba80bd7f717fba80c080bd80c080bd80bd826f78307e037e0380267e0380267f8e80197e037f8e802680198026801980197f54),
    (694, 0x7ad27fa07fa0808e7fa0808e7e787e677fa07e78808e7e67808e7e677e6778307cbc80578057821b8057821b8047806380578047821b8063821b80638063803b),
    (385494, 0x78307fd67fd680d67fd680d6803480d27fd6803480d680d280d680d280d2807380007ccb7ccb7fdb7ccb7fdb808d7f197ccb808d7fdb7f197fdb7f197f19808f),
    (41881, 0x80008120814d86cd7eb37f7f800086437ee0800080818743793378bd79bd80008000833383b683da7c4a7fb7800086bd7ccd8000804987d07c26783079438000)]

def raw_packetM6S19N51_11 : Packet := (plus (sqBlock 51 5 E6_6 (E6_5[12]?.getD []) wM6S19N51_12) (sqBlock 51 5 E6_6 (E6_5[13]?.getD []) wM6S19N51_13))

def packetM6S19N51_11 : Packet := fromPair (eval% toPair (raw_packetM6S19N51_11))

theorem negM6S19N51_11 {A : Mat 51} (h : Avoiding 5 18 A) :
    Nonpos (freq A 7 S6_7) packetM6S19N51_11 := by
  have eq : raw_packetM6S19N51_11 = packetM6S19N51_11 := by decide +kernel
  rw [←eq]
  exact (Nonpos.plus (squares_ok h V6_5 V6_6 (i:=12) (by decide) (by decide) wM6S19N51_12)
    (squares_ok h V6_5 V6_6 (i:=13) (by decide) (by decide) wM6S19N51_13))

end LeapsInBounds.Proofs.BookRamseyMore.Flags
