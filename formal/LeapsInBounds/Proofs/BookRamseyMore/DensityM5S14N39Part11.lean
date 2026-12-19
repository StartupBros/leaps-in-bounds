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

def wM5S14N39_12 : List (ℕ × ℕ) := [
    (34467, 0x7de27f977f977d8f7f0381e381e383ab8369836480017dc5813b7830818c81218369800183647dc5813b818c78308121801d7ee47ee480ed7fac7da27da280bd),
    (381600, 0x86ef80ba80ba805d7e247cb47cb4840687d07dab7e7e7f958081843b7e80839787d07e7e7dab7f9580817e80843b839784917d0b7d0b7dfc81257f187f18821e),
    (1250917, 0x800080757f8b8000800080307fd0800080d87ac680387fa3800878307fc5805a7f287fc8853a805d7ff8803b87d07fa6800080127fee800080007fcd80338000),
    (242110, 0x80007fcd803380008000805a7fa680007fb987d081c381fc7f44839980bf80c980477e3d78307e0480bc7f417c677f3780007de1821f800080007e7f81818000)]

def wM5S14N39_13 : List (ℕ × ℕ) := [
    (25940, 0x7a2480a080a07fc780a07fc781197f7180a081197fc77f717fc77f717f71783080007cc77cc77ff07cc77ff082597ec77cc782597ff07ec77ff07ec77ec77f90),
    (416941, 0x78307f9e7f9e81f27f9e81f2803882c67f9e803881f282c681f282c682c686b68000795979597eff79597eff7f2e7ed979597f2e7eff7ed97eff7ed97ed97fa5),
    (236395, 0x78307e2a7e2a81557e2a8155828182cc7e2a8281815582cc815582cc82cc823f80007b917b917ea27b917ea27fd67f3f7b917fd67ea27f3f7ea27f3f7f3f7c7d),
    (350327, 0x800082287dc47ff5823c82698000806f7dd880007d977f8d800b80737f918000800086e178de7fdc872287d080008337791f800078307cab802483557cc98000),
    (125443, 0x78308022802280e1802280e17f6e803f80227f6e80e1803f80e1803f803f7fa580007b5f7b5f80107b5f801081377ed37b5f813780107ed380107ed37ed381c6),
    (9903, 0x800082197de780007de7800082f6846382197d0a80007b9d80007b9d84638000800083c97c3780007c378000783080c383c987d080007f3d80007f3d80c38000)]

def raw_packetM5S14N39_11 : Packet := (plus (sqBlock 39 5 E5_6 (E5_5[12]?.getD []) wM5S14N39_12) (sqBlock 39 5 E5_6 (E5_5[13]?.getD []) wM5S14N39_13))

def packetM5S14N39_11 : Packet := fromPair (eval% toPair (raw_packetM5S14N39_11))

theorem negM5S14N39_11 {A : Mat 39} (h : Avoiding 4 13 A) :
    Nonpos (freq A 7 S5_7) packetM5S14N39_11 := by
  have eq : raw_packetM5S14N39_11 = packetM5S14N39_11 := by decide +kernel
  rw [←eq]
  exact (Nonpos.plus (squares_ok h V5_5 V5_6 (i:=12) (by decide) (by decide) wM5S14N39_12)
    (squares_ok h V5_5 V5_6 (i:=13) (by decide) (by decide) wM5S14N39_13))

end LeapsInBounds.Proofs.BookRamseyMore.Flags
