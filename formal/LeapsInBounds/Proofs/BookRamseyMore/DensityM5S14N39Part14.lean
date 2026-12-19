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

def wM5S14N39_17 : List (ℕ × ℕ) := [
    (7082761, 0x80007f798597803082387f747fe3816882387f747fe38168810b80697ebc7d2180007e907c758023783081637fcb7f28783081637fcb7f287f0e7fef802e7f72),
    (1923828, 0x80007ece80837fb678df7fa27fdf809878df7fa27fdf809882e3809f80de827c800078307fcf80ac79487e5b804b803379487e5b804b803380767e1b807080a7),
    (1618130, 0x80007f0e87d07e887ea97e857fcc81f97ea97e857fcc81f980cb81507f0e7b56800080ad79118112811c839180f07e7e811c839180f07e7e81957f487f797f34),
    (1039025, 0x80007f6e7830806185d580cb7f757f0b85d580cb7f757f0b7e147fdd833678db8000787d83047ff37b697e597ffa80c17b697e597ffa80c1805e80147f857f8b),
    (3901134, 0x80008243816e7eea87d07f707ec67da787d07f707ec67da781797fec7ef57bfa8000850184b0821d82397fad80bb80a882397fad80bb80a880c07fd180128245),
    (279645, 0x800080008000800087d081488401812c78307eb87bff7ed4800080008000800080008000800080007fc27afb80067b3d803e85057ffa84c38000800080008000),
    (412731, 0x8000806083e581c282a47e0d8161816d82a47e0d8161816d87d0830f87b37cbf80007907794384427b6f7cf27cd37ead7b6f7cf27cd37ead7c7c7c4e80367f81)]

def wM5S14N39_18 : List (ℕ × ℕ) := [
    (96912, 0x80008000800080007b097dfa7dfa8020836f816681667fea7d977e547e547ee5818880a080a07ff67a997c407c407d8487d0856c856c83978000800080008000),
    (40240, 0x800087d087d0829e7c557fd37fd37dd57c557fd37fd37dd57b817f727f727e937c557fd37fd37dd57b817f727f727e937b817f727f727e937fa2842d842d86a7),
    (8469, 0x8000867086707a3587d084da84da7ac487d084da84da7ac48349833783377ba987d084da84da7ac48349833783377ba98349833783377ba97f4f81b881b87c48),
    (134026, 0x800087d078308000800085ed7a138000800085ed7a138000800084157beb8000800085ed7a138000800084157beb8000800084157beb80008000826f7d918000)]

def raw_packetM5S14N39_14 : Packet := (plus (sqBlock 39 5 E5_6 (E5_5[17]?.getD []) wM5S14N39_17) (sqBlock 39 5 E5_6 (E5_5[18]?.getD []) wM5S14N39_18))

def packetM5S14N39_14 : Packet := fromPair (eval% toPair (raw_packetM5S14N39_14))

theorem negM5S14N39_14 {A : Mat 39} (h : Avoiding 4 13 A) :
    Nonpos (freq A 7 S5_7) packetM5S14N39_14 := by
  have eq : raw_packetM5S14N39_14 = packetM5S14N39_14 := by decide +kernel
  rw [←eq]
  exact (Nonpos.plus (squares_ok h V5_5 V5_6 (i:=17) (by decide) (by decide) wM5S14N39_17)
    (squares_ok h V5_5 V5_6 (i:=18) (by decide) (by decide) wM5S14N39_18))

end LeapsInBounds.Proofs.BookRamseyMore.Flags
