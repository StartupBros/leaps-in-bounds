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

def wM6S19N51_2 : List (ℕ × ℕ) := [
    (41814, 0x80008000800080008000800080008000783078ad7b8579f17b8579f179637df687d08753847b860f847b860f869d820a80008000800080008000800080008000),
    (887346, 0x80ad80ec7fb1808f7fb1808f7f5b80187fe880677fa880117fa880117fb87fd87fe880677fa880117fa880117fb87fd878307fc980187fd180187fd17ff18033),
    (63151, 0x800080008000800080008000800080007e5a85e280ff85da80ff85da819387d081a67a1e7f017a267f017a267e6d783080008000800080008000800080008000),
    (358659, 0x7fbe7ff9803f801f803f801f816180b77fee7fac7f907fd57f907fd5800a803f7fee7fac7f907fd57f907fd5800a803f7830808d7faf80067faf80067fc47fed),
    (151128, 0x8000800078be7f12874280ee80008000800080007830803587d07fcb80008000800080007830803587d07fcb800080008000800078fb801687057fea80008000),
    (81490, 0x7dbb7f7980427ff880427ff880bf801d7d367f658087806e8087806e81df809e7d367f658087806e8087806e81df809e87d07db27f4c7ecd7f4c7ecd81027f4a)]

def wM6S19N51_3 : List (ℕ × ℕ) := [
    (47416, 0x809680f57fcb80557fcb80557f94800c7fcb80557f94800c7f94800c80107fbb87d07fef7fa07f8a7fa07f8a7fd47fb57fa07f8a7fd47fb57fd47fb580938064),
    (46262, 0x80008000827982928470849e7ef48495791878cf80ac7d0f80607e5c800080008000800082cb8261850584457edc81d57830795a80bc7ed380697f5880008000),
    (233090, 0x81827feb80267f7f80267f7f80277fe880267f7f80277fe880277fe881ae812c87d0812080148030801480307ea47fdc801480307ea47fdc7ea47fdc7f35806d),
    (16464, 0x783084507be083c37be083c37feb84977be083c37feb84977feb8497843a86917bb87e8578dd7cd678dd7cd67de27d8b78dd7cd67de27d8b7de27d8b82197f9d),
    (394280, 0x800080007df77f647e567f807e227f6283b3811c80d780478107805780008000800080007bb47d5f7c7c7dda79dd7c1e87d084c882c381bf8361822380008000)]

def raw_packetM6S19N51_6 : Packet := (plus (sqBlock 51 5 E6_6 (E6_5[2]?.getD []) wM6S19N51_2) (sqBlock 51 5 E6_6 (E6_5[3]?.getD []) wM6S19N51_3))

def packetM6S19N51_6 : Packet := fromPair (eval% toPair (raw_packetM6S19N51_6))

theorem negM6S19N51_6 {A : Mat 51} (h : Avoiding 5 18 A) :
    Nonpos (freq A 7 S6_7) packetM6S19N51_6 := by
  have eq : raw_packetM6S19N51_6 = packetM6S19N51_6 := by decide +kernel
  rw [←eq]
  exact (Nonpos.plus (squares_ok h V6_5 V6_6 (i:=2) (by decide) (by decide) wM6S19N51_2)
    (squares_ok h V6_5 V6_6 (i:=3) (by decide) (by decide) wM6S19N51_3))

end LeapsInBounds.Proofs.BookRamseyMore.Flags
