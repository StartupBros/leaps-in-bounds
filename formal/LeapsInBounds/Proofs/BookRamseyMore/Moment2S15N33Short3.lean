module

public import LeapsInBounds.Proofs.BookRamseyMore.Prefixes
public import LeapsInBounds.Proofs.BookRamseyMore.Atlas2L6
public import LeapsInBounds.Proofs.BookRamseyMore.Subtotals
import Mathlib.Tactic.Eval
meta import LeapsInBounds.Proofs.BookRamseyMore.Prefixes
meta import LeapsInBounds.Proofs.BookRamseyMore.Atlas2L6
meta import LeapsInBounds.Proofs.BookRamseyMore.Subtotals

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def wDeepM2S15N33_0 : List (ℕ × ℕ) := [
    (39642, 0x7448776777677afd77677afd7afd7f2177677afd7afd7f217afd7f217f21845677677afd7afd7f217afd7f217f2184567afd7f217f2184567f21845684568ba3)]

def wDeepM2S15N33_1 : List (ℕ × ℕ) := [
    (1, 0x7f7b7f8e7f8e7e4b7f9d807c807c810e7f9d807c807c810e7f557fd37fd37f317f9d807c807c810e7f557fd37fd37f317f557fd37fd37f318bb8801e801e8085),
    (1, 0x7f5d7ee57ee57d627f5e80128012806c7f5e80128012806c7f597fe97fe97fb27f5e80128012806c7f597fe97fe97fb27f597fe97fe97fb28bb880e080e0805b),
    (1, 0x7e857fe37fe37f417e9e80738073804e7e9e80738073804e81f07fa77fa77dbd7e9e80738073804e81f07fa77fa77dbd81f07fa77fa77dbd8bb880858085823d),
    (1, 0x805680a780a782b280597fb77fb77f7780597fb77fb77f777f818064806480ed80597fb77fb77f777f818064806480ed7f818064806480ed74487f647f647ede),
    (2, 0x7f607f2e7f2e7d767f1180088008804a7f1180088008804a803f7fa57fa57f797f1180088008804a803f7fa57fa57f79803f7fa57fa57f798bb880bc80bc812d),
    (2907507, 0x80867f387f3881c281737f087f087f5881737f087f087f587ef68029802981f681737f087f087f587ef68029802981f67ef68029802981f67448802080207f5f),
    (1, 0x80cb81ef81ef82f6805880848084806b805880848084806b7fa4802380238025805880848084806b7fa48023802380257fa480238023802574487e827e827eb8),
    (1789461, 0x803d8061806181d4808f7fc17fc17fb1808f7fc17fc17fb17ebd805380538110808f7fc17fc17fb17ebd8053805381107ebd80538053811074487fa47fa47eb7),
    (4595070, 0x7f9b7fdf7fdf815980247f927f927fef80247f927f927fef7dd78050805081c280247f927f927fef7dd78050805081c27dd78050805081c274487fa97fa97ea4)]

def wDeepM2S15N33_5 : List (ℕ × ℕ) := [
    (7, 0x82a480278027824780277ce37ce37d7480277ce37ce37d7482477d747d747ebd8457843584358bb8843580ab80ab81a2843580ab80ab81a28bb881a281a282ee),
    (1, 0x81097f1f7f1f835a7f1f7d447d447e027f1f7d447d447e02835a7e027e0280a7812f81de81de8bb881de805a805a81bb81de805a805a81bb8bb881bb81bb82a8),
    (787309, 0x7b2177b777b7883e77b775227522773477b7752275227734883e773477347772875686bd86bd86cb86bd8339833986db86bd8339833986db86cb86db86db8bb8)]

def raw_shortM2S15N33_3 : Packet := (plus (sqBlock 33 5 E2_6 (E2_5[0]?.getD []) wDeepM2S15N33_0) (plus (sqBlock 33 5 E2_6 (E2_5[1]?.getD []) wDeepM2S15N33_1) (sqBlock 33 5 E2_6 (E2_5[5]?.getD []) wDeepM2S15N33_5)))

def shortM2S15N33_3 : Packet := fromPair (eval% toPair (raw_shortM2S15N33_3))

theorem paidM2S15N33_3 {A : Mat 33} (h : Avoiding 1 14 A) :
    Nonpos (freq A 7 S2_7) shortM2S15N33_3 := by
  have eq : raw_shortM2S15N33_3 = shortM2S15N33_3 := by decide +kernel
  rw [←eq]
  exact (Nonpos.plus (squares_ok h V2_5 V2_6 (i:=0) (by decide) (by decide) wDeepM2S15N33_0)
    (Nonpos.plus (squares_ok h V2_5 V2_6 (i:=1) (by decide) (by decide) wDeepM2S15N33_1)
    (squares_ok h V2_5 V2_6 (i:=5) (by decide) (by decide) wDeepM2S15N33_5)))

end LeapsInBounds.Proofs.BookRamseyMore.Flags
