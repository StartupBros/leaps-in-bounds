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

def cap35_41 : List Cap := [⟨3, 4, 6215260303⟩]

def cap35_42 : List Cap := [⟨1, 5, 356968810919⟩, ⟨4, 5, 150601852444⟩, ⟨0, 1, 116858430298⟩]

def cap35_43 : List Cap := [⟨4, 5, 14829523672⟩]

def cap35_44 : List Cap := [⟨5, 6, 9306296791⟩]

def cap35_46 : List Cap := [⟨2, 4, 36969012685⟩, ⟨5, 6, 118929874021⟩, ⟨0, 6, 500223263558⟩]

def cap35_47 : List Cap := [⟨1, 2, 44697156525⟩, ⟨5, 6, 76505783104⟩]

def cap35_48 : List Cap := [⟨5, 6, 237728398⟩, ⟨2, 3, 128689050824⟩, ⟨0, 1, 299518078794⟩]

def cap35_49 : List Cap := [⟨3, 4, 15399426682⟩, ⟨2, 6, 330742145764⟩]

def cap35_50 : List Cap := [⟨2, 5, 127405050655⟩, ⟨3, 4, 1999282368913⟩]

def cap35_51 : List Cap := [⟨4, 6, 99832826661⟩, ⟨0, 6, 1412023492024⟩, ⟨3, 4, 834354256648⟩]

def cap35_54 : List Cap := [⟨2, 3, 1391396852650⟩]

def cap35_55 : List Cap := [⟨3, 6, 428307787879⟩, ⟨2, 5, 937713184367⟩]

def cap35_56 : List Cap := [⟨2, 6, 12818414643⟩]

def cap35_57 : List Cap := [⟨2, 4, 2886483542927⟩]

def cap35_58 : List Cap := [⟨2, 4, 142281926338⟩, ⟨4, 5, 212408030990⟩]

def cap35_60 : List Cap := [⟨5, 6, 284279551377⟩, ⟨0, 4, 412833699442⟩, ⟨0, 2, 703339303150⟩]

def cap35_61 : List Cap := [⟨1, 2, 103011608685⟩, ⟨4, 5, 133630492610⟩]

def cap35_62 : List Cap := [⟨5, 6, 35909738002⟩, ⟨2, 3, 81957825737⟩, ⟨0, 6, 92806415745⟩]

def cap35_63 : List Cap := [⟨2, 6, 34227694470⟩, ⟨3, 4, 70999742124⟩, ⟨5, 6, 205704279746⟩, ⟨0, 1, 910579890899⟩, ⟨1, 4, 1218590858519⟩]

def cap35_64 : List Cap := [⟨3, 5, 223175292851⟩]

def cap35_65 : List Cap := [⟨0, 2, 32113262000⟩, ⟨2, 6, 55364729963⟩, ⟨3, 5, 598872087583⟩]

def cap35_66 : List Cap := [⟨5, 6, 167100342532⟩, ⟨0, 1, 290626778400⟩, ⟨0, 4, 343702093188⟩]

def cap35_67 : List Cap := [⟨0, 1, 180312901512⟩, ⟨2, 5, 194370519315⟩, ⟨3, 4, 456095576345⟩]

def cap35_68 : List Cap := [⟨3, 6, 89832075521⟩]

def cap35_69 : List Cap := [⟨0, 6, 899604788544⟩, ⟨3, 6, 1030991136133⟩, ⟨1, 6, 834520763946⟩]

def cap35_70 : List Cap := [⟨0, 5, 59439677945⟩, ⟨0, 1, 147406026838⟩, ⟨3, 5, 757174870424⟩, ⟨1, 5, 1516016125397⟩]

def cap35_71 : List Cap := [⟨1, 6, 2608559703⟩, ⟨4, 5, 273232614896⟩, ⟨0, 5, 454250161463⟩, ⟨5, 6, 702657693086⟩, ⟨3, 4, 1458932755744⟩, ⟨1, 5, 722336878929⟩, ⟨0, 6, 1821576572013⟩]

def cap35_72 : List Cap := [⟨0, 1, 4998004566⟩, ⟨4, 5, 306615177852⟩]

def cap35_73 : List Cap := [⟨3, 6, 3222940988⟩, ⟨4, 5, 95713044713⟩]

def cap35_74 : List Cap := [⟨3, 4, 15181883957⟩, ⟨4, 6, 84109454197⟩, ⟨1, 3, 306150575975⟩, ⟨2, 4, 365216951623⟩, ⟨5, 6, 2756062145653⟩]

def cap35_75 : List Cap := [⟨4, 5, 70356554230⟩, ⟨1, 3, 100076469913⟩]

def cap35_76 : List Cap := [⟨2, 5, 51824504925⟩, ⟨0, 3, 131959522562⟩, ⟨0, 5, 1946940831860⟩]

def raw_packet35_1 : Packet := (plus (plus (plus (plus (plus (pageBlock 35 7 1 15 (get S2_7 41) (E2_7[41]?.getD []) cap35_41) (pageBlock 35 7 1 15 (get S2_7 42) (E2_7[42]?.getD []) cap35_42)) (plus (pageBlock 35 7 1 15 (get S2_7 43) (E2_7[43]?.getD []) cap35_43) (pageBlock 35 7 1 15 (get S2_7 44) (E2_7[44]?.getD []) cap35_44))) (plus (plus (pageBlock 35 7 1 15 (get S2_7 46) (E2_7[46]?.getD []) cap35_46) (pageBlock 35 7 1 15 (get S2_7 47) (E2_7[47]?.getD []) cap35_47)) (plus (pageBlock 35 7 1 15 (get S2_7 48) (E2_7[48]?.getD []) cap35_48) (pageBlock 35 7 1 15 (get S2_7 49) (E2_7[49]?.getD []) cap35_49)))) (plus (plus (plus (pageBlock 35 7 1 15 (get S2_7 50) (E2_7[50]?.getD []) cap35_50) (pageBlock 35 7 1 15 (get S2_7 51) (E2_7[51]?.getD []) cap35_51)) (plus (pageBlock 35 7 1 15 (get S2_7 54) (E2_7[54]?.getD []) cap35_54) (pageBlock 35 7 1 15 (get S2_7 55) (E2_7[55]?.getD []) cap35_55))) (plus (plus (pageBlock 35 7 1 15 (get S2_7 56) (E2_7[56]?.getD []) cap35_56) (pageBlock 35 7 1 15 (get S2_7 57) (E2_7[57]?.getD []) cap35_57)) (plus (pageBlock 35 7 1 15 (get S2_7 58) (E2_7[58]?.getD []) cap35_58) (pageBlock 35 7 1 15 (get S2_7 60) (E2_7[60]?.getD []) cap35_60))))) (plus (plus (plus (plus (pageBlock 35 7 1 15 (get S2_7 61) (E2_7[61]?.getD []) cap35_61) (pageBlock 35 7 1 15 (get S2_7 62) (E2_7[62]?.getD []) cap35_62)) (plus (pageBlock 35 7 1 15 (get S2_7 63) (E2_7[63]?.getD []) cap35_63) (pageBlock 35 7 1 15 (get S2_7 64) (E2_7[64]?.getD []) cap35_64))) (plus (plus (pageBlock 35 7 1 15 (get S2_7 65) (E2_7[65]?.getD []) cap35_65) (pageBlock 35 7 1 15 (get S2_7 66) (E2_7[66]?.getD []) cap35_66)) (plus (pageBlock 35 7 1 15 (get S2_7 67) (E2_7[67]?.getD []) cap35_67) (pageBlock 35 7 1 15 (get S2_7 68) (E2_7[68]?.getD []) cap35_68)))) (plus (plus (plus (pageBlock 35 7 1 15 (get S2_7 69) (E2_7[69]?.getD []) cap35_69) (pageBlock 35 7 1 15 (get S2_7 70) (E2_7[70]?.getD []) cap35_70)) (plus (pageBlock 35 7 1 15 (get S2_7 71) (E2_7[71]?.getD []) cap35_71) (pageBlock 35 7 1 15 (get S2_7 72) (E2_7[72]?.getD []) cap35_72))) (plus (plus (pageBlock 35 7 1 15 (get S2_7 73) (E2_7[73]?.getD []) cap35_73) (pageBlock 35 7 1 15 (get S2_7 74) (E2_7[74]?.getD []) cap35_74)) (plus (pageBlock 35 7 1 15 (get S2_7 75) (E2_7[75]?.getD []) cap35_75) (pageBlock 35 7 1 15 (get S2_7 76) (E2_7[76]?.getD []) cap35_76))))))

def packet35_1 : Packet := fromPair (eval% toPair (raw_packet35_1))

theorem neg35_1 {A : Mat 35} (h : Avoiding 1 15 A) :
    Nonpos (freq A 8 S2_8) packet35_1 := by
  have eq : raw_packet35_1 = packet35_1 := by decide +kernel
  rw [←eq]
  exact (Nonpos.plus (Nonpos.plus (Nonpos.plus (Nonpos.plus (Nonpos.plus (pages_ok h V2_7 (i:=41) (by decide) (l:=cap35_41) (by decide))
    (pages_ok h V2_7 (i:=42) (by decide) (l:=cap35_42) (by decide)))
    (Nonpos.plus (pages_ok h V2_7 (i:=43) (by decide) (l:=cap35_43) (by decide))
    (pages_ok h V2_7 (i:=44) (by decide) (l:=cap35_44) (by decide))))
    (Nonpos.plus (Nonpos.plus (pages_ok h V2_7 (i:=46) (by decide) (l:=cap35_46) (by decide))
    (pages_ok h V2_7 (i:=47) (by decide) (l:=cap35_47) (by decide)))
    (Nonpos.plus (pages_ok h V2_7 (i:=48) (by decide) (l:=cap35_48) (by decide))
    (pages_ok h V2_7 (i:=49) (by decide) (l:=cap35_49) (by decide)))))
    (Nonpos.plus (Nonpos.plus (Nonpos.plus (pages_ok h V2_7 (i:=50) (by decide) (l:=cap35_50) (by decide))
    (pages_ok h V2_7 (i:=51) (by decide) (l:=cap35_51) (by decide)))
    (Nonpos.plus (pages_ok h V2_7 (i:=54) (by decide) (l:=cap35_54) (by decide))
    (pages_ok h V2_7 (i:=55) (by decide) (l:=cap35_55) (by decide))))
    (Nonpos.plus (Nonpos.plus (pages_ok h V2_7 (i:=56) (by decide) (l:=cap35_56) (by decide))
    (pages_ok h V2_7 (i:=57) (by decide) (l:=cap35_57) (by decide)))
    (Nonpos.plus (pages_ok h V2_7 (i:=58) (by decide) (l:=cap35_58) (by decide))
    (pages_ok h V2_7 (i:=60) (by decide) (l:=cap35_60) (by decide))))))
    (Nonpos.plus (Nonpos.plus (Nonpos.plus (Nonpos.plus (pages_ok h V2_7 (i:=61) (by decide) (l:=cap35_61) (by decide))
    (pages_ok h V2_7 (i:=62) (by decide) (l:=cap35_62) (by decide)))
    (Nonpos.plus (pages_ok h V2_7 (i:=63) (by decide) (l:=cap35_63) (by decide))
    (pages_ok h V2_7 (i:=64) (by decide) (l:=cap35_64) (by decide))))
    (Nonpos.plus (Nonpos.plus (pages_ok h V2_7 (i:=65) (by decide) (l:=cap35_65) (by decide))
    (pages_ok h V2_7 (i:=66) (by decide) (l:=cap35_66) (by decide)))
    (Nonpos.plus (pages_ok h V2_7 (i:=67) (by decide) (l:=cap35_67) (by decide))
    (pages_ok h V2_7 (i:=68) (by decide) (l:=cap35_68) (by decide)))))
    (Nonpos.plus (Nonpos.plus (Nonpos.plus (pages_ok h V2_7 (i:=69) (by decide) (l:=cap35_69) (by decide))
    (pages_ok h V2_7 (i:=70) (by decide) (l:=cap35_70) (by decide)))
    (Nonpos.plus (pages_ok h V2_7 (i:=71) (by decide) (l:=cap35_71) (by decide))
    (pages_ok h V2_7 (i:=72) (by decide) (l:=cap35_72) (by decide))))
    (Nonpos.plus (Nonpos.plus (pages_ok h V2_7 (i:=73) (by decide) (l:=cap35_73) (by decide))
    (pages_ok h V2_7 (i:=74) (by decide) (l:=cap35_74) (by decide)))
    (Nonpos.plus (pages_ok h V2_7 (i:=75) (by decide) (l:=cap35_75) (by decide))
    (pages_ok h V2_7 (i:=76) (by decide) (l:=cap35_76) (by decide)))))))

end LeapsInBounds.Proofs.BookRamseyMore.Flags
