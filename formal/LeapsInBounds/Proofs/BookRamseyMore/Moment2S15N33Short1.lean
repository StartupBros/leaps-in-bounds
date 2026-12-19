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

def capDeepM2S15N33_32 : List Cap := [⟨4, 5, 1547579914651171⟩, ⟨3, 4, 2002532141859194⟩, ⟨2, 5, 270135584⟩, ⟨2, 4, 302299218⟩, ⟨0, 5, 1066418574833547⟩, ⟨0, 4, 110199242701214⟩]

def capDeepM2S15N33_33 : List Cap := [⟨4, 5, 173935⟩, ⟨3, 4, 80989⟩, ⟨2, 5, 281394⟩, ⟨2, 4, 2346915⟩, ⟨2, 3, 61521⟩, ⟨1, 2, 85658⟩, ⟨0, 5, 2376532⟩, ⟨0, 4, 143783⟩, ⟨0, 2, 1853825⟩]

def capDeepM2S15N33_34 : List Cap := [⟨4, 5, 17024463⟩, ⟨3, 5, 14163944⟩, ⟨3, 4, 36914291⟩, ⟨2, 5, 1425928⟩, ⟨2, 4, 977157⟩, ⟨2, 3, 93899987⟩, ⟨0, 5, 794334⟩, ⟨0, 4, 1633259⟩, ⟨0, 3, 116678079⟩]

def capDeepM2S15N33_35 : List Cap := [⟨4, 5, 1788909⟩, ⟨3, 5, 1563507⟩, ⟨3, 4, 12775387⟩, ⟨2, 5, 761632949448112⟩, ⟨2, 4, 217053⟩, ⟨2, 3, 619027⟩, ⟨0, 5, 21501964⟩, ⟨0, 4, 243322⟩, ⟨0, 3, 7395957⟩]

def capDeepM2S15N33_36 : List Cap := [⟨4, 5, 4043212⟩, ⟨2, 4, 33501154⟩, ⟨0, 5, 986648⟩]

def capDeepM2S15N33_37 : List Cap := [⟨4, 5, 789676⟩, ⟨2, 4, 773276⟩, ⟨0, 5, 10044957⟩]

def capDeepM2S15N33_38 : List Cap := [⟨4, 5, 12947874⟩, ⟨3, 5, 636775⟩, ⟨2, 3, 868262665648042⟩, ⟨1, 2, 10315315⟩]

def capDeepM2S15N33_39 : List Cap := [⟨4, 5, 215858⟩, ⟨3, 5, 3243005⟩, ⟨3, 4, 210230⟩, ⟨2, 3, 7260998⟩, ⟨1, 5, 28354088⟩, ⟨1, 4, 125848⟩, ⟨1, 3, 14819047⟩, ⟨1, 2, 349331⟩, ⟨0, 1, 97685⟩]

def capDeepM2S15N33_40 : List Cap := [⟨4, 5, 147671⟩, ⟨3, 4, 10556148330846⟩, ⟨2, 5, 16441065⟩, ⟨2, 4, 237595⟩, ⟨1, 5, 117993⟩, ⟨1, 4, 20793484⟩, ⟨1, 2, 125588⟩, ⟨0, 5, 373732⟩, ⟨0, 4, 7846364⟩, ⟨0, 2, 5693247⟩, ⟨0, 1, 2694783⟩]

def capDeepM2S15N33_41 : List Cap := [⟨4, 5, 2451753244817896⟩, ⟨3, 5, 248410280703235⟩, ⟨0, 5, 4925913583443540⟩, ⟨0, 3, 108257347⟩]

def capDeepM2S15N33_42 : List Cap := [⟨4, 5, 2566134554847578⟩, ⟨3, 5, 311578333⟩, ⟨3, 4, 2822950657690328⟩, ⟨1, 5, 1687635651340622⟩, ⟨1, 4, 483520225⟩, ⟨1, 3, 155294736⟩, ⟨0, 5, 55827613⟩, ⟨0, 4, 6130964238959455⟩, ⟨0, 1, 3190153800270052⟩]

def capDeepM2S15N33_43 : List Cap := [⟨4, 5, 5118620⟩, ⟨3, 5, 839958⟩, ⟨1, 5, 80464972⟩, ⟨1, 3, 260444⟩, ⟨0, 5, 35471081⟩, ⟨0, 1, 544338⟩]

def capDeepM2S15N33_44 : List Cap := [⟨4, 5, 1568897⟩, ⟨3, 5, 711776⟩, ⟨3, 4, 83245222⟩, ⟨2, 5, 12627047⟩, ⟨2, 4, 418635⟩, ⟨2, 3, 1184269⟩, ⟨1, 5, 149250107577156⟩, ⟨1, 4, 286212⟩, ⟨1, 3, 734591⟩, ⟨0, 5, 12910528⟩, ⟨0, 4, 645926⟩, ⟨0, 3, 22398824⟩]

def capDeepM2S15N33_45 : List Cap := [⟨4, 5, 93218133⟩, ⟨3, 5, 1137614⟩, ⟨1, 5, 4507217681009955⟩, ⟨1, 3, 1631915⟩, ⟨0, 5, 1706597⟩, ⟨0, 1, 41973236⟩]

def capDeepM2S15N33_46 : List Cap := [⟨4, 5, 14032532598942278⟩, ⟨3, 5, 853275⟩, ⟨3, 4, 22322663169672⟩, ⟨1, 5, 139768597⟩, ⟨1, 3, 2553580⟩, ⟨0, 5, 1269420⟩]

def capDeepM2S15N33_47 : List Cap := [⟨4, 5, 66959⟩, ⟨3, 4, 1497545⟩, ⟨2, 3, 120868⟩]

def capDeepM2S15N33_48 : List Cap := [⟨4, 5, 238867⟩, ⟨3, 4, 154289⟩, ⟨2, 5, 69156⟩, ⟨2, 4, 2046856⟩, ⟨2, 3, 165614⟩, ⟨1, 2, 2789436⟩, ⟨0, 5, 2912362⟩, ⟨0, 4, 1745222⟩, ⟨0, 2, 82539⟩]

def capDeepM2S15N33_49 : List Cap := [⟨4, 5, 75746⟩, ⟨3, 5, 153990⟩, ⟨3, 4, 65954⟩, ⟨2, 3, 1460205⟩, ⟨1, 5, 1385921⟩, ⟨1, 4, 77158⟩, ⟨1, 3, 1594053⟩, ⟨1, 2, 167522⟩, ⟨0, 1, 1227447⟩]

def capDeepM2S15N33_50 : List Cap := [⟨4, 5, 1485995⟩, ⟨3, 4, 37920019⟩, ⟨2, 5, 380885⟩, ⟨2, 4, 15499868⟩, ⟨1, 5, 274272⟩, ⟨1, 4, 58429205⟩, ⟨1, 3, 14848971⟩]

def capDeepM2S15N33_51 : List Cap := [⟨4, 5, 243966⟩, ⟨3, 5, 457368⟩, ⟨3, 4, 324467⟩, ⟨2, 5, 143213⟩, ⟨2, 4, 4510148⟩, ⟨2, 3, 338272⟩, ⟨1, 5, 242589⟩, ⟨1, 4, 596049⟩, ⟨1, 2, 4389960⟩, ⟨0, 5, 3829235⟩, ⟨0, 4, 4082582⟩, ⟨0, 2, 395466⟩]

def capDeepM2S15N33_52 : List Cap := [⟨4, 5, 196023⟩, ⟨2, 5, 3946609⟩, ⟨2, 4, 261613⟩]

def capDeepM2S15N33_53 : List Cap := [⟨4, 5, 1253643⟩, ⟨3, 5, 85638⟩, ⟨2, 3, 358436⟩, ⟨1, 5, 1085753⟩, ⟨1, 4, 77667⟩, ⟨1, 3, 1454942⟩, ⟨0, 1, 134185⟩]

def capDeepM2S15N33_54 : List Cap := [⟨4, 5, 85808⟩, ⟨3, 4, 1069286⟩, ⟨2, 5, 1746986⟩, ⟨2, 4, 258435⟩, ⟨1, 5, 103184⟩, ⟨1, 4, 3405439⟩, ⟨1, 2, 2088387⟩, ⟨0, 1, 1461248⟩]

def capDeepM2S15N33_55 : List Cap := [⟨4, 5, 3102900⟩, ⟨3, 5, 276120⟩, ⟨3, 4, 21404617⟩, ⟨2, 5, 18403533⟩, ⟨2, 4, 27190285⟩, ⟨2, 3, 713320⟩, ⟨1, 5, 379049⟩, ⟨1, 4, 16571941⟩, ⟨1, 2, 14089948⟩, ⟨0, 5, 251388⟩, ⟨0, 4, 28876067⟩, ⟨0, 2, 1145601⟩]

def capDeepM2S15N33_56 : List Cap := [⟨4, 5, 683652⟩, ⟨3, 5, 335381⟩, ⟨2, 5, 679698⟩, ⟨1, 5, 5275358⟩, ⟨1, 3, 312139⟩, ⟨1, 2, 5223610⟩, ⟨0, 5, 5111134⟩, ⟨0, 1, 1515803⟩]

def capDeepM2S15N33_57 : List Cap := [⟨4, 5, 5892849⟩, ⟨3, 4, 296333⟩, ⟨2, 5, 115119⟩]

def raw_shortM2S15N33_1 : Packet := (plus (plus (plus (plus (pageBlock 33 6 1 14 (get S2_6 32) (E2_6[32]?.getD []) capDeepM2S15N33_32) (plus (pageBlock 33 6 1 14 (get S2_6 33) (E2_6[33]?.getD []) capDeepM2S15N33_33) (pageBlock 33 6 1 14 (get S2_6 34) (E2_6[34]?.getD []) capDeepM2S15N33_34))) (plus (pageBlock 33 6 1 14 (get S2_6 35) (E2_6[35]?.getD []) capDeepM2S15N33_35) (plus (pageBlock 33 6 1 14 (get S2_6 36) (E2_6[36]?.getD []) capDeepM2S15N33_36) (pageBlock 33 6 1 14 (get S2_6 37) (E2_6[37]?.getD []) capDeepM2S15N33_37)))) (plus (plus (pageBlock 33 6 1 14 (get S2_6 38) (E2_6[38]?.getD []) capDeepM2S15N33_38) (plus (pageBlock 33 6 1 14 (get S2_6 39) (E2_6[39]?.getD []) capDeepM2S15N33_39) (pageBlock 33 6 1 14 (get S2_6 40) (E2_6[40]?.getD []) capDeepM2S15N33_40))) (plus (plus (pageBlock 33 6 1 14 (get S2_6 41) (E2_6[41]?.getD []) capDeepM2S15N33_41) (pageBlock 33 6 1 14 (get S2_6 42) (E2_6[42]?.getD []) capDeepM2S15N33_42)) (plus (pageBlock 33 6 1 14 (get S2_6 43) (E2_6[43]?.getD []) capDeepM2S15N33_43) (pageBlock 33 6 1 14 (get S2_6 44) (E2_6[44]?.getD []) capDeepM2S15N33_44))))) (plus (plus (plus (pageBlock 33 6 1 14 (get S2_6 45) (E2_6[45]?.getD []) capDeepM2S15N33_45) (plus (pageBlock 33 6 1 14 (get S2_6 46) (E2_6[46]?.getD []) capDeepM2S15N33_46) (pageBlock 33 6 1 14 (get S2_6 47) (E2_6[47]?.getD []) capDeepM2S15N33_47))) (plus (pageBlock 33 6 1 14 (get S2_6 48) (E2_6[48]?.getD []) capDeepM2S15N33_48) (plus (pageBlock 33 6 1 14 (get S2_6 49) (E2_6[49]?.getD []) capDeepM2S15N33_49) (pageBlock 33 6 1 14 (get S2_6 50) (E2_6[50]?.getD []) capDeepM2S15N33_50)))) (plus (plus (pageBlock 33 6 1 14 (get S2_6 51) (E2_6[51]?.getD []) capDeepM2S15N33_51) (plus (pageBlock 33 6 1 14 (get S2_6 52) (E2_6[52]?.getD []) capDeepM2S15N33_52) (pageBlock 33 6 1 14 (get S2_6 53) (E2_6[53]?.getD []) capDeepM2S15N33_53))) (plus (plus (pageBlock 33 6 1 14 (get S2_6 54) (E2_6[54]?.getD []) capDeepM2S15N33_54) (pageBlock 33 6 1 14 (get S2_6 55) (E2_6[55]?.getD []) capDeepM2S15N33_55)) (plus (pageBlock 33 6 1 14 (get S2_6 56) (E2_6[56]?.getD []) capDeepM2S15N33_56) (pageBlock 33 6 1 14 (get S2_6 57) (E2_6[57]?.getD []) capDeepM2S15N33_57))))))

def shortM2S15N33_1 : Packet := fromPair (eval% toPair (raw_shortM2S15N33_1))

theorem paidM2S15N33_1 {A : Mat 33} (h : Avoiding 1 14 A) :
    Nonpos (freq A 7 S2_7) shortM2S15N33_1 := by
  have eq : raw_shortM2S15N33_1 = shortM2S15N33_1 := by decide +kernel
  rw [←eq]
  exact (Nonpos.plus (Nonpos.plus (Nonpos.plus (Nonpos.plus (pages_ok h V2_6 (i:=32) (by decide) (l:=capDeepM2S15N33_32) (by decide))
    (Nonpos.plus (pages_ok h V2_6 (i:=33) (by decide) (l:=capDeepM2S15N33_33) (by decide))
    (pages_ok h V2_6 (i:=34) (by decide) (l:=capDeepM2S15N33_34) (by decide))))
    (Nonpos.plus (pages_ok h V2_6 (i:=35) (by decide) (l:=capDeepM2S15N33_35) (by decide))
    (Nonpos.plus (pages_ok h V2_6 (i:=36) (by decide) (l:=capDeepM2S15N33_36) (by decide))
    (pages_ok h V2_6 (i:=37) (by decide) (l:=capDeepM2S15N33_37) (by decide)))))
    (Nonpos.plus (Nonpos.plus (pages_ok h V2_6 (i:=38) (by decide) (l:=capDeepM2S15N33_38) (by decide))
    (Nonpos.plus (pages_ok h V2_6 (i:=39) (by decide) (l:=capDeepM2S15N33_39) (by decide))
    (pages_ok h V2_6 (i:=40) (by decide) (l:=capDeepM2S15N33_40) (by decide))))
    (Nonpos.plus (Nonpos.plus (pages_ok h V2_6 (i:=41) (by decide) (l:=capDeepM2S15N33_41) (by decide))
    (pages_ok h V2_6 (i:=42) (by decide) (l:=capDeepM2S15N33_42) (by decide)))
    (Nonpos.plus (pages_ok h V2_6 (i:=43) (by decide) (l:=capDeepM2S15N33_43) (by decide))
    (pages_ok h V2_6 (i:=44) (by decide) (l:=capDeepM2S15N33_44) (by decide))))))
    (Nonpos.plus (Nonpos.plus (Nonpos.plus (pages_ok h V2_6 (i:=45) (by decide) (l:=capDeepM2S15N33_45) (by decide))
    (Nonpos.plus (pages_ok h V2_6 (i:=46) (by decide) (l:=capDeepM2S15N33_46) (by decide))
    (pages_ok h V2_6 (i:=47) (by decide) (l:=capDeepM2S15N33_47) (by decide))))
    (Nonpos.plus (pages_ok h V2_6 (i:=48) (by decide) (l:=capDeepM2S15N33_48) (by decide))
    (Nonpos.plus (pages_ok h V2_6 (i:=49) (by decide) (l:=capDeepM2S15N33_49) (by decide))
    (pages_ok h V2_6 (i:=50) (by decide) (l:=capDeepM2S15N33_50) (by decide)))))
    (Nonpos.plus (Nonpos.plus (pages_ok h V2_6 (i:=51) (by decide) (l:=capDeepM2S15N33_51) (by decide))
    (Nonpos.plus (pages_ok h V2_6 (i:=52) (by decide) (l:=capDeepM2S15N33_52) (by decide))
    (pages_ok h V2_6 (i:=53) (by decide) (l:=capDeepM2S15N33_53) (by decide))))
    (Nonpos.plus (Nonpos.plus (pages_ok h V2_6 (i:=54) (by decide) (l:=capDeepM2S15N33_54) (by decide))
    (pages_ok h V2_6 (i:=55) (by decide) (l:=capDeepM2S15N33_55) (by decide)))
    (Nonpos.plus (pages_ok h V2_6 (i:=56) (by decide) (l:=capDeepM2S15N33_56) (by decide))
    (pages_ok h V2_6 (i:=57) (by decide) (l:=capDeepM2S15N33_57) (by decide)))))))

end LeapsInBounds.Proofs.BookRamseyMore.Flags
