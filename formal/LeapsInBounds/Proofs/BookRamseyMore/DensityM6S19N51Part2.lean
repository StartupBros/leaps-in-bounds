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

def capM6S19N51_65 : List Cap := [⟨2, 4, 56335832927629⟩, ⟨2, 3, 37398027247582⟩, ⟨1, 2, 31226579042247⟩, ⟨0, 4, 18493169639597⟩, ⟨0, 2, 3482703325762⟩]

def capM6S19N51_66 : List Cap := [⟨3, 4, 1819598175896⟩]

def capM6S19N51_67 : List Cap := [⟨3, 5, 399931221077⟩, ⟨2, 3, 44560227077⟩, ⟨1, 5, 991736640133⟩, ⟨0, 1, 672037000095⟩]

def capM6S19N51_68 : List Cap := [⟨3, 4, 522876582923⟩, ⟨2, 5, 10753368936⟩, ⟨2, 4, 207726991024⟩, ⟨0, 1, 216904672016⟩]

def capM6S19N51_69 : List Cap := [⟨2, 5, 952238173955⟩, ⟨2, 4, 921810903364⟩, ⟨2, 3, 940278129090⟩, ⟨1, 4, 1588595997662⟩, ⟨1, 3, 2472725740777⟩, ⟨1, 2, 2486984129036⟩, ⟨0, 4, 3195638665570⟩, ⟨0, 2, 2046264904827⟩]

def capM6S19N51_70 : List Cap := [⟨4, 5, 573041022875⟩, ⟨2, 3, 701928959076⟩, ⟨0, 1, 1298686514933⟩]

def capM6S19N51_71 : List Cap := [⟨2, 3, 1314781840794⟩]

def capM6S19N51_72 : List Cap := [⟨3, 4, 7618835633788⟩, ⟨1, 4, 47576657195608⟩]

def capM6S19N51_73 : List Cap := [⟨2, 5, 2849586439479⟩, ⟨2, 3, 9208516355046⟩, ⟨0, 3, 7042547211740⟩, ⟨0, 2, 4013137852482⟩]

def capM6S19N51_74 : List Cap := [⟨2, 3, 8470076580696⟩]

def capM6S19N51_75 : List Cap := [⟨3, 4, 2841822985645⟩, ⟨2, 5, 17990349024072⟩, ⟨2, 4, 1791842810305⟩, ⟨1, 5, 5255078489152⟩, ⟨1, 4, 3043550250693⟩, ⟨1, 2, 3751218281835⟩, ⟨0, 2, 821312409160⟩]

def capM6S19N51_77 : List Cap := [⟨3, 4, 1745051532429⟩, ⟨2, 3, 6663627771620⟩]

def capM6S19N51_78 : List Cap := [⟨4, 5, 573985900608⟩, ⟨3, 5, 2232605589007⟩, ⟨2, 3, 619680226646⟩]

def capM6S19N51_79 : List Cap := [⟨4, 5, 173087890485⟩, ⟨3, 5, 904642690601⟩, ⟨1, 5, 2418878825138⟩, ⟨1, 4, 3744669072652⟩, ⟨0, 1, 3934532462641⟩]

def capM6S19N51_80 : List Cap := [⟨3, 4, 19417187256844⟩, ⟨2, 3, 19658019149322⟩, ⟨1, 4, 18979165327064⟩, ⟨1, 3, 32324017023224⟩, ⟨0, 1, 346188438253⟩]

def capM6S19N51_81 : List Cap := [⟨4, 5, 1418175979095⟩, ⟨3, 4, 7090963864334⟩, ⟨1, 3, 7279680036466⟩, ⟨0, 1, 4899862792940⟩]

def capM6S19N51_82 : List Cap := [⟨4, 5, 303277137416⟩, ⟨2, 3, 4294818820566⟩, ⟨0, 1, 1959846537299⟩]

def capM6S19N51_83 : List Cap := [⟨2, 3, 703690050622⟩]

def capM6S19N51_84 : List Cap := [⟨3, 4, 1859083689903⟩, ⟨2, 3, 7789031649786⟩, ⟨0, 5, 2696318322155⟩, ⟨0, 3, 15961184121193⟩]

def capM6S19N51_85 : List Cap := [⟨4, 5, 366124821128⟩, ⟨3, 5, 2042096338535⟩, ⟨2, 3, 1091530448720⟩, ⟨1, 3, 8488313353768⟩, ⟨0, 1, 997798150688⟩]

def capM6S19N51_86 : List Cap := [⟨4, 5, 5329231329164⟩, ⟨2, 3, 3052557686514⟩, ⟨1, 5, 22898311121261⟩, ⟨1, 3, 1822900661168⟩]

def capM6S19N51_87 : List Cap := [⟨4, 5, 291177309651⟩, ⟨2, 5, 600992093279⟩]

def capM6S19N51_88 : List Cap := [⟨4, 5, 228615868903⟩, ⟨3, 5, 417851060768⟩]

def capM6S19N51_89 : List Cap := [⟨4, 5, 3751318295113⟩, ⟨3, 4, 3511505780303⟩, ⟨2, 5, 1590936910981⟩, ⟨1, 5, 5499685638954⟩, ⟨1, 3, 1317606185990⟩, ⟨0, 1, 472669634547⟩]

def capM6S19N51_90 : List Cap := [⟨3, 4, 712956644621⟩, ⟨2, 4, 10832032084150⟩, ⟨2, 3, 27873270355614⟩, ⟨1, 2, 15505506649214⟩, ⟨0, 4, 19250451508331⟩, ⟨0, 3, 21581970183527⟩, ⟨0, 2, 14088655713869⟩]

def capM6S19N51_91 : List Cap := [⟨1, 3, 1705771917854⟩]

def capM6S19N51_92 : List Cap := [⟨3, 5, 11520708874948⟩, ⟨2, 4, 10411676224230⟩, ⟨1, 4, 24017301015997⟩, ⟨1, 2, 3658281696868⟩, ⟨0, 3, 3013481482364⟩]

def capM6S19N51_93 : List Cap := [⟨3, 5, 74784842352⟩, ⟨1, 2, 1255775597885⟩, ⟨0, 3, 2440727220373⟩]

def capM6S19N51_94 : List Cap := [⟨3, 5, 15788116828979⟩, ⟨3, 4, 13602838423283⟩, ⟨2, 4, 13775405052978⟩, ⟨1, 5, 4648742060439⟩, ⟨1, 4, 45227322372807⟩, ⟨1, 3, 25750511038100⟩, ⟨1, 2, 31866451794251⟩, ⟨0, 4, 21168809682943⟩, ⟨0, 3, 8090475281482⟩, ⟨0, 2, 2039059890448⟩]

def capM6S19N51_95 : List Cap := [⟨2, 5, 16713183132585⟩, ⟨2, 4, 1504096000993⟩, ⟨1, 2, 3434827000084⟩]

def capM6S19N51_96 : List Cap := [⟨4, 5, 194761208638⟩, ⟨3, 4, 493936422636⟩, ⟨2, 3, 375781582157⟩, ⟨0, 4, 1773426216244⟩]

def capM6S19N51_97 : List Cap := [⟨4, 5, 6155283466234⟩, ⟨3, 4, 3052240626381⟩, ⟨2, 3, 33163280497004⟩, ⟨0, 4, 15497719947925⟩]

def raw_packetM6S19N51_2 : Packet := (plus (plus (plus (plus (plus (pageBlock 51 6 5 18 (get S6_6 65) (E6_6[65]?.getD []) capM6S19N51_65) (pageBlock 51 6 5 18 (get S6_6 66) (E6_6[66]?.getD []) capM6S19N51_66)) (plus (pageBlock 51 6 5 18 (get S6_6 67) (E6_6[67]?.getD []) capM6S19N51_67) (pageBlock 51 6 5 18 (get S6_6 68) (E6_6[68]?.getD []) capM6S19N51_68))) (plus (plus (pageBlock 51 6 5 18 (get S6_6 69) (E6_6[69]?.getD []) capM6S19N51_69) (pageBlock 51 6 5 18 (get S6_6 70) (E6_6[70]?.getD []) capM6S19N51_70)) (plus (pageBlock 51 6 5 18 (get S6_6 71) (E6_6[71]?.getD []) capM6S19N51_71) (pageBlock 51 6 5 18 (get S6_6 72) (E6_6[72]?.getD []) capM6S19N51_72)))) (plus (plus (plus (pageBlock 51 6 5 18 (get S6_6 73) (E6_6[73]?.getD []) capM6S19N51_73) (pageBlock 51 6 5 18 (get S6_6 74) (E6_6[74]?.getD []) capM6S19N51_74)) (plus (pageBlock 51 6 5 18 (get S6_6 75) (E6_6[75]?.getD []) capM6S19N51_75) (pageBlock 51 6 5 18 (get S6_6 77) (E6_6[77]?.getD []) capM6S19N51_77))) (plus (plus (pageBlock 51 6 5 18 (get S6_6 78) (E6_6[78]?.getD []) capM6S19N51_78) (pageBlock 51 6 5 18 (get S6_6 79) (E6_6[79]?.getD []) capM6S19N51_79)) (plus (pageBlock 51 6 5 18 (get S6_6 80) (E6_6[80]?.getD []) capM6S19N51_80) (pageBlock 51 6 5 18 (get S6_6 81) (E6_6[81]?.getD []) capM6S19N51_81))))) (plus (plus (plus (plus (pageBlock 51 6 5 18 (get S6_6 82) (E6_6[82]?.getD []) capM6S19N51_82) (pageBlock 51 6 5 18 (get S6_6 83) (E6_6[83]?.getD []) capM6S19N51_83)) (plus (pageBlock 51 6 5 18 (get S6_6 84) (E6_6[84]?.getD []) capM6S19N51_84) (pageBlock 51 6 5 18 (get S6_6 85) (E6_6[85]?.getD []) capM6S19N51_85))) (plus (plus (pageBlock 51 6 5 18 (get S6_6 86) (E6_6[86]?.getD []) capM6S19N51_86) (pageBlock 51 6 5 18 (get S6_6 87) (E6_6[87]?.getD []) capM6S19N51_87)) (plus (pageBlock 51 6 5 18 (get S6_6 88) (E6_6[88]?.getD []) capM6S19N51_88) (pageBlock 51 6 5 18 (get S6_6 89) (E6_6[89]?.getD []) capM6S19N51_89)))) (plus (plus (plus (pageBlock 51 6 5 18 (get S6_6 90) (E6_6[90]?.getD []) capM6S19N51_90) (pageBlock 51 6 5 18 (get S6_6 91) (E6_6[91]?.getD []) capM6S19N51_91)) (plus (pageBlock 51 6 5 18 (get S6_6 92) (E6_6[92]?.getD []) capM6S19N51_92) (pageBlock 51 6 5 18 (get S6_6 93) (E6_6[93]?.getD []) capM6S19N51_93))) (plus (plus (pageBlock 51 6 5 18 (get S6_6 94) (E6_6[94]?.getD []) capM6S19N51_94) (pageBlock 51 6 5 18 (get S6_6 95) (E6_6[95]?.getD []) capM6S19N51_95)) (plus (pageBlock 51 6 5 18 (get S6_6 96) (E6_6[96]?.getD []) capM6S19N51_96) (pageBlock 51 6 5 18 (get S6_6 97) (E6_6[97]?.getD []) capM6S19N51_97))))))

def packetM6S19N51_2 : Packet := fromPair (eval% toPair (raw_packetM6S19N51_2))

theorem negM6S19N51_2 {A : Mat 51} (h : Avoiding 5 18 A) :
    Nonpos (freq A 7 S6_7) packetM6S19N51_2 := by
  have eq : raw_packetM6S19N51_2 = packetM6S19N51_2 := by decide +kernel
  rw [←eq]
  exact (Nonpos.plus (Nonpos.plus (Nonpos.plus (Nonpos.plus (Nonpos.plus (pages_ok h V6_6 (i:=65) (by decide) (l:=capM6S19N51_65) (by decide))
    (pages_ok h V6_6 (i:=66) (by decide) (l:=capM6S19N51_66) (by decide)))
    (Nonpos.plus (pages_ok h V6_6 (i:=67) (by decide) (l:=capM6S19N51_67) (by decide))
    (pages_ok h V6_6 (i:=68) (by decide) (l:=capM6S19N51_68) (by decide))))
    (Nonpos.plus (Nonpos.plus (pages_ok h V6_6 (i:=69) (by decide) (l:=capM6S19N51_69) (by decide))
    (pages_ok h V6_6 (i:=70) (by decide) (l:=capM6S19N51_70) (by decide)))
    (Nonpos.plus (pages_ok h V6_6 (i:=71) (by decide) (l:=capM6S19N51_71) (by decide))
    (pages_ok h V6_6 (i:=72) (by decide) (l:=capM6S19N51_72) (by decide)))))
    (Nonpos.plus (Nonpos.plus (Nonpos.plus (pages_ok h V6_6 (i:=73) (by decide) (l:=capM6S19N51_73) (by decide))
    (pages_ok h V6_6 (i:=74) (by decide) (l:=capM6S19N51_74) (by decide)))
    (Nonpos.plus (pages_ok h V6_6 (i:=75) (by decide) (l:=capM6S19N51_75) (by decide))
    (pages_ok h V6_6 (i:=77) (by decide) (l:=capM6S19N51_77) (by decide))))
    (Nonpos.plus (Nonpos.plus (pages_ok h V6_6 (i:=78) (by decide) (l:=capM6S19N51_78) (by decide))
    (pages_ok h V6_6 (i:=79) (by decide) (l:=capM6S19N51_79) (by decide)))
    (Nonpos.plus (pages_ok h V6_6 (i:=80) (by decide) (l:=capM6S19N51_80) (by decide))
    (pages_ok h V6_6 (i:=81) (by decide) (l:=capM6S19N51_81) (by decide))))))
    (Nonpos.plus (Nonpos.plus (Nonpos.plus (Nonpos.plus (pages_ok h V6_6 (i:=82) (by decide) (l:=capM6S19N51_82) (by decide))
    (pages_ok h V6_6 (i:=83) (by decide) (l:=capM6S19N51_83) (by decide)))
    (Nonpos.plus (pages_ok h V6_6 (i:=84) (by decide) (l:=capM6S19N51_84) (by decide))
    (pages_ok h V6_6 (i:=85) (by decide) (l:=capM6S19N51_85) (by decide))))
    (Nonpos.plus (Nonpos.plus (pages_ok h V6_6 (i:=86) (by decide) (l:=capM6S19N51_86) (by decide))
    (pages_ok h V6_6 (i:=87) (by decide) (l:=capM6S19N51_87) (by decide)))
    (Nonpos.plus (pages_ok h V6_6 (i:=88) (by decide) (l:=capM6S19N51_88) (by decide))
    (pages_ok h V6_6 (i:=89) (by decide) (l:=capM6S19N51_89) (by decide)))))
    (Nonpos.plus (Nonpos.plus (Nonpos.plus (pages_ok h V6_6 (i:=90) (by decide) (l:=capM6S19N51_90) (by decide))
    (pages_ok h V6_6 (i:=91) (by decide) (l:=capM6S19N51_91) (by decide)))
    (Nonpos.plus (pages_ok h V6_6 (i:=92) (by decide) (l:=capM6S19N51_92) (by decide))
    (pages_ok h V6_6 (i:=93) (by decide) (l:=capM6S19N51_93) (by decide))))
    (Nonpos.plus (Nonpos.plus (pages_ok h V6_6 (i:=94) (by decide) (l:=capM6S19N51_94) (by decide))
    (pages_ok h V6_6 (i:=95) (by decide) (l:=capM6S19N51_95) (by decide)))
    (Nonpos.plus (pages_ok h V6_6 (i:=96) (by decide) (l:=capM6S19N51_96) (by decide))
    (pages_ok h V6_6 (i:=97) (by decide) (l:=capM6S19N51_97) (by decide)))))))

end LeapsInBounds.Proofs.BookRamseyMore.Flags
