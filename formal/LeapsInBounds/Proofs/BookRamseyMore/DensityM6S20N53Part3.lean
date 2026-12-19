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

def capM6S20N53_97 : List Cap := [⟨2, 3, 29414316731616⟩, ⟨0, 4, 18460931661652⟩]

def capM6S20N53_98 : List Cap := [⟨3, 4, 2176000293232⟩, ⟨0, 5, 3174875914960⟩]

def capM6S20N53_99 : List Cap := [⟨4, 5, 87350560855⟩, ⟨3, 4, 110584503110⟩]

def capM6S20N53_100 : List Cap := [⟨3, 5, 1541941668608⟩, ⟨2, 5, 5485745856755⟩, ⟨2, 4, 8575187428307⟩, ⟨0, 2, 4010659840222⟩]

def capM6S20N53_101 : List Cap := [⟨4, 5, 38756163975722⟩, ⟨3, 5, 4298664008637⟩, ⟨2, 3, 19678582736226⟩, ⟨1, 4, 15338376684322⟩, ⟨1, 3, 9696594394428⟩, ⟨0, 1, 6269258916918⟩]

def capM6S20N53_102 : List Cap := [⟨4, 5, 228902577783⟩, ⟨3, 4, 12543980221532⟩, ⟨2, 5, 276232589237⟩, ⟨2, 4, 12104423398231⟩, ⟨1, 2, 4658439608641⟩, ⟨0, 1, 5854091630796⟩]

def capM6S20N53_103 : List Cap := [⟨4, 5, 916853191534⟩, ⟨3, 5, 11782673171826⟩, ⟨3, 4, 13989243579636⟩, ⟨1, 5, 14335437233762⟩, ⟨1, 4, 10035883826333⟩]

def capM6S20N53_104 : List Cap := [⟨3, 5, 17816172422643⟩, ⟨3, 4, 2602030160647⟩, ⟨2, 5, 13012351167824⟩, ⟨2, 3, 24900494588984⟩, ⟨1, 5, 9724216953545⟩, ⟨1, 3, 13851328366912⟩, ⟨1, 2, 345955888848⟩, ⟨0, 5, 4087871730234⟩, ⟨0, 4, 8773916585540⟩]

def capM6S20N53_105 : List Cap := [⟨3, 4, 81274768275553⟩, ⟨2, 4, 142857400102375⟩, ⟨1, 4, 77063805605803⟩, ⟨1, 2, 57642077374949⟩, ⟨0, 5, 9682621082324⟩, ⟨0, 4, 98043747687440⟩, ⟨0, 2, 51549698697650⟩]

def capM6S20N53_106 : List Cap := [⟨3, 4, 30198871813548⟩, ⟨2, 5, 52321560798515⟩, ⟨2, 4, 96881656816890⟩, ⟨1, 5, 1093599957744⟩, ⟨1, 2, 25025439095967⟩, ⟨0, 2, 18215301193131⟩]

def capM6S20N53_108 : List Cap := [⟨2, 5, 16852554350452⟩, ⟨2, 4, 1607234138147⟩, ⟨1, 4, 9974456654907⟩]

def capM6S20N53_109 : List Cap := [⟨2, 3, 5971741537540⟩, ⟨1, 2, 8903305202267⟩, ⟨0, 3, 12661293477465⟩]

def capM6S20N53_111 : List Cap := [⟨0, 4, 2132982469829⟩]

def capM6S20N53_112 : List Cap := [⟨4, 5, 1245453719414⟩, ⟨2, 5, 16815438671980⟩, ⟨1, 2, 14862336752958⟩, ⟨0, 5, 2963100639388⟩, ⟨0, 4, 7350373317005⟩, ⟨0, 2, 51389364208899⟩]

def capM6S20N53_113 : List Cap := [⟨1, 5, 36451755812016⟩, ⟨1, 4, 15001257120556⟩, ⟨1, 2, 4101994868550⟩, ⟨0, 1, 100523461714799⟩]

def capM6S20N53_114 : List Cap := [⟨3, 4, 206288244361⟩]

def capM6S20N53_115 : List Cap := [⟨4, 5, 14355675051685⟩, ⟨3, 4, 14853378196043⟩, ⟨1, 5, 10016591813874⟩, ⟨1, 4, 48509511320341⟩, ⟨0, 1, 1043930929163⟩]

def capM6S20N53_116 : List Cap := [⟨4, 5, 42819229135748⟩, ⟨1, 2, 5938249342474⟩, ⟨0, 5, 86214384074063⟩]

def capM6S20N53_117 : List Cap := [⟨1, 2, 1585146097163⟩]

def capM6S20N53_118 : List Cap := [⟨4, 5, 1435909779286⟩]

def capM6S20N53_119 : List Cap := [⟨3, 5, 3717350683366⟩]

def capM6S20N53_120 : List Cap := [⟨4, 5, 12197963219185⟩, ⟨2, 5, 10494963887118⟩, ⟨2, 3, 15091524401800⟩, ⟨1, 2, 16679444491689⟩, ⟨0, 3, 1773747667800⟩]

def capM6S20N53_121 : List Cap := [⟨3, 5, 8533079350⟩, ⟨2, 3, 40314577188⟩]

def capM6S20N53_122 : List Cap := [⟨2, 3, 3486668450614⟩]

def capM6S20N53_123 : List Cap := [⟨2, 3, 25380493867360⟩, ⟨0, 5, 6321745763835⟩]

def capM6S20N53_124 : List Cap := [⟨3, 5, 26572870178658⟩, ⟨3, 4, 5183308603840⟩, ⟨2, 3, 7859800644728⟩, ⟨1, 2, 15977400227080⟩]

def capM6S20N53_125 : List Cap := [⟨2, 3, 15815937428466⟩, ⟨1, 5, 14130650611679⟩, ⟨1, 4, 12665402049838⟩, ⟨0, 1, 9420592106126⟩]

def capM6S20N53_126 : List Cap := [⟨4, 5, 17993051403241⟩, ⟨3, 5, 4372981636645⟩, ⟨3, 4, 11312766370789⟩, ⟨1, 5, 11003364507841⟩, ⟨1, 4, 18001184314805⟩, ⟨1, 3, 32972116712392⟩, ⟨0, 1, 18057756710880⟩]

def capM6S20N53_127 : List Cap := [⟨3, 5, 51126501060686⟩, ⟨3, 4, 21651939805525⟩, ⟨2, 3, 18168091401243⟩, ⟨1, 4, 31218957592585⟩, ⟨0, 1, 4242870919483⟩]

def capM6S20N53_128 : List Cap := [⟨3, 5, 108411680881⟩, ⟨2, 3, 13457832386858⟩, ⟨1, 4, 6445272809263⟩, ⟨1, 3, 6692690346179⟩]

def capM6S20N53_129 : List Cap := [⟨2, 3, 2420581809471⟩, ⟨1, 5, 4471351541696⟩, ⟨0, 1, 7112396440929⟩]

def capM6S20N53_130 : List Cap := [⟨4, 5, 74450116542984⟩, ⟨3, 4, 12918533352277⟩, ⟨1, 3, 32056281738038⟩, ⟨0, 5, 13032254288932⟩, ⟨0, 4, 13041621509684⟩, ⟨0, 1, 60655107255095⟩]

def raw_packetM6S20N53_3 : Packet := (plus (plus (plus (plus (plus (pageBlock 53 6 5 19 (get S6_6 97) (E6_6[97]?.getD []) capM6S20N53_97) (pageBlock 53 6 5 19 (get S6_6 98) (E6_6[98]?.getD []) capM6S20N53_98)) (plus (pageBlock 53 6 5 19 (get S6_6 99) (E6_6[99]?.getD []) capM6S20N53_99) (pageBlock 53 6 5 19 (get S6_6 100) (E6_6[100]?.getD []) capM6S20N53_100))) (plus (plus (pageBlock 53 6 5 19 (get S6_6 101) (E6_6[101]?.getD []) capM6S20N53_101) (pageBlock 53 6 5 19 (get S6_6 102) (E6_6[102]?.getD []) capM6S20N53_102)) (plus (pageBlock 53 6 5 19 (get S6_6 103) (E6_6[103]?.getD []) capM6S20N53_103) (pageBlock 53 6 5 19 (get S6_6 104) (E6_6[104]?.getD []) capM6S20N53_104)))) (plus (plus (plus (pageBlock 53 6 5 19 (get S6_6 105) (E6_6[105]?.getD []) capM6S20N53_105) (pageBlock 53 6 5 19 (get S6_6 106) (E6_6[106]?.getD []) capM6S20N53_106)) (plus (pageBlock 53 6 5 19 (get S6_6 108) (E6_6[108]?.getD []) capM6S20N53_108) (pageBlock 53 6 5 19 (get S6_6 109) (E6_6[109]?.getD []) capM6S20N53_109))) (plus (plus (pageBlock 53 6 5 19 (get S6_6 111) (E6_6[111]?.getD []) capM6S20N53_111) (pageBlock 53 6 5 19 (get S6_6 112) (E6_6[112]?.getD []) capM6S20N53_112)) (plus (pageBlock 53 6 5 19 (get S6_6 113) (E6_6[113]?.getD []) capM6S20N53_113) (pageBlock 53 6 5 19 (get S6_6 114) (E6_6[114]?.getD []) capM6S20N53_114))))) (plus (plus (plus (plus (pageBlock 53 6 5 19 (get S6_6 115) (E6_6[115]?.getD []) capM6S20N53_115) (pageBlock 53 6 5 19 (get S6_6 116) (E6_6[116]?.getD []) capM6S20N53_116)) (plus (pageBlock 53 6 5 19 (get S6_6 117) (E6_6[117]?.getD []) capM6S20N53_117) (pageBlock 53 6 5 19 (get S6_6 118) (E6_6[118]?.getD []) capM6S20N53_118))) (plus (plus (pageBlock 53 6 5 19 (get S6_6 119) (E6_6[119]?.getD []) capM6S20N53_119) (pageBlock 53 6 5 19 (get S6_6 120) (E6_6[120]?.getD []) capM6S20N53_120)) (plus (pageBlock 53 6 5 19 (get S6_6 121) (E6_6[121]?.getD []) capM6S20N53_121) (pageBlock 53 6 5 19 (get S6_6 122) (E6_6[122]?.getD []) capM6S20N53_122)))) (plus (plus (plus (pageBlock 53 6 5 19 (get S6_6 123) (E6_6[123]?.getD []) capM6S20N53_123) (pageBlock 53 6 5 19 (get S6_6 124) (E6_6[124]?.getD []) capM6S20N53_124)) (plus (pageBlock 53 6 5 19 (get S6_6 125) (E6_6[125]?.getD []) capM6S20N53_125) (pageBlock 53 6 5 19 (get S6_6 126) (E6_6[126]?.getD []) capM6S20N53_126))) (plus (plus (pageBlock 53 6 5 19 (get S6_6 127) (E6_6[127]?.getD []) capM6S20N53_127) (pageBlock 53 6 5 19 (get S6_6 128) (E6_6[128]?.getD []) capM6S20N53_128)) (plus (pageBlock 53 6 5 19 (get S6_6 129) (E6_6[129]?.getD []) capM6S20N53_129) (pageBlock 53 6 5 19 (get S6_6 130) (E6_6[130]?.getD []) capM6S20N53_130))))))

def packetM6S20N53_3 : Packet := fromPair (eval% toPair (raw_packetM6S20N53_3))

theorem negM6S20N53_3 {A : Mat 53} (h : Avoiding 5 19 A) :
    Nonpos (freq A 7 S6_7) packetM6S20N53_3 := by
  have eq : raw_packetM6S20N53_3 = packetM6S20N53_3 := by decide +kernel
  rw [←eq]
  exact (Nonpos.plus (Nonpos.plus (Nonpos.plus (Nonpos.plus (Nonpos.plus (pages_ok h V6_6 (i:=97) (by decide) (l:=capM6S20N53_97) (by decide))
    (pages_ok h V6_6 (i:=98) (by decide) (l:=capM6S20N53_98) (by decide)))
    (Nonpos.plus (pages_ok h V6_6 (i:=99) (by decide) (l:=capM6S20N53_99) (by decide))
    (pages_ok h V6_6 (i:=100) (by decide) (l:=capM6S20N53_100) (by decide))))
    (Nonpos.plus (Nonpos.plus (pages_ok h V6_6 (i:=101) (by decide) (l:=capM6S20N53_101) (by decide))
    (pages_ok h V6_6 (i:=102) (by decide) (l:=capM6S20N53_102) (by decide)))
    (Nonpos.plus (pages_ok h V6_6 (i:=103) (by decide) (l:=capM6S20N53_103) (by decide))
    (pages_ok h V6_6 (i:=104) (by decide) (l:=capM6S20N53_104) (by decide)))))
    (Nonpos.plus (Nonpos.plus (Nonpos.plus (pages_ok h V6_6 (i:=105) (by decide) (l:=capM6S20N53_105) (by decide))
    (pages_ok h V6_6 (i:=106) (by decide) (l:=capM6S20N53_106) (by decide)))
    (Nonpos.plus (pages_ok h V6_6 (i:=108) (by decide) (l:=capM6S20N53_108) (by decide))
    (pages_ok h V6_6 (i:=109) (by decide) (l:=capM6S20N53_109) (by decide))))
    (Nonpos.plus (Nonpos.plus (pages_ok h V6_6 (i:=111) (by decide) (l:=capM6S20N53_111) (by decide))
    (pages_ok h V6_6 (i:=112) (by decide) (l:=capM6S20N53_112) (by decide)))
    (Nonpos.plus (pages_ok h V6_6 (i:=113) (by decide) (l:=capM6S20N53_113) (by decide))
    (pages_ok h V6_6 (i:=114) (by decide) (l:=capM6S20N53_114) (by decide))))))
    (Nonpos.plus (Nonpos.plus (Nonpos.plus (Nonpos.plus (pages_ok h V6_6 (i:=115) (by decide) (l:=capM6S20N53_115) (by decide))
    (pages_ok h V6_6 (i:=116) (by decide) (l:=capM6S20N53_116) (by decide)))
    (Nonpos.plus (pages_ok h V6_6 (i:=117) (by decide) (l:=capM6S20N53_117) (by decide))
    (pages_ok h V6_6 (i:=118) (by decide) (l:=capM6S20N53_118) (by decide))))
    (Nonpos.plus (Nonpos.plus (pages_ok h V6_6 (i:=119) (by decide) (l:=capM6S20N53_119) (by decide))
    (pages_ok h V6_6 (i:=120) (by decide) (l:=capM6S20N53_120) (by decide)))
    (Nonpos.plus (pages_ok h V6_6 (i:=121) (by decide) (l:=capM6S20N53_121) (by decide))
    (pages_ok h V6_6 (i:=122) (by decide) (l:=capM6S20N53_122) (by decide)))))
    (Nonpos.plus (Nonpos.plus (Nonpos.plus (pages_ok h V6_6 (i:=123) (by decide) (l:=capM6S20N53_123) (by decide))
    (pages_ok h V6_6 (i:=124) (by decide) (l:=capM6S20N53_124) (by decide)))
    (Nonpos.plus (pages_ok h V6_6 (i:=125) (by decide) (l:=capM6S20N53_125) (by decide))
    (pages_ok h V6_6 (i:=126) (by decide) (l:=capM6S20N53_126) (by decide))))
    (Nonpos.plus (Nonpos.plus (pages_ok h V6_6 (i:=127) (by decide) (l:=capM6S20N53_127) (by decide))
    (pages_ok h V6_6 (i:=128) (by decide) (l:=capM6S20N53_128) (by decide)))
    (Nonpos.plus (pages_ok h V6_6 (i:=129) (by decide) (l:=capM6S20N53_129) (by decide))
    (pages_ok h V6_6 (i:=130) (by decide) (l:=capM6S20N53_130) (by decide)))))))

end LeapsInBounds.Proofs.BookRamseyMore.Flags
