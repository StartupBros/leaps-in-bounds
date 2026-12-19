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

def capM6S19N51_98 : List Cap := [⟨3, 4, 4289747031888⟩, ⟨2, 3, 2774282503736⟩, ⟨0, 5, 9145458522507⟩]

def capM6S19N51_99 : List Cap := [⟨3, 5, 345735602037⟩, ⟨2, 3, 55815364678⟩]

def capM6S19N51_100 : List Cap := [⟨2, 5, 1630899337546⟩, ⟨2, 4, 1032923843888⟩, ⟨0, 2, 1112389398957⟩]

def capM6S19N51_101 : List Cap := [⟨4, 5, 14659231995461⟩, ⟨2, 3, 14319184514777⟩, ⟨1, 5, 327898887422⟩, ⟨1, 4, 9946033913718⟩, ⟨1, 3, 20075383470391⟩, ⟨0, 1, 2591732619306⟩]

def capM6S19N51_102 : List Cap := [⟨4, 5, 323992493794⟩, ⟨3, 4, 4307314604480⟩, ⟨2, 4, 6184529150837⟩, ⟨1, 2, 5004688550549⟩, ⟨0, 1, 1981925168524⟩]

def capM6S19N51_103 : List Cap := [⟨4, 5, 2194621830409⟩, ⟨3, 5, 1081556809114⟩, ⟨3, 4, 2400286159626⟩, ⟨2, 3, 5547947231758⟩, ⟨1, 4, 5028935045592⟩, ⟨0, 1, 1957170182539⟩]

def capM6S19N51_104 : List Cap := [⟨3, 5, 2921319771322⟩, ⟨2, 4, 1617066010777⟩, ⟨2, 3, 18091051001261⟩, ⟨1, 3, 7903949221846⟩, ⟨0, 5, 4297524414040⟩, ⟨0, 4, 330288470966⟩]

def capM6S19N51_105 : List Cap := [⟨3, 4, 142785941441336⟩, ⟨2, 4, 296547212935906⟩, ⟨1, 5, 17668683356258⟩, ⟨1, 4, 261335356899726⟩, ⟨1, 2, 118126326360247⟩, ⟨0, 5, 29218781511814⟩, ⟨0, 4, 111609169699660⟩, ⟨0, 2, 62533787770035⟩, ⟨0, 1, 26914773229395⟩]

def capM6S19N51_106 : List Cap := [⟨4, 5, 18354334564865⟩, ⟨2, 5, 59424905233374⟩, ⟨1, 5, 25633638594681⟩, ⟨0, 2, 19348284391283⟩]

def capM6S19N51_107 : List Cap := [⟨2, 3, 572312544297⟩]

def capM6S19N51_108 : List Cap := [⟨1, 4, 22721669480780⟩, ⟨1, 3, 9704262975066⟩]

def capM6S19N51_109 : List Cap := [⟨2, 5, 23549007741857⟩, ⟨0, 3, 7745560476916⟩]

def capM6S19N51_110 : List Cap := [⟨2, 4, 220858915486⟩]

def capM6S19N51_112 : List Cap := [⟨4, 5, 15424165459029⟩, ⟨2, 5, 27738308209221⟩, ⟨1, 2, 13037029260013⟩, ⟨0, 5, 6239287845075⟩, ⟨0, 4, 29799800766348⟩, ⟨0, 2, 35804012445565⟩]

def capM6S19N51_113 : List Cap := [⟨1, 2, 467181747806⟩]

def capM6S19N51_115 : List Cap := [⟨3, 4, 6720197058827⟩, ⟨1, 5, 6257897073157⟩, ⟨1, 4, 14848949775072⟩]

def capM6S19N51_116 : List Cap := [⟨4, 5, 26377612308245⟩, ⟨2, 5, 163650941851043⟩, ⟨1, 2, 101957357671330⟩, ⟨0, 5, 56804892973540⟩, ⟨0, 2, 167001407339737⟩]

def capM6S19N51_117 : List Cap := [⟨2, 5, 27424647147897⟩, ⟨1, 2, 1826697255818⟩]

def capM6S19N51_118 : List Cap := [⟨4, 5, 4432518654093⟩, ⟨2, 5, 2388806659133⟩]

def capM6S19N51_119 : List Cap := [⟨4, 5, 1497602881991⟩, ⟨1, 5, 4139067205558⟩]

def capM6S19N51_120 : List Cap := [⟨4, 5, 2286029248098⟩, ⟨2, 5, 16653799691402⟩, ⟨2, 3, 39770240930133⟩, ⟨1, 2, 7108084399631⟩, ⟨0, 5, 2609850608962⟩, ⟨0, 3, 4982089578161⟩]

def capM6S19N51_121 : List Cap := [⟨4, 5, 2624700181803⟩, ⟨2, 3, 329610785587⟩]

def capM6S19N51_122 : List Cap := [⟨2, 3, 9047708241404⟩, ⟨0, 4, 7214745448476⟩]

def capM6S19N51_123 : List Cap := [⟨4, 5, 16967221636360⟩, ⟨3, 5, 4728309545317⟩, ⟨2, 3, 3318170273823⟩]

def capM6S19N51_124 : List Cap := [⟨3, 4, 779906780876⟩, ⟨1, 2, 6219225004967⟩]

def capM6S19N51_125 : List Cap := [⟨1, 5, 4609026580815⟩, ⟨1, 4, 2383492393124⟩, ⟨0, 1, 6463422398551⟩]

def capM6S19N51_126 : List Cap := [⟨4, 5, 6661935414105⟩, ⟨3, 4, 2273682235166⟩, ⟨1, 4, 3211921805555⟩, ⟨1, 3, 21191441959976⟩, ⟨0, 1, 8686799128062⟩]

def capM6S19N51_127 : List Cap := [⟨3, 5, 20328403848389⟩, ⟨3, 4, 16948397578627⟩, ⟨2, 3, 5260365059812⟩, ⟨1, 4, 5708491552084⟩]

def capM6S19N51_128 : List Cap := [⟨4, 5, 3403113145791⟩, ⟨2, 3, 5953830045561⟩, ⟨0, 1, 475736189468⟩]

def capM6S19N51_129 : List Cap := [⟨4, 5, 8898804504018⟩, ⟨2, 3, 11820269998526⟩, ⟨1, 3, 6918820492174⟩, ⟨0, 1, 2050997109425⟩]

def capM6S19N51_130 : List Cap := [⟨4, 5, 27135417654256⟩, ⟨1, 5, 8122821418506⟩, ⟨1, 4, 34614424875005⟩, ⟨0, 5, 3759450008032⟩, ⟨0, 3, 8034647334022⟩, ⟨0, 1, 12969561970770⟩]

def capM6S19N51_131 : List Cap := [⟨4, 5, 5903442645773⟩, ⟨0, 1, 1660183840046⟩]

def raw_packetM6S19N51_3 : Packet := (plus (plus (plus (plus (plus (pageBlock 51 6 5 18 (get S6_6 98) (E6_6[98]?.getD []) capM6S19N51_98) (pageBlock 51 6 5 18 (get S6_6 99) (E6_6[99]?.getD []) capM6S19N51_99)) (plus (pageBlock 51 6 5 18 (get S6_6 100) (E6_6[100]?.getD []) capM6S19N51_100) (pageBlock 51 6 5 18 (get S6_6 101) (E6_6[101]?.getD []) capM6S19N51_101))) (plus (plus (pageBlock 51 6 5 18 (get S6_6 102) (E6_6[102]?.getD []) capM6S19N51_102) (pageBlock 51 6 5 18 (get S6_6 103) (E6_6[103]?.getD []) capM6S19N51_103)) (plus (pageBlock 51 6 5 18 (get S6_6 104) (E6_6[104]?.getD []) capM6S19N51_104) (pageBlock 51 6 5 18 (get S6_6 105) (E6_6[105]?.getD []) capM6S19N51_105)))) (plus (plus (plus (pageBlock 51 6 5 18 (get S6_6 106) (E6_6[106]?.getD []) capM6S19N51_106) (pageBlock 51 6 5 18 (get S6_6 107) (E6_6[107]?.getD []) capM6S19N51_107)) (plus (pageBlock 51 6 5 18 (get S6_6 108) (E6_6[108]?.getD []) capM6S19N51_108) (pageBlock 51 6 5 18 (get S6_6 109) (E6_6[109]?.getD []) capM6S19N51_109))) (plus (plus (pageBlock 51 6 5 18 (get S6_6 110) (E6_6[110]?.getD []) capM6S19N51_110) (pageBlock 51 6 5 18 (get S6_6 112) (E6_6[112]?.getD []) capM6S19N51_112)) (plus (pageBlock 51 6 5 18 (get S6_6 113) (E6_6[113]?.getD []) capM6S19N51_113) (pageBlock 51 6 5 18 (get S6_6 115) (E6_6[115]?.getD []) capM6S19N51_115))))) (plus (plus (plus (plus (pageBlock 51 6 5 18 (get S6_6 116) (E6_6[116]?.getD []) capM6S19N51_116) (pageBlock 51 6 5 18 (get S6_6 117) (E6_6[117]?.getD []) capM6S19N51_117)) (plus (pageBlock 51 6 5 18 (get S6_6 118) (E6_6[118]?.getD []) capM6S19N51_118) (pageBlock 51 6 5 18 (get S6_6 119) (E6_6[119]?.getD []) capM6S19N51_119))) (plus (plus (pageBlock 51 6 5 18 (get S6_6 120) (E6_6[120]?.getD []) capM6S19N51_120) (pageBlock 51 6 5 18 (get S6_6 121) (E6_6[121]?.getD []) capM6S19N51_121)) (plus (pageBlock 51 6 5 18 (get S6_6 122) (E6_6[122]?.getD []) capM6S19N51_122) (pageBlock 51 6 5 18 (get S6_6 123) (E6_6[123]?.getD []) capM6S19N51_123)))) (plus (plus (plus (pageBlock 51 6 5 18 (get S6_6 124) (E6_6[124]?.getD []) capM6S19N51_124) (pageBlock 51 6 5 18 (get S6_6 125) (E6_6[125]?.getD []) capM6S19N51_125)) (plus (pageBlock 51 6 5 18 (get S6_6 126) (E6_6[126]?.getD []) capM6S19N51_126) (pageBlock 51 6 5 18 (get S6_6 127) (E6_6[127]?.getD []) capM6S19N51_127))) (plus (plus (pageBlock 51 6 5 18 (get S6_6 128) (E6_6[128]?.getD []) capM6S19N51_128) (pageBlock 51 6 5 18 (get S6_6 129) (E6_6[129]?.getD []) capM6S19N51_129)) (plus (pageBlock 51 6 5 18 (get S6_6 130) (E6_6[130]?.getD []) capM6S19N51_130) (pageBlock 51 6 5 18 (get S6_6 131) (E6_6[131]?.getD []) capM6S19N51_131))))))

def packetM6S19N51_3 : Packet := fromPair (eval% toPair (raw_packetM6S19N51_3))

theorem negM6S19N51_3 {A : Mat 51} (h : Avoiding 5 18 A) :
    Nonpos (freq A 7 S6_7) packetM6S19N51_3 := by
  have eq : raw_packetM6S19N51_3 = packetM6S19N51_3 := by decide +kernel
  rw [←eq]
  exact (Nonpos.plus (Nonpos.plus (Nonpos.plus (Nonpos.plus (Nonpos.plus (pages_ok h V6_6 (i:=98) (by decide) (l:=capM6S19N51_98) (by decide))
    (pages_ok h V6_6 (i:=99) (by decide) (l:=capM6S19N51_99) (by decide)))
    (Nonpos.plus (pages_ok h V6_6 (i:=100) (by decide) (l:=capM6S19N51_100) (by decide))
    (pages_ok h V6_6 (i:=101) (by decide) (l:=capM6S19N51_101) (by decide))))
    (Nonpos.plus (Nonpos.plus (pages_ok h V6_6 (i:=102) (by decide) (l:=capM6S19N51_102) (by decide))
    (pages_ok h V6_6 (i:=103) (by decide) (l:=capM6S19N51_103) (by decide)))
    (Nonpos.plus (pages_ok h V6_6 (i:=104) (by decide) (l:=capM6S19N51_104) (by decide))
    (pages_ok h V6_6 (i:=105) (by decide) (l:=capM6S19N51_105) (by decide)))))
    (Nonpos.plus (Nonpos.plus (Nonpos.plus (pages_ok h V6_6 (i:=106) (by decide) (l:=capM6S19N51_106) (by decide))
    (pages_ok h V6_6 (i:=107) (by decide) (l:=capM6S19N51_107) (by decide)))
    (Nonpos.plus (pages_ok h V6_6 (i:=108) (by decide) (l:=capM6S19N51_108) (by decide))
    (pages_ok h V6_6 (i:=109) (by decide) (l:=capM6S19N51_109) (by decide))))
    (Nonpos.plus (Nonpos.plus (pages_ok h V6_6 (i:=110) (by decide) (l:=capM6S19N51_110) (by decide))
    (pages_ok h V6_6 (i:=112) (by decide) (l:=capM6S19N51_112) (by decide)))
    (Nonpos.plus (pages_ok h V6_6 (i:=113) (by decide) (l:=capM6S19N51_113) (by decide))
    (pages_ok h V6_6 (i:=115) (by decide) (l:=capM6S19N51_115) (by decide))))))
    (Nonpos.plus (Nonpos.plus (Nonpos.plus (Nonpos.plus (pages_ok h V6_6 (i:=116) (by decide) (l:=capM6S19N51_116) (by decide))
    (pages_ok h V6_6 (i:=117) (by decide) (l:=capM6S19N51_117) (by decide)))
    (Nonpos.plus (pages_ok h V6_6 (i:=118) (by decide) (l:=capM6S19N51_118) (by decide))
    (pages_ok h V6_6 (i:=119) (by decide) (l:=capM6S19N51_119) (by decide))))
    (Nonpos.plus (Nonpos.plus (pages_ok h V6_6 (i:=120) (by decide) (l:=capM6S19N51_120) (by decide))
    (pages_ok h V6_6 (i:=121) (by decide) (l:=capM6S19N51_121) (by decide)))
    (Nonpos.plus (pages_ok h V6_6 (i:=122) (by decide) (l:=capM6S19N51_122) (by decide))
    (pages_ok h V6_6 (i:=123) (by decide) (l:=capM6S19N51_123) (by decide)))))
    (Nonpos.plus (Nonpos.plus (Nonpos.plus (pages_ok h V6_6 (i:=124) (by decide) (l:=capM6S19N51_124) (by decide))
    (pages_ok h V6_6 (i:=125) (by decide) (l:=capM6S19N51_125) (by decide)))
    (Nonpos.plus (pages_ok h V6_6 (i:=126) (by decide) (l:=capM6S19N51_126) (by decide))
    (pages_ok h V6_6 (i:=127) (by decide) (l:=capM6S19N51_127) (by decide))))
    (Nonpos.plus (Nonpos.plus (pages_ok h V6_6 (i:=128) (by decide) (l:=capM6S19N51_128) (by decide))
    (pages_ok h V6_6 (i:=129) (by decide) (l:=capM6S19N51_129) (by decide)))
    (Nonpos.plus (pages_ok h V6_6 (i:=130) (by decide) (l:=capM6S19N51_130) (by decide))
    (pages_ok h V6_6 (i:=131) (by decide) (l:=capM6S19N51_131) (by decide)))))))

end LeapsInBounds.Proofs.BookRamseyMore.Flags
