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

def cap35_77 : List Cap := [⟨4, 6, 91443779668⟩, ⟨1, 6, 115023212948⟩, ⟨2, 6, 189351199344⟩, ⟨3, 4, 2360948136861⟩]

def cap35_78 : List Cap := [⟨0, 5, 311660607094⟩, ⟨1, 6, 353896327621⟩, ⟨0, 1, 3491699272767⟩]

def cap35_79 : List Cap := [⟨4, 5, 1700807136⟩, ⟨0, 6, 261168734290⟩, ⟨3, 6, 676227760109⟩]

def cap35_80 : List Cap := [⟨0, 5, 3414131228376⟩, ⟨1, 3, 7251766801738⟩, ⟨4, 5, 14341652383192⟩]

def cap35_81 : List Cap := [⟨4, 5, 8365109284996⟩]

def cap35_82 : List Cap := [⟨3, 4, 620535974699⟩, ⟨5, 6, 537803679613⟩, ⟨0, 1, 582035637080⟩, ⟨1, 4, 4490918323662⟩]

def cap35_83 : List Cap := [⟨3, 6, 3710224524⟩, ⟨5, 6, 130387612562⟩, ⟨1, 4, 146505485549⟩, ⟨0, 3, 807612771997⟩, ⟨2, 4, 1061436651733⟩]

def cap35_84 : List Cap := [⟨0, 1, 160018196304⟩, ⟨1, 5, 291949770878⟩, ⟨2, 5, 1373768302744⟩]

def cap35_85 : List Cap := [⟨3, 4, 194495039855⟩, ⟨4, 5, 312947799922⟩, ⟨0, 1, 371445246074⟩, ⟨1, 4, 2647039509934⟩, ⟨5, 6, 851730923881⟩]

def cap35_87 : List Cap := [⟨3, 4, 561321908141⟩, ⟨1, 4, 3269082341771⟩]

def cap35_88 : List Cap := [⟨0, 6, 60940210630⟩, ⟨0, 1, 136359121774⟩, ⟨4, 5, 391923616281⟩, ⟨0, 5, 4505590130170⟩]

def cap35_89 : List Cap := [⟨5, 6, 23686565072⟩]

def cap35_90 : List Cap := [⟨5, 6, 328461677834⟩, ⟨2, 3, 1497307507336⟩, ⟨2, 4, 2046689444011⟩]

def cap35_91 : List Cap := [⟨5, 6, 93775110603⟩, ⟨0, 6, 1748951156332⟩]

def cap35_92 : List Cap := [⟨4, 6, 1580027017745⟩, ⟨3, 4, 3292624750861⟩, ⟨0, 6, 8496600490512⟩]

def cap35_93 : List Cap := [⟨3, 4, 9210752097⟩]

def cap35_95 : List Cap := [⟨5, 6, 67523079056⟩]

def cap35_97 : List Cap := [⟨5, 6, 22131262538⟩, ⟨2, 4, 21370964968⟩]

def cap35_98 : List Cap := [⟨2, 4, 756312401368⟩, ⟨3, 4, 4896335924828⟩, ⟨1, 3, 6106033361434⟩, ⟨1, 4, 9047936856937⟩]

def cap35_99 : List Cap := [⟨0, 2, 54060587463⟩, ⟨3, 5, 277029389816⟩, ⟨1, 4, 396925790736⟩, ⟨2, 4, 4264517381791⟩, ⟨0, 4, 5164054105736⟩]

def cap35_101 : List Cap := [⟨5, 6, 372471447089⟩]

def cap35_103 : List Cap := [⟨2, 6, 26043688774⟩, ⟨4, 6, 114927257137⟩]

def cap35_104 : List Cap := [⟨0, 1, 15506638400⟩]

def cap35_105 : List Cap := [⟨3, 4, 28579818862⟩]

def cap35_106 : List Cap := [⟨0, 6, 141588843176⟩]

def cap35_107 : List Cap := [⟨3, 4, 34369832217⟩, ⟨5, 6, 68359944801⟩]

def cap35_108 : List Cap := [⟨3, 4, 10815166404⟩]

def cap35_109 : List Cap := [⟨5, 6, 184584869296⟩, ⟨2, 4, 754373111136⟩, ⟨3, 4, 1057982538580⟩, ⟨0, 3, 1550268960185⟩, ⟨0, 6, 3840417563973⟩, ⟨1, 4, 6671041695215⟩]

def cap35_110 : List Cap := [⟨2, 3, 282095704393⟩, ⟨4, 5, 1224392579841⟩, ⟨1, 4, 1865329972472⟩, ⟨0, 2, 2134467716821⟩, ⟨2, 4, 2153758268258⟩, ⟨0, 4, 6771456265381⟩]

def cap35_111 : List Cap := [⟨2, 4, 385543965030⟩]

def cap35_112 : List Cap := [⟨3, 5, 91624460256⟩, ⟨1, 3, 219652475693⟩, ⟨0, 5, 1633703267087⟩, ⟨1, 2, 10146008756984⟩]

def cap35_115 : List Cap := [⟨0, 1, 127007914⟩, ⟨3, 4, 57758820254⟩]

def raw_packet35_2 : Packet := (plus (plus (plus (plus (plus (pageBlock 35 7 1 15 (get S2_7 77) (E2_7[77]?.getD []) cap35_77) (pageBlock 35 7 1 15 (get S2_7 78) (E2_7[78]?.getD []) cap35_78)) (plus (pageBlock 35 7 1 15 (get S2_7 79) (E2_7[79]?.getD []) cap35_79) (pageBlock 35 7 1 15 (get S2_7 80) (E2_7[80]?.getD []) cap35_80))) (plus (plus (pageBlock 35 7 1 15 (get S2_7 81) (E2_7[81]?.getD []) cap35_81) (pageBlock 35 7 1 15 (get S2_7 82) (E2_7[82]?.getD []) cap35_82)) (plus (pageBlock 35 7 1 15 (get S2_7 83) (E2_7[83]?.getD []) cap35_83) (pageBlock 35 7 1 15 (get S2_7 84) (E2_7[84]?.getD []) cap35_84)))) (plus (plus (plus (pageBlock 35 7 1 15 (get S2_7 85) (E2_7[85]?.getD []) cap35_85) (pageBlock 35 7 1 15 (get S2_7 87) (E2_7[87]?.getD []) cap35_87)) (plus (pageBlock 35 7 1 15 (get S2_7 88) (E2_7[88]?.getD []) cap35_88) (pageBlock 35 7 1 15 (get S2_7 89) (E2_7[89]?.getD []) cap35_89))) (plus (plus (pageBlock 35 7 1 15 (get S2_7 90) (E2_7[90]?.getD []) cap35_90) (pageBlock 35 7 1 15 (get S2_7 91) (E2_7[91]?.getD []) cap35_91)) (plus (pageBlock 35 7 1 15 (get S2_7 92) (E2_7[92]?.getD []) cap35_92) (pageBlock 35 7 1 15 (get S2_7 93) (E2_7[93]?.getD []) cap35_93))))) (plus (plus (plus (plus (pageBlock 35 7 1 15 (get S2_7 95) (E2_7[95]?.getD []) cap35_95) (pageBlock 35 7 1 15 (get S2_7 97) (E2_7[97]?.getD []) cap35_97)) (plus (pageBlock 35 7 1 15 (get S2_7 98) (E2_7[98]?.getD []) cap35_98) (pageBlock 35 7 1 15 (get S2_7 99) (E2_7[99]?.getD []) cap35_99))) (plus (plus (pageBlock 35 7 1 15 (get S2_7 101) (E2_7[101]?.getD []) cap35_101) (pageBlock 35 7 1 15 (get S2_7 103) (E2_7[103]?.getD []) cap35_103)) (plus (pageBlock 35 7 1 15 (get S2_7 104) (E2_7[104]?.getD []) cap35_104) (pageBlock 35 7 1 15 (get S2_7 105) (E2_7[105]?.getD []) cap35_105)))) (plus (plus (plus (pageBlock 35 7 1 15 (get S2_7 106) (E2_7[106]?.getD []) cap35_106) (pageBlock 35 7 1 15 (get S2_7 107) (E2_7[107]?.getD []) cap35_107)) (plus (pageBlock 35 7 1 15 (get S2_7 108) (E2_7[108]?.getD []) cap35_108) (pageBlock 35 7 1 15 (get S2_7 109) (E2_7[109]?.getD []) cap35_109))) (plus (plus (pageBlock 35 7 1 15 (get S2_7 110) (E2_7[110]?.getD []) cap35_110) (pageBlock 35 7 1 15 (get S2_7 111) (E2_7[111]?.getD []) cap35_111)) (plus (pageBlock 35 7 1 15 (get S2_7 112) (E2_7[112]?.getD []) cap35_112) (pageBlock 35 7 1 15 (get S2_7 115) (E2_7[115]?.getD []) cap35_115))))))

def packet35_2 : Packet := fromPair (eval% toPair (raw_packet35_2))

theorem neg35_2 {A : Mat 35} (h : Avoiding 1 15 A) :
    Nonpos (freq A 8 S2_8) packet35_2 := by
  have eq : raw_packet35_2 = packet35_2 := by decide +kernel
  rw [←eq]
  exact (Nonpos.plus (Nonpos.plus (Nonpos.plus (Nonpos.plus (Nonpos.plus (pages_ok h V2_7 (i:=77) (by decide) (l:=cap35_77) (by decide))
    (pages_ok h V2_7 (i:=78) (by decide) (l:=cap35_78) (by decide)))
    (Nonpos.plus (pages_ok h V2_7 (i:=79) (by decide) (l:=cap35_79) (by decide))
    (pages_ok h V2_7 (i:=80) (by decide) (l:=cap35_80) (by decide))))
    (Nonpos.plus (Nonpos.plus (pages_ok h V2_7 (i:=81) (by decide) (l:=cap35_81) (by decide))
    (pages_ok h V2_7 (i:=82) (by decide) (l:=cap35_82) (by decide)))
    (Nonpos.plus (pages_ok h V2_7 (i:=83) (by decide) (l:=cap35_83) (by decide))
    (pages_ok h V2_7 (i:=84) (by decide) (l:=cap35_84) (by decide)))))
    (Nonpos.plus (Nonpos.plus (Nonpos.plus (pages_ok h V2_7 (i:=85) (by decide) (l:=cap35_85) (by decide))
    (pages_ok h V2_7 (i:=87) (by decide) (l:=cap35_87) (by decide)))
    (Nonpos.plus (pages_ok h V2_7 (i:=88) (by decide) (l:=cap35_88) (by decide))
    (pages_ok h V2_7 (i:=89) (by decide) (l:=cap35_89) (by decide))))
    (Nonpos.plus (Nonpos.plus (pages_ok h V2_7 (i:=90) (by decide) (l:=cap35_90) (by decide))
    (pages_ok h V2_7 (i:=91) (by decide) (l:=cap35_91) (by decide)))
    (Nonpos.plus (pages_ok h V2_7 (i:=92) (by decide) (l:=cap35_92) (by decide))
    (pages_ok h V2_7 (i:=93) (by decide) (l:=cap35_93) (by decide))))))
    (Nonpos.plus (Nonpos.plus (Nonpos.plus (Nonpos.plus (pages_ok h V2_7 (i:=95) (by decide) (l:=cap35_95) (by decide))
    (pages_ok h V2_7 (i:=97) (by decide) (l:=cap35_97) (by decide)))
    (Nonpos.plus (pages_ok h V2_7 (i:=98) (by decide) (l:=cap35_98) (by decide))
    (pages_ok h V2_7 (i:=99) (by decide) (l:=cap35_99) (by decide))))
    (Nonpos.plus (Nonpos.plus (pages_ok h V2_7 (i:=101) (by decide) (l:=cap35_101) (by decide))
    (pages_ok h V2_7 (i:=103) (by decide) (l:=cap35_103) (by decide)))
    (Nonpos.plus (pages_ok h V2_7 (i:=104) (by decide) (l:=cap35_104) (by decide))
    (pages_ok h V2_7 (i:=105) (by decide) (l:=cap35_105) (by decide)))))
    (Nonpos.plus (Nonpos.plus (Nonpos.plus (pages_ok h V2_7 (i:=106) (by decide) (l:=cap35_106) (by decide))
    (pages_ok h V2_7 (i:=107) (by decide) (l:=cap35_107) (by decide)))
    (Nonpos.plus (pages_ok h V2_7 (i:=108) (by decide) (l:=cap35_108) (by decide))
    (pages_ok h V2_7 (i:=109) (by decide) (l:=cap35_109) (by decide))))
    (Nonpos.plus (Nonpos.plus (pages_ok h V2_7 (i:=110) (by decide) (l:=cap35_110) (by decide))
    (pages_ok h V2_7 (i:=111) (by decide) (l:=cap35_111) (by decide)))
    (Nonpos.plus (pages_ok h V2_7 (i:=112) (by decide) (l:=cap35_112) (by decide))
    (pages_ok h V2_7 (i:=115) (by decide) (l:=cap35_115) (by decide)))))))

end LeapsInBounds.Proofs.BookRamseyMore.Flags
