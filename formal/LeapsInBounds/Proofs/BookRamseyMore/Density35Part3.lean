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

def cap35_116 : List Cap := [⟨2, 6, 58657109935⟩, ⟨4, 5, 273387820423⟩, ⟨0, 1, 170156711076⟩]

def cap35_117 : List Cap := [⟨3, 4, 458950123627⟩, ⟨2, 4, 1375060341663⟩]

def cap35_118 : List Cap := [⟨0, 1, 451069440478⟩]

def cap35_119 : List Cap := [⟨1, 2, 136960487339⟩, ⟨0, 1, 278717534610⟩]

def cap35_120 : List Cap := [⟨3, 6, 43373977125⟩, ⟨2, 3, 153445791380⟩, ⟨1, 4, 172909419023⟩, ⟨1, 6, 1691704496282⟩]

def cap35_121 : List Cap := [⟨5, 6, 187458819045⟩, ⟨2, 3, 777409452745⟩, ⟨3, 4, 3026167033825⟩]

def cap35_122 : List Cap := [⟨3, 6, 536992754066⟩, ⟨4, 5, 956755763642⟩, ⟨0, 5, 1190340869294⟩, ⟨0, 1, 1194910944048⟩, ⟨2, 6, 1256852917765⟩, ⟨1, 5, 6106908098135⟩]

def cap35_123 : List Cap := [⟨5, 6, 7428955807⟩, ⟨0, 6, 183497293828⟩, ⟨0, 2, 517088345714⟩, ⟨4, 5, 539288623636⟩, ⟨2, 6, 2040423186194⟩]

def cap35_124 : List Cap := [⟨1, 2, 98078459947⟩, ⟨4, 6, 650720069747⟩, ⟨3, 4, 621770788143⟩, ⟨3, 5, 2089423044348⟩, ⟨2, 5, 2078583443240⟩, ⟨0, 6, 5655108039977⟩]

def cap35_125 : List Cap := [⟨5, 6, 156382519806⟩, ⟨3, 4, 202265441834⟩, ⟨1, 2, 407814929821⟩, ⟨0, 6, 1346310598022⟩, ⟨2, 4, 3302881664351⟩]

def cap35_126 : List Cap := [⟨4, 5, 229751768722⟩, ⟨3, 6, 901601043687⟩, ⟨2, 5, 2420106181301⟩, ⟨1, 6, 3851480032581⟩]

def cap35_127 : List Cap := [⟨0, 6, 2822009259506⟩, ⟨2, 3, 5831372458883⟩, ⟨3, 4, 6827850815108⟩, ⟨5, 6, 18087959511398⟩, ⟨2, 6, 116967018739021⟩]

def cap35_129 : List Cap := [⟨1, 2, 125391927965⟩, ⟨5, 6, 286813890371⟩]

def cap35_131 : List Cap := [⟨0, 3, 46512605620⟩, ⟨1, 4, 454373504215⟩]

def cap35_132 : List Cap := [⟨1, 4, 69234125018⟩]

def cap35_136 : List Cap := [⟨2, 4, 661076798540⟩, ⟨5, 6, 789968381803⟩]

def cap35_138 : List Cap := [⟨1, 5, 283474249929⟩, ⟨3, 4, 728847620857⟩, ⟨5, 6, 1033669770704⟩, ⟨1, 3, 2038217472295⟩]

def cap35_140 : List Cap := [⟨3, 5, 994386463878⟩, ⟨4, 6, 1544074896539⟩]

def cap35_141 : List Cap := [⟨2, 4, 2201558723405⟩, ⟨4, 5, 1326120694698⟩, ⟨0, 3, 3250162895318⟩, ⟨1, 2, 4189744701702⟩, ⟨2, 3, 22698293880055⟩]

def cap35_143 : List Cap := [⟨4, 5, 13915834073⟩, ⟨2, 3, 415803735723⟩, ⟨0, 1, 383264992243⟩]

def cap35_144 : List Cap := [⟨2, 4, 468355104566⟩, ⟨3, 4, 518768571760⟩, ⟨0, 1, 894656163129⟩, ⟨1, 4, 4704924967212⟩, ⟨5, 6, 2229335411204⟩]

def cap35_145 : List Cap := [⟨5, 6, 181027458562⟩, ⟨0, 4, 110868083627⟩]

def cap35_146 : List Cap := [⟨2, 4, 156361779347⟩, ⟨0, 1, 580049420679⟩, ⟨5, 6, 714117747470⟩]

def cap35_147 : List Cap := [⟨3, 4, 398876819497⟩, ⟨0, 1, 397196472019⟩]

def cap35_148 : List Cap := [⟨2, 3, 489615286521⟩, ⟨1, 4, 3212093695988⟩, ⟨2, 6, 2362353975372⟩]

def cap35_149 : List Cap := [⟨5, 6, 251805128001⟩]

def cap35_150 : List Cap := [⟨4, 6, 246476349599⟩, ⟨0, 5, 703625072549⟩, ⟨0, 4, 786556960710⟩, ⟨1, 4, 3399211777986⟩, ⟨2, 3, 4424187075124⟩]

def cap35_151 : List Cap := [⟨4, 5, 466749492252⟩, ⟨0, 1, 522243224507⟩]

def cap35_152 : List Cap := [⟨5, 6, 328491680721⟩, ⟨2, 3, 1956597956442⟩]

def cap35_153 : List Cap := [⟨1, 5, 696690104783⟩, ⟨4, 5, 6850850736998⟩, ⟨0, 5, 4942363790283⟩, ⟨3, 6, 14429018775805⟩]

def cap35_154 : List Cap := [⟨1, 2, 33916720380⟩, ⟨5, 6, 204622173937⟩]

def cap35_155 : List Cap := [⟨1, 4, 9224711826⟩]

def raw_packet35_3 : Packet := (plus (plus (plus (plus (plus (pageBlock 35 7 1 15 (get S2_7 116) (E2_7[116]?.getD []) cap35_116) (pageBlock 35 7 1 15 (get S2_7 117) (E2_7[117]?.getD []) cap35_117)) (plus (pageBlock 35 7 1 15 (get S2_7 118) (E2_7[118]?.getD []) cap35_118) (pageBlock 35 7 1 15 (get S2_7 119) (E2_7[119]?.getD []) cap35_119))) (plus (plus (pageBlock 35 7 1 15 (get S2_7 120) (E2_7[120]?.getD []) cap35_120) (pageBlock 35 7 1 15 (get S2_7 121) (E2_7[121]?.getD []) cap35_121)) (plus (pageBlock 35 7 1 15 (get S2_7 122) (E2_7[122]?.getD []) cap35_122) (pageBlock 35 7 1 15 (get S2_7 123) (E2_7[123]?.getD []) cap35_123)))) (plus (plus (plus (pageBlock 35 7 1 15 (get S2_7 124) (E2_7[124]?.getD []) cap35_124) (pageBlock 35 7 1 15 (get S2_7 125) (E2_7[125]?.getD []) cap35_125)) (plus (pageBlock 35 7 1 15 (get S2_7 126) (E2_7[126]?.getD []) cap35_126) (pageBlock 35 7 1 15 (get S2_7 127) (E2_7[127]?.getD []) cap35_127))) (plus (plus (pageBlock 35 7 1 15 (get S2_7 129) (E2_7[129]?.getD []) cap35_129) (pageBlock 35 7 1 15 (get S2_7 131) (E2_7[131]?.getD []) cap35_131)) (plus (pageBlock 35 7 1 15 (get S2_7 132) (E2_7[132]?.getD []) cap35_132) (pageBlock 35 7 1 15 (get S2_7 136) (E2_7[136]?.getD []) cap35_136))))) (plus (plus (plus (plus (pageBlock 35 7 1 15 (get S2_7 138) (E2_7[138]?.getD []) cap35_138) (pageBlock 35 7 1 15 (get S2_7 140) (E2_7[140]?.getD []) cap35_140)) (plus (pageBlock 35 7 1 15 (get S2_7 141) (E2_7[141]?.getD []) cap35_141) (pageBlock 35 7 1 15 (get S2_7 143) (E2_7[143]?.getD []) cap35_143))) (plus (plus (pageBlock 35 7 1 15 (get S2_7 144) (E2_7[144]?.getD []) cap35_144) (pageBlock 35 7 1 15 (get S2_7 145) (E2_7[145]?.getD []) cap35_145)) (plus (pageBlock 35 7 1 15 (get S2_7 146) (E2_7[146]?.getD []) cap35_146) (pageBlock 35 7 1 15 (get S2_7 147) (E2_7[147]?.getD []) cap35_147)))) (plus (plus (plus (pageBlock 35 7 1 15 (get S2_7 148) (E2_7[148]?.getD []) cap35_148) (pageBlock 35 7 1 15 (get S2_7 149) (E2_7[149]?.getD []) cap35_149)) (plus (pageBlock 35 7 1 15 (get S2_7 150) (E2_7[150]?.getD []) cap35_150) (pageBlock 35 7 1 15 (get S2_7 151) (E2_7[151]?.getD []) cap35_151))) (plus (plus (pageBlock 35 7 1 15 (get S2_7 152) (E2_7[152]?.getD []) cap35_152) (pageBlock 35 7 1 15 (get S2_7 153) (E2_7[153]?.getD []) cap35_153)) (plus (pageBlock 35 7 1 15 (get S2_7 154) (E2_7[154]?.getD []) cap35_154) (pageBlock 35 7 1 15 (get S2_7 155) (E2_7[155]?.getD []) cap35_155))))))

def packet35_3 : Packet := fromPair (eval% toPair (raw_packet35_3))

theorem neg35_3 {A : Mat 35} (h : Avoiding 1 15 A) :
    Nonpos (freq A 8 S2_8) packet35_3 := by
  have eq : raw_packet35_3 = packet35_3 := by decide +kernel
  rw [←eq]
  exact (Nonpos.plus (Nonpos.plus (Nonpos.plus (Nonpos.plus (Nonpos.plus (pages_ok h V2_7 (i:=116) (by decide) (l:=cap35_116) (by decide))
    (pages_ok h V2_7 (i:=117) (by decide) (l:=cap35_117) (by decide)))
    (Nonpos.plus (pages_ok h V2_7 (i:=118) (by decide) (l:=cap35_118) (by decide))
    (pages_ok h V2_7 (i:=119) (by decide) (l:=cap35_119) (by decide))))
    (Nonpos.plus (Nonpos.plus (pages_ok h V2_7 (i:=120) (by decide) (l:=cap35_120) (by decide))
    (pages_ok h V2_7 (i:=121) (by decide) (l:=cap35_121) (by decide)))
    (Nonpos.plus (pages_ok h V2_7 (i:=122) (by decide) (l:=cap35_122) (by decide))
    (pages_ok h V2_7 (i:=123) (by decide) (l:=cap35_123) (by decide)))))
    (Nonpos.plus (Nonpos.plus (Nonpos.plus (pages_ok h V2_7 (i:=124) (by decide) (l:=cap35_124) (by decide))
    (pages_ok h V2_7 (i:=125) (by decide) (l:=cap35_125) (by decide)))
    (Nonpos.plus (pages_ok h V2_7 (i:=126) (by decide) (l:=cap35_126) (by decide))
    (pages_ok h V2_7 (i:=127) (by decide) (l:=cap35_127) (by decide))))
    (Nonpos.plus (Nonpos.plus (pages_ok h V2_7 (i:=129) (by decide) (l:=cap35_129) (by decide))
    (pages_ok h V2_7 (i:=131) (by decide) (l:=cap35_131) (by decide)))
    (Nonpos.plus (pages_ok h V2_7 (i:=132) (by decide) (l:=cap35_132) (by decide))
    (pages_ok h V2_7 (i:=136) (by decide) (l:=cap35_136) (by decide))))))
    (Nonpos.plus (Nonpos.plus (Nonpos.plus (Nonpos.plus (pages_ok h V2_7 (i:=138) (by decide) (l:=cap35_138) (by decide))
    (pages_ok h V2_7 (i:=140) (by decide) (l:=cap35_140) (by decide)))
    (Nonpos.plus (pages_ok h V2_7 (i:=141) (by decide) (l:=cap35_141) (by decide))
    (pages_ok h V2_7 (i:=143) (by decide) (l:=cap35_143) (by decide))))
    (Nonpos.plus (Nonpos.plus (pages_ok h V2_7 (i:=144) (by decide) (l:=cap35_144) (by decide))
    (pages_ok h V2_7 (i:=145) (by decide) (l:=cap35_145) (by decide)))
    (Nonpos.plus (pages_ok h V2_7 (i:=146) (by decide) (l:=cap35_146) (by decide))
    (pages_ok h V2_7 (i:=147) (by decide) (l:=cap35_147) (by decide)))))
    (Nonpos.plus (Nonpos.plus (Nonpos.plus (pages_ok h V2_7 (i:=148) (by decide) (l:=cap35_148) (by decide))
    (pages_ok h V2_7 (i:=149) (by decide) (l:=cap35_149) (by decide)))
    (Nonpos.plus (pages_ok h V2_7 (i:=150) (by decide) (l:=cap35_150) (by decide))
    (pages_ok h V2_7 (i:=151) (by decide) (l:=cap35_151) (by decide))))
    (Nonpos.plus (Nonpos.plus (pages_ok h V2_7 (i:=152) (by decide) (l:=cap35_152) (by decide))
    (pages_ok h V2_7 (i:=153) (by decide) (l:=cap35_153) (by decide)))
    (Nonpos.plus (pages_ok h V2_7 (i:=154) (by decide) (l:=cap35_154) (by decide))
    (pages_ok h V2_7 (i:=155) (by decide) (l:=cap35_155) (by decide)))))))

end LeapsInBounds.Proofs.BookRamseyMore.Flags
