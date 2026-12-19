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

def cap35_156 : List Cap := [⟨3, 5, 233903021153⟩, ⟨2, 3, 425876014128⟩]

def cap35_157 : List Cap := [⟨1, 4, 31068867760⟩, ⟨0, 1, 183450295226⟩, ⟨2, 3, 212983312814⟩]

def cap35_158 : List Cap := [⟨3, 5, 907130258599⟩, ⟨0, 5, 1157325449423⟩, ⟨0, 3, 2884846445023⟩]

def cap35_159 : List Cap := [⟨3, 4, 84275718136⟩]

def cap35_160 : List Cap := [⟨1, 2, 114764950913⟩, ⟨4, 5, 253135218959⟩, ⟨0, 2, 317855951544⟩]

def cap35_161 : List Cap := [⟨5, 6, 129228008405⟩, ⟨0, 1, 332993141875⟩, ⟨2, 3, 320695228455⟩]

def cap35_162 : List Cap := [⟨4, 5, 64159877620⟩]

def cap35_163 : List Cap := [⟨5, 6, 558719640913⟩, ⟨3, 5, 848732014188⟩]

def cap35_164 : List Cap := [⟨5, 6, 320184612397⟩]

def cap35_165 : List Cap := [⟨3, 4, 152023771507⟩]

def cap35_167 : List Cap := [⟨1, 4, 14022954710⟩, ⟨3, 4, 225174814226⟩, ⟨0, 1, 475220272975⟩, ⟨2, 6, 956312313961⟩]

def cap35_168 : List Cap := [⟨3, 4, 390601679923⟩, ⟨0, 2, 410850444716⟩]

def cap35_169 : List Cap := [⟨5, 6, 1066466192⟩, ⟨4, 5, 765689154556⟩, ⟨3, 4, 440354730776⟩]

def cap35_170 : List Cap := [⟨1, 2, 4136798630⟩, ⟨0, 2, 92549547815⟩, ⟨4, 5, 213561555688⟩]

def cap35_171 : List Cap := [⟨1, 6, 52372800789⟩, ⟨1, 5, 58713362277⟩, ⟨3, 4, 377029086823⟩, ⟨0, 1, 215985776564⟩]

def cap35_172 : List Cap := [⟨2, 6, 13457354591⟩, ⟨5, 6, 522432034561⟩, ⟨1, 2, 424604602477⟩]

def cap35_173 : List Cap := [⟨2, 6, 337350890524⟩]

def cap35_174 : List Cap := [⟨0, 3, 569328917⟩, ⟨0, 4, 387802676788⟩, ⟨5, 6, 1820422293866⟩, ⟨2, 3, 1943754507308⟩, ⟨2, 4, 2950013238654⟩]

def cap35_175 : List Cap := [⟨2, 4, 3397592585824⟩]

def cap35_176 : List Cap := [⟨2, 5, 49623429327⟩]

def cap35_177 : List Cap := [⟨2, 4, 1702754695417⟩]

def cap35_180 : List Cap := [⟨1, 4, 715106447134⟩, ⟨2, 6, 1459923343596⟩]

def cap35_181 : List Cap := [⟨2, 3, 37866091890⟩, ⟨5, 6, 496001715981⟩]

def cap35_182 : List Cap := [⟨0, 6, 56294389431⟩]

def cap35_183 : List Cap := [⟨3, 4, 59852624478⟩, ⟨2, 3, 1439728145177⟩, ⟨1, 2, 2856948487719⟩]

def cap35_184 : List Cap := [⟨1, 2, 95729938894⟩, ⟨2, 6, 262568214644⟩, ⟨1, 6, 1827202269436⟩, ⟨4, 6, 2425528312141⟩, ⟨0, 4, 3983864284429⟩]

def cap35_185 : List Cap := [⟨3, 4, 249563303227⟩, ⟨1, 3, 1568031526742⟩]

def cap35_186 : List Cap := [⟨4, 5, 444940647716⟩, ⟨1, 6, 1768180750337⟩, ⟨2, 5, 7915731105622⟩, ⟨1, 4, 11808541563393⟩]

def cap35_187 : List Cap := [⟨1, 6, 419745119965⟩, ⟨1, 2, 1540240740157⟩]

def cap35_188 : List Cap := [⟨4, 6, 1527571953340⟩, ⟨3, 4, 1852197216888⟩, ⟨1, 3, 1960243496318⟩, ⟨5, 6, 5787620308628⟩]

def cap35_189 : List Cap := [⟨1, 5, 1197505529666⟩, ⟨1, 2, 6500272299714⟩]

def cap35_190 : List Cap := [⟨1, 6, 4022334490033⟩, ⟨2, 6, 9927419217177⟩]

def raw_packet35_4 : Packet := (plus (plus (plus (plus (plus (pageBlock 35 7 1 15 (get S2_7 156) (E2_7[156]?.getD []) cap35_156) (pageBlock 35 7 1 15 (get S2_7 157) (E2_7[157]?.getD []) cap35_157)) (plus (pageBlock 35 7 1 15 (get S2_7 158) (E2_7[158]?.getD []) cap35_158) (pageBlock 35 7 1 15 (get S2_7 159) (E2_7[159]?.getD []) cap35_159))) (plus (plus (pageBlock 35 7 1 15 (get S2_7 160) (E2_7[160]?.getD []) cap35_160) (pageBlock 35 7 1 15 (get S2_7 161) (E2_7[161]?.getD []) cap35_161)) (plus (pageBlock 35 7 1 15 (get S2_7 162) (E2_7[162]?.getD []) cap35_162) (pageBlock 35 7 1 15 (get S2_7 163) (E2_7[163]?.getD []) cap35_163)))) (plus (plus (plus (pageBlock 35 7 1 15 (get S2_7 164) (E2_7[164]?.getD []) cap35_164) (pageBlock 35 7 1 15 (get S2_7 165) (E2_7[165]?.getD []) cap35_165)) (plus (pageBlock 35 7 1 15 (get S2_7 167) (E2_7[167]?.getD []) cap35_167) (pageBlock 35 7 1 15 (get S2_7 168) (E2_7[168]?.getD []) cap35_168))) (plus (plus (pageBlock 35 7 1 15 (get S2_7 169) (E2_7[169]?.getD []) cap35_169) (pageBlock 35 7 1 15 (get S2_7 170) (E2_7[170]?.getD []) cap35_170)) (plus (pageBlock 35 7 1 15 (get S2_7 171) (E2_7[171]?.getD []) cap35_171) (pageBlock 35 7 1 15 (get S2_7 172) (E2_7[172]?.getD []) cap35_172))))) (plus (plus (plus (plus (pageBlock 35 7 1 15 (get S2_7 173) (E2_7[173]?.getD []) cap35_173) (pageBlock 35 7 1 15 (get S2_7 174) (E2_7[174]?.getD []) cap35_174)) (plus (pageBlock 35 7 1 15 (get S2_7 175) (E2_7[175]?.getD []) cap35_175) (pageBlock 35 7 1 15 (get S2_7 176) (E2_7[176]?.getD []) cap35_176))) (plus (plus (pageBlock 35 7 1 15 (get S2_7 177) (E2_7[177]?.getD []) cap35_177) (pageBlock 35 7 1 15 (get S2_7 180) (E2_7[180]?.getD []) cap35_180)) (plus (pageBlock 35 7 1 15 (get S2_7 181) (E2_7[181]?.getD []) cap35_181) (pageBlock 35 7 1 15 (get S2_7 182) (E2_7[182]?.getD []) cap35_182)))) (plus (plus (plus (pageBlock 35 7 1 15 (get S2_7 183) (E2_7[183]?.getD []) cap35_183) (pageBlock 35 7 1 15 (get S2_7 184) (E2_7[184]?.getD []) cap35_184)) (plus (pageBlock 35 7 1 15 (get S2_7 185) (E2_7[185]?.getD []) cap35_185) (pageBlock 35 7 1 15 (get S2_7 186) (E2_7[186]?.getD []) cap35_186))) (plus (plus (pageBlock 35 7 1 15 (get S2_7 187) (E2_7[187]?.getD []) cap35_187) (pageBlock 35 7 1 15 (get S2_7 188) (E2_7[188]?.getD []) cap35_188)) (plus (pageBlock 35 7 1 15 (get S2_7 189) (E2_7[189]?.getD []) cap35_189) (pageBlock 35 7 1 15 (get S2_7 190) (E2_7[190]?.getD []) cap35_190))))))

def packet35_4 : Packet := fromPair (eval% toPair (raw_packet35_4))

theorem neg35_4 {A : Mat 35} (h : Avoiding 1 15 A) :
    Nonpos (freq A 8 S2_8) packet35_4 := by
  have eq : raw_packet35_4 = packet35_4 := by decide +kernel
  rw [←eq]
  exact (Nonpos.plus (Nonpos.plus (Nonpos.plus (Nonpos.plus (Nonpos.plus (pages_ok h V2_7 (i:=156) (by decide) (l:=cap35_156) (by decide))
    (pages_ok h V2_7 (i:=157) (by decide) (l:=cap35_157) (by decide)))
    (Nonpos.plus (pages_ok h V2_7 (i:=158) (by decide) (l:=cap35_158) (by decide))
    (pages_ok h V2_7 (i:=159) (by decide) (l:=cap35_159) (by decide))))
    (Nonpos.plus (Nonpos.plus (pages_ok h V2_7 (i:=160) (by decide) (l:=cap35_160) (by decide))
    (pages_ok h V2_7 (i:=161) (by decide) (l:=cap35_161) (by decide)))
    (Nonpos.plus (pages_ok h V2_7 (i:=162) (by decide) (l:=cap35_162) (by decide))
    (pages_ok h V2_7 (i:=163) (by decide) (l:=cap35_163) (by decide)))))
    (Nonpos.plus (Nonpos.plus (Nonpos.plus (pages_ok h V2_7 (i:=164) (by decide) (l:=cap35_164) (by decide))
    (pages_ok h V2_7 (i:=165) (by decide) (l:=cap35_165) (by decide)))
    (Nonpos.plus (pages_ok h V2_7 (i:=167) (by decide) (l:=cap35_167) (by decide))
    (pages_ok h V2_7 (i:=168) (by decide) (l:=cap35_168) (by decide))))
    (Nonpos.plus (Nonpos.plus (pages_ok h V2_7 (i:=169) (by decide) (l:=cap35_169) (by decide))
    (pages_ok h V2_7 (i:=170) (by decide) (l:=cap35_170) (by decide)))
    (Nonpos.plus (pages_ok h V2_7 (i:=171) (by decide) (l:=cap35_171) (by decide))
    (pages_ok h V2_7 (i:=172) (by decide) (l:=cap35_172) (by decide))))))
    (Nonpos.plus (Nonpos.plus (Nonpos.plus (Nonpos.plus (pages_ok h V2_7 (i:=173) (by decide) (l:=cap35_173) (by decide))
    (pages_ok h V2_7 (i:=174) (by decide) (l:=cap35_174) (by decide)))
    (Nonpos.plus (pages_ok h V2_7 (i:=175) (by decide) (l:=cap35_175) (by decide))
    (pages_ok h V2_7 (i:=176) (by decide) (l:=cap35_176) (by decide))))
    (Nonpos.plus (Nonpos.plus (pages_ok h V2_7 (i:=177) (by decide) (l:=cap35_177) (by decide))
    (pages_ok h V2_7 (i:=180) (by decide) (l:=cap35_180) (by decide)))
    (Nonpos.plus (pages_ok h V2_7 (i:=181) (by decide) (l:=cap35_181) (by decide))
    (pages_ok h V2_7 (i:=182) (by decide) (l:=cap35_182) (by decide)))))
    (Nonpos.plus (Nonpos.plus (Nonpos.plus (pages_ok h V2_7 (i:=183) (by decide) (l:=cap35_183) (by decide))
    (pages_ok h V2_7 (i:=184) (by decide) (l:=cap35_184) (by decide)))
    (Nonpos.plus (pages_ok h V2_7 (i:=185) (by decide) (l:=cap35_185) (by decide))
    (pages_ok h V2_7 (i:=186) (by decide) (l:=cap35_186) (by decide))))
    (Nonpos.plus (Nonpos.plus (pages_ok h V2_7 (i:=187) (by decide) (l:=cap35_187) (by decide))
    (pages_ok h V2_7 (i:=188) (by decide) (l:=cap35_188) (by decide)))
    (Nonpos.plus (pages_ok h V2_7 (i:=189) (by decide) (l:=cap35_189) (by decide))
    (pages_ok h V2_7 (i:=190) (by decide) (l:=cap35_190) (by decide)))))))

end LeapsInBounds.Proofs.BookRamseyMore.Flags
