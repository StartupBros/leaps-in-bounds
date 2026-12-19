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

def cap35_229 : List Cap := [⟨0, 1, 357609050228⟩]

def cap35_230 : List Cap := [⟨0, 1, 385501793720⟩, ⟨1, 5, 4256386270908⟩]

def cap35_231 : List Cap := [⟨0, 5, 64667845916⟩, ⟨3, 5, 79572900233⟩, ⟨3, 4, 250067092794⟩, ⟨1, 6, 1364682421130⟩, ⟨4, 5, 5370964306677⟩]

def cap35_232 : List Cap := [⟨1, 2, 20744961124573⟩, ⟨4, 5, 26165659919270⟩, ⟨1, 4, 17297384882937⟩]

def cap35_233 : List Cap := [⟨3, 4, 753033001686⟩, ⟨1, 2, 12240816854500⟩, ⟨3, 5, 12412120661350⟩, ⟨1, 4, 14630581870956⟩]

def cap35_234 : List Cap := [⟨4, 6, 624154599751⟩, ⟨2, 4, 2000561385612⟩, ⟨1, 3, 5571873436026⟩, ⟨2, 6, 10577603781539⟩]

def cap35_235 : List Cap := [⟨0, 2, 7931388003532⟩, ⟨3, 4, 15772682074037⟩, ⟨0, 6, 14658203373639⟩]

def cap35_236 : List Cap := [⟨5, 6, 43563408702206⟩, ⟨1, 2, 120375513965534⟩]

def cap35_244 : List Cap := [⟨2, 5, 4474253327314⟩]

def cap35_245 : List Cap := [⟨2, 4, 515757453899⟩]

def cap35_247 : List Cap := [⟨0, 2, 130484847221⟩, ⟨0, 6, 793280778056⟩]

def cap35_248 : List Cap := [⟨2, 3, 512317097556⟩]

def cap35_249 : List Cap := [⟨0, 2, 59537491824⟩, ⟨3, 4, 78056153575⟩]

def cap35_250 : List Cap := [⟨3, 4, 308237421805⟩, ⟨1, 4, 787079038359⟩]

def cap35_252 : List Cap := [⟨1, 2, 262421679514⟩]

def cap35_253 : List Cap := [⟨1, 2, 12996455670177⟩]

def raw_packet35_6 : Packet := (plus (plus (plus (plus (pageBlock 35 7 1 15 (get S2_7 229) (E2_7[229]?.getD []) cap35_229) (pageBlock 35 7 1 15 (get S2_7 230) (E2_7[230]?.getD []) cap35_230)) (plus (pageBlock 35 7 1 15 (get S2_7 231) (E2_7[231]?.getD []) cap35_231) (pageBlock 35 7 1 15 (get S2_7 232) (E2_7[232]?.getD []) cap35_232))) (plus (plus (pageBlock 35 7 1 15 (get S2_7 233) (E2_7[233]?.getD []) cap35_233) (pageBlock 35 7 1 15 (get S2_7 234) (E2_7[234]?.getD []) cap35_234)) (plus (pageBlock 35 7 1 15 (get S2_7 235) (E2_7[235]?.getD []) cap35_235) (pageBlock 35 7 1 15 (get S2_7 236) (E2_7[236]?.getD []) cap35_236)))) (plus (plus (plus (pageBlock 35 7 1 15 (get S2_7 244) (E2_7[244]?.getD []) cap35_244) (pageBlock 35 7 1 15 (get S2_7 245) (E2_7[245]?.getD []) cap35_245)) (plus (pageBlock 35 7 1 15 (get S2_7 247) (E2_7[247]?.getD []) cap35_247) (pageBlock 35 7 1 15 (get S2_7 248) (E2_7[248]?.getD []) cap35_248))) (plus (plus (pageBlock 35 7 1 15 (get S2_7 249) (E2_7[249]?.getD []) cap35_249) (pageBlock 35 7 1 15 (get S2_7 250) (E2_7[250]?.getD []) cap35_250)) (plus (pageBlock 35 7 1 15 (get S2_7 252) (E2_7[252]?.getD []) cap35_252) (pageBlock 35 7 1 15 (get S2_7 253) (E2_7[253]?.getD []) cap35_253)))))

def packet35_6 : Packet := fromPair (eval% toPair (raw_packet35_6))

theorem neg35_6 {A : Mat 35} (h : Avoiding 1 15 A) :
    Nonpos (freq A 8 S2_8) packet35_6 := by
  have eq : raw_packet35_6 = packet35_6 := by decide +kernel
  rw [←eq]
  exact (Nonpos.plus (Nonpos.plus (Nonpos.plus (Nonpos.plus (pages_ok h V2_7 (i:=229) (by decide) (l:=cap35_229) (by decide))
    (pages_ok h V2_7 (i:=230) (by decide) (l:=cap35_230) (by decide)))
    (Nonpos.plus (pages_ok h V2_7 (i:=231) (by decide) (l:=cap35_231) (by decide))
    (pages_ok h V2_7 (i:=232) (by decide) (l:=cap35_232) (by decide))))
    (Nonpos.plus (Nonpos.plus (pages_ok h V2_7 (i:=233) (by decide) (l:=cap35_233) (by decide))
    (pages_ok h V2_7 (i:=234) (by decide) (l:=cap35_234) (by decide)))
    (Nonpos.plus (pages_ok h V2_7 (i:=235) (by decide) (l:=cap35_235) (by decide))
    (pages_ok h V2_7 (i:=236) (by decide) (l:=cap35_236) (by decide)))))
    (Nonpos.plus (Nonpos.plus (Nonpos.plus (pages_ok h V2_7 (i:=244) (by decide) (l:=cap35_244) (by decide))
    (pages_ok h V2_7 (i:=245) (by decide) (l:=cap35_245) (by decide)))
    (Nonpos.plus (pages_ok h V2_7 (i:=247) (by decide) (l:=cap35_247) (by decide))
    (pages_ok h V2_7 (i:=248) (by decide) (l:=cap35_248) (by decide))))
    (Nonpos.plus (Nonpos.plus (pages_ok h V2_7 (i:=249) (by decide) (l:=cap35_249) (by decide))
    (pages_ok h V2_7 (i:=250) (by decide) (l:=cap35_250) (by decide)))
    (Nonpos.plus (pages_ok h V2_7 (i:=252) (by decide) (l:=cap35_252) (by decide))
    (pages_ok h V2_7 (i:=253) (by decide) (l:=cap35_253) (by decide))))))

end LeapsInBounds.Proofs.BookRamseyMore.Flags
