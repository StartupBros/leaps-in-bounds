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

def cap35_0 : List Cap := [⟨5, 6, 25784587⟩]

def cap35_1 : List Cap := [⟨5, 6, 2807767605⟩, ⟨0, 1, 38606332797⟩]

def cap35_2 : List Cap := [⟨1, 2, 823978359⟩, ⟨5, 6, 2625118214⟩]

def cap35_3 : List Cap := [⟨2, 3, 13342024137⟩]

def cap35_4 : List Cap := [⟨5, 6, 9610795916⟩, ⟨3, 4, 16174339449⟩]

def cap35_5 : List Cap := [⟨4, 5, 6168061936⟩]

def cap35_6 : List Cap := [⟨5, 6, 57747019⟩]

def cap35_8 : List Cap := [⟨2, 6, 9003312099⟩, ⟨3, 4, 15297273031⟩]

def cap35_9 : List Cap := [⟨2, 6, 10905410859⟩, ⟨4, 5, 49985710882⟩, ⟨0, 5, 126991122068⟩, ⟨1, 2, 391294376342⟩]

def cap35_10 : List Cap := [⟨5, 6, 31728909509⟩, ⟨1, 2, 109227483941⟩]

def cap35_11 : List Cap := [⟨5, 6, 5681065485⟩]

def cap35_12 : List Cap := [⟨5, 6, 23477776054⟩, ⟨1, 2, 196767443008⟩]

def cap35_13 : List Cap := [⟨4, 5, 13652093321⟩, ⟨1, 2, 153433889832⟩]

def cap35_16 : List Cap := [⟨0, 3, 80787837040⟩]

def cap35_17 : List Cap := [⟨2, 4, 45194423867⟩]

def cap35_20 : List Cap := [⟨1, 6, 109135149394⟩, ⟨1, 5, 696555824433⟩]

def cap35_21 : List Cap := [⟨5, 6, 121716063292⟩, ⟨2, 3, 134103675336⟩, ⟨1, 3, 445738251109⟩]

def cap35_23 : List Cap := [⟨4, 5, 350424047674⟩]

def cap35_24 : List Cap := [⟨2, 3, 29344341732⟩, ⟨1, 3, 151899910251⟩, ⟨0, 6, 1505342945321⟩]

def cap35_25 : List Cap := [⟨2, 3, 63276184501⟩, ⟨1, 2, 33289139700⟩]

def cap35_26 : List Cap := [⟨2, 3, 11353480721⟩, ⟨5, 6, 198479307273⟩, ⟨0, 4, 391713296415⟩]

def cap35_28 : List Cap := [⟨2, 3, 3030398359⟩]

def cap35_30 : List Cap := [⟨2, 3, 5512669574⟩, ⟨5, 6, 32697035682⟩]

def cap35_31 : List Cap := [⟨2, 4, 516335487352⟩, ⟨1, 4, 724354724901⟩, ⟨1, 3, 838389027625⟩]

def cap35_32 : List Cap := [⟨2, 5, 252687632809⟩, ⟨3, 6, 773510814937⟩]

def cap35_34 : List Cap := [⟨2, 6, 5517582056⟩, ⟨4, 5, 32275853416⟩, ⟨1, 6, 623465319205⟩]

def cap35_35 : List Cap := [⟨0, 1, 54740376369⟩, ⟨2, 3, 85095743908⟩]

def cap35_36 : List Cap := [⟨5, 6, 52364590527⟩, ⟨2, 3, 103263810765⟩]

def cap35_37 : List Cap := [⟨5, 6, 84849492754⟩, ⟨3, 4, 323615155199⟩, ⟨0, 1, 298842823806⟩, ⟨1, 4, 2917200787208⟩]

def cap35_38 : List Cap := [⟨0, 1, 146677655773⟩, ⟨3, 4, 291293036659⟩]

def cap35_39 : List Cap := [⟨0, 1, 14275597303⟩]

def cap35_40 : List Cap := [⟨4, 5, 358875644924⟩]

def raw_packet35_0 : Packet := (plus (plus (plus (plus (plus (pageBlock 35 7 1 15 (get S2_7 0) (E2_7[0]?.getD []) cap35_0) (pageBlock 35 7 1 15 (get S2_7 1) (E2_7[1]?.getD []) cap35_1)) (plus (pageBlock 35 7 1 15 (get S2_7 2) (E2_7[2]?.getD []) cap35_2) (pageBlock 35 7 1 15 (get S2_7 3) (E2_7[3]?.getD []) cap35_3))) (plus (plus (pageBlock 35 7 1 15 (get S2_7 4) (E2_7[4]?.getD []) cap35_4) (pageBlock 35 7 1 15 (get S2_7 5) (E2_7[5]?.getD []) cap35_5)) (plus (pageBlock 35 7 1 15 (get S2_7 6) (E2_7[6]?.getD []) cap35_6) (pageBlock 35 7 1 15 (get S2_7 8) (E2_7[8]?.getD []) cap35_8)))) (plus (plus (plus (pageBlock 35 7 1 15 (get S2_7 9) (E2_7[9]?.getD []) cap35_9) (pageBlock 35 7 1 15 (get S2_7 10) (E2_7[10]?.getD []) cap35_10)) (plus (pageBlock 35 7 1 15 (get S2_7 11) (E2_7[11]?.getD []) cap35_11) (pageBlock 35 7 1 15 (get S2_7 12) (E2_7[12]?.getD []) cap35_12))) (plus (plus (pageBlock 35 7 1 15 (get S2_7 13) (E2_7[13]?.getD []) cap35_13) (pageBlock 35 7 1 15 (get S2_7 16) (E2_7[16]?.getD []) cap35_16)) (plus (pageBlock 35 7 1 15 (get S2_7 17) (E2_7[17]?.getD []) cap35_17) (pageBlock 35 7 1 15 (get S2_7 20) (E2_7[20]?.getD []) cap35_20))))) (plus (plus (plus (plus (pageBlock 35 7 1 15 (get S2_7 21) (E2_7[21]?.getD []) cap35_21) (pageBlock 35 7 1 15 (get S2_7 23) (E2_7[23]?.getD []) cap35_23)) (plus (pageBlock 35 7 1 15 (get S2_7 24) (E2_7[24]?.getD []) cap35_24) (pageBlock 35 7 1 15 (get S2_7 25) (E2_7[25]?.getD []) cap35_25))) (plus (plus (pageBlock 35 7 1 15 (get S2_7 26) (E2_7[26]?.getD []) cap35_26) (pageBlock 35 7 1 15 (get S2_7 28) (E2_7[28]?.getD []) cap35_28)) (plus (pageBlock 35 7 1 15 (get S2_7 30) (E2_7[30]?.getD []) cap35_30) (pageBlock 35 7 1 15 (get S2_7 31) (E2_7[31]?.getD []) cap35_31)))) (plus (plus (plus (pageBlock 35 7 1 15 (get S2_7 32) (E2_7[32]?.getD []) cap35_32) (pageBlock 35 7 1 15 (get S2_7 34) (E2_7[34]?.getD []) cap35_34)) (plus (pageBlock 35 7 1 15 (get S2_7 35) (E2_7[35]?.getD []) cap35_35) (pageBlock 35 7 1 15 (get S2_7 36) (E2_7[36]?.getD []) cap35_36))) (plus (plus (pageBlock 35 7 1 15 (get S2_7 37) (E2_7[37]?.getD []) cap35_37) (pageBlock 35 7 1 15 (get S2_7 38) (E2_7[38]?.getD []) cap35_38)) (plus (pageBlock 35 7 1 15 (get S2_7 39) (E2_7[39]?.getD []) cap35_39) (pageBlock 35 7 1 15 (get S2_7 40) (E2_7[40]?.getD []) cap35_40))))))

def packet35_0 : Packet := fromPair (eval% toPair (raw_packet35_0))

theorem neg35_0 {A : Mat 35} (h : Avoiding 1 15 A) :
    Nonpos (freq A 8 S2_8) packet35_0 := by
  have eq : raw_packet35_0 = packet35_0 := by decide +kernel
  rw [←eq]
  exact (Nonpos.plus (Nonpos.plus (Nonpos.plus (Nonpos.plus (Nonpos.plus (pages_ok h V2_7 (i:=0) (by decide) (l:=cap35_0) (by decide))
    (pages_ok h V2_7 (i:=1) (by decide) (l:=cap35_1) (by decide)))
    (Nonpos.plus (pages_ok h V2_7 (i:=2) (by decide) (l:=cap35_2) (by decide))
    (pages_ok h V2_7 (i:=3) (by decide) (l:=cap35_3) (by decide))))
    (Nonpos.plus (Nonpos.plus (pages_ok h V2_7 (i:=4) (by decide) (l:=cap35_4) (by decide))
    (pages_ok h V2_7 (i:=5) (by decide) (l:=cap35_5) (by decide)))
    (Nonpos.plus (pages_ok h V2_7 (i:=6) (by decide) (l:=cap35_6) (by decide))
    (pages_ok h V2_7 (i:=8) (by decide) (l:=cap35_8) (by decide)))))
    (Nonpos.plus (Nonpos.plus (Nonpos.plus (pages_ok h V2_7 (i:=9) (by decide) (l:=cap35_9) (by decide))
    (pages_ok h V2_7 (i:=10) (by decide) (l:=cap35_10) (by decide)))
    (Nonpos.plus (pages_ok h V2_7 (i:=11) (by decide) (l:=cap35_11) (by decide))
    (pages_ok h V2_7 (i:=12) (by decide) (l:=cap35_12) (by decide))))
    (Nonpos.plus (Nonpos.plus (pages_ok h V2_7 (i:=13) (by decide) (l:=cap35_13) (by decide))
    (pages_ok h V2_7 (i:=16) (by decide) (l:=cap35_16) (by decide)))
    (Nonpos.plus (pages_ok h V2_7 (i:=17) (by decide) (l:=cap35_17) (by decide))
    (pages_ok h V2_7 (i:=20) (by decide) (l:=cap35_20) (by decide))))))
    (Nonpos.plus (Nonpos.plus (Nonpos.plus (Nonpos.plus (pages_ok h V2_7 (i:=21) (by decide) (l:=cap35_21) (by decide))
    (pages_ok h V2_7 (i:=23) (by decide) (l:=cap35_23) (by decide)))
    (Nonpos.plus (pages_ok h V2_7 (i:=24) (by decide) (l:=cap35_24) (by decide))
    (pages_ok h V2_7 (i:=25) (by decide) (l:=cap35_25) (by decide))))
    (Nonpos.plus (Nonpos.plus (pages_ok h V2_7 (i:=26) (by decide) (l:=cap35_26) (by decide))
    (pages_ok h V2_7 (i:=28) (by decide) (l:=cap35_28) (by decide)))
    (Nonpos.plus (pages_ok h V2_7 (i:=30) (by decide) (l:=cap35_30) (by decide))
    (pages_ok h V2_7 (i:=31) (by decide) (l:=cap35_31) (by decide)))))
    (Nonpos.plus (Nonpos.plus (Nonpos.plus (pages_ok h V2_7 (i:=32) (by decide) (l:=cap35_32) (by decide))
    (pages_ok h V2_7 (i:=34) (by decide) (l:=cap35_34) (by decide)))
    (Nonpos.plus (pages_ok h V2_7 (i:=35) (by decide) (l:=cap35_35) (by decide))
    (pages_ok h V2_7 (i:=36) (by decide) (l:=cap35_36) (by decide))))
    (Nonpos.plus (Nonpos.plus (pages_ok h V2_7 (i:=37) (by decide) (l:=cap35_37) (by decide))
    (pages_ok h V2_7 (i:=38) (by decide) (l:=cap35_38) (by decide)))
    (Nonpos.plus (pages_ok h V2_7 (i:=39) (by decide) (l:=cap35_39) (by decide))
    (pages_ok h V2_7 (i:=40) (by decide) (l:=cap35_40) (by decide)))))))

end LeapsInBounds.Proofs.BookRamseyMore.Flags
