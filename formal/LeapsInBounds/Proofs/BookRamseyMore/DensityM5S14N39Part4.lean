module

public import LeapsInBounds.Proofs.BookRamseyMore.Blocks
public import LeapsInBounds.Proofs.BookRamseyMore.Atlas5L6
public import LeapsInBounds.Proofs.BookRamseyMore.Subtotals
import Mathlib.Tactic.Eval
meta import LeapsInBounds.Proofs.BookRamseyMore.Blocks
meta import LeapsInBounds.Proofs.BookRamseyMore.Atlas5L6
meta import LeapsInBounds.Proofs.BookRamseyMore.Subtotals

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

def capM5S14N39_131 : List Cap := [⟨4, 5, 15037868311807⟩, ⟨3, 5, 9658481208975⟩, ⟨1, 5, 36837239569739⟩, ⟨0, 1, 10963894154274⟩]

def capM5S14N39_132 : List Cap := [⟨3, 5, 10979581951133⟩, ⟨1, 5, 10088317210432⟩]

def capM5S14N39_133 : List Cap := [⟨3, 4, 10961416548600⟩, ⟨2, 4, 33141891815173⟩, ⟨2, 3, 25588461643054⟩, ⟨0, 5, 3131686471121⟩]

def capM5S14N39_134 : List Cap := [⟨3, 4, 5489957644170⟩, ⟨0, 5, 2648726293955⟩]

def capM5S14N39_135 : List Cap := [⟨2, 4, 4530323998229⟩]

def capM5S14N39_136 : List Cap := [⟨3, 5, 2425172512691⟩, ⟨3, 4, 47790018951298⟩, ⟨1, 5, 63990226493496⟩, ⟨1, 4, 55308224042301⟩, ⟨1, 3, 30585733826605⟩, ⟨1, 2, 41336415001122⟩, ⟨0, 1, 8527121756733⟩]

def capM5S14N39_137 : List Cap := [⟨4, 5, 34526050653494⟩, ⟨2, 5, 36267173555206⟩, ⟨0, 5, 29932826775587⟩]

def capM5S14N39_138 : List Cap := [⟨4, 5, 40673730529572⟩, ⟨3, 5, 18249935742402⟩, ⟨3, 4, 33029303144088⟩, ⟨2, 4, 4629021807359⟩, ⟨2, 3, 13787898653161⟩, ⟨1, 5, 38206496976101⟩, ⟨1, 4, 25523573792784⟩, ⟨1, 3, 160127801810051⟩, ⟨1, 2, 8316003155736⟩]

def capM5S14N39_139 : List Cap := [⟨2, 5, 236383960868557⟩, ⟨2, 3, 63555662834438⟩, ⟨1, 2, 128989309594751⟩, ⟨0, 5, 131964129939469⟩, ⟨0, 3, 16653577316676⟩]

def capM5S14N39_140 : List Cap := [⟨3, 5, 53759940368886⟩, ⟨3, 4, 42037213845968⟩, ⟨1, 3, 6103077199451⟩]

def capM5S14N39_141 : List Cap := [⟨3, 5, 3644938193026⟩]

def capM5S14N39_142 : List Cap := [⟨3, 5, 9058202661066⟩, ⟨2, 4, 68471260458542⟩]

def capM5S14N39_143 : List Cap := [⟨4, 5, 36502681037472⟩, ⟨3, 5, 281027122156692⟩, ⟨3, 4, 40303966329112⟩, ⟨2, 3, 91167272504303⟩, ⟨1, 5, 184353635873452⟩, ⟨1, 3, 221413961286994⟩]

def capM5S14N39_144 : List Cap := [⟨2, 3, 39159511792846⟩]

def capM5S14N39_145 : List Cap := [⟨4, 5, 1715464264⟩, ⟨3, 4, 31545596567⟩]

def capM5S14N39_146 : List Cap := [⟨3, 4, 1392439140506⟩]

def capM5S14N39_147 : List Cap := [⟨1, 2, 25512715723071⟩]

def capM5S14N39_148 : List Cap := [⟨4, 5, 26958916826072⟩, ⟨3, 4, 2483085561187⟩]

def capM5S14N39_149 : List Cap := [⟨2, 3, 6652041774147⟩, ⟨1, 3, 23185682545765⟩]

def capM5S14N39_150 : List Cap := [⟨1, 2, 20258248436538⟩, ⟨0, 5, 1515149886369⟩]

def capM5S14N39_152 : List Cap := [⟨4, 5, 349460735256274⟩]

def raw_packetM5S14N39_4 : Packet := (plus (plus (plus (plus (pageBlock 39 6 4 13 (get S5_6 131) (E5_6[131]?.getD []) capM5S14N39_131) (pageBlock 39 6 4 13 (get S5_6 132) (E5_6[132]?.getD []) capM5S14N39_132)) (plus (pageBlock 39 6 4 13 (get S5_6 133) (E5_6[133]?.getD []) capM5S14N39_133) (plus (pageBlock 39 6 4 13 (get S5_6 134) (E5_6[134]?.getD []) capM5S14N39_134) (pageBlock 39 6 4 13 (get S5_6 135) (E5_6[135]?.getD []) capM5S14N39_135)))) (plus (plus (pageBlock 39 6 4 13 (get S5_6 136) (E5_6[136]?.getD []) capM5S14N39_136) (pageBlock 39 6 4 13 (get S5_6 137) (E5_6[137]?.getD []) capM5S14N39_137)) (plus (pageBlock 39 6 4 13 (get S5_6 138) (E5_6[138]?.getD []) capM5S14N39_138) (plus (pageBlock 39 6 4 13 (get S5_6 139) (E5_6[139]?.getD []) capM5S14N39_139) (pageBlock 39 6 4 13 (get S5_6 140) (E5_6[140]?.getD []) capM5S14N39_140))))) (plus (plus (plus (pageBlock 39 6 4 13 (get S5_6 141) (E5_6[141]?.getD []) capM5S14N39_141) (pageBlock 39 6 4 13 (get S5_6 142) (E5_6[142]?.getD []) capM5S14N39_142)) (plus (pageBlock 39 6 4 13 (get S5_6 143) (E5_6[143]?.getD []) capM5S14N39_143) (plus (pageBlock 39 6 4 13 (get S5_6 144) (E5_6[144]?.getD []) capM5S14N39_144) (pageBlock 39 6 4 13 (get S5_6 145) (E5_6[145]?.getD []) capM5S14N39_145)))) (plus (plus (pageBlock 39 6 4 13 (get S5_6 146) (E5_6[146]?.getD []) capM5S14N39_146) (plus (pageBlock 39 6 4 13 (get S5_6 147) (E5_6[147]?.getD []) capM5S14N39_147) (pageBlock 39 6 4 13 (get S5_6 148) (E5_6[148]?.getD []) capM5S14N39_148))) (plus (pageBlock 39 6 4 13 (get S5_6 149) (E5_6[149]?.getD []) capM5S14N39_149) (plus (pageBlock 39 6 4 13 (get S5_6 150) (E5_6[150]?.getD []) capM5S14N39_150) (pageBlock 39 6 4 13 (get S5_6 152) (E5_6[152]?.getD []) capM5S14N39_152))))))

def packetM5S14N39_4 : Packet := fromPair (eval% toPair (raw_packetM5S14N39_4))

theorem negM5S14N39_4 {A : Mat 39} (h : Avoiding 4 13 A) :
    Nonpos (freq A 7 S5_7) packetM5S14N39_4 := by
  have eq : raw_packetM5S14N39_4 = packetM5S14N39_4 := by decide +kernel
  rw [←eq]
  exact (Nonpos.plus (Nonpos.plus (Nonpos.plus (Nonpos.plus (pages_ok h V5_6 (i:=131) (by decide) (l:=capM5S14N39_131) (by decide))
    (pages_ok h V5_6 (i:=132) (by decide) (l:=capM5S14N39_132) (by decide)))
    (Nonpos.plus (pages_ok h V5_6 (i:=133) (by decide) (l:=capM5S14N39_133) (by decide))
    (Nonpos.plus (pages_ok h V5_6 (i:=134) (by decide) (l:=capM5S14N39_134) (by decide))
    (pages_ok h V5_6 (i:=135) (by decide) (l:=capM5S14N39_135) (by decide)))))
    (Nonpos.plus (Nonpos.plus (pages_ok h V5_6 (i:=136) (by decide) (l:=capM5S14N39_136) (by decide))
    (pages_ok h V5_6 (i:=137) (by decide) (l:=capM5S14N39_137) (by decide)))
    (Nonpos.plus (pages_ok h V5_6 (i:=138) (by decide) (l:=capM5S14N39_138) (by decide))
    (Nonpos.plus (pages_ok h V5_6 (i:=139) (by decide) (l:=capM5S14N39_139) (by decide))
    (pages_ok h V5_6 (i:=140) (by decide) (l:=capM5S14N39_140) (by decide))))))
    (Nonpos.plus (Nonpos.plus (Nonpos.plus (pages_ok h V5_6 (i:=141) (by decide) (l:=capM5S14N39_141) (by decide))
    (pages_ok h V5_6 (i:=142) (by decide) (l:=capM5S14N39_142) (by decide)))
    (Nonpos.plus (pages_ok h V5_6 (i:=143) (by decide) (l:=capM5S14N39_143) (by decide))
    (Nonpos.plus (pages_ok h V5_6 (i:=144) (by decide) (l:=capM5S14N39_144) (by decide))
    (pages_ok h V5_6 (i:=145) (by decide) (l:=capM5S14N39_145) (by decide)))))
    (Nonpos.plus (Nonpos.plus (pages_ok h V5_6 (i:=146) (by decide) (l:=capM5S14N39_146) (by decide))
    (Nonpos.plus (pages_ok h V5_6 (i:=147) (by decide) (l:=capM5S14N39_147) (by decide))
    (pages_ok h V5_6 (i:=148) (by decide) (l:=capM5S14N39_148) (by decide))))
    (Nonpos.plus (pages_ok h V5_6 (i:=149) (by decide) (l:=capM5S14N39_149) (by decide))
    (Nonpos.plus (pages_ok h V5_6 (i:=150) (by decide) (l:=capM5S14N39_150) (by decide))
    (pages_ok h V5_6 (i:=152) (by decide) (l:=capM5S14N39_152) (by decide)))))))

end LeapsInBounds.Proofs.BookRamseyMore.Flags
