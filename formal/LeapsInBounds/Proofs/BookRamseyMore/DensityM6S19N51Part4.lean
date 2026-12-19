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

def capM6S19N51_133 : List Cap := [⟨3, 4, 9713225883268⟩, ⟨2, 3, 3847673920696⟩, ⟨1, 2, 1311846605194⟩, ⟨0, 5, 4384132164927⟩]

def capM6S19N51_134 : List Cap := [⟨4, 5, 2031753160835⟩, ⟨3, 4, 4700130298941⟩]

def capM6S19N51_135 : List Cap := [⟨2, 4, 3757629231692⟩]

def capM6S19N51_136 : List Cap := [⟨4, 5, 14499677553356⟩, ⟨3, 5, 48583608386223⟩, ⟨3, 4, 42834437106327⟩, ⟨2, 3, 4220605688723⟩, ⟨1, 5, 6213497749180⟩, ⟨1, 4, 27811214835468⟩]

def capM6S19N51_137 : List Cap := [⟨4, 5, 7360279356281⟩, ⟨3, 4, 2341312987121⟩, ⟨2, 3, 11482081834256⟩, ⟨0, 5, 7089158334727⟩, ⟨0, 2, 1909673175083⟩]

def capM6S19N51_138 : List Cap := [⟨3, 5, 5705509061291⟩, ⟨3, 4, 7285163100602⟩, ⟨2, 5, 2995552486682⟩, ⟨2, 4, 10585832216352⟩, ⟨2, 3, 30111164611825⟩, ⟨1, 5, 512914143642⟩, ⟨1, 4, 4175867077865⟩, ⟨1, 3, 19698312440914⟩, ⟨1, 2, 884064627150⟩, ⟨0, 1, 8743216156131⟩]

def capM6S19N51_139 : List Cap := [⟨4, 5, 37506016357882⟩, ⟨2, 5, 74836809197018⟩, ⟨2, 4, 27959586497676⟩, ⟨1, 2, 28020705688096⟩, ⟨0, 5, 14569710670641⟩]

def capM6S19N51_140 : List Cap := [⟨3, 5, 16360299031620⟩]

def capM6S19N51_141 : List Cap := [⟨0, 5, 9600425455716⟩]

def capM6S19N51_142 : List Cap := [⟨2, 3, 7092798010828⟩, ⟨0, 4, 8623253372239⟩]

def capM6S19N51_143 : List Cap := [⟨4, 5, 301439440148030⟩, ⟨3, 5, 314366348857142⟩, ⟨3, 4, 348618309275609⟩, ⟨2, 3, 1282087372801⟩, ⟨1, 5, 1038938924722932⟩, ⟨1, 3, 603626268164700⟩, ⟨0, 1, 463790619840558⟩]

def capM6S19N51_144 : List Cap := [⟨1, 5, 99292917031⟩]

def capM6S19N51_145 : List Cap := [⟨4, 5, 38143511827⟩, ⟨3, 4, 15982261828⟩]

def capM6S19N51_146 : List Cap := [⟨3, 4, 1150082715473⟩]

def capM6S19N51_147 : List Cap := [⟨4, 5, 22067716025973⟩, ⟨1, 2, 13650388168332⟩]

def capM6S19N51_149 : List Cap := [⟨2, 3, 18555204046398⟩, ⟨1, 3, 7130219491418⟩]

def capM6S19N51_150 : List Cap := [⟨3, 4, 5053914465217⟩, ⟨1, 2, 392032956693⟩, ⟨0, 5, 109833732609000⟩, ⟨0, 4, 3500160540941⟩]

def capM6S19N51_152 : List Cap := [⟨4, 5, 45363610129708⟩, ⟨2, 3, 50533209098591⟩]

def capM6S19N51_154 : List Cap := [⟨3, 5, 63163350⟩]

def capM6S19N51_155 : List Cap := [⟨4, 5, 119262693⟩]

def raw_packetM6S19N51_4 : Packet := (plus (plus (plus (plus (pageBlock 51 6 5 18 (get S6_6 133) (E6_6[133]?.getD []) capM6S19N51_133) (pageBlock 51 6 5 18 (get S6_6 134) (E6_6[134]?.getD []) capM6S19N51_134)) (plus (pageBlock 51 6 5 18 (get S6_6 135) (E6_6[135]?.getD []) capM6S19N51_135) (plus (pageBlock 51 6 5 18 (get S6_6 136) (E6_6[136]?.getD []) capM6S19N51_136) (pageBlock 51 6 5 18 (get S6_6 137) (E6_6[137]?.getD []) capM6S19N51_137)))) (plus (plus (pageBlock 51 6 5 18 (get S6_6 138) (E6_6[138]?.getD []) capM6S19N51_138) (pageBlock 51 6 5 18 (get S6_6 139) (E6_6[139]?.getD []) capM6S19N51_139)) (plus (pageBlock 51 6 5 18 (get S6_6 140) (E6_6[140]?.getD []) capM6S19N51_140) (plus (pageBlock 51 6 5 18 (get S6_6 141) (E6_6[141]?.getD []) capM6S19N51_141) (pageBlock 51 6 5 18 (get S6_6 142) (E6_6[142]?.getD []) capM6S19N51_142))))) (plus (plus (plus (pageBlock 51 6 5 18 (get S6_6 143) (E6_6[143]?.getD []) capM6S19N51_143) (pageBlock 51 6 5 18 (get S6_6 144) (E6_6[144]?.getD []) capM6S19N51_144)) (plus (pageBlock 51 6 5 18 (get S6_6 145) (E6_6[145]?.getD []) capM6S19N51_145) (plus (pageBlock 51 6 5 18 (get S6_6 146) (E6_6[146]?.getD []) capM6S19N51_146) (pageBlock 51 6 5 18 (get S6_6 147) (E6_6[147]?.getD []) capM6S19N51_147)))) (plus (plus (pageBlock 51 6 5 18 (get S6_6 149) (E6_6[149]?.getD []) capM6S19N51_149) (pageBlock 51 6 5 18 (get S6_6 150) (E6_6[150]?.getD []) capM6S19N51_150)) (plus (pageBlock 51 6 5 18 (get S6_6 152) (E6_6[152]?.getD []) capM6S19N51_152) (plus (pageBlock 51 6 5 18 (get S6_6 154) (E6_6[154]?.getD []) capM6S19N51_154) (pageBlock 51 6 5 18 (get S6_6 155) (E6_6[155]?.getD []) capM6S19N51_155))))))

def packetM6S19N51_4 : Packet := fromPair (eval% toPair (raw_packetM6S19N51_4))

theorem negM6S19N51_4 {A : Mat 51} (h : Avoiding 5 18 A) :
    Nonpos (freq A 7 S6_7) packetM6S19N51_4 := by
  have eq : raw_packetM6S19N51_4 = packetM6S19N51_4 := by decide +kernel
  rw [←eq]
  exact (Nonpos.plus (Nonpos.plus (Nonpos.plus (Nonpos.plus (pages_ok h V6_6 (i:=133) (by decide) (l:=capM6S19N51_133) (by decide))
    (pages_ok h V6_6 (i:=134) (by decide) (l:=capM6S19N51_134) (by decide)))
    (Nonpos.plus (pages_ok h V6_6 (i:=135) (by decide) (l:=capM6S19N51_135) (by decide))
    (Nonpos.plus (pages_ok h V6_6 (i:=136) (by decide) (l:=capM6S19N51_136) (by decide))
    (pages_ok h V6_6 (i:=137) (by decide) (l:=capM6S19N51_137) (by decide)))))
    (Nonpos.plus (Nonpos.plus (pages_ok h V6_6 (i:=138) (by decide) (l:=capM6S19N51_138) (by decide))
    (pages_ok h V6_6 (i:=139) (by decide) (l:=capM6S19N51_139) (by decide)))
    (Nonpos.plus (pages_ok h V6_6 (i:=140) (by decide) (l:=capM6S19N51_140) (by decide))
    (Nonpos.plus (pages_ok h V6_6 (i:=141) (by decide) (l:=capM6S19N51_141) (by decide))
    (pages_ok h V6_6 (i:=142) (by decide) (l:=capM6S19N51_142) (by decide))))))
    (Nonpos.plus (Nonpos.plus (Nonpos.plus (pages_ok h V6_6 (i:=143) (by decide) (l:=capM6S19N51_143) (by decide))
    (pages_ok h V6_6 (i:=144) (by decide) (l:=capM6S19N51_144) (by decide)))
    (Nonpos.plus (pages_ok h V6_6 (i:=145) (by decide) (l:=capM6S19N51_145) (by decide))
    (Nonpos.plus (pages_ok h V6_6 (i:=146) (by decide) (l:=capM6S19N51_146) (by decide))
    (pages_ok h V6_6 (i:=147) (by decide) (l:=capM6S19N51_147) (by decide)))))
    (Nonpos.plus (Nonpos.plus (pages_ok h V6_6 (i:=149) (by decide) (l:=capM6S19N51_149) (by decide))
    (pages_ok h V6_6 (i:=150) (by decide) (l:=capM6S19N51_150) (by decide)))
    (Nonpos.plus (pages_ok h V6_6 (i:=152) (by decide) (l:=capM6S19N51_152) (by decide))
    (Nonpos.plus (pages_ok h V6_6 (i:=154) (by decide) (l:=capM6S19N51_154) (by decide))
    (pages_ok h V6_6 (i:=155) (by decide) (l:=capM6S19N51_155) (by decide)))))))

end LeapsInBounds.Proofs.BookRamseyMore.Flags
