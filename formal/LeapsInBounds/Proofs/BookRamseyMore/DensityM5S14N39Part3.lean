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

def capM5S14N39_97 : List Cap := [⟨3, 4, 49460213763300⟩, ⟨2, 3, 30581584781595⟩, ⟨0, 4, 125422645245551⟩]

def capM5S14N39_98 : List Cap := [⟨3, 4, 144223593904339⟩, ⟨2, 3, 39770847022048⟩, ⟨0, 5, 15204393569260⟩]

def capM5S14N39_99 : List Cap := [⟨3, 5, 533923601128⟩, ⟨3, 4, 322524100457⟩, ⟨2, 3, 588063830643⟩]

def capM5S14N39_100 : List Cap := [⟨3, 5, 50122957111⟩, ⟨0, 2, 669801933311⟩]

def capM5S14N39_101 : List Cap := [⟨4, 5, 21975603414988⟩, ⟨3, 5, 3689256470281⟩, ⟨2, 3, 16110252259410⟩, ⟨1, 4, 14515542951215⟩, ⟨1, 3, 50362993498721⟩, ⟨0, 1, 15086511086404⟩]

def capM5S14N39_102 : List Cap := [⟨3, 4, 5472740104103⟩, ⟨2, 4, 4196311870749⟩, ⟨1, 2, 3682660892856⟩, ⟨0, 4, 4566667018664⟩, ⟨0, 2, 5973648915509⟩]

def capM5S14N39_103 : List Cap := [⟨3, 4, 11500289119485⟩, ⟨2, 3, 6946853632847⟩, ⟨1, 5, 10800976913929⟩, ⟨1, 4, 7470402031697⟩, ⟨0, 1, 1624572729594⟩]

def capM5S14N39_104 : List Cap := [⟨4, 5, 2115113624925⟩, ⟨3, 5, 3907692044873⟩, ⟨3, 4, 9252398192066⟩, ⟨2, 4, 11108992484601⟩, ⟨2, 3, 18601751321658⟩, ⟨1, 3, 17203582389805⟩]

def capM5S14N39_105 : List Cap := [⟨3, 4, 112762235502174⟩, ⟨2, 4, 179565366819170⟩, ⟨1, 5, 51573379718824⟩, ⟨1, 2, 111213281515260⟩, ⟨0, 5, 18546060450547⟩, ⟨0, 4, 110960728304777⟩, ⟨0, 2, 156704539432132⟩]

def capM5S14N39_106 : List Cap := [⟨4, 5, 51946078555729⟩, ⟨3, 4, 19415788286247⟩, ⟨2, 5, 104338980205212⟩, ⟨2, 4, 42037166522530⟩, ⟨1, 5, 60621344639536⟩, ⟨0, 5, 40372750098071⟩]

def capM5S14N39_107 : List Cap := [⟨2, 3, 16093503979908⟩]

def capM5S14N39_108 : List Cap := [⟨3, 4, 22227977217075⟩, ⟨2, 3, 363891242464⟩, ⟨1, 4, 10139403920810⟩, ⟨1, 3, 26054234394963⟩, ⟨1, 2, 20992742701044⟩, ⟨0, 1, 16142350780705⟩]

def capM5S14N39_109 : List Cap := [⟨3, 5, 13182352859583⟩, ⟨2, 4, 19568838781763⟩, ⟨2, 3, 18166111216240⟩, ⟨1, 2, 9741901175873⟩, ⟨0, 3, 20476292514796⟩]

def capM5S14N39_111 : List Cap := [⟨3, 4, 3709682694939⟩, ⟨1, 2, 9951595327343⟩]

def capM5S14N39_112 : List Cap := [⟨4, 5, 22672200053179⟩, ⟨2, 5, 25172715321432⟩, ⟨2, 4, 11233250429467⟩, ⟨1, 2, 34835908593962⟩, ⟨0, 5, 8725279103511⟩, ⟨0, 2, 25274050648549⟩]

def capM5S14N39_113 : List Cap := [⟨3, 4, 16098579698867⟩, ⟨1, 5, 45252168192⟩, ⟨1, 2, 226670102755622⟩]

def capM5S14N39_114 : List Cap := [⟨3, 4, 197768764739⟩]

def capM5S14N39_115 : List Cap := [⟨3, 4, 8323317790840⟩, ⟨1, 5, 9950751301424⟩, ⟨1, 4, 47531476726385⟩, ⟨0, 1, 3951090211173⟩]

def capM5S14N39_116 : List Cap := [⟨4, 5, 65661980457663⟩, ⟨2, 5, 21932718408967⟩, ⟨1, 2, 16175923268093⟩, ⟨0, 5, 65478201227660⟩]

def capM5S14N39_118 : List Cap := [⟨4, 5, 268776857435⟩]

def capM5S14N39_119 : List Cap := [⟨4, 5, 12760368893931⟩, ⟨1, 5, 18075366788069⟩]

def capM5S14N39_120 : List Cap := [⟨3, 5, 12814024827055⟩, ⟨2, 3, 36867764252860⟩, ⟨1, 2, 5126543951181⟩, ⟨0, 5, 1914847525282⟩, ⟨0, 2, 6776916384047⟩]

def capM5S14N39_121 : List Cap := [⟨2, 3, 893372217444⟩]

def capM5S14N39_122 : List Cap := [⟨4, 5, 669186062107⟩, ⟨0, 4, 1789573674300⟩]

def capM5S14N39_123 : List Cap := [⟨4, 5, 5883218162788⟩, ⟨2, 3, 15201329730497⟩]

def capM5S14N39_124 : List Cap := [⟨3, 5, 21936332143984⟩, ⟨2, 3, 14345158780106⟩, ⟨1, 3, 5851730606125⟩, ⟨1, 2, 21504047537295⟩]

def capM5S14N39_125 : List Cap := [⟨3, 5, 926100117250⟩, ⟨1, 5, 830868947682⟩, ⟨1, 3, 12972219213750⟩, ⟨0, 1, 6288861733771⟩]

def capM5S14N39_126 : List Cap := [⟨4, 5, 7788647462955⟩, ⟨3, 5, 1514293756843⟩, ⟨1, 5, 3504498394903⟩, ⟨1, 4, 2857476671665⟩, ⟨0, 1, 7929630310267⟩]

def capM5S14N39_127 : List Cap := [⟨3, 4, 18473476429172⟩, ⟨2, 3, 92186056948⟩, ⟨1, 4, 28036525285476⟩]

def capM5S14N39_128 : List Cap := [⟨4, 5, 3344302194580⟩, ⟨3, 5, 2216262028337⟩, ⟨1, 5, 15345091424023⟩, ⟨1, 4, 18431797755065⟩, ⟨1, 3, 24799664346580⟩]

def capM5S14N39_129 : List Cap := [⟨4, 5, 50060778555209⟩, ⟨3, 4, 18637130386704⟩, ⟨2, 3, 30439765527858⟩, ⟨1, 3, 32898985783487⟩]

def capM5S14N39_130 : List Cap := [⟨3, 5, 35751743896307⟩, ⟨3, 4, 36085349482292⟩, ⟨2, 3, 136172396985830⟩, ⟨1, 5, 33285125015970⟩, ⟨1, 4, 23812647013705⟩, ⟨1, 3, 106172049407135⟩, ⟨0, 3, 81822391747805⟩, ⟨0, 1, 63462467154789⟩]

def raw_packetM5S14N39_3 : Packet := (plus (plus (plus (plus (plus (pageBlock 39 6 4 13 (get S5_6 97) (E5_6[97]?.getD []) capM5S14N39_97) (pageBlock 39 6 4 13 (get S5_6 98) (E5_6[98]?.getD []) capM5S14N39_98)) (plus (pageBlock 39 6 4 13 (get S5_6 99) (E5_6[99]?.getD []) capM5S14N39_99) (pageBlock 39 6 4 13 (get S5_6 100) (E5_6[100]?.getD []) capM5S14N39_100))) (plus (plus (pageBlock 39 6 4 13 (get S5_6 101) (E5_6[101]?.getD []) capM5S14N39_101) (pageBlock 39 6 4 13 (get S5_6 102) (E5_6[102]?.getD []) capM5S14N39_102)) (plus (pageBlock 39 6 4 13 (get S5_6 103) (E5_6[103]?.getD []) capM5S14N39_103) (pageBlock 39 6 4 13 (get S5_6 104) (E5_6[104]?.getD []) capM5S14N39_104)))) (plus (plus (plus (pageBlock 39 6 4 13 (get S5_6 105) (E5_6[105]?.getD []) capM5S14N39_105) (pageBlock 39 6 4 13 (get S5_6 106) (E5_6[106]?.getD []) capM5S14N39_106)) (plus (pageBlock 39 6 4 13 (get S5_6 107) (E5_6[107]?.getD []) capM5S14N39_107) (pageBlock 39 6 4 13 (get S5_6 108) (E5_6[108]?.getD []) capM5S14N39_108))) (plus (plus (pageBlock 39 6 4 13 (get S5_6 109) (E5_6[109]?.getD []) capM5S14N39_109) (pageBlock 39 6 4 13 (get S5_6 111) (E5_6[111]?.getD []) capM5S14N39_111)) (plus (pageBlock 39 6 4 13 (get S5_6 112) (E5_6[112]?.getD []) capM5S14N39_112) (pageBlock 39 6 4 13 (get S5_6 113) (E5_6[113]?.getD []) capM5S14N39_113))))) (plus (plus (plus (plus (pageBlock 39 6 4 13 (get S5_6 114) (E5_6[114]?.getD []) capM5S14N39_114) (pageBlock 39 6 4 13 (get S5_6 115) (E5_6[115]?.getD []) capM5S14N39_115)) (plus (pageBlock 39 6 4 13 (get S5_6 116) (E5_6[116]?.getD []) capM5S14N39_116) (pageBlock 39 6 4 13 (get S5_6 118) (E5_6[118]?.getD []) capM5S14N39_118))) (plus (plus (pageBlock 39 6 4 13 (get S5_6 119) (E5_6[119]?.getD []) capM5S14N39_119) (pageBlock 39 6 4 13 (get S5_6 120) (E5_6[120]?.getD []) capM5S14N39_120)) (plus (pageBlock 39 6 4 13 (get S5_6 121) (E5_6[121]?.getD []) capM5S14N39_121) (pageBlock 39 6 4 13 (get S5_6 122) (E5_6[122]?.getD []) capM5S14N39_122)))) (plus (plus (plus (pageBlock 39 6 4 13 (get S5_6 123) (E5_6[123]?.getD []) capM5S14N39_123) (pageBlock 39 6 4 13 (get S5_6 124) (E5_6[124]?.getD []) capM5S14N39_124)) (plus (pageBlock 39 6 4 13 (get S5_6 125) (E5_6[125]?.getD []) capM5S14N39_125) (pageBlock 39 6 4 13 (get S5_6 126) (E5_6[126]?.getD []) capM5S14N39_126))) (plus (plus (pageBlock 39 6 4 13 (get S5_6 127) (E5_6[127]?.getD []) capM5S14N39_127) (pageBlock 39 6 4 13 (get S5_6 128) (E5_6[128]?.getD []) capM5S14N39_128)) (plus (pageBlock 39 6 4 13 (get S5_6 129) (E5_6[129]?.getD []) capM5S14N39_129) (pageBlock 39 6 4 13 (get S5_6 130) (E5_6[130]?.getD []) capM5S14N39_130))))))

def packetM5S14N39_3 : Packet := fromPair (eval% toPair (raw_packetM5S14N39_3))

theorem negM5S14N39_3 {A : Mat 39} (h : Avoiding 4 13 A) :
    Nonpos (freq A 7 S5_7) packetM5S14N39_3 := by
  have eq : raw_packetM5S14N39_3 = packetM5S14N39_3 := by decide +kernel
  rw [←eq]
  exact (Nonpos.plus (Nonpos.plus (Nonpos.plus (Nonpos.plus (Nonpos.plus (pages_ok h V5_6 (i:=97) (by decide) (l:=capM5S14N39_97) (by decide))
    (pages_ok h V5_6 (i:=98) (by decide) (l:=capM5S14N39_98) (by decide)))
    (Nonpos.plus (pages_ok h V5_6 (i:=99) (by decide) (l:=capM5S14N39_99) (by decide))
    (pages_ok h V5_6 (i:=100) (by decide) (l:=capM5S14N39_100) (by decide))))
    (Nonpos.plus (Nonpos.plus (pages_ok h V5_6 (i:=101) (by decide) (l:=capM5S14N39_101) (by decide))
    (pages_ok h V5_6 (i:=102) (by decide) (l:=capM5S14N39_102) (by decide)))
    (Nonpos.plus (pages_ok h V5_6 (i:=103) (by decide) (l:=capM5S14N39_103) (by decide))
    (pages_ok h V5_6 (i:=104) (by decide) (l:=capM5S14N39_104) (by decide)))))
    (Nonpos.plus (Nonpos.plus (Nonpos.plus (pages_ok h V5_6 (i:=105) (by decide) (l:=capM5S14N39_105) (by decide))
    (pages_ok h V5_6 (i:=106) (by decide) (l:=capM5S14N39_106) (by decide)))
    (Nonpos.plus (pages_ok h V5_6 (i:=107) (by decide) (l:=capM5S14N39_107) (by decide))
    (pages_ok h V5_6 (i:=108) (by decide) (l:=capM5S14N39_108) (by decide))))
    (Nonpos.plus (Nonpos.plus (pages_ok h V5_6 (i:=109) (by decide) (l:=capM5S14N39_109) (by decide))
    (pages_ok h V5_6 (i:=111) (by decide) (l:=capM5S14N39_111) (by decide)))
    (Nonpos.plus (pages_ok h V5_6 (i:=112) (by decide) (l:=capM5S14N39_112) (by decide))
    (pages_ok h V5_6 (i:=113) (by decide) (l:=capM5S14N39_113) (by decide))))))
    (Nonpos.plus (Nonpos.plus (Nonpos.plus (Nonpos.plus (pages_ok h V5_6 (i:=114) (by decide) (l:=capM5S14N39_114) (by decide))
    (pages_ok h V5_6 (i:=115) (by decide) (l:=capM5S14N39_115) (by decide)))
    (Nonpos.plus (pages_ok h V5_6 (i:=116) (by decide) (l:=capM5S14N39_116) (by decide))
    (pages_ok h V5_6 (i:=118) (by decide) (l:=capM5S14N39_118) (by decide))))
    (Nonpos.plus (Nonpos.plus (pages_ok h V5_6 (i:=119) (by decide) (l:=capM5S14N39_119) (by decide))
    (pages_ok h V5_6 (i:=120) (by decide) (l:=capM5S14N39_120) (by decide)))
    (Nonpos.plus (pages_ok h V5_6 (i:=121) (by decide) (l:=capM5S14N39_121) (by decide))
    (pages_ok h V5_6 (i:=122) (by decide) (l:=capM5S14N39_122) (by decide)))))
    (Nonpos.plus (Nonpos.plus (Nonpos.plus (pages_ok h V5_6 (i:=123) (by decide) (l:=capM5S14N39_123) (by decide))
    (pages_ok h V5_6 (i:=124) (by decide) (l:=capM5S14N39_124) (by decide)))
    (Nonpos.plus (pages_ok h V5_6 (i:=125) (by decide) (l:=capM5S14N39_125) (by decide))
    (pages_ok h V5_6 (i:=126) (by decide) (l:=capM5S14N39_126) (by decide))))
    (Nonpos.plus (Nonpos.plus (pages_ok h V5_6 (i:=127) (by decide) (l:=capM5S14N39_127) (by decide))
    (pages_ok h V5_6 (i:=128) (by decide) (l:=capM5S14N39_128) (by decide)))
    (Nonpos.plus (pages_ok h V5_6 (i:=129) (by decide) (l:=capM5S14N39_129) (by decide))
    (pages_ok h V5_6 (i:=130) (by decide) (l:=capM5S14N39_130) (by decide)))))))

end LeapsInBounds.Proofs.BookRamseyMore.Flags
