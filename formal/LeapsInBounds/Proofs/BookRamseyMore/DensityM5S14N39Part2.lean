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

def capM5S14N39_64 : List Cap := [⟨2, 5, 3739980410821⟩, ⟨2, 3, 5103308966722⟩, ⟨1, 5, 1219969412929⟩, ⟨1, 3, 1408503771022⟩, ⟨0, 5, 4905781637354⟩]

def capM5S14N39_65 : List Cap := [⟨2, 4, 56142687966905⟩, ⟨2, 3, 61460593676854⟩, ⟨1, 2, 13118935358336⟩, ⟨0, 4, 34427963560438⟩]

def capM5S14N39_66 : List Cap := [⟨4, 5, 1446905612765⟩, ⟨3, 4, 20214014418⟩, ⟨2, 5, 3080660901878⟩, ⟨2, 4, 22832971635350⟩, ⟨0, 2, 790739627199⟩]

def capM5S14N39_67 : List Cap := [⟨3, 5, 998707452707⟩, ⟨2, 3, 522905151113⟩, ⟨1, 3, 308896820052⟩, ⟨0, 1, 1225500589729⟩]

def capM5S14N39_68 : List Cap := [⟨2, 5, 36148256250⟩, ⟨2, 4, 349189312489⟩]

def capM5S14N39_69 : List Cap := [⟨2, 5, 8992278621279⟩, ⟨2, 4, 2144181583210⟩, ⟨1, 5, 2062867835931⟩, ⟨1, 4, 5331182304868⟩, ⟨1, 3, 4300778303220⟩, ⟨1, 2, 3421166946269⟩, ⟨0, 2, 4555725706173⟩]

def capM5S14N39_70 : List Cap := [⟨4, 5, 3031683283129⟩, ⟨2, 3, 3281820177531⟩, ⟨1, 3, 993778493521⟩, ⟨0, 1, 3129006985103⟩]

def capM5S14N39_71 : List Cap := [⟨1, 3, 81337606060⟩]

def capM5S14N39_72 : List Cap := [⟨3, 4, 9979889416778⟩, ⟨1, 4, 39521386987728⟩, ⟨1, 2, 1317899692340⟩]

def capM5S14N39_73 : List Cap := [⟨3, 5, 826561980517⟩, ⟨2, 5, 5319048602532⟩, ⟨2, 3, 25797064811365⟩, ⟨1, 2, 693750777615⟩, ⟨0, 5, 2347061442403⟩, ⟨0, 3, 9335490633877⟩]

def capM5S14N39_74 : List Cap := [⟨2, 3, 16472472821221⟩, ⟨1, 4, 13152090050712⟩, ⟨0, 4, 30071324886000⟩, ⟨0, 3, 6010876015550⟩, ⟨0, 2, 9709621677790⟩]

def capM5S14N39_75 : List Cap := [⟨3, 4, 919402784964⟩, ⟨2, 5, 8401300187819⟩, ⟨2, 4, 10202129061913⟩, ⟨1, 5, 1494312280588⟩, ⟨0, 5, 2650947103897⟩]

def capM5S14N39_77 : List Cap := [⟨2, 3, 1114910833647⟩]

def capM5S14N39_78 : List Cap := [⟨4, 5, 1682820213880⟩]

def capM5S14N39_79 : List Cap := [⟨4, 5, 1030190352568⟩, ⟨3, 5, 2062181760669⟩, ⟨1, 5, 3927342190855⟩, ⟨0, 1, 5404008906403⟩]

def capM5S14N39_80 : List Cap := [⟨3, 4, 49096099454483⟩, ⟨2, 3, 36930271020686⟩, ⟨1, 5, 2165318309406⟩, ⟨1, 4, 36804755982161⟩, ⟨1, 3, 78735667160495⟩, ⟨0, 1, 6998374878397⟩]

def capM5S14N39_81 : List Cap := [⟨4, 5, 1997337689495⟩, ⟨3, 4, 5539624757300⟩, ⟨1, 3, 9675423854198⟩, ⟨0, 4, 7280852129084⟩, ⟨0, 1, 8103005655783⟩]

def capM5S14N39_82 : List Cap := [⟨2, 3, 5471650015767⟩, ⟨1, 4, 7540807477259⟩, ⟨1, 3, 42838648467264⟩, ⟨0, 1, 6235577544273⟩]

def capM5S14N39_83 : List Cap := [⟨1, 3, 18088449039404⟩]

def capM5S14N39_84 : List Cap := [⟨3, 5, 3196597617094⟩, ⟨3, 4, 491630449638⟩, ⟨1, 4, 43345325645657⟩, ⟨0, 4, 13927884478374⟩, ⟨0, 3, 38354869771617⟩, ⟨0, 1, 18060281031434⟩]

def capM5S14N39_85 : List Cap := [⟨3, 5, 3345165586972⟩, ⟨2, 3, 2198347037968⟩, ⟨1, 3, 9491939647980⟩, ⟨0, 1, 2324132400346⟩]

def capM5S14N39_86 : List Cap := [⟨4, 5, 16723211801408⟩, ⟨2, 3, 14564516784353⟩]

def capM5S14N39_87 : List Cap := [⟨4, 5, 2929311028146⟩, ⟨2, 5, 113133879646⟩]

def capM5S14N39_88 : List Cap := [⟨3, 5, 384647466590⟩, ⟨1, 4, 660043575010⟩]

def capM5S14N39_89 : List Cap := [⟨4, 5, 7251310959405⟩, ⟨3, 4, 4882382311617⟩, ⟨1, 5, 8759234774594⟩, ⟨1, 3, 1841732603931⟩, ⟨0, 1, 1236354572423⟩]

def capM5S14N39_90 : List Cap := [⟨3, 4, 9982966716116⟩, ⟨2, 5, 5585527213048⟩, ⟨2, 4, 5091071524648⟩, ⟨2, 3, 63945614285049⟩, ⟨0, 4, 21301799019665⟩, ⟨0, 3, 18646817531609⟩]

def capM5S14N39_91 : List Cap := [⟨2, 5, 6092312432572⟩, ⟨1, 3, 4588152661275⟩]

def capM5S14N39_92 : List Cap := [⟨4, 5, 1609284203129⟩, ⟨3, 5, 10956718932470⟩, ⟨2, 4, 10961839314218⟩, ⟨1, 4, 27119100047327⟩, ⟨1, 3, 534871833888⟩, ⟨0, 3, 4979966001084⟩]

def capM5S14N39_93 : List Cap := [⟨3, 5, 2098150534030⟩, ⟨1, 2, 4262966836090⟩, ⟨0, 5, 1184754061540⟩, ⟨0, 3, 1916124216762⟩]

def capM5S14N39_94 : List Cap := [⟨3, 5, 26386968675716⟩, ⟨3, 4, 24842076143982⟩, ⟨2, 4, 47312663594087⟩, ⟨1, 4, 72438855759330⟩, ⟨1, 3, 33333340467830⟩, ⟨1, 2, 5739614650359⟩, ⟨0, 4, 51243394973889⟩, ⟨0, 1, 8667704173868⟩]

def capM5S14N39_95 : List Cap := [⟨3, 5, 8451495488773⟩, ⟨2, 5, 60151870895691⟩, ⟨1, 2, 9400804525287⟩]

def capM5S14N39_96 : List Cap := [⟨4, 5, 809496664511⟩, ⟨2, 3, 4411777459373⟩, ⟨0, 4, 5139914702318⟩]

def raw_packetM5S14N39_2 : Packet := (plus (plus (plus (plus (plus (pageBlock 39 6 4 13 (get S5_6 64) (E5_6[64]?.getD []) capM5S14N39_64) (pageBlock 39 6 4 13 (get S5_6 65) (E5_6[65]?.getD []) capM5S14N39_65)) (plus (pageBlock 39 6 4 13 (get S5_6 66) (E5_6[66]?.getD []) capM5S14N39_66) (pageBlock 39 6 4 13 (get S5_6 67) (E5_6[67]?.getD []) capM5S14N39_67))) (plus (plus (pageBlock 39 6 4 13 (get S5_6 68) (E5_6[68]?.getD []) capM5S14N39_68) (pageBlock 39 6 4 13 (get S5_6 69) (E5_6[69]?.getD []) capM5S14N39_69)) (plus (pageBlock 39 6 4 13 (get S5_6 70) (E5_6[70]?.getD []) capM5S14N39_70) (pageBlock 39 6 4 13 (get S5_6 71) (E5_6[71]?.getD []) capM5S14N39_71)))) (plus (plus (plus (pageBlock 39 6 4 13 (get S5_6 72) (E5_6[72]?.getD []) capM5S14N39_72) (pageBlock 39 6 4 13 (get S5_6 73) (E5_6[73]?.getD []) capM5S14N39_73)) (plus (pageBlock 39 6 4 13 (get S5_6 74) (E5_6[74]?.getD []) capM5S14N39_74) (pageBlock 39 6 4 13 (get S5_6 75) (E5_6[75]?.getD []) capM5S14N39_75))) (plus (plus (pageBlock 39 6 4 13 (get S5_6 77) (E5_6[77]?.getD []) capM5S14N39_77) (pageBlock 39 6 4 13 (get S5_6 78) (E5_6[78]?.getD []) capM5S14N39_78)) (plus (pageBlock 39 6 4 13 (get S5_6 79) (E5_6[79]?.getD []) capM5S14N39_79) (pageBlock 39 6 4 13 (get S5_6 80) (E5_6[80]?.getD []) capM5S14N39_80))))) (plus (plus (plus (plus (pageBlock 39 6 4 13 (get S5_6 81) (E5_6[81]?.getD []) capM5S14N39_81) (pageBlock 39 6 4 13 (get S5_6 82) (E5_6[82]?.getD []) capM5S14N39_82)) (plus (pageBlock 39 6 4 13 (get S5_6 83) (E5_6[83]?.getD []) capM5S14N39_83) (pageBlock 39 6 4 13 (get S5_6 84) (E5_6[84]?.getD []) capM5S14N39_84))) (plus (plus (pageBlock 39 6 4 13 (get S5_6 85) (E5_6[85]?.getD []) capM5S14N39_85) (pageBlock 39 6 4 13 (get S5_6 86) (E5_6[86]?.getD []) capM5S14N39_86)) (plus (pageBlock 39 6 4 13 (get S5_6 87) (E5_6[87]?.getD []) capM5S14N39_87) (pageBlock 39 6 4 13 (get S5_6 88) (E5_6[88]?.getD []) capM5S14N39_88)))) (plus (plus (plus (pageBlock 39 6 4 13 (get S5_6 89) (E5_6[89]?.getD []) capM5S14N39_89) (pageBlock 39 6 4 13 (get S5_6 90) (E5_6[90]?.getD []) capM5S14N39_90)) (plus (pageBlock 39 6 4 13 (get S5_6 91) (E5_6[91]?.getD []) capM5S14N39_91) (pageBlock 39 6 4 13 (get S5_6 92) (E5_6[92]?.getD []) capM5S14N39_92))) (plus (plus (pageBlock 39 6 4 13 (get S5_6 93) (E5_6[93]?.getD []) capM5S14N39_93) (pageBlock 39 6 4 13 (get S5_6 94) (E5_6[94]?.getD []) capM5S14N39_94)) (plus (pageBlock 39 6 4 13 (get S5_6 95) (E5_6[95]?.getD []) capM5S14N39_95) (pageBlock 39 6 4 13 (get S5_6 96) (E5_6[96]?.getD []) capM5S14N39_96))))))

def packetM5S14N39_2 : Packet := fromPair (eval% toPair (raw_packetM5S14N39_2))

theorem negM5S14N39_2 {A : Mat 39} (h : Avoiding 4 13 A) :
    Nonpos (freq A 7 S5_7) packetM5S14N39_2 := by
  have eq : raw_packetM5S14N39_2 = packetM5S14N39_2 := by decide +kernel
  rw [←eq]
  exact (Nonpos.plus (Nonpos.plus (Nonpos.plus (Nonpos.plus (Nonpos.plus (pages_ok h V5_6 (i:=64) (by decide) (l:=capM5S14N39_64) (by decide))
    (pages_ok h V5_6 (i:=65) (by decide) (l:=capM5S14N39_65) (by decide)))
    (Nonpos.plus (pages_ok h V5_6 (i:=66) (by decide) (l:=capM5S14N39_66) (by decide))
    (pages_ok h V5_6 (i:=67) (by decide) (l:=capM5S14N39_67) (by decide))))
    (Nonpos.plus (Nonpos.plus (pages_ok h V5_6 (i:=68) (by decide) (l:=capM5S14N39_68) (by decide))
    (pages_ok h V5_6 (i:=69) (by decide) (l:=capM5S14N39_69) (by decide)))
    (Nonpos.plus (pages_ok h V5_6 (i:=70) (by decide) (l:=capM5S14N39_70) (by decide))
    (pages_ok h V5_6 (i:=71) (by decide) (l:=capM5S14N39_71) (by decide)))))
    (Nonpos.plus (Nonpos.plus (Nonpos.plus (pages_ok h V5_6 (i:=72) (by decide) (l:=capM5S14N39_72) (by decide))
    (pages_ok h V5_6 (i:=73) (by decide) (l:=capM5S14N39_73) (by decide)))
    (Nonpos.plus (pages_ok h V5_6 (i:=74) (by decide) (l:=capM5S14N39_74) (by decide))
    (pages_ok h V5_6 (i:=75) (by decide) (l:=capM5S14N39_75) (by decide))))
    (Nonpos.plus (Nonpos.plus (pages_ok h V5_6 (i:=77) (by decide) (l:=capM5S14N39_77) (by decide))
    (pages_ok h V5_6 (i:=78) (by decide) (l:=capM5S14N39_78) (by decide)))
    (Nonpos.plus (pages_ok h V5_6 (i:=79) (by decide) (l:=capM5S14N39_79) (by decide))
    (pages_ok h V5_6 (i:=80) (by decide) (l:=capM5S14N39_80) (by decide))))))
    (Nonpos.plus (Nonpos.plus (Nonpos.plus (Nonpos.plus (pages_ok h V5_6 (i:=81) (by decide) (l:=capM5S14N39_81) (by decide))
    (pages_ok h V5_6 (i:=82) (by decide) (l:=capM5S14N39_82) (by decide)))
    (Nonpos.plus (pages_ok h V5_6 (i:=83) (by decide) (l:=capM5S14N39_83) (by decide))
    (pages_ok h V5_6 (i:=84) (by decide) (l:=capM5S14N39_84) (by decide))))
    (Nonpos.plus (Nonpos.plus (pages_ok h V5_6 (i:=85) (by decide) (l:=capM5S14N39_85) (by decide))
    (pages_ok h V5_6 (i:=86) (by decide) (l:=capM5S14N39_86) (by decide)))
    (Nonpos.plus (pages_ok h V5_6 (i:=87) (by decide) (l:=capM5S14N39_87) (by decide))
    (pages_ok h V5_6 (i:=88) (by decide) (l:=capM5S14N39_88) (by decide)))))
    (Nonpos.plus (Nonpos.plus (Nonpos.plus (pages_ok h V5_6 (i:=89) (by decide) (l:=capM5S14N39_89) (by decide))
    (pages_ok h V5_6 (i:=90) (by decide) (l:=capM5S14N39_90) (by decide)))
    (Nonpos.plus (pages_ok h V5_6 (i:=91) (by decide) (l:=capM5S14N39_91) (by decide))
    (pages_ok h V5_6 (i:=92) (by decide) (l:=capM5S14N39_92) (by decide))))
    (Nonpos.plus (Nonpos.plus (pages_ok h V5_6 (i:=93) (by decide) (l:=capM5S14N39_93) (by decide))
    (pages_ok h V5_6 (i:=94) (by decide) (l:=capM5S14N39_94) (by decide)))
    (Nonpos.plus (pages_ok h V5_6 (i:=95) (by decide) (l:=capM5S14N39_95) (by decide))
    (pages_ok h V5_6 (i:=96) (by decide) (l:=capM5S14N39_96) (by decide)))))))

end LeapsInBounds.Proofs.BookRamseyMore.Flags
