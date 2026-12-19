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

def capM6S20N53_64 : List Cap := [⟨2, 4, 5176730397086⟩, ⟨2, 3, 10485832274168⟩, ⟨1, 3, 23271441870401⟩, ⟨1, 2, 4991549583101⟩, ⟨0, 5, 7372639373423⟩, ⟨0, 4, 3192264676106⟩]

def capM6S20N53_65 : List Cap := [⟨2, 5, 11092310033335⟩, ⟨2, 4, 19053416537511⟩, ⟨2, 3, 6105221493244⟩, ⟨1, 2, 13904183978244⟩, ⟨0, 4, 8893933346658⟩]

def capM6S20N53_66 : List Cap := [⟨3, 4, 2708041293328⟩]

def capM6S20N53_67 : List Cap := [⟨3, 5, 1436616181722⟩, ⟨1, 5, 1182909975510⟩, ⟨1, 4, 145548971293⟩, ⟨1, 3, 1902372773143⟩, ⟨0, 1, 2106458463072⟩]

def capM6S20N53_68 : List Cap := [⟨3, 4, 879623486804⟩, ⟨2, 5, 1567597550438⟩, ⟨2, 4, 158447077828⟩, ⟨0, 1, 1182490973848⟩]

def capM6S20N53_69 : List Cap := [⟨3, 4, 5562630136209⟩, ⟨2, 5, 6862342909111⟩, ⟨2, 4, 709441236201⟩, ⟨2, 3, 3695941937145⟩, ⟨1, 5, 1863654733917⟩, ⟨1, 4, 5827897916516⟩, ⟨1, 3, 1196709035297⟩, ⟨0, 4, 2194875707304⟩, ⟨0, 3, 6187046458215⟩, ⟨0, 2, 7384228470740⟩]

def capM6S20N53_70 : List Cap := [⟨4, 5, 3607501696980⟩, ⟨2, 5, 3319515405977⟩, ⟨2, 3, 842976385501⟩, ⟨0, 2, 2566117379869⟩, ⟨0, 1, 4145331094614⟩]

def capM6S20N53_71 : List Cap := [⟨4, 5, 4149699931501⟩, ⟨2, 3, 1925020242502⟩, ⟨1, 5, 9956596507204⟩, ⟨1, 4, 3461694904854⟩, ⟨1, 3, 4891566064118⟩]

def capM6S20N53_72 : List Cap := [⟨3, 4, 21453575177145⟩, ⟨1, 5, 8221585998643⟩, ⟨1, 4, 81323688241098⟩]

def capM6S20N53_73 : List Cap := [⟨4, 5, 3957052752189⟩, ⟨2, 5, 84154672080⟩, ⟨2, 3, 19418943387922⟩, ⟨0, 3, 7509885355040⟩]

def capM6S20N53_74 : List Cap := [⟨2, 4, 36590555411446⟩, ⟨2, 3, 18091865775018⟩, ⟨0, 4, 4414517301098⟩]

def capM6S20N53_75 : List Cap := [⟨4, 5, 2194464382012⟩, ⟨2, 5, 46786142985028⟩, ⟨2, 4, 1706689514471⟩, ⟨1, 5, 3978972870881⟩, ⟨1, 4, 4791261054758⟩, ⟨1, 2, 711859489140⟩]

def capM6S20N53_76 : List Cap := [⟨2, 3, 36629838378⟩]

def capM6S20N53_77 : List Cap := [⟨3, 4, 440271893236⟩, ⟨2, 3, 4476778977962⟩]

def capM6S20N53_78 : List Cap := [⟨2, 3, 4370801346309⟩]

def capM6S20N53_79 : List Cap := [⟨1, 5, 3337736436606⟩, ⟨1, 4, 3602745832414⟩, ⟨0, 1, 3167346874009⟩]

def capM6S20N53_80 : List Cap := [⟨3, 5, 422731651365⟩, ⟨3, 4, 23739496428369⟩, ⟨2, 3, 16421075603053⟩, ⟨1, 5, 353391978344⟩, ⟨1, 4, 13810013804876⟩, ⟨1, 3, 11932732241014⟩, ⟨0, 1, 8135632417928⟩]

def capM6S20N53_81 : List Cap := [⟨4, 5, 3675792945907⟩, ⟨3, 4, 2742566992723⟩, ⟨2, 3, 5223435016868⟩, ⟨1, 4, 6124626965089⟩, ⟨0, 5, 3151639434338⟩, ⟨0, 1, 6604709406990⟩]

def capM6S20N53_82 : List Cap := [⟨2, 3, 13132403405133⟩, ⟨1, 4, 1075326907212⟩]

def capM6S20N53_83 : List Cap := [⟨2, 3, 12664209680090⟩, ⟨1, 3, 355408222479⟩]

def capM6S20N53_84 : List Cap := [⟨2, 3, 11399459599270⟩, ⟨1, 4, 11195586797883⟩, ⟨0, 4, 2956644900172⟩]

def capM6S20N53_85 : List Cap := [⟨2, 3, 4540153083404⟩, ⟨1, 3, 9880857439334⟩, ⟨0, 1, 3765390343061⟩]

def capM6S20N53_87 : List Cap := [⟨3, 4, 527113168069⟩, ⟨2, 5, 510166384097⟩]

def capM6S20N53_88 : List Cap := [⟨4, 5, 5106862938211⟩, ⟨3, 5, 784669743702⟩, ⟨1, 5, 1148651480365⟩]

def capM6S20N53_89 : List Cap := [⟨4, 5, 23940856948088⟩, ⟨3, 4, 9951440952649⟩, ⟨1, 5, 11895664769394⟩, ⟨1, 3, 2006153117581⟩, ⟨1, 2, 6352425948828⟩, ⟨0, 1, 12050716094489⟩]

def capM6S20N53_90 : List Cap := [⟨4, 5, 532255389654⟩, ⟨2, 3, 20321473144759⟩, ⟨1, 2, 5399819262514⟩, ⟨0, 4, 9957806241087⟩, ⟨0, 3, 10225478998650⟩]

def capM6S20N53_91 : List Cap := [⟨2, 5, 7600234395450⟩, ⟨2, 4, 90642402857⟩, ⟨1, 3, 4339667553837⟩]

def capM6S20N53_92 : List Cap := [⟨3, 5, 21861955218953⟩, ⟨2, 4, 18258073472487⟩, ⟨1, 5, 4279657089562⟩, ⟨1, 4, 54249775828600⟩, ⟨1, 3, 802333020567⟩, ⟨0, 4, 6683104755035⟩, ⟨0, 3, 13174568266530⟩]

def capM6S20N53_93 : List Cap := [⟨3, 5, 782462106318⟩, ⟨2, 5, 8276842224092⟩, ⟨1, 2, 6170949655278⟩, ⟨0, 5, 523246521628⟩, ⟨0, 3, 6419031365114⟩]

def capM6S20N53_94 : List Cap := [⟨3, 5, 21227678088757⟩, ⟨3, 4, 9018838711550⟩, ⟨2, 4, 30598652276247⟩, ⟨1, 4, 36867503825334⟩, ⟨1, 3, 20063118966979⟩, ⟨1, 2, 11791412550423⟩, ⟨0, 4, 37879860197925⟩, ⟨0, 3, 8370889508216⟩, ⟨0, 2, 7253670185349⟩]

def capM6S20N53_95 : List Cap := [⟨3, 5, 7893022070088⟩, ⟨2, 5, 29721714677637⟩, ⟨2, 4, 4490497762677⟩, ⟨2, 3, 43668646627665⟩, ⟨1, 2, 13868188819758⟩]

def capM6S20N53_96 : List Cap := [⟨4, 5, 445482922115⟩, ⟨2, 3, 4469585681783⟩, ⟨1, 5, 1753146515480⟩, ⟨0, 4, 3676434711023⟩]

def raw_packetM6S20N53_2 : Packet := (plus (plus (plus (plus (plus (pageBlock 53 6 5 19 (get S6_6 64) (E6_6[64]?.getD []) capM6S20N53_64) (pageBlock 53 6 5 19 (get S6_6 65) (E6_6[65]?.getD []) capM6S20N53_65)) (plus (pageBlock 53 6 5 19 (get S6_6 66) (E6_6[66]?.getD []) capM6S20N53_66) (pageBlock 53 6 5 19 (get S6_6 67) (E6_6[67]?.getD []) capM6S20N53_67))) (plus (plus (pageBlock 53 6 5 19 (get S6_6 68) (E6_6[68]?.getD []) capM6S20N53_68) (pageBlock 53 6 5 19 (get S6_6 69) (E6_6[69]?.getD []) capM6S20N53_69)) (plus (pageBlock 53 6 5 19 (get S6_6 70) (E6_6[70]?.getD []) capM6S20N53_70) (pageBlock 53 6 5 19 (get S6_6 71) (E6_6[71]?.getD []) capM6S20N53_71)))) (plus (plus (plus (pageBlock 53 6 5 19 (get S6_6 72) (E6_6[72]?.getD []) capM6S20N53_72) (pageBlock 53 6 5 19 (get S6_6 73) (E6_6[73]?.getD []) capM6S20N53_73)) (plus (pageBlock 53 6 5 19 (get S6_6 74) (E6_6[74]?.getD []) capM6S20N53_74) (pageBlock 53 6 5 19 (get S6_6 75) (E6_6[75]?.getD []) capM6S20N53_75))) (plus (plus (pageBlock 53 6 5 19 (get S6_6 76) (E6_6[76]?.getD []) capM6S20N53_76) (pageBlock 53 6 5 19 (get S6_6 77) (E6_6[77]?.getD []) capM6S20N53_77)) (plus (pageBlock 53 6 5 19 (get S6_6 78) (E6_6[78]?.getD []) capM6S20N53_78) (pageBlock 53 6 5 19 (get S6_6 79) (E6_6[79]?.getD []) capM6S20N53_79))))) (plus (plus (plus (plus (pageBlock 53 6 5 19 (get S6_6 80) (E6_6[80]?.getD []) capM6S20N53_80) (pageBlock 53 6 5 19 (get S6_6 81) (E6_6[81]?.getD []) capM6S20N53_81)) (plus (pageBlock 53 6 5 19 (get S6_6 82) (E6_6[82]?.getD []) capM6S20N53_82) (pageBlock 53 6 5 19 (get S6_6 83) (E6_6[83]?.getD []) capM6S20N53_83))) (plus (plus (pageBlock 53 6 5 19 (get S6_6 84) (E6_6[84]?.getD []) capM6S20N53_84) (pageBlock 53 6 5 19 (get S6_6 85) (E6_6[85]?.getD []) capM6S20N53_85)) (plus (pageBlock 53 6 5 19 (get S6_6 87) (E6_6[87]?.getD []) capM6S20N53_87) (pageBlock 53 6 5 19 (get S6_6 88) (E6_6[88]?.getD []) capM6S20N53_88)))) (plus (plus (plus (pageBlock 53 6 5 19 (get S6_6 89) (E6_6[89]?.getD []) capM6S20N53_89) (pageBlock 53 6 5 19 (get S6_6 90) (E6_6[90]?.getD []) capM6S20N53_90)) (plus (pageBlock 53 6 5 19 (get S6_6 91) (E6_6[91]?.getD []) capM6S20N53_91) (pageBlock 53 6 5 19 (get S6_6 92) (E6_6[92]?.getD []) capM6S20N53_92))) (plus (plus (pageBlock 53 6 5 19 (get S6_6 93) (E6_6[93]?.getD []) capM6S20N53_93) (pageBlock 53 6 5 19 (get S6_6 94) (E6_6[94]?.getD []) capM6S20N53_94)) (plus (pageBlock 53 6 5 19 (get S6_6 95) (E6_6[95]?.getD []) capM6S20N53_95) (pageBlock 53 6 5 19 (get S6_6 96) (E6_6[96]?.getD []) capM6S20N53_96))))))

def packetM6S20N53_2 : Packet := fromPair (eval% toPair (raw_packetM6S20N53_2))

theorem negM6S20N53_2 {A : Mat 53} (h : Avoiding 5 19 A) :
    Nonpos (freq A 7 S6_7) packetM6S20N53_2 := by
  have eq : raw_packetM6S20N53_2 = packetM6S20N53_2 := by decide +kernel
  rw [←eq]
  exact (Nonpos.plus (Nonpos.plus (Nonpos.plus (Nonpos.plus (Nonpos.plus (pages_ok h V6_6 (i:=64) (by decide) (l:=capM6S20N53_64) (by decide))
    (pages_ok h V6_6 (i:=65) (by decide) (l:=capM6S20N53_65) (by decide)))
    (Nonpos.plus (pages_ok h V6_6 (i:=66) (by decide) (l:=capM6S20N53_66) (by decide))
    (pages_ok h V6_6 (i:=67) (by decide) (l:=capM6S20N53_67) (by decide))))
    (Nonpos.plus (Nonpos.plus (pages_ok h V6_6 (i:=68) (by decide) (l:=capM6S20N53_68) (by decide))
    (pages_ok h V6_6 (i:=69) (by decide) (l:=capM6S20N53_69) (by decide)))
    (Nonpos.plus (pages_ok h V6_6 (i:=70) (by decide) (l:=capM6S20N53_70) (by decide))
    (pages_ok h V6_6 (i:=71) (by decide) (l:=capM6S20N53_71) (by decide)))))
    (Nonpos.plus (Nonpos.plus (Nonpos.plus (pages_ok h V6_6 (i:=72) (by decide) (l:=capM6S20N53_72) (by decide))
    (pages_ok h V6_6 (i:=73) (by decide) (l:=capM6S20N53_73) (by decide)))
    (Nonpos.plus (pages_ok h V6_6 (i:=74) (by decide) (l:=capM6S20N53_74) (by decide))
    (pages_ok h V6_6 (i:=75) (by decide) (l:=capM6S20N53_75) (by decide))))
    (Nonpos.plus (Nonpos.plus (pages_ok h V6_6 (i:=76) (by decide) (l:=capM6S20N53_76) (by decide))
    (pages_ok h V6_6 (i:=77) (by decide) (l:=capM6S20N53_77) (by decide)))
    (Nonpos.plus (pages_ok h V6_6 (i:=78) (by decide) (l:=capM6S20N53_78) (by decide))
    (pages_ok h V6_6 (i:=79) (by decide) (l:=capM6S20N53_79) (by decide))))))
    (Nonpos.plus (Nonpos.plus (Nonpos.plus (Nonpos.plus (pages_ok h V6_6 (i:=80) (by decide) (l:=capM6S20N53_80) (by decide))
    (pages_ok h V6_6 (i:=81) (by decide) (l:=capM6S20N53_81) (by decide)))
    (Nonpos.plus (pages_ok h V6_6 (i:=82) (by decide) (l:=capM6S20N53_82) (by decide))
    (pages_ok h V6_6 (i:=83) (by decide) (l:=capM6S20N53_83) (by decide))))
    (Nonpos.plus (Nonpos.plus (pages_ok h V6_6 (i:=84) (by decide) (l:=capM6S20N53_84) (by decide))
    (pages_ok h V6_6 (i:=85) (by decide) (l:=capM6S20N53_85) (by decide)))
    (Nonpos.plus (pages_ok h V6_6 (i:=87) (by decide) (l:=capM6S20N53_87) (by decide))
    (pages_ok h V6_6 (i:=88) (by decide) (l:=capM6S20N53_88) (by decide)))))
    (Nonpos.plus (Nonpos.plus (Nonpos.plus (pages_ok h V6_6 (i:=89) (by decide) (l:=capM6S20N53_89) (by decide))
    (pages_ok h V6_6 (i:=90) (by decide) (l:=capM6S20N53_90) (by decide)))
    (Nonpos.plus (pages_ok h V6_6 (i:=91) (by decide) (l:=capM6S20N53_91) (by decide))
    (pages_ok h V6_6 (i:=92) (by decide) (l:=capM6S20N53_92) (by decide))))
    (Nonpos.plus (Nonpos.plus (pages_ok h V6_6 (i:=93) (by decide) (l:=capM6S20N53_93) (by decide))
    (pages_ok h V6_6 (i:=94) (by decide) (l:=capM6S20N53_94) (by decide)))
    (Nonpos.plus (pages_ok h V6_6 (i:=95) (by decide) (l:=capM6S20N53_95) (by decide))
    (pages_ok h V6_6 (i:=96) (by decide) (l:=capM6S20N53_96) (by decide)))))))

end LeapsInBounds.Proofs.BookRamseyMore.Flags
