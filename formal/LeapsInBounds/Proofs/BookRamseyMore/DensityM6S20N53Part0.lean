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

def capM6S20N53_0 : List Cap := [⟨4, 5, 18182219⟩]

def capM6S20N53_1 : List Cap := [⟨1, 5, 34235063140⟩, ⟨0, 1, 94588166065⟩]

def capM6S20N53_2 : List Cap := [⟨4, 5, 138975932650⟩, ⟨1, 2, 450250764⟩]

def capM6S20N53_3 : List Cap := [⟨3, 5, 57869221964⟩, ⟨0, 5, 1076419964⟩]

def capM6S20N53_4 : List Cap := [⟨3, 4, 56351048918⟩]

def capM6S20N53_5 : List Cap := [⟨4, 5, 1135045253⟩]

def capM6S20N53_6 : List Cap := [⟨4, 5, 33848285373⟩, ⟨2, 3, 531512338621⟩]

def capM6S20N53_7 : List Cap := [⟨4, 5, 208541688545⟩, ⟨2, 4, 331579396278⟩, ⟨1, 2, 3120831321901⟩, ⟨0, 5, 283408354757⟩, ⟨0, 4, 1461829916953⟩]

def capM6S20N53_8 : List Cap := [⟨4, 5, 327680854494⟩, ⟨1, 2, 1219441689863⟩, ⟨0, 5, 635496207686⟩]

def capM6S20N53_9 : List Cap := [⟨1, 2, 378424067415⟩]

def capM6S20N53_10 : List Cap := [⟨3, 4, 78819863657⟩, ⟨1, 2, 128429617691⟩, ⟨0, 2, 876109465705⟩]

def capM6S20N53_11 : List Cap := [⟨4, 5, 190810232452⟩]

def capM6S20N53_12 : List Cap := [⟨1, 2, 361414618644⟩]

def capM6S20N53_13 : List Cap := [⟨4, 5, 359563331181⟩, ⟨2, 3, 1915445831204⟩, ⟨1, 2, 3402584890025⟩, ⟨0, 3, 2319509120617⟩]

def capM6S20N53_14 : List Cap := [⟨2, 4, 262105327809⟩, ⟨0, 5, 189292587009⟩]

def capM6S20N53_15 : List Cap := [⟨4, 5, 184588051600⟩, ⟨2, 5, 508695951716⟩, ⟨1, 2, 3509201826394⟩, ⟨0, 5, 968481746678⟩, ⟨0, 2, 1108622916703⟩]

def capM6S20N53_16 : List Cap := [⟨0, 1, 129575138937⟩]

def capM6S20N53_17 : List Cap := [⟨2, 5, 433894623979⟩, ⟨2, 4, 759039676620⟩, ⟨1, 4, 3632619830418⟩, ⟨0, 1, 363889791615⟩]

def capM6S20N53_18 : List Cap := [⟨2, 5, 1403760129085⟩, ⟨1, 5, 1114949237884⟩, ⟨1, 3, 7562452321261⟩, ⟨0, 2, 187201438538⟩, ⟨0, 1, 641531616118⟩]

def capM6S20N53_19 : List Cap := [⟨3, 5, 14874600761⟩, ⟨1, 2, 223453710914⟩]

def capM6S20N53_20 : List Cap := [⟨2, 3, 326119076552⟩, ⟨1, 3, 253633789080⟩, ⟨0, 1, 2872370446636⟩]

def capM6S20N53_21 : List Cap := [⟨4, 5, 194254280782⟩, ⟨3, 5, 641464381331⟩, ⟨0, 5, 150757998068⟩, ⟨0, 1, 985016213866⟩]

def capM6S20N53_22 : List Cap := [⟨3, 4, 21127782210⟩, ⟨1, 4, 1309006208271⟩]

def capM6S20N53_23 : List Cap := [⟨3, 4, 392897079231⟩, ⟨1, 4, 6232984416051⟩, ⟨1, 3, 1447959886462⟩]

def capM6S20N53_24 : List Cap := [⟨2, 5, 874824244331⟩, ⟨2, 3, 169294110780⟩, ⟨1, 5, 2346220966265⟩, ⟨1, 2, 888521827158⟩, ⟨0, 5, 2036642958939⟩]

def capM6S20N53_25 : List Cap := [⟨2, 3, 1497765528189⟩, ⟨0, 1, 5878990684938⟩]

def capM6S20N53_26 : List Cap := [⟨3, 5, 4793622282945⟩, ⟨3, 4, 2251880265170⟩, ⟨2, 3, 717341284206⟩, ⟨1, 3, 16421495803695⟩, ⟨0, 4, 6113548863851⟩, ⟨0, 3, 9994669982167⟩]

def capM6S20N53_27 : List Cap := [⟨2, 3, 443781399373⟩, ⟨1, 5, 1235916848249⟩, ⟨1, 3, 11070213489123⟩]

def capM6S20N53_28 : List Cap := [⟨3, 5, 264869765453⟩, ⟨2, 3, 1202074325981⟩, ⟨0, 1, 2070957944118⟩]

def capM6S20N53_29 : List Cap := [⟨3, 4, 548699351320⟩, ⟨1, 4, 779242794111⟩, ⟨0, 1, 722138742493⟩]

def capM6S20N53_30 : List Cap := [⟨4, 5, 713753429215⟩, ⟨3, 4, 388113485409⟩, ⟨1, 5, 277493561091⟩, ⟨1, 4, 381432364137⟩, ⟨0, 1, 1301641836710⟩]

def capM6S20N53_31 : List Cap := [⟨2, 3, 1358600199259⟩, ⟨0, 1, 30322237501⟩]

def raw_packetM6S20N53_0 : Packet := (plus (plus (plus (plus (plus (pageBlock 53 6 5 19 (get S6_6 0) (E6_6[0]?.getD []) capM6S20N53_0) (pageBlock 53 6 5 19 (get S6_6 1) (E6_6[1]?.getD []) capM6S20N53_1)) (plus (pageBlock 53 6 5 19 (get S6_6 2) (E6_6[2]?.getD []) capM6S20N53_2) (pageBlock 53 6 5 19 (get S6_6 3) (E6_6[3]?.getD []) capM6S20N53_3))) (plus (plus (pageBlock 53 6 5 19 (get S6_6 4) (E6_6[4]?.getD []) capM6S20N53_4) (pageBlock 53 6 5 19 (get S6_6 5) (E6_6[5]?.getD []) capM6S20N53_5)) (plus (pageBlock 53 6 5 19 (get S6_6 6) (E6_6[6]?.getD []) capM6S20N53_6) (pageBlock 53 6 5 19 (get S6_6 7) (E6_6[7]?.getD []) capM6S20N53_7)))) (plus (plus (plus (pageBlock 53 6 5 19 (get S6_6 8) (E6_6[8]?.getD []) capM6S20N53_8) (pageBlock 53 6 5 19 (get S6_6 9) (E6_6[9]?.getD []) capM6S20N53_9)) (plus (pageBlock 53 6 5 19 (get S6_6 10) (E6_6[10]?.getD []) capM6S20N53_10) (pageBlock 53 6 5 19 (get S6_6 11) (E6_6[11]?.getD []) capM6S20N53_11))) (plus (plus (pageBlock 53 6 5 19 (get S6_6 12) (E6_6[12]?.getD []) capM6S20N53_12) (pageBlock 53 6 5 19 (get S6_6 13) (E6_6[13]?.getD []) capM6S20N53_13)) (plus (pageBlock 53 6 5 19 (get S6_6 14) (E6_6[14]?.getD []) capM6S20N53_14) (pageBlock 53 6 5 19 (get S6_6 15) (E6_6[15]?.getD []) capM6S20N53_15))))) (plus (plus (plus (plus (pageBlock 53 6 5 19 (get S6_6 16) (E6_6[16]?.getD []) capM6S20N53_16) (pageBlock 53 6 5 19 (get S6_6 17) (E6_6[17]?.getD []) capM6S20N53_17)) (plus (pageBlock 53 6 5 19 (get S6_6 18) (E6_6[18]?.getD []) capM6S20N53_18) (pageBlock 53 6 5 19 (get S6_6 19) (E6_6[19]?.getD []) capM6S20N53_19))) (plus (plus (pageBlock 53 6 5 19 (get S6_6 20) (E6_6[20]?.getD []) capM6S20N53_20) (pageBlock 53 6 5 19 (get S6_6 21) (E6_6[21]?.getD []) capM6S20N53_21)) (plus (pageBlock 53 6 5 19 (get S6_6 22) (E6_6[22]?.getD []) capM6S20N53_22) (pageBlock 53 6 5 19 (get S6_6 23) (E6_6[23]?.getD []) capM6S20N53_23)))) (plus (plus (plus (pageBlock 53 6 5 19 (get S6_6 24) (E6_6[24]?.getD []) capM6S20N53_24) (pageBlock 53 6 5 19 (get S6_6 25) (E6_6[25]?.getD []) capM6S20N53_25)) (plus (pageBlock 53 6 5 19 (get S6_6 26) (E6_6[26]?.getD []) capM6S20N53_26) (pageBlock 53 6 5 19 (get S6_6 27) (E6_6[27]?.getD []) capM6S20N53_27))) (plus (plus (pageBlock 53 6 5 19 (get S6_6 28) (E6_6[28]?.getD []) capM6S20N53_28) (pageBlock 53 6 5 19 (get S6_6 29) (E6_6[29]?.getD []) capM6S20N53_29)) (plus (pageBlock 53 6 5 19 (get S6_6 30) (E6_6[30]?.getD []) capM6S20N53_30) (pageBlock 53 6 5 19 (get S6_6 31) (E6_6[31]?.getD []) capM6S20N53_31))))))

def packetM6S20N53_0 : Packet := fromPair (eval% toPair (raw_packetM6S20N53_0))

theorem negM6S20N53_0 {A : Mat 53} (h : Avoiding 5 19 A) :
    Nonpos (freq A 7 S6_7) packetM6S20N53_0 := by
  have eq : raw_packetM6S20N53_0 = packetM6S20N53_0 := by decide +kernel
  rw [←eq]
  exact (Nonpos.plus (Nonpos.plus (Nonpos.plus (Nonpos.plus (Nonpos.plus (pages_ok h V6_6 (i:=0) (by decide) (l:=capM6S20N53_0) (by decide))
    (pages_ok h V6_6 (i:=1) (by decide) (l:=capM6S20N53_1) (by decide)))
    (Nonpos.plus (pages_ok h V6_6 (i:=2) (by decide) (l:=capM6S20N53_2) (by decide))
    (pages_ok h V6_6 (i:=3) (by decide) (l:=capM6S20N53_3) (by decide))))
    (Nonpos.plus (Nonpos.plus (pages_ok h V6_6 (i:=4) (by decide) (l:=capM6S20N53_4) (by decide))
    (pages_ok h V6_6 (i:=5) (by decide) (l:=capM6S20N53_5) (by decide)))
    (Nonpos.plus (pages_ok h V6_6 (i:=6) (by decide) (l:=capM6S20N53_6) (by decide))
    (pages_ok h V6_6 (i:=7) (by decide) (l:=capM6S20N53_7) (by decide)))))
    (Nonpos.plus (Nonpos.plus (Nonpos.plus (pages_ok h V6_6 (i:=8) (by decide) (l:=capM6S20N53_8) (by decide))
    (pages_ok h V6_6 (i:=9) (by decide) (l:=capM6S20N53_9) (by decide)))
    (Nonpos.plus (pages_ok h V6_6 (i:=10) (by decide) (l:=capM6S20N53_10) (by decide))
    (pages_ok h V6_6 (i:=11) (by decide) (l:=capM6S20N53_11) (by decide))))
    (Nonpos.plus (Nonpos.plus (pages_ok h V6_6 (i:=12) (by decide) (l:=capM6S20N53_12) (by decide))
    (pages_ok h V6_6 (i:=13) (by decide) (l:=capM6S20N53_13) (by decide)))
    (Nonpos.plus (pages_ok h V6_6 (i:=14) (by decide) (l:=capM6S20N53_14) (by decide))
    (pages_ok h V6_6 (i:=15) (by decide) (l:=capM6S20N53_15) (by decide))))))
    (Nonpos.plus (Nonpos.plus (Nonpos.plus (Nonpos.plus (pages_ok h V6_6 (i:=16) (by decide) (l:=capM6S20N53_16) (by decide))
    (pages_ok h V6_6 (i:=17) (by decide) (l:=capM6S20N53_17) (by decide)))
    (Nonpos.plus (pages_ok h V6_6 (i:=18) (by decide) (l:=capM6S20N53_18) (by decide))
    (pages_ok h V6_6 (i:=19) (by decide) (l:=capM6S20N53_19) (by decide))))
    (Nonpos.plus (Nonpos.plus (pages_ok h V6_6 (i:=20) (by decide) (l:=capM6S20N53_20) (by decide))
    (pages_ok h V6_6 (i:=21) (by decide) (l:=capM6S20N53_21) (by decide)))
    (Nonpos.plus (pages_ok h V6_6 (i:=22) (by decide) (l:=capM6S20N53_22) (by decide))
    (pages_ok h V6_6 (i:=23) (by decide) (l:=capM6S20N53_23) (by decide)))))
    (Nonpos.plus (Nonpos.plus (Nonpos.plus (pages_ok h V6_6 (i:=24) (by decide) (l:=capM6S20N53_24) (by decide))
    (pages_ok h V6_6 (i:=25) (by decide) (l:=capM6S20N53_25) (by decide)))
    (Nonpos.plus (pages_ok h V6_6 (i:=26) (by decide) (l:=capM6S20N53_26) (by decide))
    (pages_ok h V6_6 (i:=27) (by decide) (l:=capM6S20N53_27) (by decide))))
    (Nonpos.plus (Nonpos.plus (pages_ok h V6_6 (i:=28) (by decide) (l:=capM6S20N53_28) (by decide))
    (pages_ok h V6_6 (i:=29) (by decide) (l:=capM6S20N53_29) (by decide)))
    (Nonpos.plus (pages_ok h V6_6 (i:=30) (by decide) (l:=capM6S20N53_30) (by decide))
    (pages_ok h V6_6 (i:=31) (by decide) (l:=capM6S20N53_31) (by decide)))))))

end LeapsInBounds.Proofs.BookRamseyMore.Flags
