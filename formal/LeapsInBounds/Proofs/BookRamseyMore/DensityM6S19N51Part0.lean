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

def capM6S19N51_0 : List Cap := [⟨4, 5, 2464438⟩]

def capM6S19N51_1 : List Cap := [⟨4, 5, 22602464343⟩, ⟨0, 1, 25861714611⟩]

def capM6S19N51_2 : List Cap := [⟨4, 5, 83120690602⟩, ⟨1, 2, 27563675130⟩]

def capM6S19N51_3 : List Cap := [⟨3, 5, 75315229218⟩, ⟨0, 5, 160274174845⟩]

def capM6S19N51_4 : List Cap := [⟨3, 4, 25420938986⟩]

def capM6S19N51_5 : List Cap := [⟨4, 5, 8098340871⟩, ⟨0, 5, 48476188195⟩]

def capM6S19N51_6 : List Cap := [⟨2, 3, 531876797127⟩]

def capM6S19N51_7 : List Cap := [⟨1, 2, 1696589112991⟩, ⟨0, 5, 302510054577⟩, ⟨0, 4, 514630530644⟩]

def capM6S19N51_8 : List Cap := [⟨1, 2, 685721566374⟩]

def capM6S19N51_9 : List Cap := [⟨2, 3, 98509793075⟩, ⟨1, 2, 199226867786⟩]

def capM6S19N51_10 : List Cap := [⟨2, 5, 303252439901⟩, ⟨1, 5, 34013441009⟩, ⟨1, 4, 252424166799⟩, ⟨0, 2, 206664602802⟩]

def capM6S19N51_11 : List Cap := [⟨2, 5, 66041238784⟩, ⟨1, 5, 184004351437⟩, ⟨1, 2, 1383326922512⟩]

def capM6S19N51_12 : List Cap := [⟨4, 5, 576066230393⟩, ⟨1, 2, 3513517341933⟩]

def capM6S19N51_13 : List Cap := [⟨4, 5, 333331160332⟩, ⟨3, 5, 213395516212⟩, ⟨2, 5, 454841577223⟩, ⟨2, 3, 237632578818⟩, ⟨1, 2, 4463690442608⟩]

def capM6S19N51_14 : List Cap := [⟨3, 4, 15078868874⟩, ⟨2, 4, 407823107506⟩]

def capM6S19N51_15 : List Cap := [⟨4, 5, 18773340437⟩]

def capM6S19N51_16 : List Cap := [⟨4, 5, 245576988268⟩, ⟨3, 4, 31368292559⟩, ⟨1, 5, 1672489409422⟩, ⟨1, 4, 329718161956⟩]

def capM6S19N51_17 : List Cap := [⟨2, 4, 712761488504⟩, ⟨1, 4, 3156388887327⟩, ⟨0, 1, 835187646537⟩]

def capM6S19N51_18 : List Cap := [⟨4, 5, 340360731944⟩, ⟨2, 5, 163016006785⟩, ⟨1, 3, 3297380702405⟩, ⟨1, 2, 572559088856⟩, ⟨0, 5, 40206729879⟩]

def capM6S19N51_19 : List Cap := [⟨2, 3, 221877857528⟩, ⟨1, 2, 298305254874⟩]

def capM6S19N51_20 : List Cap := [⟨4, 5, 93430001967⟩, ⟨3, 4, 210499631582⟩, ⟨1, 4, 584314246837⟩, ⟨1, 3, 638579082642⟩, ⟨0, 1, 1360348590110⟩]

def capM6S19N51_21 : List Cap := [⟨2, 3, 956790371351⟩, ⟨1, 3, 1568819621345⟩, ⟨0, 1, 513947127474⟩]

def capM6S19N51_22 : List Cap := [⟨1, 4, 252676811342⟩]

def capM6S19N51_23 : List Cap := [⟨3, 4, 89941759240⟩, ⟨2, 4, 1493293778602⟩, ⟨1, 3, 954888206610⟩]

def capM6S19N51_24 : List Cap := [⟨1, 5, 225750198608⟩]

def capM6S19N51_25 : List Cap := [⟨4, 5, 3181065681118⟩, ⟨2, 3, 9299219895217⟩, ⟨1, 3, 53078561513230⟩, ⟨0, 1, 4951764856496⟩]

def capM6S19N51_26 : List Cap := [⟨4, 5, 432781288399⟩, ⟨3, 4, 5622702488127⟩, ⟨2, 3, 1432156501065⟩, ⟨1, 3, 29477088526481⟩, ⟨0, 1, 7372932894275⟩]

def capM6S19N51_27 : List Cap := [⟨4, 5, 450243101013⟩, ⟨1, 5, 184633336958⟩, ⟨1, 3, 1843787444980⟩]

def capM6S19N51_28 : List Cap := [⟨2, 3, 392129320777⟩, ⟨1, 4, 313095451467⟩, ⟨0, 1, 834386287140⟩]

def capM6S19N51_29 : List Cap := [⟨3, 4, 302136750149⟩, ⟨1, 4, 375903576968⟩, ⟨0, 1, 315682502659⟩]

def capM6S19N51_30 : List Cap := [⟨4, 5, 58014066714⟩, ⟨3, 4, 571404036518⟩, ⟨1, 5, 174604944325⟩, ⟨0, 1, 654521114055⟩]

def capM6S19N51_32 : List Cap := [⟨4, 5, 774566802160⟩, ⟨1, 5, 3824212501580⟩, ⟨1, 4, 18371040364286⟩, ⟨0, 1, 17534550099075⟩]

def raw_packetM6S19N51_0 : Packet := (plus (plus (plus (plus (plus (pageBlock 51 6 5 18 (get S6_6 0) (E6_6[0]?.getD []) capM6S19N51_0) (pageBlock 51 6 5 18 (get S6_6 1) (E6_6[1]?.getD []) capM6S19N51_1)) (plus (pageBlock 51 6 5 18 (get S6_6 2) (E6_6[2]?.getD []) capM6S19N51_2) (pageBlock 51 6 5 18 (get S6_6 3) (E6_6[3]?.getD []) capM6S19N51_3))) (plus (plus (pageBlock 51 6 5 18 (get S6_6 4) (E6_6[4]?.getD []) capM6S19N51_4) (pageBlock 51 6 5 18 (get S6_6 5) (E6_6[5]?.getD []) capM6S19N51_5)) (plus (pageBlock 51 6 5 18 (get S6_6 6) (E6_6[6]?.getD []) capM6S19N51_6) (pageBlock 51 6 5 18 (get S6_6 7) (E6_6[7]?.getD []) capM6S19N51_7)))) (plus (plus (plus (pageBlock 51 6 5 18 (get S6_6 8) (E6_6[8]?.getD []) capM6S19N51_8) (pageBlock 51 6 5 18 (get S6_6 9) (E6_6[9]?.getD []) capM6S19N51_9)) (plus (pageBlock 51 6 5 18 (get S6_6 10) (E6_6[10]?.getD []) capM6S19N51_10) (pageBlock 51 6 5 18 (get S6_6 11) (E6_6[11]?.getD []) capM6S19N51_11))) (plus (plus (pageBlock 51 6 5 18 (get S6_6 12) (E6_6[12]?.getD []) capM6S19N51_12) (pageBlock 51 6 5 18 (get S6_6 13) (E6_6[13]?.getD []) capM6S19N51_13)) (plus (pageBlock 51 6 5 18 (get S6_6 14) (E6_6[14]?.getD []) capM6S19N51_14) (pageBlock 51 6 5 18 (get S6_6 15) (E6_6[15]?.getD []) capM6S19N51_15))))) (plus (plus (plus (plus (pageBlock 51 6 5 18 (get S6_6 16) (E6_6[16]?.getD []) capM6S19N51_16) (pageBlock 51 6 5 18 (get S6_6 17) (E6_6[17]?.getD []) capM6S19N51_17)) (plus (pageBlock 51 6 5 18 (get S6_6 18) (E6_6[18]?.getD []) capM6S19N51_18) (pageBlock 51 6 5 18 (get S6_6 19) (E6_6[19]?.getD []) capM6S19N51_19))) (plus (plus (pageBlock 51 6 5 18 (get S6_6 20) (E6_6[20]?.getD []) capM6S19N51_20) (pageBlock 51 6 5 18 (get S6_6 21) (E6_6[21]?.getD []) capM6S19N51_21)) (plus (pageBlock 51 6 5 18 (get S6_6 22) (E6_6[22]?.getD []) capM6S19N51_22) (pageBlock 51 6 5 18 (get S6_6 23) (E6_6[23]?.getD []) capM6S19N51_23)))) (plus (plus (plus (pageBlock 51 6 5 18 (get S6_6 24) (E6_6[24]?.getD []) capM6S19N51_24) (pageBlock 51 6 5 18 (get S6_6 25) (E6_6[25]?.getD []) capM6S19N51_25)) (plus (pageBlock 51 6 5 18 (get S6_6 26) (E6_6[26]?.getD []) capM6S19N51_26) (pageBlock 51 6 5 18 (get S6_6 27) (E6_6[27]?.getD []) capM6S19N51_27))) (plus (plus (pageBlock 51 6 5 18 (get S6_6 28) (E6_6[28]?.getD []) capM6S19N51_28) (pageBlock 51 6 5 18 (get S6_6 29) (E6_6[29]?.getD []) capM6S19N51_29)) (plus (pageBlock 51 6 5 18 (get S6_6 30) (E6_6[30]?.getD []) capM6S19N51_30) (pageBlock 51 6 5 18 (get S6_6 32) (E6_6[32]?.getD []) capM6S19N51_32))))))

def packetM6S19N51_0 : Packet := fromPair (eval% toPair (raw_packetM6S19N51_0))

theorem negM6S19N51_0 {A : Mat 51} (h : Avoiding 5 18 A) :
    Nonpos (freq A 7 S6_7) packetM6S19N51_0 := by
  have eq : raw_packetM6S19N51_0 = packetM6S19N51_0 := by decide +kernel
  rw [←eq]
  exact (Nonpos.plus (Nonpos.plus (Nonpos.plus (Nonpos.plus (Nonpos.plus (pages_ok h V6_6 (i:=0) (by decide) (l:=capM6S19N51_0) (by decide))
    (pages_ok h V6_6 (i:=1) (by decide) (l:=capM6S19N51_1) (by decide)))
    (Nonpos.plus (pages_ok h V6_6 (i:=2) (by decide) (l:=capM6S19N51_2) (by decide))
    (pages_ok h V6_6 (i:=3) (by decide) (l:=capM6S19N51_3) (by decide))))
    (Nonpos.plus (Nonpos.plus (pages_ok h V6_6 (i:=4) (by decide) (l:=capM6S19N51_4) (by decide))
    (pages_ok h V6_6 (i:=5) (by decide) (l:=capM6S19N51_5) (by decide)))
    (Nonpos.plus (pages_ok h V6_6 (i:=6) (by decide) (l:=capM6S19N51_6) (by decide))
    (pages_ok h V6_6 (i:=7) (by decide) (l:=capM6S19N51_7) (by decide)))))
    (Nonpos.plus (Nonpos.plus (Nonpos.plus (pages_ok h V6_6 (i:=8) (by decide) (l:=capM6S19N51_8) (by decide))
    (pages_ok h V6_6 (i:=9) (by decide) (l:=capM6S19N51_9) (by decide)))
    (Nonpos.plus (pages_ok h V6_6 (i:=10) (by decide) (l:=capM6S19N51_10) (by decide))
    (pages_ok h V6_6 (i:=11) (by decide) (l:=capM6S19N51_11) (by decide))))
    (Nonpos.plus (Nonpos.plus (pages_ok h V6_6 (i:=12) (by decide) (l:=capM6S19N51_12) (by decide))
    (pages_ok h V6_6 (i:=13) (by decide) (l:=capM6S19N51_13) (by decide)))
    (Nonpos.plus (pages_ok h V6_6 (i:=14) (by decide) (l:=capM6S19N51_14) (by decide))
    (pages_ok h V6_6 (i:=15) (by decide) (l:=capM6S19N51_15) (by decide))))))
    (Nonpos.plus (Nonpos.plus (Nonpos.plus (Nonpos.plus (pages_ok h V6_6 (i:=16) (by decide) (l:=capM6S19N51_16) (by decide))
    (pages_ok h V6_6 (i:=17) (by decide) (l:=capM6S19N51_17) (by decide)))
    (Nonpos.plus (pages_ok h V6_6 (i:=18) (by decide) (l:=capM6S19N51_18) (by decide))
    (pages_ok h V6_6 (i:=19) (by decide) (l:=capM6S19N51_19) (by decide))))
    (Nonpos.plus (Nonpos.plus (pages_ok h V6_6 (i:=20) (by decide) (l:=capM6S19N51_20) (by decide))
    (pages_ok h V6_6 (i:=21) (by decide) (l:=capM6S19N51_21) (by decide)))
    (Nonpos.plus (pages_ok h V6_6 (i:=22) (by decide) (l:=capM6S19N51_22) (by decide))
    (pages_ok h V6_6 (i:=23) (by decide) (l:=capM6S19N51_23) (by decide)))))
    (Nonpos.plus (Nonpos.plus (Nonpos.plus (pages_ok h V6_6 (i:=24) (by decide) (l:=capM6S19N51_24) (by decide))
    (pages_ok h V6_6 (i:=25) (by decide) (l:=capM6S19N51_25) (by decide)))
    (Nonpos.plus (pages_ok h V6_6 (i:=26) (by decide) (l:=capM6S19N51_26) (by decide))
    (pages_ok h V6_6 (i:=27) (by decide) (l:=capM6S19N51_27) (by decide))))
    (Nonpos.plus (Nonpos.plus (pages_ok h V6_6 (i:=28) (by decide) (l:=capM6S19N51_28) (by decide))
    (pages_ok h V6_6 (i:=29) (by decide) (l:=capM6S19N51_29) (by decide)))
    (Nonpos.plus (pages_ok h V6_6 (i:=30) (by decide) (l:=capM6S19N51_30) (by decide))
    (pages_ok h V6_6 (i:=32) (by decide) (l:=capM6S19N51_32) (by decide)))))))

end LeapsInBounds.Proofs.BookRamseyMore.Flags
