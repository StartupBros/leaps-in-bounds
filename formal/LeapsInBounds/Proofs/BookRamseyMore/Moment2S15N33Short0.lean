module

public import LeapsInBounds.Proofs.BookRamseyMore.Prefixes
public import LeapsInBounds.Proofs.BookRamseyMore.Atlas2L6
public import LeapsInBounds.Proofs.BookRamseyMore.Subtotals
import Mathlib.Tactic.Eval
meta import LeapsInBounds.Proofs.BookRamseyMore.Prefixes
meta import LeapsInBounds.Proofs.BookRamseyMore.Atlas2L6
meta import LeapsInBounds.Proofs.BookRamseyMore.Subtotals

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def capDeepM2S15N33_0 : List Cap := [⟨4, 5, 13185⟩]

def capDeepM2S15N33_1 : List Cap := [⟨4, 5, 21838⟩, ⟨1, 5, 18157⟩, ⟨0, 1, 336077⟩]

def capDeepM2S15N33_2 : List Cap := [⟨4, 5, 70042⟩, ⟨2, 5, 33010⟩, ⟨1, 2, 110831⟩, ⟨0, 5, 29039⟩, ⟨0, 2, 707053⟩]

def capDeepM2S15N33_3 : List Cap := [⟨4, 5, 473895⟩, ⟨3, 5, 49602⟩, ⟨2, 3, 141893⟩, ⟨0, 5, 32581⟩, ⟨0, 3, 1214389⟩]

def capDeepM2S15N33_4 : List Cap := [⟨4, 5, 40876⟩, ⟨3, 4, 74884⟩, ⟨0, 5, 18488⟩, ⟨0, 4, 860027⟩]

def capDeepM2S15N33_5 : List Cap := [⟨4, 5, 45559⟩, ⟨0, 5, 289991⟩]

def capDeepM2S15N33_6 : List Cap := [⟨4, 5, 52153⟩, ⟨3, 5, 71683⟩, ⟨2, 3, 920683⟩, ⟨1, 3, 30570⟩]

def capDeepM2S15N33_7 : List Cap := [⟨4, 5, 234186⟩, ⟨3, 4, 47846780821638⟩, ⟨2, 5, 2299681⟩, ⟨2, 4, 90826⟩, ⟨1, 2, 4643491⟩, ⟨0, 5, 352743⟩, ⟨0, 4, 6142773⟩, ⟨0, 2, 62168⟩]

def capDeepM2S15N33_8 : List Cap := [⟨4, 5, 1127195⟩, ⟨2, 5, 210601⟩, ⟨1, 2, 15149680⟩, ⟨0, 5, 74228789⟩, ⟨0, 2, 77500⟩]

def capDeepM2S15N33_9 : List Cap := [⟨4, 5, 192233⟩, ⟨3, 5, 50878⟩, ⟨2, 3, 64161⟩, ⟨1, 5, 37022⟩, ⟨1, 3, 998132⟩, ⟨1, 2, 112571⟩, ⟨0, 1, 1028196⟩]

def capDeepM2S15N33_10 : List Cap := [⟨4, 5, 60603⟩, ⟨3, 4, 151641⟩, ⟨2, 5, 113392⟩, ⟨2, 4, 53172⟩, ⟨1, 5, 48956⟩, ⟨1, 4, 89614⟩, ⟨1, 2, 1134058⟩, ⟨0, 5, 35483⟩, ⟨0, 4, 1211435⟩, ⟨0, 2, 70409⟩, ⟨0, 1, 1159154⟩]

def capDeepM2S15N33_11 : List Cap := [⟨4, 5, 136468⟩, ⟨2, 5, 48389⟩, ⟨1, 5, 74254⟩, ⟨1, 2, 925898⟩, ⟨0, 5, 1052128⟩, ⟨0, 2, 38937⟩, ⟨0, 1, 614244⟩]

def capDeepM2S15N33_12 : List Cap := [⟨4, 5, 14628269⟩, ⟨2, 5, 3816111⟩]

def capDeepM2S15N33_13 : List Cap := [⟨4, 5, 565498675455477⟩, ⟨3, 5, 2784497⟩, ⟨2, 5, 663608⟩, ⟨2, 3, 655439376614439⟩, ⟨0, 5, 607720⟩, ⟨0, 3, 3684055439007907⟩]

def capDeepM2S15N33_14 : List Cap := [⟨4, 5, 981961⟩, ⟨3, 4, 566611⟩, ⟨2, 5, 174090⟩, ⟨2, 4, 3949031⟩, ⟨0, 5, 114901⟩, ⟨0, 4, 23100355⟩]

def capDeepM2S15N33_15 : List Cap := [⟨4, 5, 147212⟩, ⟨2, 5, 147288⟩, ⟨0, 5, 1583913⟩]

def capDeepM2S15N33_16 : List Cap := [⟨4, 5, 508579⟩, ⟨3, 4, 7552297⟩, ⟨1, 5, 186015388730854⟩, ⟨1, 4, 354157⟩, ⟨0, 1, 155157⟩]

def capDeepM2S15N33_17 : List Cap := [⟨4, 5, 215690⟩, ⟨3, 4, 66330⟩, ⟨2, 5, 75735⟩, ⟨2, 4, 211467⟩, ⟨1, 5, 122406⟩, ⟨1, 4, 2091123⟩, ⟨1, 3, 64806⟩, ⟨1, 2, 1937251⟩, ⟨0, 1, 99601⟩]

def capDeepM2S15N33_18 : List Cap := [⟨4, 5, 52279479618433⟩, ⟨3, 5, 123092⟩, ⟨2, 5, 317590⟩, ⟨2, 3, 619589⟩, ⟨1, 5, 109745⟩, ⟨1, 3, 12853056⟩, ⟨1, 2, 3677887⟩, ⟨0, 5, 11067922⟩, ⟨0, 3, 72376⟩, ⟨0, 2, 3813782⟩, ⟨0, 1, 102542⟩]

def capDeepM2S15N33_19 : List Cap := [⟨4, 5, 67656687994141⟩, ⟨3, 5, 108654⟩, ⟨2, 3, 9260290⟩, ⟨1, 2, 18346170423093⟩]

def capDeepM2S15N33_20 : List Cap := [⟨4, 5, 219393⟩, ⟨3, 5, 69564⟩, ⟨3, 4, 144422⟩, ⟨2, 3, 684415⟩, ⟨1, 5, 80230⟩, ⟨1, 4, 109289⟩, ⟨1, 3, 2505717⟩, ⟨0, 5, 54863⟩, ⟨0, 4, 1870300⟩, ⟨0, 3, 2733644⟩, ⟨0, 1, 650372⟩]

def capDeepM2S15N33_21 : List Cap := [⟨4, 5, 270156⟩, ⟨3, 5, 83264⟩, ⟨2, 3, 218143⟩, ⟨1, 5, 51401⟩, ⟨1, 3, 1373171⟩, ⟨0, 5, 1079241⟩, ⟨0, 3, 1131737⟩, ⟨0, 1, 95249⟩]

def capDeepM2S15N33_22 : List Cap := [⟨4, 5, 65283⟩, ⟨3, 4, 602235⟩, ⟨1, 5, 1458828⟩, ⟨1, 4, 77244⟩, ⟨0, 1, 876753⟩]

def capDeepM2S15N33_23 : List Cap := [⟨4, 5, 2431657⟩, ⟨3, 4, 684053⟩, ⟨2, 5, 222072⟩, ⟨2, 4, 14813599⟩, ⟨1, 5, 186639⟩, ⟨1, 4, 17938720⟩, ⟨1, 3, 12666241⟩]

def capDeepM2S15N33_24 : List Cap := [⟨4, 5, 477872⟩, ⟨3, 5, 132923⟩, ⟨2, 5, 268563⟩, ⟨2, 3, 336485⟩, ⟨1, 5, 211111⟩, ⟨1, 3, 3543554⟩, ⟨0, 5, 3498942⟩, ⟨0, 3, 155180⟩]

def capDeepM2S15N33_25 : List Cap := [⟨4, 5, 78151⟩, ⟨3, 5, 175785⟩, ⟨2, 3, 276263⟩, ⟨1, 5, 2698482⟩, ⟨1, 4, 57402⟩, ⟨1, 3, 2597373⟩, ⟨0, 1, 136049⟩]

def capDeepM2S15N33_26 : List Cap := [⟨4, 5, 154298⟩, ⟨3, 4, 2613360⟩, ⟨1, 5, 116424⟩, ⟨1, 4, 16705265⟩, ⟨0, 1, 31257750478048⟩]

def capDeepM2S15N33_27 : List Cap := [⟨4, 5, 97739⟩, ⟨3, 4, 245214⟩, ⟨1, 5, 52268⟩, ⟨1, 4, 1475911⟩, ⟨0, 5, 1025522⟩, ⟨0, 4, 1307507⟩, ⟨0, 1, 331430⟩]

def capDeepM2S15N33_28 : List Cap := [⟨4, 5, 275614⟩, ⟨1, 5, 1207211⟩, ⟨0, 1, 2304378⟩]

def capDeepM2S15N33_29 : List Cap := [⟨4, 5, 2314903⟩, ⟨3, 5, 274481⟩]

def capDeepM2S15N33_30 : List Cap := [⟨4, 5, 624957581315212⟩, ⟨3, 5, 306715⟩, ⟨2, 3, 956423⟩, ⟨1, 5, 127583⟩, ⟨1, 3, 18106662⟩, ⟨1, 2, 5835918⟩, ⟨0, 1, 180059588092950⟩]

def capDeepM2S15N33_31 : List Cap := [⟨4, 5, 152845646⟩, ⟨3, 4, 439072881040367⟩, ⟨2, 5, 204832522⟩, ⟨2, 4, 573961142⟩]

def raw_shortM2S15N33_0 : Packet := (plus (plus (plus (plus (plus (pageBlock 33 6 1 14 (get S2_6 0) (E2_6[0]?.getD []) capDeepM2S15N33_0) (pageBlock 33 6 1 14 (get S2_6 1) (E2_6[1]?.getD []) capDeepM2S15N33_1)) (plus (pageBlock 33 6 1 14 (get S2_6 2) (E2_6[2]?.getD []) capDeepM2S15N33_2) (pageBlock 33 6 1 14 (get S2_6 3) (E2_6[3]?.getD []) capDeepM2S15N33_3))) (plus (plus (pageBlock 33 6 1 14 (get S2_6 4) (E2_6[4]?.getD []) capDeepM2S15N33_4) (pageBlock 33 6 1 14 (get S2_6 5) (E2_6[5]?.getD []) capDeepM2S15N33_5)) (plus (pageBlock 33 6 1 14 (get S2_6 6) (E2_6[6]?.getD []) capDeepM2S15N33_6) (pageBlock 33 6 1 14 (get S2_6 7) (E2_6[7]?.getD []) capDeepM2S15N33_7)))) (plus (plus (plus (pageBlock 33 6 1 14 (get S2_6 8) (E2_6[8]?.getD []) capDeepM2S15N33_8) (pageBlock 33 6 1 14 (get S2_6 9) (E2_6[9]?.getD []) capDeepM2S15N33_9)) (plus (pageBlock 33 6 1 14 (get S2_6 10) (E2_6[10]?.getD []) capDeepM2S15N33_10) (pageBlock 33 6 1 14 (get S2_6 11) (E2_6[11]?.getD []) capDeepM2S15N33_11))) (plus (plus (pageBlock 33 6 1 14 (get S2_6 12) (E2_6[12]?.getD []) capDeepM2S15N33_12) (pageBlock 33 6 1 14 (get S2_6 13) (E2_6[13]?.getD []) capDeepM2S15N33_13)) (plus (pageBlock 33 6 1 14 (get S2_6 14) (E2_6[14]?.getD []) capDeepM2S15N33_14) (pageBlock 33 6 1 14 (get S2_6 15) (E2_6[15]?.getD []) capDeepM2S15N33_15))))) (plus (plus (plus (plus (pageBlock 33 6 1 14 (get S2_6 16) (E2_6[16]?.getD []) capDeepM2S15N33_16) (pageBlock 33 6 1 14 (get S2_6 17) (E2_6[17]?.getD []) capDeepM2S15N33_17)) (plus (pageBlock 33 6 1 14 (get S2_6 18) (E2_6[18]?.getD []) capDeepM2S15N33_18) (pageBlock 33 6 1 14 (get S2_6 19) (E2_6[19]?.getD []) capDeepM2S15N33_19))) (plus (plus (pageBlock 33 6 1 14 (get S2_6 20) (E2_6[20]?.getD []) capDeepM2S15N33_20) (pageBlock 33 6 1 14 (get S2_6 21) (E2_6[21]?.getD []) capDeepM2S15N33_21)) (plus (pageBlock 33 6 1 14 (get S2_6 22) (E2_6[22]?.getD []) capDeepM2S15N33_22) (pageBlock 33 6 1 14 (get S2_6 23) (E2_6[23]?.getD []) capDeepM2S15N33_23)))) (plus (plus (plus (pageBlock 33 6 1 14 (get S2_6 24) (E2_6[24]?.getD []) capDeepM2S15N33_24) (pageBlock 33 6 1 14 (get S2_6 25) (E2_6[25]?.getD []) capDeepM2S15N33_25)) (plus (pageBlock 33 6 1 14 (get S2_6 26) (E2_6[26]?.getD []) capDeepM2S15N33_26) (pageBlock 33 6 1 14 (get S2_6 27) (E2_6[27]?.getD []) capDeepM2S15N33_27))) (plus (plus (pageBlock 33 6 1 14 (get S2_6 28) (E2_6[28]?.getD []) capDeepM2S15N33_28) (pageBlock 33 6 1 14 (get S2_6 29) (E2_6[29]?.getD []) capDeepM2S15N33_29)) (plus (pageBlock 33 6 1 14 (get S2_6 30) (E2_6[30]?.getD []) capDeepM2S15N33_30) (pageBlock 33 6 1 14 (get S2_6 31) (E2_6[31]?.getD []) capDeepM2S15N33_31))))))

def shortM2S15N33_0 : Packet := fromPair (eval% toPair (raw_shortM2S15N33_0))

theorem paidM2S15N33_0 {A : Mat 33} (h : Avoiding 1 14 A) :
    Nonpos (freq A 7 S2_7) shortM2S15N33_0 := by
  have eq : raw_shortM2S15N33_0 = shortM2S15N33_0 := by decide +kernel
  rw [←eq]
  exact (Nonpos.plus (Nonpos.plus (Nonpos.plus (Nonpos.plus (Nonpos.plus (pages_ok h V2_6 (i:=0) (by decide) (l:=capDeepM2S15N33_0) (by decide))
    (pages_ok h V2_6 (i:=1) (by decide) (l:=capDeepM2S15N33_1) (by decide)))
    (Nonpos.plus (pages_ok h V2_6 (i:=2) (by decide) (l:=capDeepM2S15N33_2) (by decide))
    (pages_ok h V2_6 (i:=3) (by decide) (l:=capDeepM2S15N33_3) (by decide))))
    (Nonpos.plus (Nonpos.plus (pages_ok h V2_6 (i:=4) (by decide) (l:=capDeepM2S15N33_4) (by decide))
    (pages_ok h V2_6 (i:=5) (by decide) (l:=capDeepM2S15N33_5) (by decide)))
    (Nonpos.plus (pages_ok h V2_6 (i:=6) (by decide) (l:=capDeepM2S15N33_6) (by decide))
    (pages_ok h V2_6 (i:=7) (by decide) (l:=capDeepM2S15N33_7) (by decide)))))
    (Nonpos.plus (Nonpos.plus (Nonpos.plus (pages_ok h V2_6 (i:=8) (by decide) (l:=capDeepM2S15N33_8) (by decide))
    (pages_ok h V2_6 (i:=9) (by decide) (l:=capDeepM2S15N33_9) (by decide)))
    (Nonpos.plus (pages_ok h V2_6 (i:=10) (by decide) (l:=capDeepM2S15N33_10) (by decide))
    (pages_ok h V2_6 (i:=11) (by decide) (l:=capDeepM2S15N33_11) (by decide))))
    (Nonpos.plus (Nonpos.plus (pages_ok h V2_6 (i:=12) (by decide) (l:=capDeepM2S15N33_12) (by decide))
    (pages_ok h V2_6 (i:=13) (by decide) (l:=capDeepM2S15N33_13) (by decide)))
    (Nonpos.plus (pages_ok h V2_6 (i:=14) (by decide) (l:=capDeepM2S15N33_14) (by decide))
    (pages_ok h V2_6 (i:=15) (by decide) (l:=capDeepM2S15N33_15) (by decide))))))
    (Nonpos.plus (Nonpos.plus (Nonpos.plus (Nonpos.plus (pages_ok h V2_6 (i:=16) (by decide) (l:=capDeepM2S15N33_16) (by decide))
    (pages_ok h V2_6 (i:=17) (by decide) (l:=capDeepM2S15N33_17) (by decide)))
    (Nonpos.plus (pages_ok h V2_6 (i:=18) (by decide) (l:=capDeepM2S15N33_18) (by decide))
    (pages_ok h V2_6 (i:=19) (by decide) (l:=capDeepM2S15N33_19) (by decide))))
    (Nonpos.plus (Nonpos.plus (pages_ok h V2_6 (i:=20) (by decide) (l:=capDeepM2S15N33_20) (by decide))
    (pages_ok h V2_6 (i:=21) (by decide) (l:=capDeepM2S15N33_21) (by decide)))
    (Nonpos.plus (pages_ok h V2_6 (i:=22) (by decide) (l:=capDeepM2S15N33_22) (by decide))
    (pages_ok h V2_6 (i:=23) (by decide) (l:=capDeepM2S15N33_23) (by decide)))))
    (Nonpos.plus (Nonpos.plus (Nonpos.plus (pages_ok h V2_6 (i:=24) (by decide) (l:=capDeepM2S15N33_24) (by decide))
    (pages_ok h V2_6 (i:=25) (by decide) (l:=capDeepM2S15N33_25) (by decide)))
    (Nonpos.plus (pages_ok h V2_6 (i:=26) (by decide) (l:=capDeepM2S15N33_26) (by decide))
    (pages_ok h V2_6 (i:=27) (by decide) (l:=capDeepM2S15N33_27) (by decide))))
    (Nonpos.plus (Nonpos.plus (pages_ok h V2_6 (i:=28) (by decide) (l:=capDeepM2S15N33_28) (by decide))
    (pages_ok h V2_6 (i:=29) (by decide) (l:=capDeepM2S15N33_29) (by decide)))
    (Nonpos.plus (pages_ok h V2_6 (i:=30) (by decide) (l:=capDeepM2S15N33_30) (by decide))
    (pages_ok h V2_6 (i:=31) (by decide) (l:=capDeepM2S15N33_31) (by decide)))))))

end LeapsInBounds.Proofs.BookRamseyMore.Flags
