module

public import LeapsInBounds.Proofs.BookRamseyMore.Blocks
public import LeapsInBounds.Proofs.BookRamseyMore.Atlas2L5

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

def cap39_0 : List Cap := [⟨3, 4, 7081427⟩]

def cap39_1 : List Cap := [⟨0, 1, 561572438⟩]

def cap39_2 : List Cap := [⟨1, 2, 2267315653⟩]

def cap39_3 : List Cap := [⟨2, 3, 1797699521⟩]

def cap39_4 : List Cap := [⟨3, 4, 14853543⟩]

def cap39_5 : List Cap := [⟨2, 3, 9049904⟩]

def cap39_6 : List Cap := [⟨3, 4, 5946174155⟩, ⟨1, 2, 11384280235⟩, ⟨0, 4, 1376407942⟩]

def cap39_7 : List Cap := [⟨0, 1, 1391854169⟩]

def cap39_8 : List Cap := [⟨1, 2, 5279045276⟩, ⟨0, 1, 3362874912⟩]

def cap39_9 : List Cap := [⟨2, 4, 3082625560⟩]

def cap39_10 : List Cap := [⟨3, 4, 14448483150⟩, ⟨2, 3, 13926455822⟩, ⟨0, 3, 2022836058⟩]

def cap39_12 : List Cap := [⟨2, 4, 12448434481⟩]

def cap39_13 : List Cap := [⟨2, 3, 98415799988⟩, ⟨1, 2, 21674123225⟩]

def cap39_14 : List Cap := [⟨2, 3, 11254894660⟩, ⟨0, 4, 43606412845⟩, ⟨0, 3, 16992908272⟩, ⟨0, 1, 8328227533⟩]

def cap39_15 : List Cap := [⟨2, 4, 4169940426⟩]

def cap39_16 : List Cap := [⟨3, 4, 11885435549⟩, ⟨0, 1, 12664465790⟩]

def cap39_17 : List Cap := [⟨3, 4, 6158191097⟩, ⟨2, 4, 7578004153⟩]

def cap39_18 : List Cap := [⟨3, 4, 556510519⟩]

def cap39_20 : List Cap := [⟨3, 4, 34970969428⟩]

def cap39_21 : List Cap := [⟨1, 4, 4721032108⟩]

def packet39_0 : Packet := ⟨-0x119653babfffffffffffffff88c22937dffffffffffffffc7c2a4d378ffffffffffffffeeadc20d2ffffffffffffffffa2632a871ffffffffffffffd79baad56800000000000000058547e816000000000000002a44a0d6cfffffffffffffff10757c1833ffffffffffffff806a13a2aa000000000000005c85207090000000000000002e5fc0930ffffffffffffffffb6015b7b4000000000000012cbb1276f7ffffffffffffffcd2e2d39ae000000000000002aa0e2ec520000000000000004d70d8f2700000000000000306958d001ffffffffffffff62ea05411e0000000000000032d17e5baa00000000000000274359a41300000000000000087764a7acffffffffffffffc5531bb86effffffffffffff89592948250000000000000104405f1027fffffffffffffe6473dce98f0000000000000020f89ad7c8ffffffffffffff9ce5a7afdc0000000000000093af04342c0000000000000059cd8392a7ffffffffffffffd3d11e1987ffffffffffffffffee3302d00000000000000056baa10aa7fffffffffffffffc95e6669f000000000000007b8d14a25500000000000000330e076dfa000000000000000362bde9f1ffffffffffffffe1efaf8980000000000000002fcee62f450000000000000000008a173000000000000000005e3a571d000000000000000705e9510cffffffffffffffc61343819cffffffffffffffde91b61c6cffffffffffffffd8e1419e74ffffffffffffff7e207ba182fffffffffffffff7fb63e71d000000000000000a07714cc10000000000000028c4a30fd8ffffffffffffffc3ff5d8ffcffffffffffffff7f71d80678ffffffffffffffec28e9362bffffffffffffffc74d8a1ca0fffffffffffffffba8549db1ffffffffffffff7dd945319cffffffffffffff7aba1b5f87ffffffffffffffeec41d6539fffffffffffffffa4b1640dcfffffffffffffff3fd19f97f0000000000000010f2123d72ffffffffffffffe0d8390022ffffffffffffffd501c829a4000000000000000064f4d631fffffffffffffffff5167624fffffffffffffff818d9d8f9ffffffffffffffee3128c06bfffffffffffffff64b468c5f000000000000000013f72ff5fffffffffffffffff78eeb84000000000000000000000000, 47331233334314⟩

theorem neg39_0 {A : Mat 39} (h : Avoiding 1 17 A) :
    Nonpos (freq A 6 S2_6) packet39_0 := by
  have eq : (plus (plus (plus (plus (pageBlock 39 5 1 17 (get S2_5 0) (E2_5[0]?.getD []) cap39_0) (pageBlock 39 5 1 17 (get S2_5 1) (E2_5[1]?.getD []) cap39_1)) (plus (pageBlock 39 5 1 17 (get S2_5 2) (E2_5[2]?.getD []) cap39_2) (plus (pageBlock 39 5 1 17 (get S2_5 3) (E2_5[3]?.getD []) cap39_3) (pageBlock 39 5 1 17 (get S2_5 4) (E2_5[4]?.getD []) cap39_4)))) (plus (plus (pageBlock 39 5 1 17 (get S2_5 5) (E2_5[5]?.getD []) cap39_5) (pageBlock 39 5 1 17 (get S2_5 6) (E2_5[6]?.getD []) cap39_6)) (plus (pageBlock 39 5 1 17 (get S2_5 7) (E2_5[7]?.getD []) cap39_7) (plus (pageBlock 39 5 1 17 (get S2_5 8) (E2_5[8]?.getD []) cap39_8) (pageBlock 39 5 1 17 (get S2_5 9) (E2_5[9]?.getD []) cap39_9))))) (plus (plus (plus (pageBlock 39 5 1 17 (get S2_5 10) (E2_5[10]?.getD []) cap39_10) (pageBlock 39 5 1 17 (get S2_5 12) (E2_5[12]?.getD []) cap39_12)) (plus (pageBlock 39 5 1 17 (get S2_5 13) (E2_5[13]?.getD []) cap39_13) (plus (pageBlock 39 5 1 17 (get S2_5 14) (E2_5[14]?.getD []) cap39_14) (pageBlock 39 5 1 17 (get S2_5 15) (E2_5[15]?.getD []) cap39_15)))) (plus (plus (pageBlock 39 5 1 17 (get S2_5 16) (E2_5[16]?.getD []) cap39_16) (pageBlock 39 5 1 17 (get S2_5 17) (E2_5[17]?.getD []) cap39_17)) (plus (pageBlock 39 5 1 17 (get S2_5 18) (E2_5[18]?.getD []) cap39_18) (plus (pageBlock 39 5 1 17 (get S2_5 20) (E2_5[20]?.getD []) cap39_20) (pageBlock 39 5 1 17 (get S2_5 21) (E2_5[21]?.getD []) cap39_21)))))) = packet39_0 := by decide +kernel
  rw [←eq]
  exact (Nonpos.plus (Nonpos.plus (Nonpos.plus (Nonpos.plus (pages_ok h V2_5 (i:=0) (by decide) (l:=cap39_0) (by decide))
    (pages_ok h V2_5 (i:=1) (by decide) (l:=cap39_1) (by decide)))
    (Nonpos.plus (pages_ok h V2_5 (i:=2) (by decide) (l:=cap39_2) (by decide))
    (Nonpos.plus (pages_ok h V2_5 (i:=3) (by decide) (l:=cap39_3) (by decide))
    (pages_ok h V2_5 (i:=4) (by decide) (l:=cap39_4) (by decide)))))
    (Nonpos.plus (Nonpos.plus (pages_ok h V2_5 (i:=5) (by decide) (l:=cap39_5) (by decide))
    (pages_ok h V2_5 (i:=6) (by decide) (l:=cap39_6) (by decide)))
    (Nonpos.plus (pages_ok h V2_5 (i:=7) (by decide) (l:=cap39_7) (by decide))
    (Nonpos.plus (pages_ok h V2_5 (i:=8) (by decide) (l:=cap39_8) (by decide))
    (pages_ok h V2_5 (i:=9) (by decide) (l:=cap39_9) (by decide))))))
    (Nonpos.plus (Nonpos.plus (Nonpos.plus (pages_ok h V2_5 (i:=10) (by decide) (l:=cap39_10) (by decide))
    (pages_ok h V2_5 (i:=12) (by decide) (l:=cap39_12) (by decide)))
    (Nonpos.plus (pages_ok h V2_5 (i:=13) (by decide) (l:=cap39_13) (by decide))
    (Nonpos.plus (pages_ok h V2_5 (i:=14) (by decide) (l:=cap39_14) (by decide))
    (pages_ok h V2_5 (i:=15) (by decide) (l:=cap39_15) (by decide)))))
    (Nonpos.plus (Nonpos.plus (pages_ok h V2_5 (i:=16) (by decide) (l:=cap39_16) (by decide))
    (pages_ok h V2_5 (i:=17) (by decide) (l:=cap39_17) (by decide)))
    (Nonpos.plus (pages_ok h V2_5 (i:=18) (by decide) (l:=cap39_18) (by decide))
    (Nonpos.plus (pages_ok h V2_5 (i:=20) (by decide) (l:=cap39_20) (by decide))
    (pages_ok h V2_5 (i:=21) (by decide) (l:=cap39_21) (by decide)))))))

end LeapsInBounds.Proofs.BookRamseyMore.Flags
