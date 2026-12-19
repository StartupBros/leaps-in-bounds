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

def capDeepM2S15N33_58 : List Cap := [⟨4, 5, 3390191⟩, ⟨3, 5, 71265⟩, ⟨3, 4, 101931⟩, ⟨1, 5, 2235658⟩, ⟨1, 4, 272441⟩, ⟨0, 1, 2853541⟩]

def capDeepM2S15N33_59 : List Cap := [⟨4, 5, 20605902⟩, ⟨3, 4, 1394923⟩, ⟨2, 5, 251297⟩, ⟨2, 4, 1001081⟩, ⟨1, 5, 349398⟩, ⟨1, 4, 14321473⟩, ⟨1, 3, 715906⟩]

def capDeepM2S15N33_60 : List Cap := [⟨4, 5, 212245⟩, ⟨3, 4, 13224095⟩, ⟨2, 5, 9547252⟩, ⟨2, 4, 370297⟩, ⟨1, 5, 556212⟩, ⟨1, 4, 11557636⟩, ⟨1, 3, 3239348⟩]

def capDeepM2S15N33_61 : List Cap := [⟨4, 5, 1219672⟩, ⟨3, 5, 1213263⟩, ⟨2, 4, 1186009⟩, ⟨2, 3, 19547488⟩, ⟨1, 2, 2290567⟩, ⟨0, 3, 2290963⟩]

def capDeepM2S15N33_62 : List Cap := [⟨4, 5, 82744⟩, ⟨3, 5, 1752754⟩, ⟨3, 4, 215726⟩, ⟨2, 3, 530940⟩, ⟨1, 3, 2049178⟩]

def capDeepM2S15N33_63 : List Cap := [⟨4, 5, 260171⟩, ⟨3, 5, 619712⟩, ⟨2, 5, 5114446⟩, ⟨2, 4, 322328⟩, ⟨0, 5, 4793723⟩, ⟨0, 3, 5540680⟩, ⟨0, 2, 605282⟩]

def capDeepM2S15N33_64 : List Cap := [⟨4, 5, 1765714⟩, ⟨3, 4, 3916773⟩]

def capDeepM2S15N33_65 : List Cap := [⟨2, 5, 1054238746678331⟩]

def capDeepM2S15N33_66 : List Cap := [⟨3, 5, 917791242⟩, ⟨1, 3, 2958843923467080⟩, ⟨0, 1, 4657358988814179⟩]

def capDeepM2S15N33_67 : List Cap := [⟨4, 5, 1280501⟩, ⟨3, 4, 2510308⟩, ⟨1, 3, 130476078⟩, ⟨1, 2, 4656648539741203⟩]

def capDeepM2S15N33_68 : List Cap := [⟨2, 5, 22406920⟩, ⟨2, 4, 2291854⟩]

def raw_shortM2S15N33_2 : Packet := (plus (plus (plus (pageBlock 33 6 1 14 (get S2_6 58) (E2_6[58]?.getD []) capDeepM2S15N33_58) (pageBlock 33 6 1 14 (get S2_6 59) (E2_6[59]?.getD []) capDeepM2S15N33_59)) (plus (pageBlock 33 6 1 14 (get S2_6 60) (E2_6[60]?.getD []) capDeepM2S15N33_60) (plus (pageBlock 33 6 1 14 (get S2_6 61) (E2_6[61]?.getD []) capDeepM2S15N33_61) (pageBlock 33 6 1 14 (get S2_6 62) (E2_6[62]?.getD []) capDeepM2S15N33_62)))) (plus (plus (pageBlock 33 6 1 14 (get S2_6 63) (E2_6[63]?.getD []) capDeepM2S15N33_63) (plus (pageBlock 33 6 1 14 (get S2_6 64) (E2_6[64]?.getD []) capDeepM2S15N33_64) (pageBlock 33 6 1 14 (get S2_6 65) (E2_6[65]?.getD []) capDeepM2S15N33_65))) (plus (pageBlock 33 6 1 14 (get S2_6 66) (E2_6[66]?.getD []) capDeepM2S15N33_66) (plus (pageBlock 33 6 1 14 (get S2_6 67) (E2_6[67]?.getD []) capDeepM2S15N33_67) (pageBlock 33 6 1 14 (get S2_6 68) (E2_6[68]?.getD []) capDeepM2S15N33_68)))))

def shortM2S15N33_2 : Packet := fromPair (eval% toPair (raw_shortM2S15N33_2))

theorem paidM2S15N33_2 {A : Mat 33} (h : Avoiding 1 14 A) :
    Nonpos (freq A 7 S2_7) shortM2S15N33_2 := by
  have eq : raw_shortM2S15N33_2 = shortM2S15N33_2 := by decide +kernel
  rw [←eq]
  exact (Nonpos.plus (Nonpos.plus (Nonpos.plus (pages_ok h V2_6 (i:=58) (by decide) (l:=capDeepM2S15N33_58) (by decide))
    (pages_ok h V2_6 (i:=59) (by decide) (l:=capDeepM2S15N33_59) (by decide)))
    (Nonpos.plus (pages_ok h V2_6 (i:=60) (by decide) (l:=capDeepM2S15N33_60) (by decide))
    (Nonpos.plus (pages_ok h V2_6 (i:=61) (by decide) (l:=capDeepM2S15N33_61) (by decide))
    (pages_ok h V2_6 (i:=62) (by decide) (l:=capDeepM2S15N33_62) (by decide)))))
    (Nonpos.plus (Nonpos.plus (pages_ok h V2_6 (i:=63) (by decide) (l:=capDeepM2S15N33_63) (by decide))
    (Nonpos.plus (pages_ok h V2_6 (i:=64) (by decide) (l:=capDeepM2S15N33_64) (by decide))
    (pages_ok h V2_6 (i:=65) (by decide) (l:=capDeepM2S15N33_65) (by decide))))
    (Nonpos.plus (pages_ok h V2_6 (i:=66) (by decide) (l:=capDeepM2S15N33_66) (by decide))
    (Nonpos.plus (pages_ok h V2_6 (i:=67) (by decide) (l:=capDeepM2S15N33_67) (by decide))
    (pages_ok h V2_6 (i:=68) (by decide) (l:=capDeepM2S15N33_68) (by decide))))))

end LeapsInBounds.Proofs.BookRamseyMore.Flags
