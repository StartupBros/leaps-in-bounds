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

def wM5S14N39_8 : List (ℕ × ℕ) := [
    (69681, 0x8000800080008000800080008000800083b47c1f806f783085817d5f82017a677c4c83e17f9187d07a7f82a17dff859980008000800080008000800080008000),
    (6336, 0x800080008000800080008000800080007d3d7b7982248116783078b17de67c1b82c384877ddc7eea87d0874f821a83e580008000800080008000800080008000),
    (63833, 0x87d080d980e47f0782a381b6811d830584477e8f7e617de381287ffa7d0b806984477e8f7e617de381287ffa7d0b806983cc80337edd7f9b802881857e7e81bc)]

def wM5S14N39_9 : List (ℕ × ℕ) := [
    (82413, 0x800080008000800080008000800080008000783078307b6878307b687b687e55800087d087d0849887d08498849881ab80008000800080008000800080008000),
    (1478420, 0x8000807980d980d17eae7f7a7fb58000800080a4812680e07e377f707fb08000800080a4812680e07e377f707fb08000800082cc8504813e78307f347f8e8000),
    (87922, 0x87d080a480a4855680a48556855685ee80007c217c217fab7c217fab7fab7e1980007c217c217fab7c217fab7fab7e198000789e789e80b0789e80b080b07c34)]

def raw_packetM5S14N39_9 : Packet := (plus (sqBlock 39 5 E5_6 (E5_5[8]?.getD []) wM5S14N39_8) (sqBlock 39 5 E5_6 (E5_5[9]?.getD []) wM5S14N39_9))

def packetM5S14N39_9 : Packet := fromPair (eval% toPair (raw_packetM5S14N39_9))

theorem negM5S14N39_9 {A : Mat 39} (h : Avoiding 4 13 A) :
    Nonpos (freq A 7 S5_7) packetM5S14N39_9 := by
  have eq : raw_packetM5S14N39_9 = packetM5S14N39_9 := by decide +kernel
  rw [←eq]
  exact (Nonpos.plus (squares_ok h V5_5 V5_6 (i:=8) (by decide) (by decide) wM5S14N39_8)
    (squares_ok h V5_5 V5_6 (i:=9) (by decide) (by decide) wM5S14N39_9))

end LeapsInBounds.Proofs.BookRamseyMore.Flags
