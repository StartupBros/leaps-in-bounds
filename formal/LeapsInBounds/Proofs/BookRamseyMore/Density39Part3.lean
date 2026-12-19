module

public import LeapsInBounds.Proofs.BookRamseyMore.Blocks
public import LeapsInBounds.Proofs.BookRamseyMore.Atlas2L5

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

def w39_6 : List (ℕ × ℕ) := [
    (7986, 0x80008000800083e8800083e883e87ff88000800080007def80007def7def7e5f),
    (23814, 0x800080008000823b800081ad7c1880008000800080008059800080437f648000)]

def w39_7 : List (ℕ × ℕ) := [
    (26711, 0x8000800080007f9380007f9383e881648000800080007fbc80007fbc808c7eb5),
    (1222, 0x800080008000827480007d8c8000800080008000800083e880007c1880008000)]

def w39_8 : List (ℕ × ℕ) := [
    (2853, 0x80008000800083e880007c1880008000800080007c18800083e8800080008000),
    (8424, 0x8000800080008180800083e880007f21800080007c1880637e807f9d80df8000),
    (3996, 0x80008000800083e88000832f80007f77800080007cd17ff27c18800e80898000)]

def packet39_3 : Packet := ⟨0x9ff7bfcd1e000000000000004210f3c619ffffffffffffffd97f1de323fffffffffffffffffeef0a7fffffffffffffffffffffffffffffffffffffff7bd5832a47ffffffffffffffffbb2f464800000000000000fc6f2155f400000000000000178ae935c9ffffffffffffff97bb79d93fffffffffffffffff765e8c8fffffffffffffffffffffffffffffffffffffffea7c37ffe00000000000000131e34b31b1ffffffffffffffffbb2f46480000000000000008dee7f0b80000000000000010c3e72a6000000000000000613dc87503ffffffffffffff6ebe8c871fffffffffffffffff765e8c90000000000000000000000000000000000000000000000000000000000000005e2aac15430000000000000073aaa7694e00000000000001c7f1b12f35fffffffffffffdf851b257940000000000000022138592e2ffffffffffffffff4026c20dffffffffffffffffbb2f4647ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffba2fb9da0000000000000000475060eacb000000000000005ceee1d67300000000000000693532b3deffffffffffffffffffffffffffffffffffffffe4c8115170fffffffffffffff3f035e437ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbb2f46480000000000000000000000000000000000000008dee7f0b7fffffffffffffff1409a751fffffffffffffff84392dc33dfffffffffffffffffffffffffffffffffffffff697769bd7ffffffffffffffffbb2f4647fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbbbd1d32fffffffffffffffd50730deeaffffffffffffff91be34ec42fffffffffffffff4aefe2caa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 24829666163440⟩

theorem neg39_3 {A : Mat 39} (h : Avoiding 1 17 A) :
    Nonpos (freq A 6 S2_6) packet39_3 := by
  have eq : (plus (sqBlock 39 4 E2_5 (E2_4[6]?.getD []) w39_6) (plus (sqBlock 39 4 E2_5 (E2_4[7]?.getD []) w39_7) (sqBlock 39 4 E2_5 (E2_4[8]?.getD []) w39_8))) = packet39_3 := by decide +kernel
  rw [←eq]
  exact (Nonpos.plus (squares_ok h V2_4 V2_5 (i:=6) (by decide) (by decide) w39_6)
    (Nonpos.plus (squares_ok h V2_4 V2_5 (i:=7) (by decide) (by decide) w39_7)
    (squares_ok h V2_4 V2_5 (i:=8) (by decide) (by decide) w39_8)))

end LeapsInBounds.Proofs.BookRamseyMore.Flags
