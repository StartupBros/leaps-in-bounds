import LeapsInBounds.Proofs.Ramsey615.Graph

/-!
# Ramsey615.Rows — Precomputed 6×67-Bit Block-Rotation Adjacency (`rowR6`, `rowB6`, `filtB1_6`, `filtNon1_6`)

Because `adj402` and `edgeOid` are invariant under cyclic translation `powT`, every 67-bit block
of all 402 rows across red, blue, and rank-0-filtered blue adjacency is a cyclic rotation of just
12 base 67-bit words (6 red, 6 blue). Storing their 67 cyclic shifts in two compact depth-6 binary
trees (`rotRed`, `rotBlue`) gives O(log 67) zero-shift lookups in the Lean 4 kernel while keeping
the entire table around 20 kB.
-/

set_option maxRecDepth 200000
set_option exponentiation.threshold 1024

namespace LeapsInBounds.Proofs.Ramsey615

private theorem testBit_one_shl' (k v : Nat) : (1 <<< k).testBit v = decide (v = k) :=
  testBit_one_shl k v

/-- 67-bit cyclic left shift by `x` (`s = 67 - x`, `1 ≤ x < 67`). -/
def rot67 (blk x s : Nat) : Nat :=
  Nat.lor (Nat.land (Nat.shiftLeft blk x) mask67) (Nat.shiftRight blk s)

/-- All 67 cyclic shifts of the 6 distinct red 67-bit base words. -/
def rotRed (x : Nat) : M6 :=
  (Bool.casesOn (Nat.ble x 33) (Bool.casesOn (Nat.ble x 50) (Bool.casesOn (Nat.ble x 58) (Bool.casesOn (Nat.ble x 62) (Bool.casesOn (Nat.ble x 64) (Bool.casesOn (Nat.ble x 65) ⟨0x48c0612fd2180c48,0x448c0612fd2180c48,0x11127885028479222,0x51127885028479222,0x2a618168005a06195,0x6a618168005a06195⟩ ⟨0x24603097e90c0624,0x224603097e90c0624,0x8893c4281423c911,0x28893c4281423c911,0x5530c0b4002d030ca,0x7530c0b4002d030ca⟩) (Bool.casesOn (Nat.ble x 63) ⟨0x1230184bf4860312,0x11230184bf4860312,0x44449e2140a11e488,0x54449e2140a11e488,0x2a98605a001681865,0x3a98605a001681865⟩ ⟨0x9180c25fa430189,0x89180c25fa430189,0x22224f10a0508f244,0x2a224f10a0508f244,0x554c302d000b40c32,0x5d4c302d000b40c32⟩)) (Bool.casesOn (Nat.ble x 60) (Bool.casesOn (Nat.ble x 61) ⟨0x4048c0612fd2180c4,0x4448c0612fd2180c4,0x11112788502847922,0x15112788502847922,0x2aa618168005a0619,0x2ea618168005a0619⟩ ⟨0x2024603097e90c062,0x2224603097e90c062,0x88893c4281423c91,0xa8893c4281423c91,0x55530c0b4002d030c,0x57530c0b4002d030c⟩) (Bool.casesOn (Nat.ble x 59) ⟨0x101230184bf486031,0x111230184bf486031,0x444449e2140a11e48,0x454449e2140a11e48,0x2aa98605a00168186,0x2ba98605a00168186⟩ ⟨0x4809180c25fa43018,0x4889180c25fa43018,0x222224f10a0508f24,0x22a224f10a0508f24,0x1554c302d000b40c3,0x15d4c302d000b40c3⟩))) (Bool.casesOn (Nat.ble x 54) (Bool.casesOn (Nat.ble x 56) (Bool.casesOn (Nat.ble x 57) ⟨0x24048c0612fd2180c,0x24448c0612fd2180c,0x11111278850284792,0x11511278850284792,0x4aaa618168005a061,0x4aea618168005a061⟩ ⟨0x12024603097e90c06,0x12224603097e90c06,0x888893c4281423c9,0x8a8893c4281423c9,0x655530c0b4002d030,0x657530c0b4002d030⟩) (Bool.casesOn (Nat.ble x 55) ⟨0x901230184bf48603,0x911230184bf48603,0x4444449e2140a11e4,0x4454449e2140a11e4,0x32aa98605a0016818,0x32ba98605a0016818⟩ ⟨0x44809180c25fa4301,0x44889180c25fa4301,0x2222224f10a0508f2,0x222a224f10a0508f2,0x19554c302d000b40c,0x195d4c302d000b40c⟩)) (Bool.casesOn (Nat.ble x 52) (Bool.casesOn (Nat.ble x 53) ⟨0x624048c0612fd2180,0x624448c0612fd2180,0x11111127885028479,0x11151127885028479,0xcaaa618168005a06,0xcaea618168005a06⟩ ⟨0x312024603097e90c0,0x312224603097e90c0,0x48888893c4281423c,0x488a8893c4281423c,0x655530c0b4002d03,0x657530c0b4002d03⟩) (Bool.casesOn (Nat.ble x 51) ⟨0x18901230184bf4860,0x18911230184bf4860,0x24444449e2140a11e,0x24454449e2140a11e,0x432aa98605a001681,0x432ba98605a001681⟩ ⟨0xc4809180c25fa430,0xc4889180c25fa430,0x12222224f10a0508f,0x1222a224f10a0508f,0x619554c302d000b40,0x6195d4c302d000b40⟩)))) (Bool.casesOn (Nat.ble x 42) (Bool.casesOn (Nat.ble x 46) (Bool.casesOn (Nat.ble x 48) (Bool.casesOn (Nat.ble x 49) ⟨0x624048c0612fd218,0x624448c0612fd218,0x49111112788502847,0x49115112788502847,0x30caaa618168005a0,0x30caea618168005a0⟩ ⟨0x312024603097e90c,0x312224603097e90c,0x648888893c4281423,0x6488a8893c4281423,0x18655530c0b4002d0,0x18657530c0b4002d0⟩) (Bool.casesOn (Nat.ble x 47) ⟨0x18901230184bf486,0x18911230184bf486,0x724444449e2140a11,0x724454449e2140a11,0xc32aa98605a00168,0xc32ba98605a00168⟩ ⟨0xc4809180c25fa43,0xc4889180c25fa43,0x792222224f10a0508,0x79222a224f10a0508,0x619554c302d000b4,0x6195d4c302d000b4⟩)) (Bool.casesOn (Nat.ble x 44) (Bool.casesOn (Nat.ble x 45) ⟨0x40624048c0612fd21,0x40624448c0612fd21,0x3c911111278850284,0x3c911511278850284,0x30caaa618168005a,0x30caea618168005a⟩ ⟨0x60312024603097e90,0x60312224603097e90,0x1e48888893c428142,0x1e488a8893c428142,0x18655530c0b4002d,0x18657530c0b4002d⟩) (Bool.casesOn (Nat.ble x 43) ⟨0x3018901230184bf48,0x3018911230184bf48,0xf24444449e2140a1,0xf24454449e2140a1,0x40c32aa98605a0016,0x40c32ba98605a0016⟩ ⟨0x180c4809180c25fa4,0x180c4889180c25fa4,0x4792222224f10a050,0x479222a224f10a050,0x20619554c302d000b,0x206195d4c302d000b⟩))) (Bool.casesOn (Nat.ble x 38) (Bool.casesOn (Nat.ble x 40) (Bool.casesOn (Nat.ble x 41) ⟨0xc0624048c0612fd2,0xc0624448c0612fd2,0x23c91111127885028,0x23c91151127885028,0x5030caaa618168005,0x5030caea618168005⟩ ⟨0x60312024603097e9,0x60312224603097e9,0x11e48888893c42814,0x11e488a8893c42814,0x6818655530c0b4002,0x6818657530c0b4002⟩) (Bool.casesOn (Nat.ble x 39) ⟨0x43018901230184bf4,0x43018911230184bf4,0x8f24444449e2140a,0x8f24454449e2140a,0x340c32aa98605a001,0x340c32ba98605a001⟩ ⟨0x2180c4809180c25fa,0x2180c4889180c25fa,0x4792222224f10a05,0x479222a224f10a05,0x5a0619554c302d000,0x5a06195d4c302d000⟩)) (Bool.casesOn (Nat.ble x 36) (Bool.casesOn (Nat.ble x 37) ⟨0x10c0624048c0612fd,0x10c0624448c0612fd,0x423c9111112788502,0x423c9115112788502,0x2d030caaa61816800,0x2d030caea61816800⟩ ⟨0x4860312024603097e,0x4860312224603097e,0x211e48888893c4281,0x211e488a8893c4281,0x16818655530c0b400,0x16818657530c0b400⟩) (Bool.casesOn (Nat.ble x 35) ⟨0x243018901230184bf,0x243018911230184bf,0x508f24444449e2140,0x508f24454449e2140,0xb40c32aa98605a00,0xb40c32ba98605a00⟩ (Bool.casesOn (Nat.ble x 34) ⟨0x52180c4809180c25f,0x52180c4889180c25f,0x284792222224f10a0,0x28479222a224f10a0,0x5a0619554c302d00,0x5a06195d4c302d00⟩ ⟨0x690c0624048c0612f,0x690c0624448c0612f,0x1423c911111278850,0x1423c911511278850,0x2d030caaa6181680,0x2d030caea6181680⟩)))))) (Bool.casesOn (Nat.ble x 16) (Bool.casesOn (Nat.ble x 25) (Bool.casesOn (Nat.ble x 29) (Bool.casesOn (Nat.ble x 31) (Bool.casesOn (Nat.ble x 32) ⟨0x74860312024603097,0x74860312224603097,0xa11e48888893c428,0xa11e488a8893c428,0x16818655530c0b40,0x16818657530c0b40⟩ ⟨0x7a43018901230184b,0x7a43018911230184b,0x508f24444449e214,0x508f24454449e214,0xb40c32aa98605a0,0xb40c32ba98605a0⟩) (Bool.casesOn (Nat.ble x 30) ⟨0x7d2180c4809180c25,0x7d2180c4889180c25,0x284792222224f10a,0x28479222a224f10a,0x5a0619554c302d0,0x5a06195d4c302d0⟩ ⟨0x7e90c0624048c0612,0x7e90c0624448c0612,0x1423c91111127885,0x1423c91151127885,0x2d030caaa618168,0x2d030caea618168⟩)) (Bool.casesOn (Nat.ble x 27) (Bool.casesOn (Nat.ble x 28) ⟨0x3f486031202460309,0x3f486031222460309,0x40a11e48888893c42,0x40a11e488a8893c42,0x16818655530c0b4,0x16818657530c0b4⟩ ⟨0x5fa43018901230184,0x5fa43018911230184,0x20508f24444449e21,0x20508f24454449e21,0xb40c32aa98605a,0xb40c32ba98605a⟩) (Bool.casesOn (Nat.ble x 26) ⟨0x2fd2180c4809180c2,0x2fd2180c4889180c2,0x50284792222224f10,0x5028479222a224f10,0x5a0619554c302d,0x5a06195d4c302d⟩ ⟨0x17e90c0624048c061,0x17e90c0624448c061,0x281423c9111112788,0x281423c9115112788,0x4002d030caaa61816,0x4002d030caea61816⟩))) (Bool.casesOn (Nat.ble x 21) (Bool.casesOn (Nat.ble x 23) (Bool.casesOn (Nat.ble x 24) ⟨0x4bf48603120246030,0x4bf48603122246030,0x140a11e48888893c4,0x140a11e488a8893c4,0x20016818655530c0b,0x20016818657530c0b⟩ ⟨0x25fa4301890123018,0x25fa4301891123018,0xa0508f24444449e2,0xa0508f24454449e2,0x5000b40c32aa98605,0x5000b40c32ba98605⟩) (Bool.casesOn (Nat.ble x 22) ⟨0x12fd2180c4809180c,0x12fd2180c4889180c,0x50284792222224f1,0x5028479222a224f1,0x68005a0619554c302,0x68005a06195d4c302⟩ ⟨0x97e90c0624048c06,0x97e90c0624448c06,0x4281423c911111278,0x4281423c911511278,0x34002d030caaa6181,0x34002d030caea6181⟩)) (Bool.casesOn (Nat.ble x 19) (Bool.casesOn (Nat.ble x 20) ⟨0x4bf4860312024603,0x4bf4860312224603,0x2140a11e48888893c,0x2140a11e488a8893c,0x5a0016818655530c0,0x5a0016818657530c0⟩ ⟨0x425fa430189012301,0x425fa430189112301,0x10a0508f24444449e,0x10a0508f24454449e,0x2d000b40c32aa9860,0x2d000b40c32ba9860⟩) (Bool.casesOn (Nat.ble x 18) ⟨0x612fd2180c4809180,0x612fd2180c4889180,0x850284792222224f,0x85028479222a224f,0x168005a0619554c30,0x168005a06195d4c30⟩ (Bool.casesOn (Nat.ble x 17) ⟨0x3097e90c0624048c0,0x3097e90c0624448c0,0x44281423c91111127,0x44281423c91151127,0xb4002d030caaa618,0xb4002d030caea618⟩ ⟨0x184bf486031202460,0x184bf486031222460,0x62140a11e48888893,0x62140a11e488a8893,0x5a0016818655530c,0x5a0016818657530c⟩))))) (Bool.casesOn (Nat.ble x 8) (Bool.casesOn (Nat.ble x 12) (Bool.casesOn (Nat.ble x 14) (Bool.casesOn (Nat.ble x 15) ⟨0xc25fa43018901230,0xc25fa43018911230,0x710a0508f24444449,0x710a0508f24454449,0x2d000b40c32aa986,0x2d000b40c32ba986⟩ ⟨0x612fd2180c480918,0x612fd2180c488918,0x78850284792222224,0x7885028479222a224,0x168005a0619554c3,0x168005a06195d4c3⟩) (Bool.casesOn (Nat.ble x 13) ⟨0x3097e90c0624048c,0x3097e90c0624448c,0x3c4281423c9111112,0x3c4281423c9115112,0x40b4002d030caaa61,0x40b4002d030caea61⟩ ⟨0x184bf48603120246,0x184bf48603122246,0x1e2140a11e4888889,0x1e2140a11e488a889,0x605a0016818655530,0x605a0016818657530⟩)) (Bool.casesOn (Nat.ble x 10) (Bool.casesOn (Nat.ble x 11) ⟨0xc25fa4301890123,0xc25fa4301891123,0x4f10a0508f2444444,0x4f10a0508f2445444,0x302d000b40c32aa98,0x302d000b40c32ba98⟩ ⟨0x40612fd2180c48091,0x40612fd2180c48891,0x27885028479222222,0x27885028479222a22,0x18168005a0619554c,0x18168005a06195d4c⟩) (Bool.casesOn (Nat.ble x 9) ⟨0x603097e90c0624048,0x603097e90c0624448,0x13c4281423c911111,0x13c4281423c911511,0xc0b4002d030caaa6,0xc0b4002d030caea6⟩ ⟨0x30184bf4860312024,0x30184bf4860312224,0x49e2140a11e488888,0x49e2140a11e488a88,0x605a001681865553,0x605a001681865753⟩))) (Bool.casesOn (Nat.ble x 4) (Bool.casesOn (Nat.ble x 6) (Bool.casesOn (Nat.ble x 7) ⟨0x180c25fa430189012,0x180c25fa430189112,0x24f10a0508f244444,0x24f10a0508f244544,0x4302d000b40c32aa9,0x4302d000b40c32ba9⟩ ⟨0xc0612fd2180c4809,0xc0612fd2180c4889,0x12788502847922222,0x127885028479222a2,0x618168005a0619554,0x618168005a06195d4⟩) (Bool.casesOn (Nat.ble x 5) ⟨0x4603097e90c062404,0x4603097e90c062444,0x93c4281423c91111,0x93c4281423c91151,0x30c0b4002d030caaa,0x30c0b4002d030caea⟩ ⟨0x230184bf486031202,0x230184bf486031222,0x449e2140a11e48888,0x449e2140a11e488a8,0x18605a00168186555,0x18605a00168186575⟩)) (Bool.casesOn (Nat.ble x 2) (Bool.casesOn (Nat.ble x 3) ⟨0x1180c25fa43018901,0x1180c25fa43018911,0x224f10a0508f24444,0x224f10a0508f24454,0x4c302d000b40c32aa,0x4c302d000b40c32ba⟩ ⟨0x48c0612fd2180c480,0x48c0612fd2180c488,0x11278850284792222,0x1127885028479222a,0x2618168005a061955,0x2618168005a06195d⟩) (Bool.casesOn (Nat.ble x 1) ⟨0x24603097e90c06240,0x24603097e90c06244,0x893c4281423c9111,0x893c4281423c9115,0x530c0b4002d030caa,0x530c0b4002d030cae⟩ (Bool.casesOn (Nat.ble x 0) ⟨0x1230184bf48603120,0x1230184bf48603122,0x4449e2140a11e4888,0x4449e2140a11e488a,0x298605a0016818655,0x298605a0016818657⟩ ⟨0x9180c25fa4301890,0x9180c25fa4301891,0x2224f10a0508f2444,0x2224f10a0508f2445,0x54c302d000b40c32a,0x54c302d000b40c32b⟩)))))))

/-- All 67 cyclic shifts of the 6 distinct blue 67-bit base words. -/
def rotBlue (x : Nat) : M6 :=
  (Bool.casesOn (Nat.ble x 33) (Bool.casesOn (Nat.ble x 50) (Bool.casesOn (Nat.ble x 58) (Bool.casesOn (Nat.ble x 62) (Bool.casesOn (Nat.ble x 64) (Bool.casesOn (Nat.ble x 65) ⟨0x159e7e97ffa5f9e6a,0x559e7e97ffa5f9e6a,0x2eed877afd7b86ddd,0x6eed877afd7b86ddd,0x3b73f9ed02de7f3b7,0x7b73f9ed02de7f3b7⟩ ⟨0xacf3f4bffd2fcf35,0x2acf3f4bffd2fcf35,0x5776c3bd7ebdc36ee,0x7776c3bd7ebdc36ee,0x5db9fcf6816f3f9db,0x7db9fcf6816f3f9db⟩) (Bool.casesOn (Nat.ble x 63) ⟨0x45679fa5ffe97e79a,0x55679fa5ffe97e79a,0x2bbb61debf5ee1b77,0x3bbb61debf5ee1b77,0x6edcfe7b40b79fced,0x7edcfe7b40b79fced⟩ ⟨0x22b3cfd2fff4bf3cd,0x2ab3cfd2fff4bf3cd,0x55ddb0ef5faf70dbb,0x5dddb0ef5faf70dbb,0x776e7f3da05bcfe76,0x7f6e7f3da05bcfe76⟩)) (Bool.casesOn (Nat.ble x 60) (Bool.casesOn (Nat.ble x 61) ⟨0x5159e7e97ffa5f9e6,0x5559e7e97ffa5f9e6,0x6aeed877afd7b86dd,0x6eeed877afd7b86dd,0x3bb73f9ed02de7f3b,0x3fb73f9ed02de7f3b⟩ ⟨0x28acf3f4bffd2fcf3,0x2aacf3f4bffd2fcf3,0x75776c3bd7ebdc36e,0x77776c3bd7ebdc36e,0x5ddb9fcf6816f3f9d,0x5fdb9fcf6816f3f9d⟩) (Bool.casesOn (Nat.ble x 59) ⟨0x545679fa5ffe97e79,0x555679fa5ffe97e79,0x3abbb61debf5ee1b7,0x3bbbb61debf5ee1b7,0x6eedcfe7b40b79fce,0x6fedcfe7b40b79fce⟩ ⟨0x6a2b3cfd2fff4bf3c,0x6aab3cfd2fff4bf3c,0x5d5ddb0ef5faf70db,0x5ddddb0ef5faf70db,0x3776e7f3da05bcfe7,0x37f6e7f3da05bcfe7⟩))) (Bool.casesOn (Nat.ble x 54) (Bool.casesOn (Nat.ble x 56) (Bool.casesOn (Nat.ble x 57) ⟨0x35159e7e97ffa5f9e,0x35559e7e97ffa5f9e,0x6eaeed877afd7b86d,0x6eeeed877afd7b86d,0x5bbb73f9ed02de7f3,0x5bfb73f9ed02de7f3⟩ ⟨0x1a8acf3f4bffd2fcf,0x1aaacf3f4bffd2fcf,0x775776c3bd7ebdc36,0x777776c3bd7ebdc36,0x6dddb9fcf6816f3f9,0x6dfdb9fcf6816f3f9⟩) (Bool.casesOn (Nat.ble x 55) ⟨0x4d45679fa5ffe97e7,0x4d55679fa5ffe97e7,0x3babbb61debf5ee1b,0x3bbbbb61debf5ee1b,0x76eedcfe7b40b79fc,0x76fedcfe7b40b79fc⟩ ⟨0x66a2b3cfd2fff4bf3,0x66aab3cfd2fff4bf3,0x5dd5ddb0ef5faf70d,0x5dddddb0ef5faf70d,0x3b776e7f3da05bcfe,0x3b7f6e7f3da05bcfe⟩)) (Bool.casesOn (Nat.ble x 52) (Bool.casesOn (Nat.ble x 53) ⟨0x735159e7e97ffa5f9,0x735559e7e97ffa5f9,0x6eeaeed877afd7b86,0x6eeeeed877afd7b86,0x1dbbb73f9ed02de7f,0x1dbfb73f9ed02de7f⟩ ⟨0x79a8acf3f4bffd2fc,0x79aaacf3f4bffd2fc,0x3775776c3bd7ebdc3,0x3777776c3bd7ebdc3,0x4edddb9fcf6816f3f,0x4edfdb9fcf6816f3f⟩) (Bool.casesOn (Nat.ble x 51) ⟨0x3cd45679fa5ffe97e,0x3cd55679fa5ffe97e,0x5bbabbb61debf5ee1,0x5bbbbbb61debf5ee1,0x676eedcfe7b40b79f,0x676fedcfe7b40b79f⟩ ⟨0x1e6a2b3cfd2fff4bf,0x1e6aab3cfd2fff4bf,0x6ddd5ddb0ef5faf70,0x6ddddddb0ef5faf70,0x73b776e7f3da05bcf,0x73b7f6e7f3da05bcf⟩)))) (Bool.casesOn (Nat.ble x 42) (Bool.casesOn (Nat.ble x 46) (Bool.casesOn (Nat.ble x 48) (Bool.casesOn (Nat.ble x 49) ⟨0x4f35159e7e97ffa5f,0x4f35559e7e97ffa5f,0x36eeaeed877afd7b8,0x36eeeeed877afd7b8,0x79dbbb73f9ed02de7,0x79dbfb73f9ed02de7⟩ ⟨0x679a8acf3f4bffd2f,0x679aaacf3f4bffd2f,0x1b775776c3bd7ebdc,0x1b777776c3bd7ebdc,0x7cedddb9fcf6816f3,0x7cedfdb9fcf6816f3⟩) (Bool.casesOn (Nat.ble x 47) ⟨0x73cd45679fa5ffe97,0x73cd55679fa5ffe97,0xdbbabbb61debf5ee,0xdbbbbbb61debf5ee,0x7e76eedcfe7b40b79,0x7e76fedcfe7b40b79⟩ ⟨0x79e6a2b3cfd2fff4b,0x79e6aab3cfd2fff4b,0x6ddd5ddb0ef5faf7,0x6ddddddb0ef5faf7,0x7f3b776e7f3da05bc,0x7f3b7f6e7f3da05bc⟩)) (Bool.casesOn (Nat.ble x 44) (Bool.casesOn (Nat.ble x 45) ⟨0x7cf35159e7e97ffa5,0x7cf35559e7e97ffa5,0x436eeaeed877afd7b,0x436eeeeed877afd7b,0x3f9dbbb73f9ed02de,0x3f9dbfb73f9ed02de⟩ ⟨0x7e79a8acf3f4bffd2,0x7e79aaacf3f4bffd2,0x61b775776c3bd7ebd,0x61b777776c3bd7ebd,0x1fcedddb9fcf6816f,0x1fcedfdb9fcf6816f⟩) (Bool.casesOn (Nat.ble x 43) ⟨0x3f3cd45679fa5ffe9,0x3f3cd55679fa5ffe9,0x70dbbabbb61debf5e,0x70dbbbbbb61debf5e,0x4fe76eedcfe7b40b7,0x4fe76fedcfe7b40b7⟩ ⟨0x5f9e6a2b3cfd2fff4,0x5f9e6aab3cfd2fff4,0x386ddd5ddb0ef5faf,0x386ddddddb0ef5faf,0x67f3b776e7f3da05b,0x67f3b7f6e7f3da05b⟩))) (Bool.casesOn (Nat.ble x 38) (Bool.casesOn (Nat.ble x 40) (Bool.casesOn (Nat.ble x 41) ⟨0x2fcf35159e7e97ffa,0x2fcf35559e7e97ffa,0x5c36eeaeed877afd7,0x5c36eeeeed877afd7,0x73f9dbbb73f9ed02d,0x73f9dbfb73f9ed02d⟩ ⟨0x17e79a8acf3f4bffd,0x17e79aaacf3f4bffd,0x6e1b775776c3bd7eb,0x6e1b777776c3bd7eb,0x79fcedddb9fcf6816,0x79fcedfdb9fcf6816⟩) (Bool.casesOn (Nat.ble x 39) ⟨0x4bf3cd45679fa5ffe,0x4bf3cd55679fa5ffe,0x770dbbabbb61debf5,0x770dbbbbbb61debf5,0x3cfe76eedcfe7b40b,0x3cfe76fedcfe7b40b⟩ ⟨0x25f9e6a2b3cfd2fff,0x25f9e6aab3cfd2fff,0x7b86ddd5ddb0ef5fa,0x7b86ddddddb0ef5fa,0x5e7f3b776e7f3da05,0x5e7f3b7f6e7f3da05⟩)) (Bool.casesOn (Nat.ble x 36) (Bool.casesOn (Nat.ble x 37) ⟨0x52fcf35159e7e97ff,0x52fcf35559e7e97ff,0x3dc36eeaeed877afd,0x3dc36eeeeed877afd,0x6f3f9dbbb73f9ed02,0x6f3f9dbfb73f9ed02⟩ ⟨0x697e79a8acf3f4bff,0x697e79aaacf3f4bff,0x5ee1b775776c3bd7e,0x5ee1b777776c3bd7e,0x379fcedddb9fcf681,0x379fcedfdb9fcf681⟩) (Bool.casesOn (Nat.ble x 35) ⟨0x74bf3cd45679fa5ff,0x74bf3cd55679fa5ff,0x2f70dbbabbb61debf,0x2f70dbbbbbb61debf,0x5bcfe76eedcfe7b40,0x5bcfe76fedcfe7b40⟩ (Bool.casesOn (Nat.ble x 34) ⟨0x7a5f9e6a2b3cfd2ff,0x7a5f9e6aab3cfd2ff,0x57b86ddd5ddb0ef5f,0x57b86ddddddb0ef5f,0x2de7f3b776e7f3da0,0x2de7f3b7f6e7f3da0⟩ ⟨0x7d2fcf35159e7e97f,0x7d2fcf35559e7e97f,0x6bdc36eeaeed877af,0x6bdc36eeeeed877af,0x16f3f9dbbb73f9ed0,0x16f3f9dbfb73f9ed0⟩)))))) (Bool.casesOn (Nat.ble x 16) (Bool.casesOn (Nat.ble x 25) (Bool.casesOn (Nat.ble x 29) (Bool.casesOn (Nat.ble x 31) (Bool.casesOn (Nat.ble x 32) ⟨0x7e97e79a8acf3f4bf,0x7e97e79aaacf3f4bf,0x75ee1b775776c3bd7,0x75ee1b777776c3bd7,0xb79fcedddb9fcf68,0xb79fcedfdb9fcf68⟩ ⟨0x7f4bf3cd45679fa5f,0x7f4bf3cd55679fa5f,0x7af70dbbabbb61deb,0x7af70dbbbbbb61deb,0x5bcfe76eedcfe7b4,0x5bcfe76fedcfe7b4⟩) (Bool.casesOn (Nat.ble x 30) ⟨0x7fa5f9e6a2b3cfd2f,0x7fa5f9e6aab3cfd2f,0x7d7b86ddd5ddb0ef5,0x7d7b86ddddddb0ef5,0x2de7f3b776e7f3da,0x2de7f3b7f6e7f3da⟩ ⟨0x7fd2fcf35159e7e97,0x7fd2fcf35559e7e97,0x7ebdc36eeaeed877a,0x7ebdc36eeeeed877a,0x16f3f9dbbb73f9ed,0x16f3f9dbfb73f9ed⟩)) (Bool.casesOn (Nat.ble x 27) (Bool.casesOn (Nat.ble x 28) ⟨0x7fe97e79a8acf3f4b,0x7fe97e79aaacf3f4b,0x3f5ee1b775776c3bd,0x3f5ee1b777776c3bd,0x40b79fcedddb9fcf6,0x40b79fcedfdb9fcf6⟩ ⟨0x7ff4bf3cd45679fa5,0x7ff4bf3cd55679fa5,0x5faf70dbbabbb61de,0x5faf70dbbbbbb61de,0x205bcfe76eedcfe7b,0x205bcfe76fedcfe7b⟩) (Bool.casesOn (Nat.ble x 26) ⟨0x7ffa5f9e6a2b3cfd2,0x7ffa5f9e6aab3cfd2,0x2fd7b86ddd5ddb0ef,0x2fd7b86ddddddb0ef,0x502de7f3b776e7f3d,0x502de7f3b7f6e7f3d⟩ ⟨0x3ffd2fcf35159e7e9,0x3ffd2fcf35559e7e9,0x57ebdc36eeaeed877,0x57ebdc36eeeeed877,0x6816f3f9dbbb73f9e,0x6816f3f9dbfb73f9e⟩))) (Bool.casesOn (Nat.ble x 21) (Bool.casesOn (Nat.ble x 23) (Bool.casesOn (Nat.ble x 24) ⟨0x5ffe97e79a8acf3f4,0x5ffe97e79aaacf3f4,0x6bf5ee1b775776c3b,0x6bf5ee1b777776c3b,0x340b79fcedddb9fcf,0x340b79fcedfdb9fcf⟩ ⟨0x2fff4bf3cd45679fa,0x2fff4bf3cd55679fa,0x75faf70dbbabbb61d,0x75faf70dbbbbbb61d,0x5a05bcfe76eedcfe7,0x5a05bcfe76fedcfe7⟩) (Bool.casesOn (Nat.ble x 22) ⟨0x17ffa5f9e6a2b3cfd,0x17ffa5f9e6aab3cfd,0x7afd7b86ddd5ddb0e,0x7afd7b86ddddddb0e,0x6d02de7f3b776e7f3,0x6d02de7f3b7f6e7f3⟩ ⟨0x4bffd2fcf35159e7e,0x4bffd2fcf35559e7e,0x3d7ebdc36eeaeed87,0x3d7ebdc36eeeeed87,0x76816f3f9dbbb73f9,0x76816f3f9dbfb73f9⟩)) (Bool.casesOn (Nat.ble x 19) (Bool.casesOn (Nat.ble x 20) ⟨0x25ffe97e79a8acf3f,0x25ffe97e79aaacf3f,0x5ebf5ee1b775776c3,0x5ebf5ee1b777776c3,0x7b40b79fcedddb9fc,0x7b40b79fcedfdb9fc⟩ ⟨0x52fff4bf3cd45679f,0x52fff4bf3cd55679f,0x6f5faf70dbbabbb61,0x6f5faf70dbbbbbb61,0x3da05bcfe76eedcfe,0x3da05bcfe76fedcfe⟩) (Bool.casesOn (Nat.ble x 18) ⟨0x697ffa5f9e6a2b3cf,0x697ffa5f9e6aab3cf,0x77afd7b86ddd5ddb0,0x77afd7b86ddddddb0,0x1ed02de7f3b776e7f,0x1ed02de7f3b7f6e7f⟩ (Bool.casesOn (Nat.ble x 17) ⟨0x74bffd2fcf35159e7,0x74bffd2fcf35559e7,0x3bd7ebdc36eeaeed8,0x3bd7ebdc36eeeeed8,0x4f6816f3f9dbbb73f,0x4f6816f3f9dbfb73f⟩ ⟨0x7a5ffe97e79a8acf3,0x7a5ffe97e79aaacf3,0x1debf5ee1b775776c,0x1debf5ee1b777776c,0x67b40b79fcedddb9f,0x67b40b79fcedfdb9f⟩))))) (Bool.casesOn (Nat.ble x 8) (Bool.casesOn (Nat.ble x 12) (Bool.casesOn (Nat.ble x 14) (Bool.casesOn (Nat.ble x 15) ⟨0x7d2fff4bf3cd45679,0x7d2fff4bf3cd55679,0xef5faf70dbbabbb6,0xef5faf70dbbbbbb6,0x73da05bcfe76eedcf,0x73da05bcfe76fedcf⟩ ⟨0x7e97ffa5f9e6a2b3c,0x7e97ffa5f9e6aab3c,0x77afd7b86ddd5ddb,0x77afd7b86ddddddb,0x79ed02de7f3b776e7,0x79ed02de7f3b7f6e7⟩) (Bool.casesOn (Nat.ble x 13) ⟨0x3f4bffd2fcf35159e,0x3f4bffd2fcf35559e,0x43bd7ebdc36eeaeed,0x43bd7ebdc36eeeeed,0x7cf6816f3f9dbbb73,0x7cf6816f3f9dbfb73⟩ ⟨0x1fa5ffe97e79a8acf,0x1fa5ffe97e79aaacf,0x61debf5ee1b775776,0x61debf5ee1b777776,0x7e7b40b79fcedddb9,0x7e7b40b79fcedfdb9⟩)) (Bool.casesOn (Nat.ble x 10) (Bool.casesOn (Nat.ble x 11) ⟨0x4fd2fff4bf3cd4567,0x4fd2fff4bf3cd5567,0x30ef5faf70dbbabbb,0x30ef5faf70dbbbbbb,0x7f3da05bcfe76eedc,0x7f3da05bcfe76fedc⟩ ⟨0x67e97ffa5f9e6a2b3,0x67e97ffa5f9e6aab3,0x5877afd7b86ddd5dd,0x5877afd7b86dddddd,0x3f9ed02de7f3b776e,0x3f9ed02de7f3b7f6e⟩) (Bool.casesOn (Nat.ble x 9) ⟨0x73f4bffd2fcf35159,0x73f4bffd2fcf35559,0x6c3bd7ebdc36eeaee,0x6c3bd7ebdc36eeeee,0x1fcf6816f3f9dbbb7,0x1fcf6816f3f9dbfb7⟩ ⟨0x79fa5ffe97e79a8ac,0x79fa5ffe97e79aaac,0x361debf5ee1b77577,0x361debf5ee1b77777,0x4fe7b40b79fcedddb,0x4fe7b40b79fcedfdb⟩))) (Bool.casesOn (Nat.ble x 4) (Bool.casesOn (Nat.ble x 6) (Bool.casesOn (Nat.ble x 7) ⟨0x3cfd2fff4bf3cd456,0x3cfd2fff4bf3cd556,0x5b0ef5faf70dbbabb,0x5b0ef5faf70dbbbbb,0x67f3da05bcfe76eed,0x67f3da05bcfe76fed⟩ ⟨0x1e7e97ffa5f9e6a2b,0x1e7e97ffa5f9e6aab,0x6d877afd7b86ddd5d,0x6d877afd7b86ddddd,0x73f9ed02de7f3b776,0x73f9ed02de7f3b7f6⟩) (Bool.casesOn (Nat.ble x 5) ⟨0x4f3f4bffd2fcf3515,0x4f3f4bffd2fcf3555,0x76c3bd7ebdc36eeae,0x76c3bd7ebdc36eeee,0x39fcf6816f3f9dbbb,0x39fcf6816f3f9dbfb⟩ ⟨0x679fa5ffe97e79a8a,0x679fa5ffe97e79aaa,0x3b61debf5ee1b7757,0x3b61debf5ee1b7777,0x5cfe7b40b79fceddd,0x5cfe7b40b79fcedfd⟩)) (Bool.casesOn (Nat.ble x 2) (Bool.casesOn (Nat.ble x 3) ⟨0x33cfd2fff4bf3cd45,0x33cfd2fff4bf3cd55,0x5db0ef5faf70dbbab,0x5db0ef5faf70dbbbb,0x6e7f3da05bcfe76ee,0x6e7f3da05bcfe76fe⟩ ⟨0x59e7e97ffa5f9e6a2,0x59e7e97ffa5f9e6aa,0x6ed877afd7b86ddd5,0x6ed877afd7b86dddd,0x373f9ed02de7f3b77,0x373f9ed02de7f3b7f⟩) (Bool.casesOn (Nat.ble x 1) ⟨0x2cf3f4bffd2fcf351,0x2cf3f4bffd2fcf355,0x776c3bd7ebdc36eea,0x776c3bd7ebdc36eee,0x5b9fcf6816f3f9dbb,0x5b9fcf6816f3f9dbf⟩ (Bool.casesOn (Nat.ble x 0) ⟨0x5679fa5ffe97e79a8,0x5679fa5ffe97e79aa,0x3bb61debf5ee1b775,0x3bb61debf5ee1b777,0x6dcfe7b40b79fcedd,0x6dcfe7b40b79fcedf⟩ ⟨0x2b3cfd2fff4bf3cd4,0x2b3cfd2fff4bf3cd5,0x5ddb0ef5faf70dbba,0x5ddb0ef5faf70dbbb,0x76e7f3da05bcfe76e,0x76e7f3da05bcfe76f⟩)))))))

def rowR6 (a x : Nat) : M6 :=
  M6.casesOn (rotRed x) fun r0 r1 r2 r3 r4 r5 =>
    match a with
    | 0 => ⟨r4, r5, r0, r0, r2, r3⟩
    | 1 => ⟨r5, r0, r1, r2, r2, r4⟩
    | 2 => ⟨r0, r1, r2, r3, r4, r4⟩
    | 3 => ⟨r0, r2, r3, r4, r5, r0⟩
    | 4 => ⟨r2, r2, r4, r5, r0, r1⟩
    | 5 => ⟨r3, r4, r4, r0, r1, r2⟩
    | _ => ⟨0, 0, 0, 0, 0, 0⟩

def rowB6 (a x : Nat) : M6 :=
  M6.casesOn (rotBlue x) fun b0 b1 b2 b3 b4 b5 =>
    match a with
    | 0 => ⟨b0, b0, b5, b5, b3, b2⟩
    | 1 => ⟨b0, b4, b4, b3, b3, b1⟩
    | 2 => ⟨b5, b4, b2, b2, b1, b1⟩
    | 3 => ⟨b5, b3, b2, b0, b0, b5⟩
    | 4 => ⟨b3, b3, b1, b0, b4, b4⟩
    | 5 => ⟨b2, b1, b1, b5, b4, b2⟩
    | _ => ⟨0, 0, 0, 0, 0, 0⟩

def filtB1_6 (a x : Nat) : M6 :=
  M6.casesOn (rotRed x) fun r0 _ r2 _ r4 _ =>
  M6.casesOn (rotBlue x) fun b0 b1 b2 b3 b4 b5 =>
    match a with
    | 0 => ⟨r0, b0, b5, b5, b3, b2⟩
    | 1 => ⟨b0, r2, b4, b3, b3, b1⟩
    | 2 => ⟨b5, b4, r4, b2, b1, b1⟩
    | 3 => ⟨b5, b3, b2, r0, b0, b5⟩
    | 4 => ⟨b3, b3, b1, b0, r2, b4⟩
    | 5 => ⟨b2, b1, b1, b5, b4, r4⟩
    | _ => ⟨0, 0, 0, 0, 0, 0⟩

def filtNon1_6 (a x : Nat) : M6 :=
  M6.casesOn (rotRed x) fun r0 r1 r2 r3 r4 r5 =>
  M6.casesOn (rotBlue x) fun b0 _ b2 _ b4 _ =>
    match a with
    | 0 => ⟨b4, r5, r0, r0, r2, r3⟩
    | 1 => ⟨r5, b2, r1, r2, r2, r4⟩
    | 2 => ⟨r0, r1, b0, r3, r4, r4⟩
    | 3 => ⟨r0, r2, r3, b4, r5, r0⟩
    | 4 => ⟨r2, r2, r4, r5, b2, r1⟩
    | 5 => ⟨r3, r4, r4, r0, r1, b0⟩
    | _ => ⟨0, 0, 0, 0, 0, 0⟩

def rowR (u : Nat) : Nat := (rowR6 (Nat.div u 67) (Nat.mod u 67)).toNat
def rowB (u : Nat) : Nat := (rowB6 (Nat.div u 67) (Nat.mod u 67)).toNat
def filtB1 (u : Nat) : Nat := (filtB1_6 (Nat.div u 67) (Nat.mod u 67)).toNat

/-! ### Bit-Exact Cyclic-Shift Specification (`rot67_testBit`, `rotRed_eq`, `rotBlue_eq`) -/

private theorem rot67_bounded (blk x s : Nat) (hb : blk < 2 ^ 67) : rot67 blk x s < 2 ^ 67 := by
  unfold rot67
  change ((blk <<< x) &&& mask67) ||| (blk >>> s) < 2 ^ 67
  have h1 : (blk <<< x) &&& mask67 < 2 ^ 67 := Nat.lt_of_le_of_lt Nat.and_le_right mask67_lt
  have h2 : blk >>> s < 2 ^ 67 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.lt_of_le_of_lt (Nat.div_le_self blk (2 ^ s)) hb
  exact Nat.or_lt_two_pow h1 h2

private theorem rot67_testBit (blk x s y : Nat) (hb : blk < 2 ^ 67)
    (hx1 : 1 ≤ x) (hx67 : x < 67) (hs : s = 67 - x) (hy : y < 67) :
    (rot67 blk x s).testBit y = blk.testBit ((y + (67 - x)) % 67) := by
  unfold rot67
  change (((blk <<< x) &&& mask67) ||| (blk >>> s)).testBit y = _
  rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, mask67_testBit, Nat.testBit_shiftRight]
  simp only [hy, decide_true, Bool.and_true]
  if hyx : y < x then
    have hge : ¬ (y ≥ x) := by omega
    have hmod : (y + (67 - x)) % 67 = s + y := by omega
    simp [hge, hmod]
  else
    have hge : y ≥ x := by omega
    have hmod : (y + (67 - x)) % 67 = y - x := by omega
    have hsy : 67 ≤ s + y := by omega
    have hhi : blk.testBit (s + y) = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) hsy))
    simp [hge, hmod, hhi]

private def rotM6 (m : M6) (x : Nat) : M6 :=
  Nat.casesOn x m fun x' =>
    ⟨rot67 m.b0 (Nat.succ x') (Nat.sub 66 x'), rot67 m.b1 (Nat.succ x') (Nat.sub 66 x'),
     rot67 m.b2 (Nat.succ x') (Nat.sub 66 x'), rot67 m.b3 (Nat.succ x') (Nat.sub 66 x'),
     rot67 m.b4 (Nat.succ x') (Nat.sub 66 x'), rot67 m.b5 (Nat.succ x') (Nat.sub 66 x')⟩

private theorem rotM6_bounded (m : M6) (x : Nat) (hm : m.bounded) : (rotM6 m x).bounded := by
  rcases hm with ⟨h0, h1, h2, h3, h4, h5⟩
  cases x with
  | zero => exact ⟨h0, h1, h2, h3, h4, h5⟩
  | succ x' =>
    exact ⟨rot67_bounded _ _ _ h0, rot67_bounded _ _ _ h1, rot67_bounded _ _ _ h2,
           rot67_bounded _ _ _ h3, rot67_bounded _ _ _ h4, rot67_bounded _ _ _ h5⟩

private theorem rotM6_testBit (m : M6) (x v : Nat) (hm : m.bounded) (hx : x < 67) :
    (rotM6 m x).testBit v = if v < 402 then m.testBit (powT (67 - x) v) else false := by
  rcases hm with ⟨h0, h1, h2, h3, h4, h5⟩
  have hmlt : v % 67 < 67 := Nat.mod_lt v (by omega)
  have hblk : powT (67 - x) v / 67 = v / 67 := powT_block (67 - x) v
  have hrem : powT (67 - x) v % 67 = (v % 67 + (67 - x)) % 67 := by
    unfold powT; have := Nat.mod_lt (v % 67 + (67 - x)) (by omega : 0 < 67); omega
  cases x with
  | zero =>
    change m.testBit v = if v < 402 then m.testBit (powT (67 - 0) v) else false
    if hv : v < 402 then
      have hp : powT (67 - 0) v = v := by unfold powT; omega
      simp [hv, hp]
    else
      simp only [hv, ite_false]
      unfold M6.testBit
      have hge : 6 ≤ v / 67 := by omega
      split <;> first | omega | rfl
  | succ x' =>
    unfold rotM6 M6.testBit
    rw [hblk, hrem]
    if hv : v < 402 then
      simp only [hv, ite_true]
      if hd0 : v / 67 = 0 then rw [hd0]; exact rot67_testBit m.b0 (x' + 1) (66 - x') (v % 67) h0 (by omega) hx (by omega) hmlt
      else if hd1 : v / 67 = 1 then rw [hd1]; exact rot67_testBit m.b1 (x' + 1) (66 - x') (v % 67) h1 (by omega) hx (by omega) hmlt
      else if hd2 : v / 67 = 2 then rw [hd2]; exact rot67_testBit m.b2 (x' + 1) (66 - x') (v % 67) h2 (by omega) hx (by omega) hmlt
      else if hd3 : v / 67 = 3 then rw [hd3]; exact rot67_testBit m.b3 (x' + 1) (66 - x') (v % 67) h3 (by omega) hx (by omega) hmlt
      else if hd4 : v / 67 = 4 then rw [hd4]; exact rot67_testBit m.b4 (x' + 1) (66 - x') (v % 67) h4 (by omega) hx (by omega) hmlt
      else if hd5 : v / 67 = 5 then rw [hd5]; exact rot67_testBit m.b5 (x' + 1) (66 - x') (v % 67) h5 (by omega) hx (by omega) hmlt
      else omega
    else
      simp only [hv, ite_false]
      have hge : 6 ≤ v / 67 := by omega
      split <;> first | omega | rfl

private def m6Eq (a b : M6) : Bool :=
  (a.b0 == b.b0) && (a.b1 == b.b1) && (a.b2 == b.b2) &&
  (a.b3 == b.b3) && (a.b4 == b.b4) && (a.b5 == b.b5)

private theorem eq_of_m6Eq (a b : M6) (h : m6Eq a b = true) : a = b := by
  cases a; cases b
  unfold m6Eq at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩
  subst h0 h1 h2 h3 h4 h5; rfl

private def checkRotLoop (f : Nat → M6) : Nat → Bool
  | 0 => true
  | n + 1 => m6Eq (f n) (rotM6 (f 0) n) && checkRotLoop f n

private theorem checkRotLoop_ok (f : Nat → M6) : ∀ (n x : Nat),
    checkRotLoop f n = true → x < n → f x = rotM6 (f 0) x
  | 0, _, _, hx => by omega
  | n + 1, x, h, hx => by
    simp only [checkRotLoop, Bool.and_eq_true] at h
    if hxn : x = n then subst hxn; exact eq_of_m6Eq _ _ h.1
    else exact checkRotLoop_ok f n x h.2 (by omega)

private theorem rotRed_ok : checkRotLoop rotRed 67 = true := by rfl
private theorem rotBlue_ok : checkRotLoop rotBlue 67 = true := by rfl

private theorem rotRed_eq (x : Nat) (hx : x < 67) : rotRed x = rotM6 (rotRed 0) x :=
  checkRotLoop_ok rotRed 67 x rotRed_ok hx

private theorem rotBlue_eq (x : Nat) (hx : x < 67) : rotBlue x = rotM6 (rotBlue 0) x :=
  checkRotLoop_ok rotBlue 67 x rotBlue_ok hx

private theorem rowR6_eq_rot (a x : Nat) (ha : a < 6) (hx : x < 67) :
    rowR6 a x = rotM6 (rowR6 a 0) x := by
  unfold rowR6; rw [rotRed_eq x hx]
  match a with | 0 | 1 | 2 | 3 | 4 | 5 => cases x <;> rfl | _ + 6 => omega

private theorem rowB6_eq_rot (a x : Nat) (ha : a < 6) (hx : x < 67) :
    rowB6 a x = rotM6 (rowB6 a 0) x := by
  unfold rowB6; rw [rotBlue_eq x hx]
  match a with | 0 | 1 | 2 | 3 | 4 | 5 => cases x <;> rfl | _ + 6 => omega

private theorem filtB1_6_eq_rot (a x : Nat) (ha : a < 6) (hx : x < 67) :
    filtB1_6 a x = rotM6 (filtB1_6 a 0) x := by
  unfold filtB1_6; rw [rotRed_eq x hx, rotBlue_eq x hx]
  match a with | 0 | 1 | 2 | 3 | 4 | 5 => cases x <;> rfl | _ + 6 => omega

private theorem filtNon1_6_eq_rot (a x : Nat) (ha : a < 6) (hx : x < 67) :
    filtNon1_6 a x = rotM6 (filtNon1_6 a 0) x := by
  unfold filtNon1_6; rw [rotRed_eq x hx, rotBlue_eq x hx]
  match a with | 0 | 1 | 2 | 3 | 4 | 5 => cases x <;> rfl | _ + 6 => omega

/-! ### Base-6 Verification & Equivariant Adjacency Theorems -/

def full402 : Nat := 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff

private theorem full402_testBit (v : Nat) : full402.testBit v = decide (v < 402) := by
  have hm : full402 = 2 ^ 402 - 1 := by rfl
  rw [hm]; exact Nat.testBit_two_pow_sub_one 402 v

private def buildRow (f : Nat → Bool) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc => buildRow f k (if f k then acc ||| (1 <<< k) else acc)

private theorem buildRow_testBit (f : Nat → Bool) : ∀ (n acc v : Nat),
    (buildRow f n acc).testBit v = (if v < n then f v || acc.testBit v else acc.testBit v)
  | 0, acc, v => by simp [buildRow]
  | k + 1, acc, v => by
    simp only [buildRow]
    rw [buildRow_testBit f k _ v]
    if hlt : v < k then
      have hlt1 : v < k + 1 := by omega
      have hne : v ≠ k := by omega
      simp only [hlt, hlt1, ite_true]
      split
      · rw [Nat.testBit_or, testBit_one_shl']; simp [hne]
      · rfl
    else if heq : v = k then
      subst heq
      have hlt1 : v < v + 1 := Nat.lt_succ_self v
      simp only [hlt, hlt1, ite_false, ite_true]
      cases hf : f v
      · simp
      · simp [Nat.testBit_or]
    else
      have hlt1 : ¬ (v < k + 1) := by omega
      simp only [hlt, hlt1, ite_false]
      split
      · rw [Nat.testBit_or, testBit_one_shl']; simp [heq]
      · rfl

private def filtPred (u v : Nat) : Bool :=
  (u != v) && !adj402 u v && (edgeOid u v != 1)

private def checkBase6R : Bool :=
  m6Eq (rowR6 0 0) (M6.ofNat (buildRow (adj402 0) 402 0)) &&
  m6Eq (rowR6 1 0) (M6.ofNat (buildRow (adj402 67) 402 0)) &&
  m6Eq (rowR6 2 0) (M6.ofNat (buildRow (adj402 134) 402 0)) &&
  m6Eq (rowR6 3 0) (M6.ofNat (buildRow (adj402 201) 402 0)) &&
  m6Eq (rowR6 4 0) (M6.ofNat (buildRow (adj402 268) 402 0)) &&
  m6Eq (rowR6 5 0) (M6.ofNat (buildRow (adj402 335) 402 0))

private def checkBase6B : Bool :=
  m6Eq (rowB6 0 0) (M6.ofNat ((full402 ^^^ (1 <<< 0)) ^^^ (rowR6 0 0).toNat)) &&
  m6Eq (rowB6 1 0) (M6.ofNat ((full402 ^^^ (1 <<< 67)) ^^^ (rowR6 1 0).toNat)) &&
  m6Eq (rowB6 2 0) (M6.ofNat ((full402 ^^^ (1 <<< 134)) ^^^ (rowR6 2 0).toNat)) &&
  m6Eq (rowB6 3 0) (M6.ofNat ((full402 ^^^ (1 <<< 201)) ^^^ (rowR6 3 0).toNat)) &&
  m6Eq (rowB6 4 0) (M6.ofNat ((full402 ^^^ (1 <<< 268)) ^^^ (rowR6 4 0).toNat)) &&
  m6Eq (rowB6 5 0) (M6.ofNat ((full402 ^^^ (1 <<< 335)) ^^^ (rowR6 5 0).toNat))

private def checkBase6F : Bool :=
  m6Eq (filtB1_6 0 0) (M6.ofNat (buildRow (filtPred 0) 402 0)) &&
  m6Eq (filtB1_6 1 0) (M6.ofNat (buildRow (filtPred 67) 402 0)) &&
  m6Eq (filtB1_6 2 0) (M6.ofNat (buildRow (filtPred 134) 402 0)) &&
  m6Eq (filtB1_6 3 0) (M6.ofNat (buildRow (filtPred 201) 402 0)) &&
  m6Eq (filtB1_6 4 0) (M6.ofNat (buildRow (filtPred 268) 402 0)) &&
  m6Eq (filtB1_6 5 0) (M6.ofNat (buildRow (filtPred 335) 402 0))

private def checkBase6FN : Bool :=
  m6Eq (filtNon1_6 0 0) (M6.ofNat ((full402 ^^^ (1 <<< 0)) ^^^ (filtB1_6 0 0).toNat)) &&
  m6Eq (filtNon1_6 1 0) (M6.ofNat ((full402 ^^^ (1 <<< 67)) ^^^ (filtB1_6 1 0).toNat)) &&
  m6Eq (filtNon1_6 2 0) (M6.ofNat ((full402 ^^^ (1 <<< 134)) ^^^ (filtB1_6 2 0).toNat)) &&
  m6Eq (filtNon1_6 3 0) (M6.ofNat ((full402 ^^^ (1 <<< 201)) ^^^ (filtB1_6 3 0).toNat)) &&
  m6Eq (filtNon1_6 4 0) (M6.ofNat ((full402 ^^^ (1 <<< 268)) ^^^ (filtB1_6 4 0).toNat)) &&
  m6Eq (filtNon1_6 5 0) (M6.ofNat ((full402 ^^^ (1 <<< 335)) ^^^ (filtB1_6 5 0).toNat))

private theorem base6R_ok : checkBase6R = true := by rfl
private theorem base6B_ok : checkBase6B = true := by rfl
private theorem base6F_ok : checkBase6F = true := by rfl
private theorem base6FN_ok : checkBase6FN = true := by rfl

private theorem rowR6_base_eq (a : Nat) (ha : a < 6) :
    rowR6 a 0 = M6.ofNat (buildRow (adj402 (67 * a)) 402 0) := by
  have h := base6R_ok; unfold checkBase6R at h; simp only [Bool.and_eq_true] at h
  match a with
  | 0 => exact eq_of_m6Eq _ _ h.1.1.1.1.1
  | 1 => exact eq_of_m6Eq _ _ h.1.1.1.1.2
  | 2 => exact eq_of_m6Eq _ _ h.1.1.1.2
  | 3 => exact eq_of_m6Eq _ _ h.1.1.2
  | 4 => exact eq_of_m6Eq _ _ h.1.2
  | 5 => exact eq_of_m6Eq _ _ h.2
  | _ + 6 => omega

private theorem rowB6_base_eq (a : Nat) (ha : a < 6) :
    rowB6 a 0 = M6.ofNat ((full402 ^^^ (1 <<< (67 * a))) ^^^ (rowR6 a 0).toNat) := by
  have h := base6B_ok; unfold checkBase6B at h; simp only [Bool.and_eq_true] at h
  match a with
  | 0 => exact eq_of_m6Eq _ _ h.1.1.1.1.1
  | 1 => exact eq_of_m6Eq _ _ h.1.1.1.1.2
  | 2 => exact eq_of_m6Eq _ _ h.1.1.1.2
  | 3 => exact eq_of_m6Eq _ _ h.1.1.2
  | 4 => exact eq_of_m6Eq _ _ h.1.2
  | 5 => exact eq_of_m6Eq _ _ h.2
  | _ + 6 => omega

private theorem filtB1_6_base_eq (a : Nat) (ha : a < 6) :
    filtB1_6 a 0 = M6.ofNat (buildRow (filtPred (67 * a)) 402 0) := by
  have h := base6F_ok; unfold checkBase6F at h; simp only [Bool.and_eq_true] at h
  match a with
  | 0 => exact eq_of_m6Eq _ _ h.1.1.1.1.1
  | 1 => exact eq_of_m6Eq _ _ h.1.1.1.1.2
  | 2 => exact eq_of_m6Eq _ _ h.1.1.1.2
  | 3 => exact eq_of_m6Eq _ _ h.1.1.2
  | 4 => exact eq_of_m6Eq _ _ h.1.2
  | 5 => exact eq_of_m6Eq _ _ h.2
  | _ + 6 => omega

private theorem filtNon1_6_base_eq (a : Nat) (ha : a < 6) :
    filtNon1_6 a 0 = M6.ofNat ((full402 ^^^ (1 <<< (67 * a))) ^^^ (filtB1_6 a 0).toNat) := by
  have h := base6FN_ok; unfold checkBase6FN at h; simp only [Bool.and_eq_true] at h
  match a with
  | 0 => exact eq_of_m6Eq _ _ h.1.1.1.1.1
  | 1 => exact eq_of_m6Eq _ _ h.1.1.1.1.2
  | 2 => exact eq_of_m6Eq _ _ h.1.1.1.2
  | 3 => exact eq_of_m6Eq _ _ h.1.1.2
  | 4 => exact eq_of_m6Eq _ _ h.1.2
  | 5 => exact eq_of_m6Eq _ _ h.2
  | _ + 6 => omega

private theorem powT_cancel_ax (a x : Nat) (hx : x < 67) : powT (67 - x) (67 * a + x) = 67 * a := by
  unfold powT
  have hd : (67 * a + x) / 67 = a := by omega
  have hr : (67 * a + x) % 67 = x := by omega
  rw [hd, hr]
  have hm : (x + (67 - x)) % 67 = 0 := by omega
  rw [hm, Nat.add_zero, Nat.mul_comm]

private theorem adj402_shift_ax (a x v : Nat) (hx : x < 67) :
    adj402 (67 * a) (powT (67 - x) v) = adj402 (67 * a + x) v :=
  (congrArg (fun z => adj402 z (powT (67 - x) v)) (powT_cancel_ax a x hx).symm).trans (powT_aut _ _ _)

private theorem edgeOid_shift_ax (a x v : Nat) (hx : x < 67) :
    edgeOid (67 * a) (powT (67 - x) v) = edgeOid (67 * a + x) v :=
  (congrArg (fun z => edgeOid z (powT (67 - x) v)) (powT_cancel_ax a x hx).symm).trans (powT_edgeOid _ _ _)

theorem rowR6_bounded (a x : Nat) (hx : x < 67) : (rowR6 a x).bounded := by
  if ha : a < 6 then
    rw [rowR6_eq_rot a x ha hx, rowR6_base_eq a ha]
    exact rotM6_bounded _ x (M6.ofNat_bounded _)
  else
    have h0 : rowR6 a x = ⟨0, 0, 0, 0, 0, 0⟩ := by
      unfold rowR6; cases rotRed x; dsimp only; split <;> first | omega | rfl
    rw [h0]; exact ⟨Nat.two_pow_pos 67, Nat.two_pow_pos 67, Nat.two_pow_pos 67,
                    Nat.two_pow_pos 67, Nat.two_pow_pos 67, Nat.two_pow_pos 67⟩

theorem rowB6_bounded (a x : Nat) (hx : x < 67) : (rowB6 a x).bounded := by
  if ha : a < 6 then
    rw [rowB6_eq_rot a x ha hx, rowB6_base_eq a ha]
    exact rotM6_bounded _ x (M6.ofNat_bounded _)
  else
    have h0 : rowB6 a x = ⟨0, 0, 0, 0, 0, 0⟩ := by
      unfold rowB6; cases rotBlue x; dsimp only; split <;> first | omega | rfl
    rw [h0]; exact ⟨Nat.two_pow_pos 67, Nat.two_pow_pos 67, Nat.two_pow_pos 67,
                    Nat.two_pow_pos 67, Nat.two_pow_pos 67, Nat.two_pow_pos 67⟩

theorem filtB1_6_bounded (a x : Nat) (hx : x < 67) : (filtB1_6 a x).bounded := by
  if ha : a < 6 then
    rw [filtB1_6_eq_rot a x ha hx, filtB1_6_base_eq a ha]
    exact rotM6_bounded _ x (M6.ofNat_bounded _)
  else
    have h0 : filtB1_6 a x = ⟨0, 0, 0, 0, 0, 0⟩ := by
      unfold filtB1_6; cases rotRed x; cases rotBlue x; dsimp only; split <;> first | omega | rfl
    rw [h0]; exact ⟨Nat.two_pow_pos 67, Nat.two_pow_pos 67, Nat.two_pow_pos 67,
                    Nat.two_pow_pos 67, Nat.two_pow_pos 67, Nat.two_pow_pos 67⟩

theorem rowR6_testBit (a x v : Nat) (ha : a < 6) (hx : x < 67) :
    (rowR6 a x).testBit v = (if v < 402 then adj402 (67 * a + x) v else false) := by
  rw [rowR6_eq_rot a x ha hx, rowR6_base_eq a ha, rotM6_testBit _ x v (M6.ofNat_bounded _) hx]
  if hv : v < 402 then
    simp only [hv, ite_true]
    have hplt : powT (67 - x) v < 402 := powT_lt _ v hv
    rw [M6.ofNat_testBit, ite_eq_left_of_eq_true _ _ (eq_true hplt), buildRow_testBit]
    simp only [hplt, ite_true, Nat.zero_testBit, Bool.or_false]
    exact adj402_shift_ax a x v hx
  else simp [hv]

theorem rowB6_testBit (a x v : Nat) (ha : a < 6) (hx : x < 67) :
    (rowB6 a x).testBit v = (if v < 402 ∧ 67 * a + x ≠ v then !adj402 (67 * a + x) v else false) := by
  rw [rowB6_eq_rot a x ha hx, rowB6_base_eq a ha, rotM6_testBit _ x v (M6.ofNat_bounded _) hx]
  if hv : v < 402 then
    simp only [hv, ite_true]
    have hplt : powT (67 - x) v < 402 := powT_lt _ v hv
    rw [M6.ofNat_testBit, ite_eq_left_of_eq_true _ _ (eq_true hplt), Nat.testBit_xor, Nat.testBit_xor,
        full402_testBit, testBit_one_shl', M6.toNat_testBit _ (rowR6_bounded a 0 (by omega)),
        rowR6_testBit a 0 _ ha (by omega)]
    simp only [hplt, decide_true, ite_true, Nat.add_zero]
    rw [adj402_shift_ax a x v hx]
    have hax := powT_cancel_ax a x hx
    if huv : 67 * a + x = v then
      subst huv; rw [hax]; simp [adj402_irr]
    else
      have hne_p : powT (67 - x) v ≠ 67 * a := by rw [← hax]; exact fun he => huv (powT_inj _ v _ he).symm
      simp [huv, hne_p]
  else simp [hv]

theorem filtB1_6_testBit (a x v : Nat) (ha : a < 6) (hx : x < 67) :
    (filtB1_6 a x).testBit v =
      (if v < 402 ∧ 67 * a + x ≠ v ∧ adj402 (67 * a + x) v = false ∧ edgeOid (67 * a + x) v ≠ 1 then true else false) := by
  rw [filtB1_6_eq_rot a x ha hx, filtB1_6_base_eq a ha, rotM6_testBit _ x v (M6.ofNat_bounded _) hx]
  if hv : v < 402 then
    simp only [hv, ite_true]
    have hplt : powT (67 - x) v < 402 := powT_lt _ v hv
    rw [M6.ofNat_testBit, ite_eq_left_of_eq_true _ _ (eq_true hplt), buildRow_testBit]
    simp only [hplt, ite_true, Nat.zero_testBit, Bool.or_false]
    unfold filtPred
    rw [adj402_shift_ax a x v hx, edgeOid_shift_ax a x v hx]
    have hax := powT_cancel_ax a x hx
    if huv : 67 * a + x = v then
      subst huv; rw [hax]; simp
    else
      have hne_p : 67 * a ≠ powT (67 - x) v := by rw [← hax]; exact fun he => huv (powT_inj _ _ v he)
      cases hadj : adj402 (67 * a + x) v <;> by_cases he1 : edgeOid (67 * a + x) v = 1 <;>
        simp [huv, hne_p, he1]
  else simp [hv]

theorem filtNon1_6_testBit (a x v : Nat) (ha : a < 6) (hx : x < 67) :
    (filtNon1_6 a x).testBit v =
      (if v < 402 ∧ 67 * a + x ≠ v then !(filtB1_6 a x).testBit v else false) := by
  rw [filtNon1_6_eq_rot a x ha hx, filtNon1_6_base_eq a ha, rotM6_testBit _ x v (M6.ofNat_bounded _) hx]
  if hv : v < 402 then
    simp only [hv, ite_true]
    have hplt : powT (67 - x) v < 402 := powT_lt _ v hv
    rw [M6.ofNat_testBit, ite_eq_left_of_eq_true _ _ (eq_true hplt), Nat.testBit_xor, Nat.testBit_xor,
        full402_testBit, testBit_one_shl', M6.toNat_testBit _ (filtB1_6_bounded a 0 (by omega)),
        filtB1_6_testBit a 0 _ ha (by omega), filtB1_6_testBit a x v ha hx]
    simp only [hplt, decide_true, Nat.add_zero]
    rw [adj402_shift_ax a x v hx, edgeOid_shift_ax a x v hx]
    have hax := powT_cancel_ax a x hx
    if huv : 67 * a + x = v then
      subst huv; rw [hax]; simp
    else
      have hne_p : powT (67 - x) v ≠ 67 * a := by rw [← hax]; exact fun he => huv (powT_inj _ v _ he).symm
      have hne_p2 : 67 * a ≠ powT (67 - x) v := Ne.symm hne_p
      cases hadj : adj402 (67 * a + x) v <;> by_cases he1 : edgeOid (67 * a + x) v = 1 <;>
        simp [hv, huv, hne_p, hne_p2, he1]
  else simp [hv]

/-! ### `Nat`-Adjacency Views (`rowR`, `rowB`, `filtB1`) & Symmetry / Non-Adjacency Bridges -/

theorem rowR_testBit (u v : Nat) :
    (rowR u).testBit v = (if u < 402 ∧ v < 402 then adj402 u v else false) := by
  unfold rowR
  change (rowR6 (u / 67) (u % 67)).toNat.testBit v = _
  rw [M6.toNat_testBit _ (rowR6_bounded _ _ (Nat.mod_lt u (by omega)))]
  if hu : u < 402 then
    rw [rowR6_testBit (u / 67) (u % 67) v (by omega) (Nat.mod_lt u (by omega))]
    rw [show 67 * (u / 67) + u % 67 = u by omega]
    if hv : v < 402 then simp [hu, hv] else simp [hu, hv]
  else
    have h0 : rowR6 (u / 67) (u % 67) = ⟨0, 0, 0, 0, 0, 0⟩ := by
      have : 6 ≤ u / 67 := by omega
      unfold rowR6; cases rotRed (u % 67); dsimp only; split <;> first | omega | rfl
    rw [h0, M6.isZero_testBit _ rfl]; simp [hu]

theorem rowB_testBit (u v : Nat) :
    (rowB u).testBit v = (if u < 402 ∧ v < 402 ∧ u ≠ v then !adj402 u v else false) := by
  unfold rowB
  change (rowB6 (u / 67) (u % 67)).toNat.testBit v = _
  rw [M6.toNat_testBit _ (rowB6_bounded _ _ (Nat.mod_lt u (by omega)))]
  if hu : u < 402 then
    rw [rowB6_testBit (u / 67) (u % 67) v (by omega) (Nat.mod_lt u (by omega))]
    rw [show 67 * (u / 67) + u % 67 = u by omega]
    if hv : v < 402 then
      if huv : u = v then simp [hv, huv] else simp [hu, hv, huv]
    else simp [hu, hv]
  else
    have h0 : rowB6 (u / 67) (u % 67) = ⟨0, 0, 0, 0, 0, 0⟩ := by
      have : 6 ≤ u / 67 := by omega
      unfold rowB6; cases rotBlue (u % 67); dsimp only; split <;> first | omega | rfl
    rw [h0, M6.isZero_testBit _ rfl]; simp [hu]

theorem filtB1_testBit (u v : Nat) :
    (filtB1 u).testBit v =
      (if u < 402 ∧ v < 402 ∧ u ≠ v ∧ adj402 u v = false ∧ edgeOid u v ≠ 1 then true else false) := by
  unfold filtB1
  change (filtB1_6 (u / 67) (u % 67)).toNat.testBit v = _
  rw [M6.toNat_testBit _ (filtB1_6_bounded _ _ (Nat.mod_lt u (by omega)))]
  if hu : u < 402 then
    rw [filtB1_6_testBit (u / 67) (u % 67) v (by omega) (Nat.mod_lt u (by omega))]
    rw [show 67 * (u / 67) + u % 67 = u by omega]
    if hv : v < 402 then
      if huv : u = v then simp [hv, huv]
      else cases hadj : adj402 u v <;> by_cases he : edgeOid u v = 1 <;> simp [hu, hv, huv, he]
    else simp [hu, hv]
  else
    have h0 : filtB1_6 (u / 67) (u % 67) = ⟨0, 0, 0, 0, 0, 0⟩ := by
      have : 6 ≤ u / 67 := by omega
      unfold filtB1_6; cases rotRed (u % 67); cases rotBlue (u % 67); dsimp only; split <;> first | omega | rfl
    rw [h0, M6.isZero_testBit _ rfl]; simp [hu]

private theorem rowR6_eq_rowR (u w : Nat) (_hu : u < 402) :
    (rowR6 (u / 67) (u % 67)).testBit w = (rowR u).testBit w := by
  unfold rowR; exact (M6.toNat_testBit _ (rowR6_bounded _ _ (Nat.mod_lt u (by omega))) w).symm

private theorem rowB6_eq_rowB (u w : Nat) (_hu : u < 402) :
    (rowB6 (u / 67) (u % 67)).testBit w = (rowB u).testBit w := by
  unfold rowB; exact (M6.toNat_testBit _ (rowB6_bounded _ _ (Nat.mod_lt u (by omega))) w).symm

private theorem filtB1_6_eq_filtB1 (u w : Nat) (_hu : u < 402) :
    (filtB1_6 (u / 67) (u % 67)).testBit w = (filtB1 u).testBit w := by
  unfold filtB1; exact (M6.toNat_testBit _ (filtB1_6_bounded _ _ (Nat.mod_lt u (by omega))) w).symm

private theorem rowR6_symm (u w : Nat) (hu : u < 402) (hw : w < 402) :
    (rowR6 (u / 67) (u % 67)).testBit w = (rowR6 (w / 67) (w % 67)).testBit u := by
  rw [rowR6_testBit _ _ _ (by omega) (Nat.mod_lt u (by omega)),
      rowR6_testBit _ _ _ (by omega) (Nat.mod_lt w (by omega)),
      show 67 * (u / 67) + u % 67 = u by omega, show 67 * (w / 67) + w % 67 = w by omega]
  simp only [hu, hw, ite_true]
  exact adj402_symm u w hu hw

private theorem rowB6_symm (u w : Nat) (hu : u < 402) (hw : w < 402) :
    (rowB6 (u / 67) (u % 67)).testBit w = (rowB6 (w / 67) (w % 67)).testBit u := by
  rw [rowB6_testBit _ _ _ (by omega) (Nat.mod_lt u (by omega)),
      rowB6_testBit _ _ _ (by omega) (Nat.mod_lt w (by omega)),
      show 67 * (u / 67) + u % 67 = u by omega, show 67 * (w / 67) + w % 67 = w by omega]
  if huv : u = w then subst huv; simp
  else
    have hvu : w ≠ u := Ne.symm huv
    simp [hu, hw, huv, hvu, adj402_symm u w hu hw]

private theorem filtB1_6_symm (u w : Nat) (hu : u < 402) (hw : w < 402) :
    (filtB1_6 (u / 67) (u % 67)).testBit w = (filtB1_6 (w / 67) (w % 67)).testBit u := by
  rw [filtB1_6_testBit _ _ _ (by omega) (Nat.mod_lt u (by omega)),
      filtB1_6_testBit _ _ _ (by omega) (Nat.mod_lt w (by omega)),
      show 67 * (u / 67) + u % 67 = u by omega, show 67 * (w / 67) + w % 67 = w by omega]
  have hsym1 : ∀ a b, a < 402 → b < 402 → edgeOid a b = 1 → edgeOid b a = 1 := by
    intro a b ha hb h1
    have hr : uorbRank a b = 0 := by unfold uorbRank; rw [h1]; rfl
    rw [uorbRank_symm a b ha hb] at hr
    unfold uorbRank at hr
    have hlt : edgeOid b a < 24 := by
      unfold edgeOid; dsimp only
      have hda := Nat.mod_lt (a / 67 + 6 - b / 67) (by omega : 0 < 6)
      split <;> omega
    have hchk : ∀ o : Fin 24, rankOfOid o.val = 0 → o.val = 1 := by decide
    exact hchk ⟨edgeOid b a, hlt⟩ hr
  if huv : u = w then subst huv; simp
  else
    have hvu : w ≠ u := Ne.symm huv
    have hiff : (adj402 u w = false ∧ edgeOid u w ≠ 1) ↔ (adj402 w u = false ∧ edgeOid w u ≠ 1) := by
      rw [adj402_symm w u hw hu]
      exact ⟨fun ⟨ha, he⟩ => ⟨ha, fun h1 => he (hsym1 w u hw hu h1)⟩,
             fun ⟨ha, he⟩ => ⟨ha, fun h1 => he (hsym1 u w hu hw h1)⟩⟩
    by_cases hp : adj402 u w = false ∧ edgeOid u w ≠ 1
    · simp [hu, hw, huv, hvu, hp, hiff.mp hp]
    · have hq : ¬ (adj402 w u = false ∧ edgeOid w u ≠ 1) := fun h => hp (hiff.mpr h)
      simp [hu, hw, huv, hvu, hp, hq]

private theorem rowB6_nonAdj_of_rowR6 (a b w : Nat) (ha : a < 6) (hb : b < 67)
    (h : (rowB6 a b).testBit w = true) : 67 * a + b ≠ w ∧ (rowR6 a b).testBit w = false := by
  rw [rowB6_testBit a b w ha hb] at h
  split at h
  · next hlt =>
    have hadj : adj402 (67 * a + b) w = false := by cases h1 : adj402 (67 * a + b) w <;> simp [h1] at h ⊢
    refine ⟨hlt.2, ?_⟩
    rw [rowR6_testBit a b w ha hb]; simp [hlt.1, hadj]
  · cases h

private theorem rowR6_nonAdj_of_rowB6 (a b w : Nat) (ha : a < 6) (hb : b < 67)
    (h : (rowR6 a b).testBit w = true) : 67 * a + b ≠ w ∧ (rowB6 a b).testBit w = false := by
  rw [rowR6_testBit a b w ha hb] at h
  split at h
  · next hlt =>
    have hne : 67 * a + b ≠ w := by intro heq; rw [heq, adj402_irr] at h; cases h
    refine ⟨hne, ?_⟩
    rw [rowB6_testBit a b w ha hb]; simp [hlt, hne, h]
  · cases h

private theorem filtNon1_6_ok (a b w : Nat) (ha : a < 6) (hb : b < 67)
    (h : (filtNon1_6 a b).testBit w = true) : 67 * a + b ≠ w ∧ (filtB1_6 a b).testBit w = false := by
  rw [filtNon1_6_testBit a b w ha hb] at h
  split at h
  · next hlt =>
    refine ⟨hlt.2, ?_⟩
    cases hf : (filtB1_6 a b).testBit w <;> simp [hf] at h ⊢
  · cases h

/-! ### Shorthand Helpers for Sharded Leaves and Split Nodes -/

theorem okR {k mask : Nat} (h1 : (Nat.shiftRight mask 402 == 0) = true)
    (h2 : checkAuto6 rowR6 rowB6 k (M6.ofNat mask) = true) : NoCliqueMask rowR k mask :=
  noCliqueMask_auto6 rowR rowR6 rowB6 rowR6_eq_rowR rowB6_nonAdj_of_rowR6 rowR6_symm k mask h1 h2

theorem okB {k mask : Nat} (h1 : (Nat.shiftRight mask 402 == 0) = true)
    (h2 : checkAuto6 rowB6 rowR6 k (M6.ofNat mask) = true) : NoCliqueMask rowB k mask :=
  noCliqueMask_auto6 rowB rowB6 rowR6 rowB6_eq_rowB rowR6_nonAdj_of_rowB6 rowB6_symm k mask h1 h2

theorem okF {k mask : Nat} (h1 : (Nat.shiftRight mask 402 == 0) = true)
    (h2 : checkAuto6 filtB1_6 filtNon1_6 k (M6.ofNat mask) = true) : NoCliqueMask filtB1 k mask :=
  noCliqueMask_auto6 filtB1 filtB1_6 filtNon1_6 filtB1_6_eq_filtB1 filtNon1_6_ok filtB1_6_symm k mask h1 h2

theorem brR {k mask maskW maskWo : Nat} (v : Nat)
    (hchk : (mask.testBit v && (maskWo == (mask ^^^ Nat.shiftLeft 1 v)) &&
             (maskW == (maskWo &&& rowR v))) = true)
    (h1 : NoCliqueMask rowR k maskW) (h2 : NoCliqueMask rowR (k + 1) maskWo) :
    NoCliqueMask rowR (k + 1) mask :=
  noCliqueMask_branch_eq rowR k v mask maskW maskWo hchk h1 h2

theorem brB {k mask maskW maskWo : Nat} (v : Nat)
    (hchk : (mask.testBit v && (maskWo == (mask ^^^ Nat.shiftLeft 1 v)) &&
             (maskW == (maskWo &&& rowB v))) = true)
    (h1 : NoCliqueMask rowB k maskW) (h2 : NoCliqueMask rowB (k + 1) maskWo) :
    NoCliqueMask rowB (k + 1) mask :=
  noCliqueMask_branch_eq rowB k v mask maskW maskWo hchk h1 h2

theorem brF {k mask maskW maskWo : Nat} (v : Nat)
    (hchk : (mask.testBit v && (maskWo == (mask ^^^ Nat.shiftLeft 1 v)) &&
             (maskW == (maskWo &&& filtB1 v))) = true)
    (h1 : NoCliqueMask filtB1 k maskW) (h2 : NoCliqueMask filtB1 (k + 1) maskWo) :
    NoCliqueMask filtB1 (k + 1) mask :=
  noCliqueMask_branch_eq filtB1 k v mask maskW maskWo hchk h1 h2

end LeapsInBounds.Proofs.Ramsey615
