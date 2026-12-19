module

public import LeapsInBounds.Proofs.BookRamseyMore.Lower
public import LeapsInBounds.Proofs.BookRamseyMore.DensityM5S17N45Part0
public import LeapsInBounds.Proofs.BookRamseyMore.DensityM5S17N45Part1
public import LeapsInBounds.Proofs.BookRamseyMore.DensityM5S17N45Part2
public import LeapsInBounds.Proofs.BookRamseyMore.DensityM5S17N45Part3
public import LeapsInBounds.Proofs.BookRamseyMore.DensityM5S17N45Part4

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

open LeapsInBounds.BookRamsey
theorem excludeM5S17N45 (A : Mat 45) (h : Avoiding 4 16 A) : False := by
  have all : Nonpos (freq A 6 S5_6) (plus (plus packetM5S17N45_0 packetM5S17N45_1) (plus packetM5S17N45_2 (plus packetM5S17N45_3 packetM5S17N45_4))) :=
    (Nonpos.plus (Nonpos.plus (negM5S17N45_0 h)
    (negM5S17N45_1 h))
    (Nonpos.plus (negM5S17N45_2 h)
    (Nonpos.plus (negM5S17N45_3 h)
    (negM5S17N45_4 h))))
  obtain ⟨i,hi,hp⟩ := witnessed5_6 h (by decide)
  apply conclude (n:=S5_6.length) all (freq_nn A _ _) (by simp [freq]) (by decide)
  · exact ⟨i,hi,by simpa [freq] using hp⟩
  · decide +kernel

theorem upper_5_17 : UpperBound 5 17 45 :=
  upperBound_of_no_avoiding (r:=4) (b:=16) (by decide) (by decide) excludeM5S17N45

end LeapsInBounds.Proofs.BookRamseyMore.Flags
