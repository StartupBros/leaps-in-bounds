module

public import LeapsInBounds.Proofs.BookRamseyMore.Lower
public import LeapsInBounds.Proofs.BookRamseyMore.DensityM5S15N41Part0
public import LeapsInBounds.Proofs.BookRamseyMore.DensityM5S15N41Part1
public import LeapsInBounds.Proofs.BookRamseyMore.DensityM5S15N41Part2
public import LeapsInBounds.Proofs.BookRamseyMore.DensityM5S15N41Part3
public import LeapsInBounds.Proofs.BookRamseyMore.DensityM5S15N41Part4
public import LeapsInBounds.Proofs.BookRamseyMore.DensityM5S15N41Part5

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

open LeapsInBounds.BookRamsey
theorem excludeM5S15N41 (A : Mat 41) (h : Avoiding 4 14 A) : False := by
  have all : Nonpos (freq A 6 S5_6) (plus (plus packetM5S15N41_0 (plus packetM5S15N41_1 packetM5S15N41_2)) (plus packetM5S15N41_3 (plus packetM5S15N41_4 packetM5S15N41_5))) :=
    (Nonpos.plus (Nonpos.plus (negM5S15N41_0 h)
    (Nonpos.plus (negM5S15N41_1 h)
    (negM5S15N41_2 h)))
    (Nonpos.plus (negM5S15N41_3 h)
    (Nonpos.plus (negM5S15N41_4 h)
    (negM5S15N41_5 h))))
  obtain ⟨i,hi,hp⟩ := witnessed5_6 h (by decide)
  apply conclude (n:=S5_6.length) all (freq_nn A _ _) (by simp [freq]) (by decide)
  · exact ⟨i,hi,by simpa [freq] using hp⟩
  · decide +kernel

theorem upper_5_15 : UpperBound 5 15 41 :=
  upperBound_of_no_avoiding (r:=4) (b:=14) (by decide) (by decide) excludeM5S15N41

end LeapsInBounds.Proofs.BookRamseyMore.Flags
