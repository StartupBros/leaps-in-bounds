module

public import LeapsInBounds.Proofs.BookRamseyMore.Lower
public import LeapsInBounds.Proofs.BookRamseyMore.DensityM5S16N43Part0
public import LeapsInBounds.Proofs.BookRamseyMore.DensityM5S16N43Part1
public import LeapsInBounds.Proofs.BookRamseyMore.DensityM5S16N43Part2
public import LeapsInBounds.Proofs.BookRamseyMore.DensityM5S16N43Part3
public import LeapsInBounds.Proofs.BookRamseyMore.DensityM5S16N43Part4
public import LeapsInBounds.Proofs.BookRamseyMore.DensityM5S16N43Part5

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

open LeapsInBounds.BookRamsey
theorem excludeM5S16N43 (A : Mat 43) (h : Avoiding 4 15 A) : False := by
  have all : Nonpos (freq A 6 S5_6) (plus (plus packetM5S16N43_0 (plus packetM5S16N43_1 packetM5S16N43_2)) (plus packetM5S16N43_3 (plus packetM5S16N43_4 packetM5S16N43_5))) :=
    (Nonpos.plus (Nonpos.plus (negM5S16N43_0 h)
    (Nonpos.plus (negM5S16N43_1 h)
    (negM5S16N43_2 h)))
    (Nonpos.plus (negM5S16N43_3 h)
    (Nonpos.plus (negM5S16N43_4 h)
    (negM5S16N43_5 h))))
  obtain ⟨i,hi,hp⟩ := witnessed5_6 h (by decide)
  apply conclude (n:=S5_6.length) all (freq_nn A _ _) (by simp [freq]) (by decide)
  · exact ⟨i,hi,by simpa [freq] using hp⟩
  · decide +kernel

theorem upper_5_16 : UpperBound 5 16 43 :=
  upperBound_of_no_avoiding (r:=4) (b:=15) (by decide) (by decide) excludeM5S16N43

end LeapsInBounds.Proofs.BookRamseyMore.Flags
