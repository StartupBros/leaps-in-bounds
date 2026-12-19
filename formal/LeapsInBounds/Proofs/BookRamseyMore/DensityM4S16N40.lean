module

public import LeapsInBounds.Proofs.BookRamseyMore.Lower
public import LeapsInBounds.Proofs.BookRamseyMore.DensityM4S16N40Part0
public import LeapsInBounds.Proofs.BookRamseyMore.DensityM4S16N40Part1
public import LeapsInBounds.Proofs.BookRamseyMore.DensityM4S16N40Part2
public import LeapsInBounds.Proofs.BookRamseyMore.DensityM4S16N40Part3
public import LeapsInBounds.Proofs.BookRamseyMore.DensityM4S16N40Part4

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

open LeapsInBounds.BookRamsey
theorem excludeM4S16N40 (A : Mat 40) (h : Avoiding 3 15 A) : False := by
  have all : Nonpos (freq A 6 S4_6) (plus (plus packetM4S16N40_0 packetM4S16N40_1) (plus packetM4S16N40_2 (plus packetM4S16N40_3 packetM4S16N40_4))) :=
    (Nonpos.plus (Nonpos.plus (negM4S16N40_0 h)
    (negM4S16N40_1 h))
    (Nonpos.plus (negM4S16N40_2 h)
    (Nonpos.plus (negM4S16N40_3 h)
    (negM4S16N40_4 h))))
  obtain ⟨i,hi,hp⟩ := witnessed4_6 h (by decide)
  apply conclude (n:=S4_6.length) all (freq_nn A _ _) (by simp [freq]) (by decide)
  · exact ⟨i,hi,by simpa [freq] using hp⟩
  · decide +kernel

theorem upper_4_16 : UpperBound 4 16 40 :=
  upperBound_of_no_avoiding (r:=3) (b:=15) (by decide) (by decide) excludeM4S16N40

end LeapsInBounds.Proofs.BookRamseyMore.Flags
