module

public import LeapsInBounds.Proofs.BookRamseyMore.Lower
public import LeapsInBounds.Proofs.BookRamseyMore.Density39Part0
public import LeapsInBounds.Proofs.BookRamseyMore.Density39Part1
public import LeapsInBounds.Proofs.BookRamseyMore.Density39Part2
public import LeapsInBounds.Proofs.BookRamseyMore.Density39Part3

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

open LeapsInBounds.BookRamsey
theorem exclude39 (A : Mat 39) (h : Avoiding 1 17 A) : False := by
  have all : Nonpos (freq A 6 S2_6) (plus (plus packet39_0 packet39_1) (plus packet39_2 packet39_3)) :=
    (Nonpos.plus (Nonpos.plus (neg39_0 h)
    (neg39_1 h))
    (Nonpos.plus (neg39_2 h)
    (neg39_3 h)))
  obtain ⟨i,hi,hp⟩ := witnessed2_6 h (by decide)
  apply conclude (n:=S2_6.length) all (freq_nn A _ _) (by simp [freq]) (by decide)
  · exact ⟨i,hi,by simpa [freq] using hp⟩
  · decide +kernel

theorem upper_2_18 : UpperBound 2 18 39 :=
  upperBound_of_no_avoiding (r:=1) (b:=17) (by decide) (by decide) exclude39

theorem exact_2_18 : LowerBound 2 18 39 ∧ UpperBound 2 18 39 :=
  ⟨familyLower 18 (by decide), upper_2_18⟩

end LeapsInBounds.Proofs.BookRamseyMore.Flags
