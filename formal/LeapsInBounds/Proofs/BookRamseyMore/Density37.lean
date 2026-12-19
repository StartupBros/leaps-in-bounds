module

public import LeapsInBounds.Proofs.BookRamseyMore.Lower
public import LeapsInBounds.Proofs.BookRamseyMore.Density37Part0
public import LeapsInBounds.Proofs.BookRamseyMore.Density37Part1
public import LeapsInBounds.Proofs.BookRamseyMore.Density37Part2
public import LeapsInBounds.Proofs.BookRamseyMore.Density37Part3
public import LeapsInBounds.Proofs.BookRamseyMore.Density37Part4
public import LeapsInBounds.Proofs.BookRamseyMore.Density37Part5
public import LeapsInBounds.Proofs.BookRamseyMore.Density37Part6
public import LeapsInBounds.Proofs.BookRamseyMore.Density37Part7
public import LeapsInBounds.Proofs.BookRamseyMore.Density37Part8
public import LeapsInBounds.Proofs.BookRamseyMore.Density37Part9

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

open LeapsInBounds.BookRamsey
theorem exclude37 (A : Mat 37) (h : Avoiding 1 16 A) : False := by
  have all : Nonpos (freq A 7 S2_7) (plus (plus (plus packet37_0 packet37_1) (plus packet37_2 (plus packet37_3 packet37_4))) (plus (plus packet37_5 packet37_6) (plus packet37_7 (plus packet37_8 packet37_9)))) :=
    (Nonpos.plus (Nonpos.plus (Nonpos.plus (neg37_0 h)
    (neg37_1 h))
    (Nonpos.plus (neg37_2 h)
    (Nonpos.plus (neg37_3 h)
    (neg37_4 h))))
    (Nonpos.plus (Nonpos.plus (neg37_5 h)
    (neg37_6 h))
    (Nonpos.plus (neg37_7 h)
    (Nonpos.plus (neg37_8 h)
    (neg37_9 h)))))
  obtain ⟨i,hi,hp⟩ := witnessed2_7 h (by decide)
  apply conclude (n:=S2_7.length) all (freq_nn A _ _) (by simp [freq]) (by decide)
  · exact ⟨i,hi,by simpa [freq] using hp⟩
  · decide +kernel

theorem upper_2_17 : UpperBound 2 17 37 :=
  upperBound_of_no_avoiding (r:=1) (b:=16) (by decide) (by decide) exclude37

theorem exact_2_17 : LowerBound 2 17 37 ∧ UpperBound 2 17 37 :=
  ⟨familyLower 17 (by decide), upper_2_17⟩

end LeapsInBounds.Proofs.BookRamseyMore.Flags
