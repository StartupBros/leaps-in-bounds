module

public import LeapsInBounds.Proofs.BookRamseyMore.Lower
public import LeapsInBounds.Proofs.BookRamseyMore.Density35Part0
public import LeapsInBounds.Proofs.BookRamseyMore.Density35Part1
public import LeapsInBounds.Proofs.BookRamseyMore.Density35Part2
public import LeapsInBounds.Proofs.BookRamseyMore.Density35Part3
public import LeapsInBounds.Proofs.BookRamseyMore.Density35Part4
public import LeapsInBounds.Proofs.BookRamseyMore.Density35Part5
public import LeapsInBounds.Proofs.BookRamseyMore.Density35Part6
public import LeapsInBounds.Proofs.BookRamseyMore.Density35Part7
public import LeapsInBounds.Proofs.BookRamseyMore.Density35Part8
public import LeapsInBounds.Proofs.BookRamseyMore.Density35Part9
public import LeapsInBounds.Proofs.BookRamseyMore.Density35Part10
public import LeapsInBounds.Proofs.BookRamseyMore.Density35Part11
public import LeapsInBounds.Proofs.BookRamseyMore.Density35Part12
public import LeapsInBounds.Proofs.BookRamseyMore.Density35Part13
public import LeapsInBounds.Proofs.BookRamseyMore.Density35Part14
public import LeapsInBounds.Proofs.BookRamseyMore.Density35Part15
public import LeapsInBounds.Proofs.BookRamseyMore.Density35Part16
public import LeapsInBounds.Proofs.BookRamseyMore.Density35Part17
public import LeapsInBounds.Proofs.BookRamseyMore.Density35Part18
public import LeapsInBounds.Proofs.BookRamseyMore.Density35Part19
public import LeapsInBounds.Proofs.BookRamseyMore.Density35Part20
public import LeapsInBounds.Proofs.BookRamseyMore.Density35Part21
public import LeapsInBounds.Proofs.BookRamseyMore.Density35Part22
public import LeapsInBounds.Proofs.BookRamseyMore.Density35Part23
public import LeapsInBounds.Proofs.BookRamseyMore.Density35Part24
public import LeapsInBounds.Proofs.BookRamseyMore.Density35Part25
public import LeapsInBounds.Proofs.BookRamseyMore.Density35Part26
public import LeapsInBounds.Proofs.BookRamseyMore.Density35Part27
public import LeapsInBounds.Proofs.BookRamseyMore.Density35Part28
public import LeapsInBounds.Proofs.BookRamseyMore.Density35Part29
public import LeapsInBounds.Proofs.BookRamseyMore.Density35Part30
public import LeapsInBounds.Proofs.BookRamseyMore.Density35Part31
public import LeapsInBounds.Proofs.BookRamseyMore.Density35Part32
public import LeapsInBounds.Proofs.BookRamseyMore.Density35Part33
public import LeapsInBounds.Proofs.BookRamseyMore.Density35Part34
public import LeapsInBounds.Proofs.BookRamseyMore.Density35Part35
public import LeapsInBounds.Proofs.BookRamseyMore.Density35Part36
public import LeapsInBounds.Proofs.BookRamseyMore.Density35Part37

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

open LeapsInBounds.BookRamsey
theorem exclude35 (A : Mat 35) (h : Avoiding 1 15 A) : False := by
  have all : Nonpos (freq A 8 S2_8) (plus (plus (plus (plus (plus packet35_0 packet35_1) (plus packet35_2 packet35_3)) (plus (plus packet35_4 packet35_5) (plus packet35_6 (plus packet35_7 packet35_8)))) (plus (plus (plus packet35_9 packet35_10) (plus packet35_11 (plus packet35_12 packet35_13))) (plus (plus packet35_14 packet35_15) (plus packet35_16 (plus packet35_17 packet35_18))))) (plus (plus (plus (plus packet35_19 packet35_20) (plus packet35_21 packet35_22)) (plus (plus packet35_23 packet35_24) (plus packet35_25 (plus packet35_26 packet35_27)))) (plus (plus (plus packet35_28 packet35_29) (plus packet35_30 (plus packet35_31 packet35_32))) (plus (plus packet35_33 packet35_34) (plus packet35_35 (plus packet35_36 packet35_37)))))) :=
    (Nonpos.plus (Nonpos.plus (Nonpos.plus (Nonpos.plus (Nonpos.plus (neg35_0 h)
    (neg35_1 h))
    (Nonpos.plus (neg35_2 h)
    (neg35_3 h)))
    (Nonpos.plus (Nonpos.plus (neg35_4 h)
    (neg35_5 h))
    (Nonpos.plus (neg35_6 h)
    (Nonpos.plus (neg35_7 h)
    (neg35_8 h)))))
    (Nonpos.plus (Nonpos.plus (Nonpos.plus (neg35_9 h)
    (neg35_10 h))
    (Nonpos.plus (neg35_11 h)
    (Nonpos.plus (neg35_12 h)
    (neg35_13 h))))
    (Nonpos.plus (Nonpos.plus (neg35_14 h)
    (neg35_15 h))
    (Nonpos.plus (neg35_16 h)
    (Nonpos.plus (neg35_17 h)
    (neg35_18 h))))))
    (Nonpos.plus (Nonpos.plus (Nonpos.plus (Nonpos.plus (neg35_19 h)
    (neg35_20 h))
    (Nonpos.plus (neg35_21 h)
    (neg35_22 h)))
    (Nonpos.plus (Nonpos.plus (neg35_23 h)
    (neg35_24 h))
    (Nonpos.plus (neg35_25 h)
    (Nonpos.plus (neg35_26 h)
    (neg35_27 h)))))
    (Nonpos.plus (Nonpos.plus (Nonpos.plus (neg35_28 h)
    (neg35_29 h))
    (Nonpos.plus (neg35_30 h)
    (Nonpos.plus (neg35_31 h)
    (neg35_32 h))))
    (Nonpos.plus (Nonpos.plus (neg35_33 h)
    (neg35_34 h))
    (Nonpos.plus (neg35_35 h)
    (Nonpos.plus (neg35_36 h)
    (neg35_37 h)))))))
  obtain ⟨i,hi,hp⟩ := witnessed2_8 h (by decide)
  apply conclude (n:=S2_8.length) all (freq_nn A _ _) (by simp [freq]) (by decide)
  · exact ⟨i,hi,by simpa [freq] using hp⟩
  · decide +kernel

theorem upper_2_16 : UpperBound 2 16 35 :=
  upperBound_of_no_avoiding (r:=1) (b:=15) (by decide) (by decide) exclude35

theorem exact_2_16 : LowerBound 2 16 35 ∧ UpperBound 2 16 35 :=
  ⟨familyLower 16 (by decide), upper_2_16⟩

end LeapsInBounds.Proofs.BookRamseyMore.Flags
