module

public import LeapsInBounds.Proofs.BookRamseyMore.Spines

@[expose] public section

open LeapsInBounds.BookRamsey
namespace LeapsInBounds.Proofs.BookRamseyMore
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem upper_4_12 : UpperBound 4 12 33 :=
  checkedSpines (r:=3) (b:=11) 13 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)

theorem upper_4_13 : UpperBound 4 13 35 :=
  checkedSpines (r:=3) (b:=12) 8 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)

theorem upper_4_14 : UpperBound 4 14 37 :=
  checkedSpines (r:=3) (b:=13) 9 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)

theorem upper_4_15 : UpperBound 4 15 39 :=
  checkedSpines (r:=3) (b:=14) 6 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)

theorem upper_4_17 : UpperBound 4 17 42 :=
  checkedSpines (r:=3) (b:=16) 11 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)

theorem upper_4_18 : UpperBound 4 18 44 :=
  checkedSpines (r:=3) (b:=17) 8 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)

theorem upper_4_19 : UpperBound 4 19 46 :=
  checkedSpines (r:=3) (b:=18) 7 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)

theorem upper_4_20 : UpperBound 4 20 48 :=
  checkedSpines (r:=3) (b:=19) 6 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)

theorem upper_5_18 : UpperBound 5 18 47 :=
  checkedSpines (r:=4) (b:=17) 22 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)

theorem upper_5_19 : UpperBound 5 19 49 :=
  checkedSpines (r:=4) (b:=18) 19 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)

theorem upper_5_20 : UpperBound 5 20 51 :=
  checkedSpines (r:=4) (b:=19) 16 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)

theorem upper_7_20 : UpperBound 7 20 56 :=
  checkedSpines (r:=6) (b:=19) 148 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamseyMore
