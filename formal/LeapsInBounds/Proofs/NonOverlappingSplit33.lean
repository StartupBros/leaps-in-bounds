module

public import LeapsInBounds.Proofs.NonOverlappingSplit33Block0
public import LeapsInBounds.Proofs.NonOverlappingSplit33Block1
public import LeapsInBounds.Proofs.NonOverlappingSplit33Block2
public import LeapsInBounds.Proofs.NonOverlappingSplit33Block3
public import LeapsInBounds.Proofs.NonOverlappingSplit33Block4
public import LeapsInBounds.Proofs.NonOverlappingSplit33Block5

@[expose] public section
namespace LeapsInBounds.Proofs.SplitPotential
open LeapsInBounds.NonOverlappingCode

set_option maxHeartbeats 120000000
set_option maxRecDepth 120000

theorem upper_33 : UpperBound 33 54114452 :=
  from_root (by decide) (combine (add_child (zero_child (combine (add_child (zero_child block33_0) (combine (add_child (zero_child block33_1) (combine (add_child (add_child (zero_child block33_2) (combine (add_child (add_child (add_child (add_child (zero_child block33_3) block33_4) block33_5) block33_6) (combine (add_child (add_child (add_child (add_child (add_child (add_child (zero_child block33_7) block33_8) block33_9) block33_10) block33_11) block33_12) block33_13) (by decide))) (by decide))) (combine (add_child (add_child (add_child (add_child (zero_child block33_14) block33_15) block33_16) (combine (add_child (add_child (add_child (add_child (add_child (add_child (add_child (zero_child block33_17) block33_18) block33_19) block33_20) block33_21) block33_22) block33_23) block33_24) (by decide))) (combine (add_child (add_child (add_child (add_child (add_child (add_child (add_child (zero_child block33_25) block33_26) block33_27) block33_28) block33_29) block33_30) block33_31) (combine (add_child (add_child (add_child (add_child (add_child (add_child (add_child (add_child (add_child (add_child (add_child (add_child (add_child (zero_child block33_32) block33_33) block33_34) block33_35) block33_36) block33_37) block33_38) block33_39) block33_40) block33_41) block33_42) block33_43) block33_44) block33_45) (by decide))) (by decide))) (by decide))) (by decide))) (by decide))) (by decide))) (combine (add_child (zero_child block33_46) (combine (add_child (add_child (zero_child block33_47) block33_48) block33_49) (by decide))) (by decide))) (by decide))

#print axioms upper_33

end LeapsInBounds.Proofs.SplitPotential
