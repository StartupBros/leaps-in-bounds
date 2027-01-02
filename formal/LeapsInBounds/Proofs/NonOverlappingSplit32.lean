module

public import LeapsInBounds.Proofs.NonOverlappingSplit32Block0
public import LeapsInBounds.Proofs.NonOverlappingSplit32Block1
public import LeapsInBounds.Proofs.NonOverlappingSplit32Block2

@[expose] public section
namespace LeapsInBounds.Proofs.SplitPotential
open LeapsInBounds.NonOverlappingCode

set_option maxHeartbeats 120000000
set_option maxRecDepth 120000

theorem upper_32 : UpperBound 32 28074040 :=
  from_root (by decide) (combine (add_child (zero_child (combine (add_child (zero_child block32_0) (combine (add_child (zero_child block32_1) (combine (add_child (add_child (zero_child block32_2) block32_3) (combine (add_child (add_child (add_child (add_child (zero_child block32_4) block32_5) block32_6) block32_7) (combine (add_child (add_child (add_child (add_child (add_child (add_child (add_child (zero_child block32_8) block32_9) block32_10) block32_11) block32_12) block32_13) block32_14) block32_15) (by decide))) (by decide))) (by decide))) (by decide))) (by decide))) (combine (add_child (zero_child block32_16) block32_17) (by decide))) (by decide))

#print axioms upper_32

end LeapsInBounds.Proofs.SplitPotential
