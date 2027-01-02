module

public import LeapsInBounds.Proofs.NonOverlappingSplit31Block0

@[expose] public section
namespace LeapsInBounds.Proofs.SplitPotential
open LeapsInBounds.NonOverlappingCode

set_option maxHeartbeats 120000000
set_option maxRecDepth 120000

theorem upper_31 : UpperBound 31 14564533 :=
  from_root (by decide) (combine (add_child (zero_child (combine (add_child (zero_child block31_0) (combine (add_child (zero_child block31_1) (combine (add_child (add_child (zero_child block31_2) block31_3) (combine (add_child (add_child (add_child (add_child (zero_child block31_4) block31_5) block31_6) block31_7) block31_8) (by decide))) (by decide))) (by decide))) (by decide))) block31_9) (by decide))

#print axioms upper_31

end LeapsInBounds.Proofs.SplitPotential
