module

public import LeapsInBounds.Proofs.NonOverlappingSplit30Block0

@[expose] public section
namespace LeapsInBounds.Proofs.SplitPotential
open LeapsInBounds.NonOverlappingCode

set_option maxHeartbeats 120000000
set_option maxRecDepth 120000

theorem upper_30 : UpperBound 30 7555935 :=
  from_root (by decide) (combine (add_child (zero_child block30_0) block30_1) (by decide))

#print axioms upper_30

end LeapsInBounds.Proofs.SplitPotential
