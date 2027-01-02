import LeapsInBounds.Proofs.Shell.Bound
import LeapsInBounds.Proofs.Shell.Coil15

namespace LeapsInBounds.Proofs.CubeFace

theorem upper_coil_15 : LeapsInBounds.SnakeInTheBox.CoilUpperBound 15 15658 :=
  coil coil15 coil15_valid

end LeapsInBounds.Proofs.CubeFace
