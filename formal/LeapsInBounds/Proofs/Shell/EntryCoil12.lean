import LeapsInBounds.Proofs.Shell.Bound
import LeapsInBounds.Proofs.Shell.Coil12

namespace LeapsInBounds.Proofs.CubeFace

theorem upper_coil_12 : LeapsInBounds.SnakeInTheBox.CoilUpperBound 12 1938 :=
  coil coil12 coil12_valid

end LeapsInBounds.Proofs.CubeFace
