import LeapsInBounds.Proofs.Shell.Bound
import LeapsInBounds.Proofs.Shell.Coil11

namespace LeapsInBounds.Proofs.CubeFace

theorem upper_coil_11 : LeapsInBounds.SnakeInTheBox.CoilUpperBound 11 964 :=
  coil coil11 coil11_valid

end LeapsInBounds.Proofs.CubeFace
