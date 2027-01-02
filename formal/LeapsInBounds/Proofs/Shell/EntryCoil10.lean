import LeapsInBounds.Proofs.Shell.Bound
import LeapsInBounds.Proofs.Shell.Coil10

namespace LeapsInBounds.Proofs.CubeFace

theorem upper_coil_10 : LeapsInBounds.SnakeInTheBox.CoilUpperBound 10 480 :=
  coil coil10 coil10_valid

end LeapsInBounds.Proofs.CubeFace
