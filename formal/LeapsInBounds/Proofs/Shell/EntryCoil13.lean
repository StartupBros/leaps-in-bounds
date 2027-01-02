import LeapsInBounds.Proofs.Shell.Bound
import LeapsInBounds.Proofs.Shell.Coil13

namespace LeapsInBounds.Proofs.CubeFace

theorem upper_coil_13 : LeapsInBounds.SnakeInTheBox.CoilUpperBound 13 3890 :=
  coil coil13 coil13_valid

end LeapsInBounds.Proofs.CubeFace
