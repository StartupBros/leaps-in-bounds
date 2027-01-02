import LeapsInBounds.Proofs.Shell.Bound
import LeapsInBounds.Proofs.Shell.Snake11

namespace LeapsInBounds.Proofs.CubeFace

theorem upper_snake_11 : LeapsInBounds.SnakeInTheBox.UpperBound 11 966 :=
  snake snake11 snake11_valid

end LeapsInBounds.Proofs.CubeFace
