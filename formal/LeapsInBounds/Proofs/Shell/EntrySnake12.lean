import LeapsInBounds.Proofs.Shell.Bound
import LeapsInBounds.Proofs.Shell.Snake12

namespace LeapsInBounds.Proofs.CubeFace

theorem upper_snake_12 : LeapsInBounds.SnakeInTheBox.UpperBound 12 1939 :=
  snake snake12 snake12_valid

end LeapsInBounds.Proofs.CubeFace
