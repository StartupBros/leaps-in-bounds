import LeapsInBounds.Proofs.Shell.Bound
import LeapsInBounds.Proofs.Shell.Snake13

namespace LeapsInBounds.Proofs.CubeFace

theorem upper_snake_13 : LeapsInBounds.SnakeInTheBox.UpperBound 13 3892 :=
  snake snake13 snake13_valid

end LeapsInBounds.Proofs.CubeFace
