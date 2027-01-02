import LeapsInBounds.Proofs.Shell.Bound
import LeapsInBounds.Proofs.Shell.Snake15

namespace LeapsInBounds.Proofs.CubeFace

theorem upper_snake_15 : LeapsInBounds.SnakeInTheBox.UpperBound 15 15659 :=
  snake snake15 snake15_valid

end LeapsInBounds.Proofs.CubeFace
