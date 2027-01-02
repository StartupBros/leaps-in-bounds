import LeapsInBounds.Proofs.Contact.Order
import LeapsInBounds.Proofs.Contact.Coil9

namespace LeapsInBounds.Proofs.CubeContact

theorem upper_coil_9 : LeapsInBounds.SnakeInTheBox.CoilUpperBound 9 238 :=
  coil coil9 coil9_valid

end LeapsInBounds.Proofs.CubeContact
