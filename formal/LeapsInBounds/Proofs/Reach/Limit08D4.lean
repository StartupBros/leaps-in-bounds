import LeapsInBounds.Proofs.DegreeDiameterWindow_8_4
import LeapsInBounds.Proofs.Reach.At08D4E06
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.Reach
open Finset SimpleGraph LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

/-- Strengthen the existing bound by excluding the remaining orders one at a time. -/
theorem limit_8_4 : DegreeDiameter.UpperBound 8 4 3194 := by
  intro n G h
  classical
  have hi : n ≤ 3195 := LeapsInBounds.Proofs.DegreeDiameterWindow.upper_8_4 n G h
  by_contra bad
  generalize eq : 3201 - n = z
  have lo : 6 ≤ z := by omega
  have up : z < 7 := by omega
  have g : DefE G 8 4 z := DefE.of_hasDegreeDiameter h
    (by rw [Fintype.card_fin, show moore 8 4 = 3201 by decide +kernel]; omega)
    (by omega) (by decide) (by decide)
  interval_cases z
  · exact absent_8_4_6 g

end LeapsInBounds.Proofs.Reach
