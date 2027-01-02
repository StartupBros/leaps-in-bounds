import LeapsInBounds.Proofs.DegreeDiameterWindow_14_4
import LeapsInBounds.Proofs.Reach.At14D4E06
import LeapsInBounds.Proofs.Reach.At14D4E07
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.Reach
open Finset SimpleGraph LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

/-- Strengthen the existing bound by excluding the remaining orders one at a time. -/
theorem limit_14_4 : DegreeDiameter.UpperBound 14 4 33313 := by
  intro n G h
  classical
  have hi : n ≤ 33315 := LeapsInBounds.Proofs.DegreeDiameterWindow.upper_14_4 n G h
  by_contra bad
  generalize eq : 33321 - n = z
  have lo : 6 ≤ z := by omega
  have up : z < 8 := by omega
  have g : DefE G 14 4 z := DefE.of_hasDegreeDiameter h
    (by rw [Fintype.card_fin, show moore 14 4 = 33321 by decide +kernel]; omega)
    (by omega) (by decide) (by decide)
  interval_cases z
  · exact absent_14_4_6 g
  · exact absent_14_4_7 g

end LeapsInBounds.Proofs.Reach
