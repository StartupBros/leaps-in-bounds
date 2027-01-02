import LeapsInBounds.Proofs.DegreeDiameterWindow_18_5
import LeapsInBounds.Proofs.Reach.At18D5E09
import LeapsInBounds.Proofs.Reach.At18D5E10
import LeapsInBounds.Proofs.Reach.At18D5E11
import LeapsInBounds.Proofs.Reach.At18D5E12
import LeapsInBounds.Proofs.Reach.At18D5E13
import LeapsInBounds.Proofs.Reach.At18D5E14
import LeapsInBounds.Proofs.Reach.At18D5E15
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.Reach
open Finset SimpleGraph LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

/-- Strengthen the existing bound by excluding the remaining orders one at a time. -/
theorem limit_18_5 : DegreeDiameter.UpperBound 18 5 1597323 := by
  intro n G h
  classical
  have hi : n ≤ 1597330 := LeapsInBounds.Proofs.DegreeDiameterWindow.upper_18_5 n G h
  by_contra bad
  generalize eq : 1597339 - n = z
  have lo : 9 ≤ z := by omega
  have up : z < 16 := by omega
  have g : DefE G 18 5 z := DefE.of_hasDegreeDiameter h
    (by rw [Fintype.card_fin, show moore 18 5 = 1597339 by decide +kernel]; omega)
    (by omega) (by decide) (by decide)
  interval_cases z
  · exact absent_18_5_9 g
  · exact absent_18_5_10 g
  · exact absent_18_5_11 g
  · exact absent_18_5_12 g
  · exact absent_18_5_13 g
  · exact absent_18_5_14 g
  · exact absent_18_5_15 g

end LeapsInBounds.Proofs.Reach
