import LeapsInBounds.Proofs.DegreeDiameterWindow_10_5
import LeapsInBounds.Proofs.Reach.At10D5E09
import LeapsInBounds.Proofs.Reach.At10D5E10
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.Reach
open Finset SimpleGraph LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

/-- Strengthen the existing bound by excluding the remaining orders one at a time. -/
theorem limit_10_5 : DegreeDiameter.UpperBound 10 5 73800 := by
  intro n G h
  classical
  have hi : n ≤ 73802 := LeapsInBounds.Proofs.DegreeDiameterWindow.upper_10_5 n G h
  by_contra bad
  generalize eq : 73811 - n = z
  have lo : 9 ≤ z := by omega
  have up : z < 11 := by omega
  have g : DefE G 10 5 z := DefE.of_hasDegreeDiameter h
    (by rw [Fintype.card_fin, show moore 10 5 = 73811 by decide +kernel]; omega)
    (by omega) (by decide) (by decide)
  interval_cases z
  · exact absent_10_5_9 g
  · exact absent_10_5_10 g

end LeapsInBounds.Proofs.Reach
