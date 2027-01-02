import LeapsInBounds.Proofs.DegreeDiameterWindow_18_4
import LeapsInBounds.Proofs.Reach.At18D4E05
import LeapsInBounds.Proofs.Reach.At18D4E06
import LeapsInBounds.Proofs.Reach.At18D4E07
import LeapsInBounds.Proofs.Reach.At18D4E08
import LeapsInBounds.Proofs.Reach.At18D4E09
import LeapsInBounds.Proofs.Reach.At18D4E10
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.Reach
open Finset SimpleGraph LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

/-- Strengthen the existing bound by excluding the remaining orders one at a time. -/
theorem limit_18_4 : DegreeDiameter.UpperBound 18 4 93950 := by
  intro n G h
  classical
  have hi : n ≤ 93956 := LeapsInBounds.Proofs.DegreeDiameterWindow.upper_18_4 n G h
  by_contra bad
  generalize eq : 93961 - n = z
  have lo : 5 ≤ z := by omega
  have up : z < 11 := by omega
  have g : DefE G 18 4 z := DefE.of_hasDegreeDiameter h
    (by rw [Fintype.card_fin, show moore 18 4 = 93961 by decide +kernel]; omega)
    (by omega) (by decide) (by decide)
  interval_cases z
  · exact absent_18_4_5 g
  · exact absent_18_4_6 g
  · exact absent_18_4_7 g
  · exact absent_18_4_8 g
  · exact absent_18_4_9 g
  · exact absent_18_4_10 g

end LeapsInBounds.Proofs.Reach
