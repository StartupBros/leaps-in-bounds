import LeapsInBounds.Proofs.DegreeDiameterWindow_12_5
import LeapsInBounds.Proofs.Reach.At12D5E10
import LeapsInBounds.Proofs.Reach.At12D5E11
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.Reach
open Finset SimpleGraph LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

/-- Strengthen the existing bound by excluding the remaining orders one at a time. -/
theorem limit_12_5 : DegreeDiameter.UpperBound 12 5 193249 := by
  intro n G h
  classical
  have hi : n ≤ 193251 := LeapsInBounds.Proofs.DegreeDiameterWindow.upper_12_5 n G h
  by_contra bad
  generalize eq : 193261 - n = z
  have lo : 10 ≤ z := by omega
  have up : z < 12 := by omega
  have g : DefE G 12 5 z := DefE.of_hasDegreeDiameter h
    (by rw [Fintype.card_fin, show moore 12 5 = 193261 by decide +kernel]; omega)
    (by omega) (by decide) (by decide)
  interval_cases z
  · exact absent_12_5_10 g
  · exact absent_12_5_11 g

end LeapsInBounds.Proofs.Reach
