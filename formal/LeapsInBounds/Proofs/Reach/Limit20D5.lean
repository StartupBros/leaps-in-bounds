import LeapsInBounds.Proofs.DegreeDiameterWide_20_5
import LeapsInBounds.Proofs.Reach.At20D5E13
import LeapsInBounds.Proofs.Reach.At20D5E14
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.Reach
open Finset SimpleGraph LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

/-- Strengthen the existing bound by excluding the remaining orders one at a time. -/
theorem limit_20_5 : DegreeDiameter.UpperBound 20 5 2751206 := by
  intro n G h
  classical
  have hi : n ≤ 2751208 := LeapsInBounds.Proofs.DegreeDiameterWide.upper_20_5 n G h
  by_contra bad
  generalize eq : 2751221 - n = z
  have lo : 13 ≤ z := by omega
  have up : z < 15 := by omega
  have g : DefE G 20 5 z := DefE.of_hasDegreeDiameter h
    (by rw [Fintype.card_fin, show moore 20 5 = 2751221 by decide +kernel]; omega)
    (by omega) (by decide) (by decide)
  interval_cases z
  · exact absent_20_5_13 g
  · exact absent_20_5_14 g

end LeapsInBounds.Proofs.Reach
