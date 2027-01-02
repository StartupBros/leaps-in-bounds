import LeapsInBounds.Proofs.DegreeDiameterWide_16_5
import LeapsInBounds.Proofs.Reach.At16D5E11
import LeapsInBounds.Proofs.Reach.At16D5E12
import LeapsInBounds.Proofs.Reach.At16D5E13
import LeapsInBounds.Proofs.Reach.At16D5E14
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.Reach
open Finset SimpleGraph LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

/-- Strengthen the existing bound by excluding the remaining orders one at a time. -/
theorem limit_16_5 : DegreeDiameter.UpperBound 16 5 867842 := by
  intro n G h
  classical
  have hi : n ≤ 867846 := LeapsInBounds.Proofs.DegreeDiameterWide.upper_16_5 n G h
  by_contra bad
  generalize eq : 867857 - n = z
  have lo : 11 ≤ z := by omega
  have up : z < 15 := by omega
  have g : DefE G 16 5 z := DefE.of_hasDegreeDiameter h
    (by rw [Fintype.card_fin, show moore 16 5 = 867857 by decide +kernel]; omega)
    (by omega) (by decide) (by decide)
  interval_cases z
  · exact absent_16_5_11 g
  · exact absent_16_5_12 g
  · exact absent_16_5_13 g
  · exact absent_16_5_14 g

end LeapsInBounds.Proofs.Reach
