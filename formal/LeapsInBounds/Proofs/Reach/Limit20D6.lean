import LeapsInBounds.Proofs.DegreeDiameterWide_20_6
import LeapsInBounds.Proofs.Reach.At20D6E14
import LeapsInBounds.Proofs.Reach.At20D6E15
import LeapsInBounds.Proofs.Reach.At20D6E16
import LeapsInBounds.Proofs.Reach.At20D6E17
import LeapsInBounds.Proofs.Reach.At20D6E18
import LeapsInBounds.Proofs.Reach.At20D6E19
import LeapsInBounds.Proofs.Reach.At20D6E20
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.Reach
open Finset SimpleGraph LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

/-- Strengthen the existing bound by excluding the remaining orders one at a time. -/
theorem limit_20_6 : DegreeDiameter.UpperBound 20 6 52273180 := by
  intro n G h
  classical
  have hi : n ≤ 52273187 := LeapsInBounds.Proofs.DegreeDiameterWide.upper_20_6 n G h
  by_contra bad
  generalize eq : 52273201 - n = z
  have lo : 14 ≤ z := by omega
  have up : z < 21 := by omega
  have g : DefE G 20 6 z := DefE.of_hasDegreeDiameter h
    (by rw [Fintype.card_fin, show moore 20 6 = 52273201 by decide +kernel]; omega)
    (by omega) (by decide) (by decide)
  interval_cases z
  · exact absent_20_6_14 g
  · exact absent_20_6_15 g
  · exact absent_20_6_16 g
  · exact absent_20_6_17 g
  · exact absent_20_6_18 g
  · exact absent_20_6_19 g
  · exact absent_20_6_20 g

end LeapsInBounds.Proofs.Reach
