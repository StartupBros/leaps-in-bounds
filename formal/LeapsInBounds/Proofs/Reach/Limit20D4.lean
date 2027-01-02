import LeapsInBounds.Proofs.DegreeDiameterWindow_20_4
import LeapsInBounds.Proofs.Reach.At20D4E05
import LeapsInBounds.Proofs.Reach.At20D4E06
import LeapsInBounds.Proofs.Reach.At20D4E07
import LeapsInBounds.Proofs.Reach.At20D4E08
import LeapsInBounds.Proofs.Reach.At20D4E09
import LeapsInBounds.Proofs.Reach.At20D4E10
import LeapsInBounds.Proofs.Reach.At20D4E11
import LeapsInBounds.Proofs.Reach.At20D4E12
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.Reach
open Finset SimpleGraph LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

/-- Strengthen the existing bound by excluding the remaining orders one at a time. -/
theorem limit_20_4 : DegreeDiameter.UpperBound 20 4 144788 := by
  intro n G h
  classical
  have hi : n ≤ 144796 := LeapsInBounds.Proofs.DegreeDiameterWindow.upper_20_4 n G h
  by_contra bad
  generalize eq : 144801 - n = z
  have lo : 5 ≤ z := by omega
  have up : z < 13 := by omega
  have g : DefE G 20 4 z := DefE.of_hasDegreeDiameter h
    (by rw [Fintype.card_fin, show moore 20 4 = 144801 by decide +kernel]; omega)
    (by omega) (by decide) (by decide)
  interval_cases z
  · exact absent_20_4_5 g
  · exact absent_20_4_6 g
  · exact absent_20_4_7 g
  · exact absent_20_4_8 g
  · exact absent_20_4_9 g
  · exact absent_20_4_10 g
  · exact absent_20_4_11 g
  · exact absent_20_4_12 g

end LeapsInBounds.Proofs.Reach
