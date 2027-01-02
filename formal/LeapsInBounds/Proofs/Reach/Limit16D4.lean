import LeapsInBounds.Proofs.DegreeDiameterWindow_16_4
import LeapsInBounds.Proofs.Reach.At16D4E06
import LeapsInBounds.Proofs.Reach.At16D4E07
import LeapsInBounds.Proofs.Reach.At16D4E08
import LeapsInBounds.Proofs.Reach.At16D4E09
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.Reach
open Finset SimpleGraph LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

/-- Strengthen the existing bound by excluding the remaining orders one at a time. -/
theorem limit_16_4 : DegreeDiameter.UpperBound 16 4 57847 := by
  intro n G h
  classical
  have hi : n ≤ 57851 := LeapsInBounds.Proofs.DegreeDiameterWindow.upper_16_4 n G h
  by_contra bad
  generalize eq : 57857 - n = z
  have lo : 6 ≤ z := by omega
  have up : z < 10 := by omega
  have g : DefE G 16 4 z := DefE.of_hasDegreeDiameter h
    (by rw [Fintype.card_fin, show moore 16 4 = 57857 by decide +kernel]; omega)
    (by omega) (by decide) (by decide)
  interval_cases z
  · exact absent_16_4_6 g
  · exact absent_16_4_7 g
  · exact absent_16_4_8 g
  · exact absent_16_4_9 g

end LeapsInBounds.Proofs.Reach
