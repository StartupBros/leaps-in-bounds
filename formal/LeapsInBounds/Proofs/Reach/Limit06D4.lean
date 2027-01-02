import LeapsInBounds.Proofs.DegreeDiameterWindow_6_4
import LeapsInBounds.Proofs.Reach.At06D4E04
import LeapsInBounds.Proofs.Reach.At06D4E05
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.Reach
open Finset SimpleGraph LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

/-- Strengthen the existing bound by excluding the remaining orders one at a time. -/
theorem limit_6_4 : DegreeDiameter.UpperBound 6 4 931 := by
  intro n G h
  classical
  have hi : n ≤ 933 := LeapsInBounds.Proofs.DegreeDiameterWindow.upper_6_4 n G h
  by_contra bad
  generalize eq : 937 - n = z
  have lo : 4 ≤ z := by omega
  have up : z < 6 := by omega
  have g : DefE G 6 4 z := DefE.of_hasDegreeDiameter h
    (by rw [Fintype.card_fin, show moore 6 4 = 937 by decide +kernel]; omega)
    (by omega) (by decide) (by decide)
  interval_cases z
  · exact absent_6_4_4 g
  · exact absent_6_4_5 g

end LeapsInBounds.Proofs.Reach
