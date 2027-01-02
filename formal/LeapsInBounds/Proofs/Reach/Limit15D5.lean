import LeapsInBounds.Proofs.DegreeDiameterWindow_15_5
import LeapsInBounds.Proofs.Reach.At15D5E10
import LeapsInBounds.Proofs.Reach.At15D5E12
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.Reach
open Finset SimpleGraph LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

/-- Strengthen the existing bound by excluding the remaining orders one at a time. -/
theorem limit_15_5 : DegreeDiameter.UpperBound 15 5 620552 := by
  intro n G h
  classical
  have hi : n ≤ 620556 := LeapsInBounds.Proofs.DegreeDiameterWindow.upper_15_5 n G h
  by_contra bad
  generalize eq : 620566 - n = z
  have lo : 10 ≤ z := by omega
  have up : z < 14 := by omega
  have g : DefE G 15 5 z := DefE.of_hasDegreeDiameter h
    (by rw [Fintype.card_fin, show moore 15 5 = 620566 by decide +kernel]; omega)
    (by omega) (by decide) (by decide)
  have even : Even z := by
    have ev := RegularWindow.even_moore (show Odd 15 by decide) (show 0 < 5 by decide)
    rw [← g.card, Nat.even_add] at ev
    exact ev.mp (even_card_of_odd_regular g.regular (by decide))
  interval_cases z
  · exact absent_15_5_10 g
  · exact absurd even (by decide)
  · exact absent_15_5_12 g
  · exact absurd even (by decide)

end LeapsInBounds.Proofs.Reach
