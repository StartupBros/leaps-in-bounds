import LeapsInBounds.Proofs.DegreeDiameterWindow_19_5
import LeapsInBounds.Proofs.Reach.At19D5E10
import LeapsInBounds.Proofs.Reach.At19D5E12
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.Reach
open Finset SimpleGraph LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

/-- Strengthen the existing bound by excluding the remaining orders one at a time. -/
theorem limit_19_5 : DegreeDiameter.UpperBound 19 5 2111856 := by
  intro n G h
  classical
  have hi : n ≤ 2111860 := LeapsInBounds.Proofs.DegreeDiameterWindow.upper_19_5 n G h
  by_contra bad
  generalize eq : 2111870 - n = z
  have lo : 10 ≤ z := by omega
  have up : z < 14 := by omega
  have g : DefE G 19 5 z := DefE.of_hasDegreeDiameter h
    (by rw [Fintype.card_fin, show moore 19 5 = 2111870 by decide +kernel]; omega)
    (by omega) (by decide) (by decide)
  have even : Even z := by
    have ev := RegularWindow.even_moore (show Odd 19 by decide) (show 0 < 5 by decide)
    rw [← g.card, Nat.even_add] at ev
    exact ev.mp (even_card_of_odd_regular g.regular (by decide))
  interval_cases z
  · exact absent_19_5_10 g
  · exact absurd even (by decide)
  · exact absent_19_5_12 g
  · exact absurd even (by decide)

end LeapsInBounds.Proofs.Reach
