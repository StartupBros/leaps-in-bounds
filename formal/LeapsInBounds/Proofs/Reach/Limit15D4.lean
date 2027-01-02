import LeapsInBounds.Proofs.DegreeDiameterWindow_15_4
import LeapsInBounds.Proofs.Reach.At15D4E08
import LeapsInBounds.Proofs.Reach.At15D4E10
import LeapsInBounds.Proofs.Reach.At15D4E12
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.Reach
open Finset SimpleGraph LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

/-- Strengthen the existing bound by excluding the remaining orders one at a time. -/
theorem limit_15_4 : DegreeDiameter.UpperBound 15 4 44312 := by
  intro n G h
  classical
  have hi : n ≤ 44318 := LeapsInBounds.Proofs.DegreeDiameterWindow.upper_15_4 n G h
  by_contra bad
  generalize eq : 44326 - n = z
  have lo : 8 ≤ z := by omega
  have up : z < 14 := by omega
  have g : DefE G 15 4 z := DefE.of_hasDegreeDiameter h
    (by rw [Fintype.card_fin, show moore 15 4 = 44326 by decide +kernel]; omega)
    (by omega) (by decide) (by decide)
  have even : Even z := by
    have ev := RegularWindow.even_moore (show Odd 15 by decide) (show 0 < 4 by decide)
    rw [← g.card, Nat.even_add] at ev
    exact ev.mp (even_card_of_odd_regular g.regular (by decide))
  interval_cases z
  · exact absent_15_4_8 g
  · exact absurd even (by decide)
  · exact absent_15_4_10 g
  · exact absurd even (by decide)
  · exact absent_15_4_12 g
  · exact absurd even (by decide)

end LeapsInBounds.Proofs.Reach
