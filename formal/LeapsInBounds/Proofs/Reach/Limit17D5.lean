import LeapsInBounds.Proofs.DegreeDiameterWindow_17_5
import LeapsInBounds.Proofs.Reach.At17D5E14
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.Reach
open Finset SimpleGraph LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

/-- Strengthen the existing bound by excluding the remaining orders one at a time. -/
theorem limit_17_5 : DegreeDiameter.UpperBound 17 5 1188370 := by
  intro n G h
  classical
  have hi : n ≤ 1188372 := LeapsInBounds.Proofs.DegreeDiameterWindow.upper_17_5 n G h
  by_contra bad
  generalize eq : 1188386 - n = z
  have lo : 14 ≤ z := by omega
  have up : z < 16 := by omega
  have g : DefE G 17 5 z := DefE.of_hasDegreeDiameter h
    (by rw [Fintype.card_fin, show moore 17 5 = 1188386 by decide +kernel]; omega)
    (by omega) (by decide) (by decide)
  have even : Even z := by
    have ev := RegularWindow.even_moore (show Odd 17 by decide) (show 0 < 5 by decide)
    rw [← g.card, Nat.even_add] at ev
    exact ev.mp (even_card_of_odd_regular g.regular (by decide))
  interval_cases z
  · exact absent_17_5_14 g
  · exact absurd even (by decide)

end LeapsInBounds.Proofs.Reach
