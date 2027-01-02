import LeapsInBounds.Proofs.DegreeDiameterWide_17_6
import LeapsInBounds.Proofs.Reach.At17D6E16
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.Reach
open Finset SimpleGraph LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

/-- Strengthen the existing bound by excluding the remaining orders one at a time. -/
theorem limit_17_6 : DegreeDiameter.UpperBound 17 6 19014160 := by
  intro n G h
  classical
  have hi : n ≤ 19014162 := LeapsInBounds.Proofs.DegreeDiameterWide.upper_17_6 n G h
  by_contra bad
  generalize eq : 19014178 - n = z
  have lo : 16 ≤ z := by omega
  have up : z < 18 := by omega
  have g : DefE G 17 6 z := DefE.of_hasDegreeDiameter h
    (by rw [Fintype.card_fin, show moore 17 6 = 19014178 by decide +kernel]; omega)
    (by omega) (by decide) (by decide)
  have even : Even z := by
    have ev := RegularWindow.even_moore (show Odd 17 by decide) (show 0 < 6 by decide)
    rw [← g.card, Nat.even_add] at ev
    exact ev.mp (even_card_of_odd_regular g.regular (by decide))
  interval_cases z
  · exact absent_17_6_16 g
  · exact absurd even (by decide)

end LeapsInBounds.Proofs.Reach
