import LeapsInBounds.Proofs.DegreeDiameterWide_19_6
import LeapsInBounds.Proofs.Reach.At19D6E18
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.Reach
open Finset SimpleGraph LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

/-- Strengthen the existing bound by excluding the remaining orders one at a time. -/
theorem limit_19_6 : DegreeDiameter.UpperBound 19 6 38013642 := by
  intro n G h
  classical
  have hi : n ≤ 38013644 := LeapsInBounds.Proofs.DegreeDiameterWide.upper_19_6 n G h
  by_contra bad
  generalize eq : 38013662 - n = z
  have lo : 18 ≤ z := by omega
  have up : z < 20 := by omega
  have g : DefE G 19 6 z := DefE.of_hasDegreeDiameter h
    (by rw [Fintype.card_fin, show moore 19 6 = 38013662 by decide +kernel]; omega)
    (by omega) (by decide) (by decide)
  have even : Even z := by
    have ev := RegularWindow.even_moore (show Odd 19 by decide) (show 0 < 6 by decide)
    rw [← g.card, Nat.even_add] at ev
    exact ev.mp (even_card_of_odd_regular g.regular (by decide))
  interval_cases z
  · exact absent_19_6_18 g
  · exact absurd even (by decide)

end LeapsInBounds.Proofs.Reach
