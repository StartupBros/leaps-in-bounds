import LeapsInBounds.Proofs.DegreeDiameterWindow_11_4
import LeapsInBounds.Proofs.Reach.At11D4E08
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.Reach
open Finset SimpleGraph LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

/-- Strengthen the existing bound by excluding the remaining orders one at a time. -/
theorem limit_11_4 : DegreeDiameter.UpperBound 11 4 12212 := by
  intro n G h
  classical
  have hi : n ≤ 12214 := LeapsInBounds.Proofs.DegreeDiameterWindow.upper_11_4 n G h
  by_contra bad
  generalize eq : 12222 - n = z
  have lo : 8 ≤ z := by omega
  have up : z < 10 := by omega
  have g : DefE G 11 4 z := DefE.of_hasDegreeDiameter h
    (by rw [Fintype.card_fin, show moore 11 4 = 12222 by decide +kernel]; omega)
    (by omega) (by decide) (by decide)
  have even : Even z := by
    have ev := RegularWindow.even_moore (show Odd 11 by decide) (show 0 < 4 by decide)
    rw [← g.card, Nat.even_add] at ev
    exact ev.mp (even_card_of_odd_regular g.regular (by decide))
  interval_cases z
  · exact absent_11_4_8 g
  · exact absurd even (by decide)

end LeapsInBounds.Proofs.Reach
