import LeapsInBounds.Proofs.CageLifts.Rules
import LeapsInBounds.Proofs.CageLifts.Case13_4_12
import LeapsInBounds.Proofs.CageRange_13_9

namespace LeapsInBounds.Proofs.CageLifts
open SimpleGraph LeapsInBounds.Proofs.CageWindow LeapsInBounds.Proofs.RegularWindow
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.CageWindowThree
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

theorem lower_13_9 : Cage.LowerBound 13 9 24520 := by
  refine lower_of_prior_odd 13 4 12 14 24518 24520 (by decide) (by omega)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) LeapsInBounds.Proofs.CageRange.lower_13_9
    fun e h1 h2 even m G _ h => ?_
  interval_cases e
  · exact exclude_13_4_12 h
  · exact absurd even (by decide)

end LeapsInBounds.Proofs.CageLifts
