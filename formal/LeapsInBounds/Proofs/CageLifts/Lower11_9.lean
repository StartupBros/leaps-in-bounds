import LeapsInBounds.Proofs.CageLifts.Rules
import LeapsInBounds.Proofs.CageLifts.Case11_4_12
import LeapsInBounds.Proofs.CageRange_11_9

namespace LeapsInBounds.Proofs.CageLifts
open SimpleGraph LeapsInBounds.Proofs.CageWindow LeapsInBounds.Proofs.RegularWindow
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.CageWindowThree
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

theorem lower_11_9 : Cage.LowerBound 11 9 12236 := by
  refine lower_of_prior_odd 11 4 12 14 12234 12236 (by decide) (by omega)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) LeapsInBounds.Proofs.CageRange.lower_11_9
    fun e h1 h2 even m G _ h => ?_
  interval_cases e
  · exact exclude_11_4_12 h
  · exact absurd even (by decide)

end LeapsInBounds.Proofs.CageLifts
