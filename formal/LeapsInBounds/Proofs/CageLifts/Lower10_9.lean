import LeapsInBounds.Proofs.CageLifts.Rules
import LeapsInBounds.Proofs.CageLifts.Case10_4_10
import LeapsInBounds.Proofs.CageRange_10_9

namespace LeapsInBounds.Proofs.CageLifts
open SimpleGraph LeapsInBounds.Proofs.CageWindow LeapsInBounds.Proofs.RegularWindow
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.CageWindowThree
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

theorem lower_10_9 : Cage.LowerBound 10 9 8212 := by
  refine lower_of_prior 10 4 10 11 8211 8212
    (by decide +kernel) (by decide +kernel) (by decide +kernel) LeapsInBounds.Proofs.CageRange.lower_10_9
    fun e h1 h2 m G _ h => ?_
  interval_cases e
  · exact exclude_10_4_10 h

end LeapsInBounds.Proofs.CageLifts
