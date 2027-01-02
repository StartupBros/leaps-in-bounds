import LeapsInBounds.Proofs.CageLifts.Rules
import LeapsInBounds.Proofs.CageLifts.Case18_3_8
import LeapsInBounds.Proofs.CageLifts.Case18_3_9
import LeapsInBounds.Proofs.CageLifts.Case18_3_10
import LeapsInBounds.Proofs.CageLifts.Case18_3_11
import LeapsInBounds.Proofs.CageRange_18_7

namespace LeapsInBounds.Proofs.CageLifts
open SimpleGraph LeapsInBounds.Proofs.CageWindow LeapsInBounds.Proofs.RegularWindow
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.CageWindowThree
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

theorem lower_18_7 : Cage.LowerBound 18 7 5539 := by
  refine lower_of_prior 18 3 8 12 5535 5539
    (by decide +kernel) (by decide +kernel) (by decide +kernel) LeapsInBounds.Proofs.CageRange.lower_18_7
    fun e h1 h2 m G _ h => ?_
  interval_cases e
  · exact exclude_18_3_8 h
  · exact exclude_18_3_9 h
  · exact exclude_18_3_10 h
  · exact exclude_18_3_11 h

end LeapsInBounds.Proofs.CageLifts
