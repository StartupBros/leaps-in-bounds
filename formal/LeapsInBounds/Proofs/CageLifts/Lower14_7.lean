import LeapsInBounds.Proofs.CageLifts.Rules
import LeapsInBounds.Proofs.CageLifts.Case14_3_7
import LeapsInBounds.Proofs.CageLifts.Case14_3_8
import LeapsInBounds.Proofs.CageLifts.Case14_3_9
import LeapsInBounds.Proofs.CageLifts.Case14_3_10
import LeapsInBounds.Proofs.CageRange_14_7

namespace LeapsInBounds.Proofs.CageLifts
open SimpleGraph LeapsInBounds.Proofs.CageWindow LeapsInBounds.Proofs.RegularWindow
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.CageWindowThree
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

theorem lower_14_7 : Cage.LowerBound 14 7 2574 := by
  refine lower_of_prior 14 3 7 11 2570 2574
    (by decide +kernel) (by decide +kernel) (by decide +kernel) LeapsInBounds.Proofs.CageRange.lower_14_7
    fun e h1 h2 m G _ h => ?_
  interval_cases e
  · exact exclude_14_3_7 h
  · exact exclude_14_3_8 h
  · exact exclude_14_3_9 h
  · exact exclude_14_3_10 h

end LeapsInBounds.Proofs.CageLifts
