import LeapsInBounds.Proofs.CageLifts.Rules
import LeapsInBounds.Proofs.CageLifts.Case12_5_21
import LeapsInBounds.Proofs.CageLifts.Case12_5_22
import LeapsInBounds.Proofs.CageRange_12_11

namespace LeapsInBounds.Proofs.CageLifts
open SimpleGraph LeapsInBounds.Proofs.CageWindow LeapsInBounds.Proofs.RegularWindow
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.CageWindowThree
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

theorem lower_12_11 : Cage.LowerBound 12 11 193284 := by
  refine lower_of_prior 12 5 21 23 193282 193284
    (by decide +kernel) (by decide +kernel) (by decide +kernel) LeapsInBounds.Proofs.CageRange.lower_12_11
    fun e h1 h2 m G _ h => ?_
  interval_cases e
  · exact exclude_12_5_21 h
  · exact exclude_12_5_22 h

end LeapsInBounds.Proofs.CageLifts
