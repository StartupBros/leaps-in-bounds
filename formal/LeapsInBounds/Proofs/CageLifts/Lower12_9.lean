import LeapsInBounds.Proofs.CageLifts.Rules
import LeapsInBounds.Proofs.CageLifts.Case12_4_8
import LeapsInBounds.Proofs.CageLifts.Case12_4_9
import LeapsInBounds.Proofs.CageLifts.Case12_4_10
import LeapsInBounds.Proofs.CageLifts.Case12_4_11
import LeapsInBounds.Proofs.CageRange_12_9

namespace LeapsInBounds.Proofs.CageLifts
open SimpleGraph LeapsInBounds.Proofs.CageWindow LeapsInBounds.Proofs.RegularWindow
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.CageWindowThree
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

theorem lower_12_9 : Cage.LowerBound 12 9 17581 := by
  refine lower_of_prior 12 4 8 12 17577 17581
    (by decide +kernel) (by decide +kernel) (by decide +kernel) LeapsInBounds.Proofs.CageRange.lower_12_9
    fun e h1 h2 m G _ h => ?_
  interval_cases e
  · exact exclude_12_4_8 h
  · exact exclude_12_4_9 h
  · exact exclude_12_4_10 h
  · exact exclude_12_4_11 h

end LeapsInBounds.Proofs.CageLifts
