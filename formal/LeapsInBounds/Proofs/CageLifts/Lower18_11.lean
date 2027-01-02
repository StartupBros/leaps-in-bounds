import LeapsInBounds.Proofs.CageLifts.Rules
import LeapsInBounds.Proofs.CageLifts.Case18_5_26
import LeapsInBounds.Proofs.CageLifts.Case18_5_27
import LeapsInBounds.Proofs.CageLifts.Case18_5_28
import LeapsInBounds.Proofs.CageLifts.Case18_5_29
import LeapsInBounds.Proofs.CageLifts.Case18_5_30
import LeapsInBounds.Proofs.CageLifts.Case18_5_31
import LeapsInBounds.Proofs.CageLifts.Case18_5_32
import LeapsInBounds.Proofs.CageLifts.Case18_5_33
import LeapsInBounds.Proofs.CageRange_18_11

namespace LeapsInBounds.Proofs.CageLifts
open SimpleGraph LeapsInBounds.Proofs.CageWindow LeapsInBounds.Proofs.RegularWindow
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.CageWindowThree
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

theorem lower_18_11 : Cage.LowerBound 18 11 1597373 := by
  refine lower_of_prior 18 5 26 34 1597365 1597373
    (by decide +kernel) (by decide +kernel) (by decide +kernel) LeapsInBounds.Proofs.CageRange.lower_18_11
    fun e h1 h2 m G _ h => ?_
  interval_cases e
  · exact exclude_18_5_26 h
  · exact exclude_18_5_27 h
  · exact exclude_18_5_28 h
  · exact exclude_18_5_29 h
  · exact exclude_18_5_30 h
  · exact exclude_18_5_31 h
  · exact exclude_18_5_32 h
  · exact exclude_18_5_33 h

end LeapsInBounds.Proofs.CageLifts
