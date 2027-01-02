import LeapsInBounds.Proofs.CageLifts.Rules
import LeapsInBounds.Proofs.CageLifts.Case16_3_7
import LeapsInBounds.Proofs.CageLifts.Case16_3_8
import LeapsInBounds.Proofs.CageLifts.Case16_3_9
import LeapsInBounds.Proofs.CageLifts.Case16_3_10
import LeapsInBounds.Proofs.CageRange_16_7

namespace LeapsInBounds.Proofs.CageLifts
open SimpleGraph LeapsInBounds.Proofs.CageWindow LeapsInBounds.Proofs.RegularWindow
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.CageWindowThree
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

theorem lower_16_7 : Cage.LowerBound 16 7 3868 := by
  refine lower_of_prior 16 3 7 11 3864 3868
    (by decide +kernel) (by decide +kernel) (by decide +kernel) LeapsInBounds.Proofs.CageRange.lower_16_7
    fun e h1 h2 m G _ h => ?_
  interval_cases e
  · exact exclude_16_3_7 h
  · exact exclude_16_3_8 h
  · exact exclude_16_3_9 h
  · exact exclude_16_3_10 h

end LeapsInBounds.Proofs.CageLifts
