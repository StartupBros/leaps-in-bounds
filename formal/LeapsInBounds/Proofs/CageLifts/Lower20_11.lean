import LeapsInBounds.Proofs.CageLifts.Rules
import LeapsInBounds.Proofs.CageLifts.Case20_5_28
import LeapsInBounds.Proofs.CageLifts.Case20_5_29
import LeapsInBounds.Proofs.CageLifts.Case20_5_30
import LeapsInBounds.Proofs.CageLifts.Case20_5_31
import LeapsInBounds.Proofs.CageLifts.Case20_5_32
import LeapsInBounds.Proofs.CageRange_20_11

namespace LeapsInBounds.Proofs.CageLifts
open SimpleGraph LeapsInBounds.Proofs.CageWindow LeapsInBounds.Proofs.RegularWindow
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.CageWindowThree
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

theorem lower_20_11 : Cage.LowerBound 20 11 2751254 := by
  refine lower_of_prior 20 5 28 33 2751249 2751254
    (by decide +kernel) (by decide +kernel) (by decide +kernel) LeapsInBounds.Proofs.CageRange.lower_20_11
    fun e h1 h2 m G _ h => ?_
  interval_cases e
  · exact exclude_20_5_28 h
  · exact exclude_20_5_29 h
  · exact exclude_20_5_30 h
  · exact exclude_20_5_31 h
  · exact exclude_20_5_32 h

end LeapsInBounds.Proofs.CageLifts
