import LeapsInBounds.Proofs.CageLifts.Rules
import LeapsInBounds.Proofs.CageLifts.Case20_4_15
import LeapsInBounds.Proofs.CageLifts.Case20_4_16
import LeapsInBounds.Proofs.CageLifts.Case20_4_17
import LeapsInBounds.Proofs.CageLifts.Case20_4_18
import LeapsInBounds.Proofs.CageLifts.Case20_4_19
import LeapsInBounds.Proofs.CageRange_20_9

namespace LeapsInBounds.Proofs.CageLifts
open SimpleGraph LeapsInBounds.Proofs.CageWindow LeapsInBounds.Proofs.RegularWindow
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.CageWindowThree
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

theorem lower_20_9 : Cage.LowerBound 20 9 144821 := by
  refine lower_of_prior 20 4 15 20 144816 144821
    (by decide +kernel) (by decide +kernel) (by decide +kernel) LeapsInBounds.Proofs.CageRange.lower_20_9
    fun e h1 h2 m G _ h => ?_
  interval_cases e
  · exact exclude_20_4_15 h
  · exact exclude_20_4_16 h
  · exact exclude_20_4_17 h
  · exact exclude_20_4_18 h
  · exact exclude_20_4_19 h

end LeapsInBounds.Proofs.CageLifts
