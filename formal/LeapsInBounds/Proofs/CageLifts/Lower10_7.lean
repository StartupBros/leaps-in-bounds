import LeapsInBounds.Proofs.CageLifts.Rules
import LeapsInBounds.Proofs.CageLifts.Case10_3_0
import LeapsInBounds.Proofs.CageLifts.Case10_3_1
import LeapsInBounds.Proofs.CageLifts.Case10_3_2
import LeapsInBounds.Proofs.CageLifts.Case10_3_3
import LeapsInBounds.Proofs.CageLifts.Case10_3_4
import LeapsInBounds.Proofs.CageLifts.Case10_3_5
import LeapsInBounds.Proofs.MooreBound

namespace LeapsInBounds.Proofs.CageLifts
open SimpleGraph LeapsInBounds.Proofs.CageWindow LeapsInBounds.Proofs.RegularWindow
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.CageWindowThree
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

theorem lower_10_7 : Cage.LowerBound 10 7 917 := by
  refine lower_of_prior 10 3 0 6 911 917
    (by decide +kernel) (by decide +kernel) (by decide +kernel) LeapsInBounds.Proofs.MooreBound.lower_10_7
    fun e h1 h2 m G _ h => ?_
  interval_cases e
  · exact exclude_10_3_0 h
  · exact exclude_10_3_1 h
  · exact exclude_10_3_2 h
  · exact exclude_10_3_3 h
  · exact exclude_10_3_4 h
  · exact exclude_10_3_5 h

end LeapsInBounds.Proofs.CageLifts
