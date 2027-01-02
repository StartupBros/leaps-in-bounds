import LeapsInBounds.Proofs.CageLifts.Rules
import LeapsInBounds.Proofs.CageLifts.Case8_5_10
import LeapsInBounds.Proofs.CageLifts.Case8_5_11
import LeapsInBounds.Proofs.CageLifts.Case8_5_12
import LeapsInBounds.Proofs.CageLifts.Case8_5_13
import LeapsInBounds.Proofs.CageLifts.Case8_5_14
import LeapsInBounds.Proofs.CageLifts.Case8_5_15
import LeapsInBounds.Proofs.CageLifts.Case8_5_16
import LeapsInBounds.Proofs.CageRange_8_11

namespace LeapsInBounds.Proofs.CageLifts
open SimpleGraph LeapsInBounds.Proofs.CageWindow LeapsInBounds.Proofs.RegularWindow
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.CageWindowThree
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

theorem lower_8_11 : Cage.LowerBound 8 11 22426 := by
  refine lower_of_prior 8 5 10 17 22419 22426
    (by decide +kernel) (by decide +kernel) (by decide +kernel) LeapsInBounds.Proofs.CageRange.lower_8_11
    fun e h1 h2 m G _ h => ?_
  interval_cases e
  · exact exclude_8_5_10 h
  · exact exclude_8_5_11 h
  · exact exclude_8_5_12 h
  · exact exclude_8_5_13 h
  · exact exclude_8_5_14 h
  · exact exclude_8_5_15 h
  · exact exclude_8_5_16 h

end LeapsInBounds.Proofs.CageLifts
