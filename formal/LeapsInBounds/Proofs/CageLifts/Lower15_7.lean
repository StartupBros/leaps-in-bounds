import LeapsInBounds.Proofs.CageLifts.Rules
import LeapsInBounds.Proofs.CageLifts.Case15_3_6
import LeapsInBounds.Proofs.CageLifts.Case15_3_8
import LeapsInBounds.Proofs.CageRange_15_7

namespace LeapsInBounds.Proofs.CageLifts
open SimpleGraph LeapsInBounds.Proofs.CageWindow LeapsInBounds.Proofs.RegularWindow
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.CageWindowThree
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

theorem lower_15_7 : Cage.LowerBound 15 7 3176 := by
  refine lower_of_prior_odd 15 3 6 10 3172 3176 (by decide) (by omega)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) LeapsInBounds.Proofs.CageRange.lower_15_7
    fun e h1 h2 even m G _ h => ?_
  interval_cases e
  · exact exclude_15_3_6 h
  · exact absurd even (by decide)
  · exact exclude_15_3_8 h
  · exact absurd even (by decide)

end LeapsInBounds.Proofs.CageLifts
