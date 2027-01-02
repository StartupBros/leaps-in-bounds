import LeapsInBounds.Proofs.CageLifts.Rules
import LeapsInBounds.Proofs.CageLifts.Case17_3_8
import LeapsInBounds.Proofs.CageLifts.Case17_3_10
import LeapsInBounds.Proofs.CageRange_17_7

namespace LeapsInBounds.Proofs.CageLifts
open SimpleGraph LeapsInBounds.Proofs.CageWindow LeapsInBounds.Proofs.RegularWindow
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.CageWindowThree
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

theorem lower_17_7 : Cage.LowerBound 17 7 4654 := by
  refine lower_of_prior_odd 17 3 8 12 4650 4654 (by decide) (by omega)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) LeapsInBounds.Proofs.CageRange.lower_17_7
    fun e h1 h2 even m G _ h => ?_
  interval_cases e
  · exact exclude_17_3_8 h
  · exact absurd even (by decide)
  · exact exclude_17_3_10 h
  · exact absurd even (by decide)

end LeapsInBounds.Proofs.CageLifts
