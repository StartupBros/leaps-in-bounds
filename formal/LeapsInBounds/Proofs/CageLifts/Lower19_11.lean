import LeapsInBounds.Proofs.CageLifts.Rules
import LeapsInBounds.Proofs.CageLifts.Case19_5_38
import LeapsInBounds.Proofs.CageRange_19_11

namespace LeapsInBounds.Proofs.CageLifts
open SimpleGraph LeapsInBounds.Proofs.CageWindow LeapsInBounds.Proofs.RegularWindow
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.CageWindowThree
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

theorem lower_19_11 : Cage.LowerBound 19 11 2111910 := by
  refine lower_of_prior_odd 19 5 38 40 2111908 2111910 (by decide) (by omega)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) LeapsInBounds.Proofs.CageRange.lower_19_11
    fun e h1 h2 even m G _ h => ?_
  interval_cases e
  · exact exclude_19_5_38 h
  · exact absurd even (by decide)

end LeapsInBounds.Proofs.CageLifts
