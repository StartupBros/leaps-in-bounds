import LeapsInBounds.Proofs.CageLifts.Rules
import LeapsInBounds.Proofs.CageLifts.Case19_4_18
import LeapsInBounds.Proofs.CageLifts.Case19_4_20
import LeapsInBounds.Proofs.CageRange_19_9

namespace LeapsInBounds.Proofs.CageLifts
open SimpleGraph LeapsInBounds.Proofs.CageWindow LeapsInBounds.Proofs.RegularWindow
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.CageWindowThree
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

theorem lower_19_9 : Cage.LowerBound 19 9 117348 := by
  refine lower_of_prior_odd 19 4 18 22 117344 117348 (by decide) (by omega)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) LeapsInBounds.Proofs.CageRange.lower_19_9
    fun e h1 h2 even m G _ h => ?_
  interval_cases e
  · exact exclude_19_4_18 h
  · exact absurd even (by decide)
  · exact exclude_19_4_20 h
  · exact absurd even (by decide)

end LeapsInBounds.Proofs.CageLifts
