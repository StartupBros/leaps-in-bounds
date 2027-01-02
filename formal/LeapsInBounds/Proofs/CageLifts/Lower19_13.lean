import LeapsInBounds.Proofs.CageLifts.Rules
import LeapsInBounds.Proofs.CageLifts.Case19_6_40
import LeapsInBounds.Proofs.CageLifts.Case19_6_42
import LeapsInBounds.Proofs.CageLifts.Case19_6_44
import LeapsInBounds.Proofs.CageLifts.Case19_6_46
import LeapsInBounds.Proofs.CageLifts.Case19_6_48
import LeapsInBounds.Proofs.CageLifts.Case19_6_50
import LeapsInBounds.Proofs.CageLifts.Case19_6_52
import LeapsInBounds.Proofs.CageLifts.Case19_6_54
import LeapsInBounds.Proofs.CageWalk_19_13

namespace LeapsInBounds.Proofs.CageLifts
open SimpleGraph LeapsInBounds.Proofs.CageWindow LeapsInBounds.Proofs.RegularWindow
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.CageWindowThree
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

theorem lower_19_13 : Cage.LowerBound 19 13 38013718 := by
  refine lower_of_prior_odd 19 6 40 56 38013702 38013718 (by decide) (by omega)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) LeapsInBounds.Proofs.CageWalk.lower_19_13
    fun e h1 h2 even m G _ h => ?_
  interval_cases e
  · exact exclude_19_6_40 h
  · exact absurd even (by decide)
  · exact exclude_19_6_42 h
  · exact absurd even (by decide)
  · exact exclude_19_6_44 h
  · exact absurd even (by decide)
  · exact exclude_19_6_46 h
  · exact absurd even (by decide)
  · exact exclude_19_6_48 h
  · exact absurd even (by decide)
  · exact exclude_19_6_50 h
  · exact absurd even (by decide)
  · exact exclude_19_6_52 h
  · exact absurd even (by decide)
  · exact exclude_19_6_54 h
  · exact absurd even (by decide)

end LeapsInBounds.Proofs.CageLifts
