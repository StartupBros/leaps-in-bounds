import LeapsInBounds.Proofs.CageLifts.Rules
import LeapsInBounds.Proofs.CageLifts.Case16_4_16
import LeapsInBounds.Proofs.CageWalk_16_9

namespace LeapsInBounds.Proofs.CageLifts
open SimpleGraph LeapsInBounds.Proofs.CageWindow LeapsInBounds.Proofs.RegularWindow
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.CageWindowThree
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

theorem lower_16_9 : Cage.LowerBound 16 9 57874 := by
  refine lower_of_prior 16 4 16 17 57873 57874
    (by decide +kernel) (by decide +kernel) (by decide +kernel) LeapsInBounds.Proofs.CageWalk.lower_16_9
    fun e h1 h2 m G _ h => ?_
  interval_cases e
  · exact exclude_16_4_16 h

end LeapsInBounds.Proofs.CageLifts
