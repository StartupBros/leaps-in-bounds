import LeapsInBounds.Proofs.RamseyThreeSixAll
import LeapsInBounds.Proofs.RamseyFiveMixed
import LeapsInBounds.Proofs.RamseyThreeSix666Blocks1
import LeapsInBounds.Proofs.RamseyThreeSix666Blocks2
import LeapsInBounds.Proofs.RamseyThreeSix666Blocks3
import LeapsInBounds.Proofs.RamseyThreeSix666Blocks4
import LeapsInBounds.Proofs.RamseyThreeSix666Reps1
import LeapsInBounds.Proofs.RamseyThreeSix666Reps2
import LeapsInBounds.Proofs.RamseyThreeSix666Reps3
import LeapsInBounds.Proofs.RamseyThreeSix666Reps4

/-! `R(6, 6, 6) ≤ 58716` from six points (generated). -/

namespace LeapsInBounds.Proofs.RamseyPoints

open LeapsInBounds.Proofs.RamseyCounting

set_option maxRecDepth 1000000

all_blocks_six% c666 6 6 6 58716
all_reps_six% c666 6 6 6

theorem c666.good : Bound ![6, 6, 6] 58716 :=
  six_good (U3_good (two := c666.two) (show ∀ e ∈ twoLow, Good2 e from twoLow_good) (env := c666.env) (show ∀ e ∈ small3_566, Good3 e from small3_566_good)) (by norm_num) covOk_all
    c666.blocks c666.reps

theorem six_upper_6_6_6 : ThreeColorRamsey.UpperBound 6 6 6 58716 := toUpper3 c666.good

end LeapsInBounds.Proofs.RamseyPoints
