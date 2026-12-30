import LeapsInBounds.Proofs.RamseyThreeSixAll
import LeapsInBounds.Proofs.RamseyFiveDiag
import LeapsInBounds.Proofs.RamseyThreeSix336Blocks1
import LeapsInBounds.Proofs.RamseyThreeSix336Blocks2
import LeapsInBounds.Proofs.RamseyThreeSix336Blocks3
import LeapsInBounds.Proofs.RamseyThreeSix336Blocks4
import LeapsInBounds.Proofs.RamseyThreeSix336Reps1
import LeapsInBounds.Proofs.RamseyThreeSix336Reps2
import LeapsInBounds.Proofs.RamseyThreeSix336Reps3
import LeapsInBounds.Proofs.RamseyThreeSix336Reps4

/-! `R(3, 3, 6) ≤ 85` from six points (generated). -/

namespace LeapsInBounds.Proofs.RamseyPoints

open LeapsInBounds.Proofs.RamseyCounting

set_option maxRecDepth 1000000

all_blocks_six% c336 3 3 6 85
all_reps_six% c336 3 3 6

theorem c336.good : Bound ![3, 3, 6] 85 :=
  six_good (U3_good (two := c336.two) (show ∀ e ∈ twoLow, Good2 e from twoLow_good) (env := c336.env) (show ∀ e ∈ small3_355, Good3 e from small3_355_good)) (by norm_num) covOk_all
    c336.blocks c336.reps

theorem six_upper_3_3_6 : ThreeColorRamsey.UpperBound 3 3 6 85 := toUpper3 c336.good

end LeapsInBounds.Proofs.RamseyPoints
