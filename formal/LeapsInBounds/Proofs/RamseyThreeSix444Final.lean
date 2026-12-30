import LeapsInBounds.Proofs.RamseyThreeSixAll
import LeapsInBounds.Proofs.RamseyFiveFew
import LeapsInBounds.Proofs.RamseyThreeSix444Blocks1
import LeapsInBounds.Proofs.RamseyThreeSix444Blocks2
import LeapsInBounds.Proofs.RamseyThreeSix444Blocks3
import LeapsInBounds.Proofs.RamseyThreeSix444Blocks4
import LeapsInBounds.Proofs.RamseyThreeSix444Reps1
import LeapsInBounds.Proofs.RamseyThreeSix444Reps2
import LeapsInBounds.Proofs.RamseyThreeSix444Reps3
import LeapsInBounds.Proofs.RamseyThreeSix444Reps4

/-! `R(4, 4, 4) ≤ 197` from six points (generated). -/

namespace LeapsInBounds.Proofs.RamseyPoints

open LeapsInBounds.Proofs.RamseyCounting

set_option maxRecDepth 1000000

all_blocks_six% c444 4 4 4 197
all_reps_six% c444 4 4 4

theorem c444.good : Bound ![4, 4, 4] 197 :=
  six_good (U3_good (two := c444.two) (show ∀ e ∈ twoFew, Good2 e from twoFew_good) (env := c444.env) (show ∀ e ∈ few344, Good3 e from few344_good)) (by norm_num) covOk_all
    c444.blocks c444.reps

theorem six_upper_4_4_4 : ThreeColorRamsey.UpperBound 4 4 4 197 := toUpper3 c444.good

end LeapsInBounds.Proofs.RamseyPoints
