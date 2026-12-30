import LeapsInBounds.Proofs.RamseyThreeSixAll
import LeapsInBounds.Proofs.RamseyFiveFew
import LeapsInBounds.Proofs.RamseyThreeSix445Blocks1
import LeapsInBounds.Proofs.RamseyThreeSix445Blocks2
import LeapsInBounds.Proofs.RamseyThreeSix445Blocks3
import LeapsInBounds.Proofs.RamseyThreeSix445Blocks4
import LeapsInBounds.Proofs.RamseyThreeSix445Reps1
import LeapsInBounds.Proofs.RamseyThreeSix445Reps2
import LeapsInBounds.Proofs.RamseyThreeSix445Reps3
import LeapsInBounds.Proofs.RamseyThreeSix445Reps4

/-! `R(4, 4, 5) ≤ 414` from six points (generated). -/

namespace LeapsInBounds.Proofs.RamseyPoints

open LeapsInBounds.Proofs.RamseyCounting

set_option maxRecDepth 1000000

all_blocks_six% c445 4 4 5 414
all_reps_six% c445 4 4 5

theorem c445.good : Bound ![4, 4, 5] 414 :=
  six_good (U3_good (two := c445.two) (show ∀ e ∈ twoFew, Good2 e from twoFew_good) (env := c445.env) (show ∀ e ∈ few444, Good3 e from few444_good)) (by norm_num) covOk_all
    c445.blocks c445.reps

theorem six_upper_4_4_5 : ThreeColorRamsey.UpperBound 4 4 5 414 := toUpper3 c445.good

end LeapsInBounds.Proofs.RamseyPoints
