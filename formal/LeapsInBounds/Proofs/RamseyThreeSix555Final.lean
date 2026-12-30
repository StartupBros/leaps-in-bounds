import LeapsInBounds.Proofs.RamseyThreeSixAll
import LeapsInBounds.Proofs.RamseyThreeSix455Final
import LeapsInBounds.Proofs.RamseyThreeSix555Blocks1
import LeapsInBounds.Proofs.RamseyThreeSix555Blocks2
import LeapsInBounds.Proofs.RamseyThreeSix555Blocks3
import LeapsInBounds.Proofs.RamseyThreeSix555Blocks4
import LeapsInBounds.Proofs.RamseyThreeSix555Reps1
import LeapsInBounds.Proofs.RamseyThreeSix555Reps2
import LeapsInBounds.Proofs.RamseyThreeSix555Reps3
import LeapsInBounds.Proofs.RamseyThreeSix555Reps4

/-! `R(5, 5, 5) ≤ 3012` from six points (generated). -/

namespace LeapsInBounds.Proofs.RamseyPoints

open LeapsInBounds.Proofs.RamseyCounting

set_option maxRecDepth 1000000

all_blocks_six% c555 5 5 5 3012
all_reps_six% c555 5 5 5

theorem c555.good : Bound ![5, 5, 5] 3012 :=
  six_good (U3_good (two := c555.two) (show ∀ e ∈ twoFew, Good2 e from twoFew_good) (env := c555.env) (show ∀ e ∈ (4, 5, 5, 1053) :: (4, 4, 5, 414) :: (3, 5, 5, 310) :: few444, Good3 e from good_cons3 (good_cons3 (good_cons3 few444_good c355c.good) c445.good) c455.good)) (by norm_num) covOk_all
    c555.blocks c555.reps

theorem six_upper_5_5_5 : ThreeColorRamsey.UpperBound 5 5 5 3012 := toUpper3 c555.good

end LeapsInBounds.Proofs.RamseyPoints
