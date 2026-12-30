import LeapsInBounds.Proofs.RamseyThreeSixAll
import LeapsInBounds.Proofs.RamseyThreeSix355cFinal
import LeapsInBounds.Proofs.RamseyThreeSix445Final
import LeapsInBounds.Proofs.RamseyThreeSix455Blocks1
import LeapsInBounds.Proofs.RamseyThreeSix455Blocks2
import LeapsInBounds.Proofs.RamseyThreeSix455Blocks3
import LeapsInBounds.Proofs.RamseyThreeSix455Blocks4
import LeapsInBounds.Proofs.RamseyThreeSix455Reps1
import LeapsInBounds.Proofs.RamseyThreeSix455Reps2
import LeapsInBounds.Proofs.RamseyThreeSix455Reps3
import LeapsInBounds.Proofs.RamseyThreeSix455Reps4

/-! `R(4, 5, 5) ≤ 1053` from six points (generated). -/

namespace LeapsInBounds.Proofs.RamseyPoints

open LeapsInBounds.Proofs.RamseyCounting

set_option maxRecDepth 1000000

all_blocks_six% c455 4 5 5 1053
all_reps_six% c455 4 5 5

theorem c455.good : Bound ![4, 5, 5] 1053 :=
  six_good (U3_good (two := c455.two) (show ∀ e ∈ twoFew, Good2 e from twoFew_good) (env := c455.env) (show ∀ e ∈ (4, 4, 5, 414) :: (3, 5, 5, 310) :: few444, Good3 e from good_cons3 (good_cons3 few444_good c355c.good) c445.good)) (by norm_num) covOk_all
    c455.blocks c455.reps

theorem six_upper_4_5_5 : ThreeColorRamsey.UpperBound 4 5 5 1053 := toUpper3 c455.good

end LeapsInBounds.Proofs.RamseyPoints
