import LeapsInBounds.Proofs.RamseyThreeSixAll
import LeapsInBounds.Proofs.RamseyFiveFew
import LeapsInBounds.Proofs.RamseyThreeSix355Blocks1
import LeapsInBounds.Proofs.RamseyThreeSix355Blocks2
import LeapsInBounds.Proofs.RamseyThreeSix355Blocks3
import LeapsInBounds.Proofs.RamseyThreeSix355Blocks4
import LeapsInBounds.Proofs.RamseyThreeSix355Reps1
import LeapsInBounds.Proofs.RamseyThreeSix355Reps2
import LeapsInBounds.Proofs.RamseyThreeSix355Reps3
import LeapsInBounds.Proofs.RamseyThreeSix355Reps4

/-! `R(3, 5, 5) ≤ 307` from six points (generated). -/

namespace LeapsInBounds.Proofs.RamseyPoints

open LeapsInBounds.Proofs.RamseyCounting

set_option maxRecDepth 1000000

all_blocks_six% c355 3 5 5 307
all_reps_six% c355 3 5 5

theorem c355.good : Bound ![3, 5, 5] 307 :=
  six_good (U3_good (two := c355.two) (show ∀ e ∈ twoFew, Good2 e from twoFew_good) (env := c355.env) (show ∀ e ∈ few444, Good3 e from few444_good)) (by norm_num) covOk_all
    c355.blocks c355.reps

theorem six_upper_3_5_5 : ThreeColorRamsey.UpperBound 3 5 5 307 := toUpper3 c355.good

end LeapsInBounds.Proofs.RamseyPoints
