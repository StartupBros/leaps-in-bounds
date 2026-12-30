import LeapsInBounds.Proofs.RamseyThreeSixAll
import LeapsInBounds.Proofs.RamseyFiveFew
import LeapsInBounds.Proofs.RamseyThreeSix355cBlocks1
import LeapsInBounds.Proofs.RamseyThreeSix355cBlocks2
import LeapsInBounds.Proofs.RamseyThreeSix355cBlocks3
import LeapsInBounds.Proofs.RamseyThreeSix355cBlocks4
import LeapsInBounds.Proofs.RamseyThreeSix355cReps1
import LeapsInBounds.Proofs.RamseyThreeSix355cReps2
import LeapsInBounds.Proofs.RamseyThreeSix355cReps3
import LeapsInBounds.Proofs.RamseyThreeSix355cReps4

/-! `R(3, 5, 5) ≤ 310` from six points (generated). -/

namespace LeapsInBounds.Proofs.RamseyPoints

open LeapsInBounds.Proofs.RamseyCounting

set_option maxRecDepth 1000000

all_blocks_six% c355c 3 5 5 310
all_reps_six% c355c 3 5 5

theorem c355c.good : Bound ![3, 5, 5] 310 :=
  six_good (U3_good (two := c355c.two) (show ∀ e ∈ twoFew, Good2 e from twoFew_good) (env := c355c.env) (show ∀ e ∈ few444, Good3 e from few444_good)) (by norm_num) covOk_all
    c355c.blocks c355c.reps

theorem six_upper_3_5_5_chain : ThreeColorRamsey.UpperBound 3 5 5 310 := toUpper3 c355c.good

end LeapsInBounds.Proofs.RamseyPoints
