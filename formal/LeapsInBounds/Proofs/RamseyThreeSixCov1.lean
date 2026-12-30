import LeapsInBounds.Proofs.RamseyThreeSixReps

/-! The orders of the colorings of six points, checked by the kernel, part 1 (generated). -/

namespace LeapsInBounds.Proofs.RamseyPoints

set_option maxRecDepth 100000
-- one after the other: each check takes up to 1 GB
set_option Elab.async false

theorem covOk0 : allFrom covOk 0 33 = true := by decide +kernel
theorem covOk33 : allFrom covOk 33 33 = true := by decide +kernel
theorem covOk66 : allFrom covOk 66 33 = true := by decide +kernel
theorem covOk99 : allFrom covOk 99 33 = true := by decide +kernel
theorem covOk132 : allFrom covOk 132 33 = true := by decide +kernel
theorem covOk165 : allFrom covOk 165 33 = true := by decide +kernel

end LeapsInBounds.Proofs.RamseyPoints
