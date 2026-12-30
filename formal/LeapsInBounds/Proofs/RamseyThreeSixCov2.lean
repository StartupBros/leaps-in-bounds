import LeapsInBounds.Proofs.RamseyThreeSixReps

/-! The orders of the colorings of six points, checked by the kernel, part 2 (generated). -/

namespace LeapsInBounds.Proofs.RamseyPoints

set_option maxRecDepth 100000
-- one after the other: each check takes up to 1 GB
set_option Elab.async false

theorem covOk198 : allFrom covOk 198 33 = true := by decide +kernel
theorem covOk231 : allFrom covOk 231 33 = true := by decide +kernel
theorem covOk264 : allFrom covOk 264 33 = true := by decide +kernel
theorem covOk297 : allFrom covOk 297 33 = true := by decide +kernel
theorem covOk330 : allFrom covOk 330 33 = true := by decide +kernel
theorem covOk363 : allFrom covOk 363 33 = true := by decide +kernel

end LeapsInBounds.Proofs.RamseyPoints
