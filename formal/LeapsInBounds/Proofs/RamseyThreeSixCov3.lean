import LeapsInBounds.Proofs.RamseyThreeSixReps

/-! The orders of the colorings of six points, checked by the kernel, part 3 (generated). -/

namespace LeapsInBounds.Proofs.RamseyPoints

set_option maxRecDepth 100000
-- one after the other: each check takes up to 1 GB
set_option Elab.async false

theorem covOk396 : allFrom covOk 396 33 = true := by decide +kernel
theorem covOk429 : allFrom covOk 429 33 = true := by decide +kernel
theorem covOk462 : allFrom covOk 462 33 = true := by decide +kernel
theorem covOk495 : allFrom covOk 495 33 = true := by decide +kernel
theorem covOk528 : allFrom covOk 528 33 = true := by decide +kernel
theorem covOk561 : allFrom covOk 561 33 = true := by decide +kernel

end LeapsInBounds.Proofs.RamseyPoints
