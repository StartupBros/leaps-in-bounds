import LeapsInBounds.Proofs.RamseyThreeSixReps

/-! The orders of the colorings of six points, checked by the kernel, part 4 (generated). -/

namespace LeapsInBounds.Proofs.RamseyPoints

set_option maxRecDepth 100000
-- one after the other: each check takes up to 1 GB
set_option Elab.async false

theorem covOk594 : allFrom covOk 594 33 = true := by decide +kernel
theorem covOk627 : allFrom covOk 627 33 = true := by decide +kernel
theorem covOk660 : allFrom covOk 660 33 = true := by decide +kernel
theorem covOk693 : allFrom covOk 693 33 = true := by decide +kernel
theorem covOk726 : allFrom covOk 726 33 = true := by decide +kernel
theorem covOk759 : allFrom covOk 759 33 = true := by decide +kernel

end LeapsInBounds.Proofs.RamseyPoints
