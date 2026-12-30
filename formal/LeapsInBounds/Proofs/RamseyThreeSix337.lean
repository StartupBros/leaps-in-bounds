import LeapsInBounds.Proofs.RamseyThreeSix336Final

/-! `R(3, 3, 7) ≤ 134` from `R(3, 3, 6) ≤ 85` by the neighborhood recursion. -/

namespace LeapsInBounds.Proofs.RamseyPoints

open LeapsInBounds.Proofs.RamseyCounting

theorem six_upper_3_3_7 : ThreeColorRamsey.UpperBound 3 3 7 134 :=
  toUpper3 (recOk3_good twoLow_good (env := (3, 3, 6, 85) :: small3_355)
    (good_cons3 small3_355_good c336.good) (e := (3, 3, 7, 134)) (by decide +kernel))

end LeapsInBounds.Proofs.RamseyPoints
