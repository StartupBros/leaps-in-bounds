module

public import LeapsInBounds.Proofs.TernaryCoveringShellCG

/-! A shell-rounding bound for the ternary covering number of length 14
and radius 2. The four weights multiply the covering inequalities summed over
the shells of radii zero through three, respectively. -/

namespace LeapsInBounds.Proofs.TernaryCoveringShellBounds

open CoveringCode TernaryCoveringShellCG

/-- Rounding the weighted shell sum with weights 6, 1, 2, 3 and divisor 15
gives a lower bound of 12186 for every radius-two ternary covering in length 14. -/
public theorem lower_14_2 : LowerBound 3 14 2 12186 :=
  lowerBound_of_twoRoundCG3 (s₁ := 3) (s₂ := 0) (D₁ := 15) (D₂ := 1)
    (fun | 0 => 6 | 1 => 1 | 2 => 2 | 3 => 3 | _ => 0)
    (fun | 0 => 1 | _ => 0) (by decide) (by decide) (by decide +kernel)

end LeapsInBounds.Proofs.TernaryCoveringShellBounds
