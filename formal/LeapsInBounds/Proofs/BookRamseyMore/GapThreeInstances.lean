module

public import LeapsInBounds.Statements.BookRamsey
import all LeapsInBounds.Proofs.BookRamseyGap34
import Mathlib.Tactic

/-! Two direct specializations of NeoKazuya's nonsquare obstruction.
Importing the full module leaves the upstream theorem and its visibility intact. -/
public section
namespace LeapsInBounds.Proofs.BookRamseyMore
open LeapsInBounds.BookRamsey
open LeapsInBounds.Proofs.BookRamseyGap34

theorem upper_9_12 : UpperBound 9 12 43 :=
  upperBound_sub_three 12 (by decide) (by
    rintro ⟨j,hj⟩
    by_cases h : j ≤ 3
    · have := Nat.mul_self_le_mul_self h; omega
    · have := Nat.mul_self_le_mul_self (show 4 ≤ j by omega); omega)

theorem upper_10_13 : UpperBound 10 13 47 :=
  upperBound_sub_three 13 (by decide) (by
    rintro ⟨j,hj⟩
    by_cases h : j ≤ 3
    · have := Nat.mul_self_le_mul_self h; omega
    · have := Nat.mul_self_le_mul_self (show 4 ≤ j by omega); omega)

end LeapsInBounds.Proofs.BookRamseyMore
end
