import LeapsInBounds.Proofs.ThreeSteps.Both
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.ThreeSteps
open Finset LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

/- The proposed upper bound for degree 13 excludes defects below 6. -/

theorem missing_13_0 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] : ¬ DefE G 13 3 0 :=
  no_defE_of_cert 10000000000
    [(-51834764192, -51834764187), (-4948459032, -4948459027), (46783223216, 46783223221)]
    ⟨100000, [0, 1, 0],
      [[46413, 0, 0, 0], [-2083, 0, 0, 0], [-4123, 0, 0, 0]], 954⟩
    ⟨100000, [0, -1, 0],
      [[-46365, 0, 0, 0], [2083, 0, 0, 0], [4123, 0, 0, 0]], -953⟩
    (by decide +kernel)

theorem missing_13_2 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] : ¬ DefE G 13 3 2 :=
  no_defE_of_cert 10000000000
    [(-52261556927, -51396187958), (-5774624756, -4125013653), (46386570578, 47170812716)]
    ⟨100000, [0, 1, 0],
      [[46410, 80, 0, -1], [-2081, 167, -1, 0], [-4124, -7, -1, 0]], 953⟩
    ⟨1000000, [0, -1, 0],
      [[-463754, -782, -29, 0], [20827, -1667, 0, 0], [41246, 68, 9, 0]], -952⟩
    (by decide +kernel)

theorem missing_13_4 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] : ¬ DefE G 13 3 4 :=
  Pairs.pair (by decide) 10000000000
    [(-52677375620, -50944915870), (-6604954045, -3302891919), (45980267537, 47549869917)]
    ⟨10000000, [0, 1, 0],
      [[4640522, 7837, 296, 3, 1, 96], [-208279, 16687, -3, 4], [-412640, -682, -89, 0]], 952⟩
    ⟨1000000, [0, -1, 0],
      [[-463694, -786, -16, -7, 7, 0], [20822, -1668, -1, 0], [41265, 69, 9, 0]], -951⟩
    (by decide +kernel)

theorem upper_13 : DegreeDiameter.UpperBound 13 3 2036 := by
  have hsum : 6 ≤ ∑ j ∈ range 3, (13 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg_odd 13 3 6 2036 (by decide) (by omega) (by omega) hsum (by decide +kernel)
    fun e he even m G _ h => ?_
  interval_cases e
  · exact missing_13_0 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact missing_13_2 (h.toDefE (by omega))
  · exact absurd even (by decide)
  · exact missing_13_4 (h.toDefE (by omega))
  · exact absurd even (by decide)

end LeapsInBounds.Proofs.ThreeSteps
