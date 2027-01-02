import LeapsInBounds.Proofs.ThreeSteps.Improved
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.ThreeSteps
open Finset LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

/- The proposed upper bound for degree 6 excludes defects below 4. -/

theorem missing_6_0 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] : ¬ DefE G 6 3 0 :=
  no_defE_of_cert 10000000000
    [(-34678592111, -34678592106), (-4878119479, -4878119474), (29556711583, 29556711588)]
    ⟨100000, [0, 1, 0],
      [[41815, 0, 0, 0], [-4991, 0, 0, 0], [-9745, 0, 0, 0]], 81⟩
    ⟨100000, [0, -1, 0],
      [[-41278, 0, 0, 0], [4991, 0, 0, 0], [9745, 0, 0, 0]], -80⟩
    (by decide +kernel)

theorem missing_6_1 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] : ¬ DefE G 6 3 1 :=
  no_defE_of_cert 10000000000
    [(-35188166935, -34142135621), (-5857864379, -3906992726), (29095159659, 30000000002)]
    ⟨100000, [0, 1, 0],
      [[41513, 390, -141, 0], [-4993, 909, 0, 0], [-9773, -87, 0, 0]], 80⟩
    ⟨100000, [0, -1, 0],
      [[-40974, -390, -195, 0], [4993, -909, 0, 0], [9773, 87, 0, 0]], -79⟩
    (by decide +kernel)

theorem missing_6_2 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] : ¬ DefE G 6 3 2 :=
  no_defE_of_cert 10000000000
    [(-35674184183, -33574625366), (-6852202477, -2939008761), (28613192942, 30426827845)]
    ⟨100000, [0, 1, 0],
      [[41743, 408, 0, -12], [-4968, 922, -15, -3], [-9795, -87, -32, -2]], 80⟩
    ⟨100000, [0, -1, 0],
      [[-41383, -393, -28, -2], [4994, -916, 2, -3], [9802, 88, 29, 1]], -79⟩
    (by decide +kernel)

theorem missing_6_3 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] : ¬ DefE G 6 3 3 :=
  exclude_more 245 (by norm_num; exact six) 10000000000
    [(-36139342482, -32970705441), (-7868018153, -1968867792), (28108210271, 30838723597)]
    [ ⟨100000, [0, 1, 0],
      [[41962, 435, 0, -7], [-4921, 940, -14, -1], [-9810, -86, -34, -2]], 80⟩,
      ⟨100000, [0, -1, 0],
      [[-41142, -393, -26, -1], [4995, -923, 1, -3], [9831, 89, 29, 1]], -78⟩,
      ⟨100000, [1, 0, 0],
      [[24152, -404, -25, -1], [-12969, -399, -26, -2], [5281, 275, 19, 1]], 44⟩,
      ⟨100000, [-1, 0, 0],
      [[-23630, 421, 22, 0], [12985, 404, 22, 0], [-5276, -274, -20, -2]], -42⟩,
      ⟨100000, [0, 0, 1],
      [[34988, 19, 17, 0], [17934, -532, 17, -2], [4563, -182, 14, 0]], 62⟩,
      ⟨100000, [0, 0, -1],
      [[-34216, -13, 0, 1], [-17967, 526, -27, 1], [-4549, 185, -10, 1]], -60⟩,
      ⟨100000, [7, 6, 0],
      [[415142, -477, -16, -3], [-120753, 2748, -188, 5], [-22020, 1387, -40, 5]], 775⟩ ]
    (by decide +kernel)

theorem upper_6 : DegreeDiameter.UpperBound 6 3 183 := by
  have hsum : 4 ≤ ∑ j ∈ range 3, (6 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg 6 3 4 183 (by omega) (by omega) hsum (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact missing_6_0 (h.toDefE (by omega))
  · exact missing_6_1 (h.toDefE (by omega))
  · exact missing_6_2 (h.toDefE (by omega))
  · exact missing_6_3 (h.toDefE (by omega))

end LeapsInBounds.Proofs.ThreeSteps
