import LeapsInBounds.Proofs.ThreeSteps.Both
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.ThreeSteps
open Finset LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

/- The proposed upper bound for degree 16 excludes defects below 5. -/

theorem missing_16_0 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] : ¬ DefE G 16 3 0 :=
  no_defE_of_cert 10000000000
    [(-57578375099, -57578375094), (-4958680487, -4958680482), (52537055578, 52537055583)]
    ⟨100000, [0, 1, 0],
      [[47116, 0, 0, 0], [-1666, 0, 0, 0], [-3305, 0, 0, 0]], 1825⟩
    ⟨100000, [0, -1, 0],
      [[-47091, 0, 0, 0], [1666, 0, 0, 0], [3305, 0, 0, 0]], -1824⟩
    (by decide +kernel)

theorem missing_16_1 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] : ¬ DefE G 16 3 1 :=
  no_defE_of_cert 10000000000
    [(-57750130874, -57404946066), (-5289402650, -4628310548), (52378441419, 52694348718)]
    ⟨10000000, [0, 1, 0],
      [[4710269, 5110, -464, 0], [-166634, 10749, 0, 0], [-330570, -352, 0, 0]], 1824⟩
    ⟨100000, [0, -1, 0],
      [[-47077, -51, -7, 0], [1666, -107, 0, 0], [3306, 4, 0, 0]], -1823⟩
    (by decide +kernel)

theorem missing_16_2 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] : ¬ DefE G 16 3 2 :=
  no_defE_of_cert 10000000000
    [(-57920255837, -57229799499), (-5620550209, -4298220444), (52218476278, 52850349711)]
    ⟨1000000, [0, 1, 0],
      [[471151, 519, 0, -8], [-16653, 1078, -5, -2], [-33059, -35, -4, 0]], 1824⟩
    ⟨1000000, [0, -1, 0],
      [[-470962, -511, -16, 0], [16663, -1075, 0, 0], [33061, 35, 4, 0]], -1823⟩
    (by decide +kernel)

theorem missing_16_3 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] : ¬ DefE G 16 3 3 :=
  exclude 10000000000
    [(-58088790690, -57052889153), (-5952197271, -3968338379), (52057129067, 53005086426)]
    [ ⟨1000000, [0, 1, 0],
      [[471274, 514, 0, 0], [-16632, 1076, -5, 0], [-33059, -35, -4, 0]], 1824⟩,
      ⟨1000000, [0, -1, 0],
      [[-470842, -511, -16, 0], [16664, -1076, 0, 0], [33064, 35, 4, 0]], -1822⟩,
      ⟨10000000, [1, 0, 0],
      [[2311568, -8919, -114, -1], [-821312, -4986, -60, -1], [172650, 1675, 22, 0]], 889⟩,
      ⟨1000000, [-1, 0, 0],
      [[-230988, 893, 3, 0], [82147, 499, 3, 0], [-17262, -167, -3, 0]], -887⟩,
      ⟨1000000, [0, 0, 1],
      [[297979, 380, -4, 0], [98795, -577, 6, 0], [15799, -132, 1, 0]], 1143⟩,
      ⟨10000000, [0, 0, -1],
      [[-2977641, -3797, 39, -3], [-987938, 5772, -62, 0], [-157991, 1322, -15, 0]], -1141⟩,
      ⟨10000000, [-1, -4, 0],
      [[-21153634, -11537, -516, -3], [1487853, -38036, 63, -5], [1149922, -263, 124, 0]], -8180⟩ ]
    (by decide +kernel)

theorem missing_16_4 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] : ¬ DefE G 16 3 4 :=
  Pairs.pair (by decide) 10000000000
    [(-58255774495, -56874166703), (-6284419047, -3638593014), (51894367506, 53158585752)]
    ⟨10000000, [0, 1, 0],
      [[4711153, 5116, 158, 1, 0, 49], [-166636, 10759, -1, 2], [-330680, -353, -36, 0]], 1823⟩
    ⟨1000000, [0, -1, 0],
      [[-470927, -513, -10, -3, 3, 0], [16662, -1076, 0, 0], [33068, 35, 4, 0]], -1822⟩
    (by decide +kernel)

theorem upper_16 : DegreeDiameter.UpperBound 16 3 3852 := by
  have hsum : 5 ≤ ∑ j ∈ range 3, (16 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg 16 3 5 3852 (by omega) (by omega) hsum (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact missing_16_0 (h.toDefE (by omega))
  · exact missing_16_1 (h.toDefE (by omega))
  · exact missing_16_2 (h.toDefE (by omega))
  · exact missing_16_3 (h.toDefE (by omega))
  · exact missing_16_4 (h.toDefE (by omega))

end LeapsInBounds.Proofs.ThreeSteps
