import LeapsInBounds.Proofs.ThreeSteps.Both
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.ThreeSteps
open Finset LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

/- The proposed upper bound for degree 12 excludes defects below 5. -/

theorem missing_12_0 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] : ¬ DefE G 12 3 0 :=
  no_defE_of_cert 10000000000
    [(-49765656870, -49765656865), (-4943827238, -4943827233), (44709484101, 44709484106)]
    ⟨100000, [0, 1, 0],
      [[46102, 0, 0, 0], [-2272, 0, 0, 0], [-4493, 0, 0, 0]], 742⟩
    ⟨100000, [0, -1, 0],
      [[-46040, 0, 0, 0], [2272, 0, 0, 0], [4493, 0, 0, 0]], -741⟩
    (by decide +kernel)

theorem missing_12_1 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] : ¬ DefE G 12 3 1 :=
  no_defE_of_cert 10000000000
    [(-50000000002, -49527643845), (-5393634039, -4494897425), (44494897425, 44921277887)]
    ⟨1000000, [0, 1, 0],
      [[460694, 922, -121, 0], [-22719, 1975, 0, 0], [-44945, -88, 0, 0]], 741⟩
    ⟨100000, [0, -1, 0],
      [[-46007, -92, -18, 0], [2272, -198, 0, 0], [4495, 9, 0, 0]], -740⟩
    (by decide +kernel)

theorem missing_12_2 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] : ¬ DefE G 12 3 2 :=
  no_defE_of_cert 10000000000
    [(-50230820644, -49285803136), (-5844570306, -4046596970), (44277417612, 45130373444)]
    ⟨100000, [0, 1, 0],
      [[46098, 94, 0, -2], [-2269, 198, -1, -1], [-4495, -9, -2, 0]], 741⟩
    ⟨1000000, [0, -1, 0],
      [[-460538, -923, -37, 0], [22720, -1977, 0, -1], [44958, 88, 13, 0]], -740⟩
    (by decide +kernel)

theorem missing_12_3 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] : ¬ DefE G 12 3 3 :=
  Transport.pair (by decide) 10000000000
    [(-50458256718, -49039965475), (-6296894823, -3598681663), (44056938379, 45336860300)]
    ⟨100000000, [0, 0, 1],
      [[30824063, 48014, -682, -142, 142], [11667851, -107488, 1754, -14], [2133148, -27962, 475, 0]], 487⟩
    ⟨1000000, [0, 0, -1],
      [[-307798, -465, 26, -26, 26], [-116677, 1078, -19, 0], [-21332, 279, -4, 0]], -486⟩
    (by decide +kernel)

theorem missing_12_4 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] : ¬ DefE G 12 3 4 :=
  Pairs.pair (by decide) 10000000000
    [(-50682437501, -48789948949), (-6750874256, -3150909385), (43833346884, 45540823207)]
    ⟨1000000, [0, 1, 0],
      [[460907, 924, 38, 1, 0, 13], [-22721, 1980, 0, 1], [-44983, -88, -13, 0]], 740⟩
    ⟨1000000, [0, -1, 0],
      [[-460473, -926, -19, -9, 9, 0], [22712, -1978, -2, 0], [44984, 89, 12, 0]], -739⟩
    (by decide +kernel)

theorem upper_12 : DegreeDiameter.UpperBound 12 3 1592 := by
  have hsum : 5 ≤ ∑ j ∈ range 3, (12 - 1) ^ j := by decide +kernel
  refine upper_of_no_reg 12 3 5 1592 (by omega) (by omega) hsum (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact missing_12_0 (h.toDefE (by omega))
  · exact missing_12_1 (h.toDefE (by omega))
  · exact missing_12_2 (h.toDefE (by omega))
  · exact missing_12_3 (h.toDefE (by omega))
  · exact missing_12_4 (h.toDefE (by omega))

end LeapsInBounds.Proofs.ThreeSteps
