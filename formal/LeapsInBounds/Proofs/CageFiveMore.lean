module

public import LeapsInBounds.Statements.Cage
import LeapsInBounds.Proofs.CageFiveTree
import LeapsInBounds.Proofs.CageBrown
import LeapsInBounds.Proofs.CageMooreDiameter
import Mathlib.Tactic

/-!
# Girth 5: excess up to 3, 4 or 5

`n(k, 5) ≥ 105, 128, 201, 232, 296, 368, 407` for `k = 10, 11, 14, 15, 17, 19, 20`. The orders `k² + 1` and
`k² + 2` are excluded by the bounds for diameter 2 and by `CageBrown`. Each order `k² + 1 + e`, `e ≥ 2`, of
the right parity is excluded by two certificates of `CageFiveCount`: the number of eigenvalues of `A`
above `-1/2` would lie strictly between two consecutive integers.
-/

namespace LeapsInBounds.Proofs.CageFiveMore

open SimpleGraph Finset LeapsInBounds.Proofs.CageWindow LeapsInBounds.Proofs.CageFiveCount

/-- Orders up to `d² + 2`: the bounds for diameter 2, and Brown's theorem. -/
theorem start (d u : ℕ) (hd : 3 ≤ d) (upper : DegreeDiameter.UpperBound d 2 u) (strict : u < d ^ 2 + 1) :
    Cage.LowerBound d 5 (d ^ 2 + 3) := by
  intro n hn G hG
  by_cases h1 : n < d ^ 2 + 1 + 1
  · refine CageMooreDiameter.lower_of_diameter (k := 2) (m := d ^ 2 + 1) ?_ upper strict n h1 G hG
    rcases d with _ | d
    · omega
    · simp only [sum_range_succ, sum_range_zero, Nat.add_sub_cancel]; ring
  · exact CageBrown.no_excess_one hd (by omega) G hG

theorem ok_10_2 : allOk 10 2 2 10000000 21925822 28541022
    ⟨100000000000, 58215890146, 444206504, 37035837, 3189875, 16438769042, 888849405, 74512868, 6611545,
    0, 0⟩
    ⟨100000000000, -58232349509, -416340222, -49640536, -18080520, -16435976784, -901528510, -68550022, 0,
    68550022, 0⟩ 57 = true := by
  decide +kernel

theorem no_10_2 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : Excess G 10 2 2) : False :=
  no_excess_of_certs h 2 (tau_any h) ok_10_2

theorem ok_10_3 : allOk 10 3 6 10000000 19999998 30000002
    ⟨100000000000, 58212308536, 445012165, 34301856, 2508664, 16437792488, 889674994, 76588494, 6610872,
    0, 0⟩
    ⟨100000000000, -58221746049, -430979449, -76928103, -17714022, -16439383628, -895273366, -59127862, 0,
    59127862, 0⟩ 58 = true := by
  decide +kernel

theorem no_10_3 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : Excess G 10 2 3) : False :=
  no_excess_of_certs h 6 (tau_any h) ok_10_3

/-- `n(10, 5) ≥ 105`. -/
public theorem lower_10_5 : Cage.LowerBound 10 5 105 := by
  have a2 : Cage.LowerBound 10 5 103 := start 10 _ (by norm_num) DegreeDiameterSmallDefect.upper_10_two (by norm_num)
  have a3 : Cage.LowerBound 10 5 104 := next 10 2 103 (by norm_num) (by norm_num) a2
    fun G _ h => no_10_2 G h
  exact next 10 3 104 (by norm_num) (by norm_num) a3
    fun G _ h => no_10_3 G h

theorem ok_11_2 : allOk 11 2 2 10000000 23722811 30000002
    ⟨100000000000, 57806087576, 380873806, 28462037, 2203849, 15616686781, 761967500, 57273945, 4587673,
    0, 0⟩
    ⟨100000000000, -57818480152, -359088669, -37405697, -13380152, -15614379146, -771090310, -53378940, 0,
    53378940, 0⟩ 69 = true := by
  decide +kernel

theorem no_11_2 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : Excess G 11 2 2) : False :=
  no_excess_of_certs h 2 (tau_any h) ok_11_2

theorem ok_11_4 : allOk 11 4 6 10000000 19999998 32749175
    ⟨100000000000, 57800610918, 382379136, 23420235, 1203049, 15615266111, 763351751, 60296674, 4591728,
    0, 0⟩
    ⟨100000000000, -57820396315, -369539745, -65973026, -12111183, -15618150286, -773758853, -45138043, 0,
    12111183, 33026861⟩ 70 = true := by
  decide +kernel

theorem no_11_4 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : Excess G 11 2 4) : False :=
  no_excess_of_certs h 6 (by exact_mod_cast tau_four h) ok_11_4

/-- `n(11, 5) ≥ 128`. -/
public theorem lower_11_5 : Cage.LowerBound 11 5 128 := by
  have a2 : Cage.LowerBound 11 5 124 := start 11 _ (by norm_num) DegreeDiameterSmallDefect.upper_11_two (by norm_num)
  have b2 : Cage.LowerBound 11 5 125 := next 11 2 124 (by norm_num) (by norm_num) a2
    fun G _ h => no_11_2 G h
  have a4 : Cage.LowerBound 11 5 126 :=
    CageMooreDiameter.round_odd (by decide) (by decide) b2
  have b4 : Cage.LowerBound 11 5 127 := next 11 4 126 (by norm_num) (by norm_num) a4
    fun G _ h => no_11_4 G h
  exact CageMooreDiameter.round_odd (by decide) (by decide) b4

theorem ok_14_2 : allOk 14 2 2 10000000 28541017 34051251
    ⟨100000000000, 56867008508, 259124245, 14901665, 926991, 13735816769, 518361559, 29831378, 1866061,
    0, 0⟩
    ⟨100000000000, -56873423646, -247762448, -18536052, -6271574, -13734584320, -522382348, -28467092, 0,
    28467092, 0⟩ 110 = true := by
  decide +kernel

theorem no_14_2 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : Excess G 14 2 2) : False :=
  no_excess_of_certs h 2 (tau_any h) ok_14_2

theorem ok_14_3 : allOk 14 3 6 10000000 27015619 35311291
    ⟨100000000000, 56865818289, 259242764, 14384216, 825732, 13735534046, 518474727, 30263769, 1867956,
    0, 0⟩
    ⟨100000000000, -56869917337, -250279221, -27686569, -6166475, -13735559370, -521602187, -25857850, 0,
    25857850, 0⟩ 111 = true := by
  decide +kernel

theorem no_14_3 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : Excess G 14 2 3) : False :=
  no_excess_of_certs h 6 (tau_any h) ok_14_3

/-- `n(14, 5) ≥ 201`. -/
public theorem lower_14_5 : Cage.LowerBound 14 5 201 := by
  have a2 : Cage.LowerBound 14 5 199 := start 14 _ (by norm_num) DegreeDiameterModFive.upper_14_2 (by norm_num)
  have a3 : Cage.LowerBound 14 5 200 := next 14 2 199 (by norm_num) (by norm_num) a2
    fun G _ h => no_14_2 G h
  exact next 14 3 200 (by norm_num) (by norm_num) a3
    fun G _ h => no_14_3 G h

theorem ok_15_2 : allOk 15 2 2 10000000 29999998 35311291
    ⟨100000000000, 56621885136, 232389644, 12402395, 695948, 13245147935, 464768916, 24814934, 1440122,
    0, 0⟩
    ⟨100000000000, -56626991545, -223033802, -15354280, -5072481, -13244166792, -467879000, -23766167, 0,
    23766167, 0⟩ 126 = true := by
  decide +kernel

theorem no_15_2 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : Excess G 15 2 2) : False :=
  no_excess_of_certs h 2 (tau_any h) ok_15_2

theorem ok_15_4 : allOk 15 4 6 10000000 27015619 37720021
    ⟨100000000000, 56620046173, 232487615, 11217439, 562838, 13244727919, 464986531, 25515668, 1449845,
    0, 0⟩
    ⟨100000000000, -56648571398, -254995520, -23680495, 0, -13250480611, -474041590, -23897729, 0,
    0, 23897729⟩ 127 = true := by
  decide +kernel

theorem no_15_4 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : Excess G 15 2 4) : False :=
  no_excess_of_certs h 6 (by exact_mod_cast tau_four h) ok_15_4

/-- `n(15, 5) ≥ 232`. -/
public theorem lower_15_5 : Cage.LowerBound 15 5 232 := by
  have a2 : Cage.LowerBound 15 5 228 := start 15 _ (by norm_num) DegreeDiameterSmallDefect.upper_15_two (by norm_num)
  have b2 : Cage.LowerBound 15 5 229 := next 15 2 228 (by norm_num) (by norm_num) a2
    fun G _ h => no_15_2 G h
  have a4 : Cage.LowerBound 15 5 230 :=
    CageMooreDiameter.round_odd (by decide) (by decide) b2
  have b4 : Cage.LowerBound 15 5 231 := next 15 4 230 (by norm_num) (by norm_num) a4
    fun G _ h => no_15_4 G h
  exact CageMooreDiameter.round_odd (by decide) (by decide) b4

theorem ok_17_2 : allOk 17 2 2 10000000 32749170 37720021
    ⟨100000000000, 56201238834, 190836916, 8917786, 440182, 12403370136, 381653495, 17813643, 908576,
    0, 0⟩
    ⟨100000000000, -56205123366, -183939788, -10619594, -3454543, -12402608609, -383742829, -17247942, 0,
    17247942, 0⟩ 161 = true := by
  decide +kernel

theorem no_17_2 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : Excess G 17 2 2) : False :=
  no_excess_of_certs h 2 (tau_any h) ok_17_2

theorem ok_17_4 : allOk 17 4 6 10000000 29999998 40000002
    ⟨100000000000, 56200118524, 190902952, 8223185, 372227, 12403125656, 381755597, 18199760, 913175,
    0, 0⟩
    ⟨100000000000, -56219063772, -205065841, -16388035, 0, -12406591700, -387579522, -17245124, 0,
    0, 17245124⟩ 162 = true := by
  decide +kernel

theorem no_17_4 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : Excess G 17 2 4) : False :=
  no_excess_of_certs h 6 (by exact_mod_cast tau_four h) ok_17_4

/-- `n(17, 5) ≥ 296`. -/
public theorem lower_17_5 : Cage.LowerBound 17 5 296 := by
  have a2 : Cage.LowerBound 17 5 292 := start 17 _ (by norm_num) DegreeDiameterSmallDefect.upper_17_two (by norm_num)
  have b2 : Cage.LowerBound 17 5 293 := next 17 2 292 (by norm_num) (by norm_num) a2
    fun G _ h => no_17_2 G h
  have a4 : Cage.LowerBound 17 5 294 :=
    CageMooreDiameter.round_odd (by decide) (by decide) b2
  have b4 : Cage.LowerBound 17 5 295 := next 17 4 294 (by norm_num) (by norm_num) a4
    fun G _ h => no_17_4 G h
  exact CageMooreDiameter.round_odd (by decide) (by decide) b4

theorem ok_19_2 : allOk 19 2 2 10000000 35311286 40000002
    ⟨100000000000, 55851729429, 160322676, 6659438, 302188, 11704051939, 320662203, 13296672, 606122,
    0, 0⟩
    ⟨100000000000, -55854519272, -155409063, -7842958, -2436105, -11703534592, -322068764, -12928512, 0,
    12928512, 0⟩ 200 = true := by
  decide +kernel

theorem no_19_2 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : Excess G 19 2 2) : False :=
  no_excess_of_certs h 2 (tau_any h) ok_19_2

theorem ok_19_4 : allOk 19 4 6 10000000 32749170 42169908
    ⟨100000000000, 55851012365, 160388335, 6224045, 253879, 11703902778, 320720634, 13524769, 606432,
    0, 0⟩
    ⟨100000000000, -55864246930, -169742021, -11853024, 0, -11706099300, -324667785, -12931890, 0,
    0, 12931891⟩ 201 = true := by
  decide +kernel

theorem no_19_4 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : Excess G 19 2 4) : False :=
  no_excess_of_certs h 6 (by exact_mod_cast tau_four h) ok_19_4

/-- `n(19, 5) ≥ 368`. -/
public theorem lower_19_5 : Cage.LowerBound 19 5 368 := by
  have a2 : Cage.LowerBound 19 5 364 := start 19 _ (by norm_num) DegreeDiameterModFive.upper_19_2 (by norm_num)
  have b2 : Cage.LowerBound 19 5 365 := next 19 2 364 (by norm_num) (by norm_num) a2
    fun G _ h => no_19_2 G h
  have a4 : Cage.LowerBound 19 5 366 :=
    CageMooreDiameter.round_odd (by decide) (by decide) b2
  have b4 : Cage.LowerBound 19 5 367 := next 19 4 366 (by norm_num) (by norm_num) a4
    fun G _ h => no_19_4 G h
  exact CageMooreDiameter.round_odd (by decide) (by decide) b4

theorem ok_20_2 : allOk 20 2 2 10000000 36533117 41097725
    ⟨100000000000, 55697761998, 147990865, 5821207, 251806, 11396008559, 296003491, 11625890, 502286,
    0, 0⟩
    ⟨100000000000, -55700086129, -143814815, -6868120, -2080090, -11395586196, -297159567, -11313957, 0,
    11313957, 0⟩ 221 = true := by
  decide +kernel

theorem no_20_2 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : Excess G 20 2 2) : False :=
  no_excess_of_certs h 2 (tau_any h) ok_20_2

theorem ok_20_3 : allOk 20 3 6 10000000 35311286 42169908
    ⟨100000000000, 55697568609, 147957177, 5675656, 247123, 11395970415, 296018038, 11700068, 503464,
    0, 0⟩
    ⟨100000000000, -55699280336, -143618992, -9680234, -2056669, -11395772443, -297230033, -10655162, 0,
    10655162, 0⟩ 222 = true := by
  decide +kernel

theorem no_20_3 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : Excess G 20 2 3) : False :=
  no_excess_of_certs h 6 (tau_any h) ok_20_3

theorem ok_20_4 : allOk 20 4 6 10000000 34051246 43218256
    ⟨100000000000, 55697220816, 148039466, 5459852, 213176, 11395898641, 296047415, 11802863, 502454,
    0, 0⟩
    ⟨100000000000, -55708232333, -155709546, -10256123, 0, -11397636453, -299326427, -11334101, 0,
    0, 11334102⟩ 222 = true := by
  decide +kernel

theorem no_20_4 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : Excess G 20 2 4) : False :=
  no_excess_of_certs h 6 (by exact_mod_cast tau_four h) ok_20_4

theorem ok_20_5 : allOk 20 5 20 10000000 32749170 44244292
    ⟨100000000000, 55696825891, 148068041, 5132404, 193547, 11395819186, 296080316, 11929337, 505263,
    0, 0⟩
    ⟨100000000000, -55698238036, -149944537, -20811873, -3131560, -11396064961, -295478967, -7634391, 352353,
    7634391, 0⟩ 223 = true := by
  decide +kernel

theorem no_20_5 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : Excess G 20 2 5) : False :=
  no_excess_of_certs h 20 (tau_any h) ok_20_5

/-- `n(20, 5) ≥ 407`. -/
public theorem lower_20_5 : Cage.LowerBound 20 5 407 := by
  have a2 : Cage.LowerBound 20 5 403 := start 20 _ (by norm_num) DegreeDiameterSmallDefect.upper_20_two (by norm_num)
  have a3 : Cage.LowerBound 20 5 404 := next 20 2 403 (by norm_num) (by norm_num) a2
    fun G _ h => no_20_2 G h
  have a4 : Cage.LowerBound 20 5 405 := next 20 3 404 (by norm_num) (by norm_num) a3
    fun G _ h => no_20_3 G h
  have a5 : Cage.LowerBound 20 5 406 := next 20 4 405 (by norm_num) (by norm_num) a4
    fun G _ h => no_20_4 G h
  exact next 20 5 406 (by norm_num) (by norm_num) a5
    fun G _ h => no_20_5 G h

end LeapsInBounds.Proofs.CageFiveMore
