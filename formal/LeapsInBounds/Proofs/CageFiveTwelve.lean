module

public import LeapsInBounds.Statements.Cage
import LeapsInBounds.Proofs.CageFiveCount
import LeapsInBounds.Proofs.CageFiveTwo

/-! # `n(12, 5) ≥ 149`: excess 3 by `CageFiveCount`, smaller orders by `CageFiveTwo` -/

namespace LeapsInBounds.Proofs.CageFiveTwelve

open SimpleGraph Finset LeapsInBounds.Proofs.CageWindow LeapsInBounds.Proofs.CageFiveCount

theorem ok_12_3 : allOk 12 3 6 10000000 23722811 32749175
    ⟨100000000000, 57449724568, 331454239, 21416876, 1394088, 14906144655, 662881077, 46069063, 3320171,
    0, 0⟩
    ⟨100000000000, -57455600391, -319921514, -44003210, -9969496, -14906554383, -667277703, -37844700, 0,
    37844700, 0⟩ 82 = true := by
  decide +kernel

theorem no_12_3 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : Excess G 12 2 3) : False :=
  no_excess_of_certs h 6 (tau_any h) ok_12_3

/-- `n(12, 5) ≥ 149`. -/
public theorem lower_12_5 : Cage.LowerBound 12 5 149 :=
  next 12 3 148 (by norm_num) (by norm_num) CageFiveTwo.lower_12_5
    fun G _ h => no_12_3 G h

end LeapsInBounds.Proofs.CageFiveTwelve
