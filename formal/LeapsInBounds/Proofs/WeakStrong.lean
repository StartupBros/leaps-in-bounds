module
public import LeapsInBounds.Proofs.WeakRegion07
public import LeapsInBounds.Proofs.WeakRegion12
public import LeapsInBounds.Proofs.WeakRegion13
public import LeapsInBounds.Proofs.WeakRegion16
public import LeapsInBounds.Proofs.WeakRegion20
import Mathlib.Tactic

@[expose] public section
namespace LeapsInBounds.Proofs.WeakTranslation
open Schur WeakWordCore
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

def v147 : Key := ([],0)
def t147 : Trie :=
  .grow [.grow [.prior,.grow [.prior,.grow [b1251,b1252,b1253],.grow [b1251,.grow [.prior,b1279,.grow [b1278,.clash 2,.grow [b1280,b1281,b1282,b1281],b1278],.grow [b1278,.clash 2,.grow [.prior,.grow [b1264,b1341,b1342,b1264,b1264],b1343,.grow [b1264,.grow [b1344,b1345,.clash 3,.grow [b1283,.clash 2,b1283,.grow [.grow [.clash 1,.clash 4,.grow [b1346,b1346,b1347,.grow [b1294,b1348,b1348,.clash 5,b1294],b1346],.clash 5,.grow [b1346,b1346,b1347,.grow [b1294,b1294,b1348,.clash 5,b1294,b1294],b1346,b1346]],b1349,b1349,.grow [b1350,.clash 4,b1351,.clash 5,b1350],b1349],b1283],b1344],.grow [b1344,b1345,.clash 3,.grow [b1334,b1334,b1283,.grow [b1335,b1335,.clash 3,b1352,b1335],b1334],b1344],b1264,b1264],.grow [b1264,.prior,.grow [.grow [.clash 1,b1334,b1283,.grow [b1335,b1335,.clash 3,.grow [b1397,b1397,.grow [b1398,b1398,.grow [b1399,b1399,.clash 6,b1399,b1400,b1399],b1334,b1398,b1398],b1397,b1397,b1397],b1335,b1335],b1334,b1334],.grow [b1401,b1401,b1401,.grow [b1402,.clash 2,.clash 3,b1402,b1335,b1402],b1401,b1401],.clash 3,b1340,.grow [b1334,b1334,b1283,.grow [b1335,b1335,.clash 3,b1316,b1335,b1335],b1334,b1334],.grow [b1334,b1334,b1283,.grow [b1335,b1335,.clash 3,b1316,b1335,b1335,b1335],b1334,b1334,b1334]],b1264,b1264,b1264]],b1278,b1278]],b1251,b1251]]]]
theorem ok147 : Reject 3 v147 := by
  refine validate 3 [v146,v145,v144,v143,v142] ?_ 48 v147.1 v147.2 t147 (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact ok146
  · exact ok145
  · exact ok144
  · exact ok143
  · exact ok142
public theorem empty_3 : Reject 3 ([],0) := ok147

theorem general_3 {k : ℕ} (hk : 4 ≤ k) :
    WeakUpperBound k (k * B (k-1) - 3) := by
  have step (j : ℕ) : B j ≤ B (j+1) := by
    have h : 1 * B j ≤ (j+1) * B j := Nat.mul_le_mul_right _ (by omega)
    rw [B_succ]
    omega
  have mono : Monotone B := monotone_nat_of_le_succ step
  have b3 : B 3 = 32 := by decide
  have h : 4 * B 3 ≤ k * B (k-1) := Nat.mul_le_mul hk (mono (by omega))
  rw [b3] at h
  have e : k * B (k-1) - 3 = k * B (k-1) - (3-1) - 1 := by omega
  rw [e]
  exact from_empty (N := k * B (k-1) - (3-1)) empty_3 (by omega) (by omega) (by omega)

theorem weak_5_647 : WeakUpperBound 5 647 :=
  from_empty (N := 648) empty_3 (by decide) (by decide) (by decide +kernel)

theorem weak_6_3909 : WeakUpperBound 6 3909 :=
  from_empty (N := 3910) empty_3 (by decide) (by decide) (by decide +kernel)

theorem weak_7_27395 : WeakUpperBound 7 27395 :=
  from_empty (N := 27396) empty_3 (by decide) (by decide) (by decide +kernel)

theorem weak_8_219197 : WeakUpperBound 8 219197 :=
  from_empty (N := 219198) empty_3 (by decide) (by decide) (by decide +kernel)

theorem weak_9_1972815 : WeakUpperBound 9 1972815 :=
  from_empty (N := 1972816) empty_3 (by decide) (by decide) (by decide +kernel)

theorem weak_10_19728197 : WeakUpperBound 10 19728197 :=
  from_empty (N := 19728198) empty_3 (by decide) (by decide) (by decide +kernel)

theorem weak_11_217010219 : WeakUpperBound 11 217010219 :=
  from_empty (N := 217010220) empty_3 (by decide) (by decide) (by decide +kernel)

theorem weak_12_2604122685 : WeakUpperBound 12 2604122685 :=
  from_empty (N := 2604122686) empty_3 (by decide) (by decide) (by decide +kernel)

theorem weak_13_33853594967 : WeakUpperBound 13 33853594967 :=
  from_empty (N := 33853594968) empty_3 (by decide) (by decide) (by decide +kernel)

theorem weak_14_473950329605 : WeakUpperBound 14 473950329605 :=
  from_empty (N := 473950329606) empty_3 (by decide) (by decide) (by decide +kernel)

end LeapsInBounds.Proofs.WeakTranslation
