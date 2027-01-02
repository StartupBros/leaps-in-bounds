import LeapsInBounds.Proofs.ThreeSteps.CutBound
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.ThreeSteps
open Finset LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000


/-- Charge part of the coefficient of tr(F₂ E) to an additional upper bound.
The other coefficients, with the unpaid balance, still fit the general estimate. -/
def charge (c : Cert) : ℤ :=
  max 0 (c.co 2 1 - max 0 (max 0 (max (c.co 0 2) (c.co 2 2)) - c.co 1 2))

def reduced (c : Cert) : Cert :=
  ⟨c.D, c.w, [[c.co 0 0, c.co 0 1, c.co 0 2, c.co 0 3],
             [c.co 1 0, c.co 1 1, c.co 1 2, c.co 1 3],
             [c.co 2 0, c.co 2 1 - charge c, c.co 2 2, c.co 2 3]], c.limit⟩

def cap (n H : ℕ) (c : Cert) :=
  budgetSmall 3 3 n (reduced c) + charge c * H

lemma cap_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d H : ℕ}
    (h : DefE G d 3 3) (hp : t1 G 3 2 ≤ H) (c : Cert) :
    ∑ i ∈ range 3, ((c.co i 1 : ℝ) * t1 G 3 i + c.co i 2 * t2 G 3 3 i +
      c.co i 3 * t3 G 3 3 i) ≤ (cap (Fintype.card V) H c : ℝ) := by
  have a := budgetSmall_spec h (reduced c)
  have b := mul_le_mul_of_nonneg_left hp (show (0 : ℝ) ≤ charge c by
    exact_mod_cast (show (0 : ℤ) ≤ charge c from le_max_left _ _))
  rw [cap, Int.cast_add, Int.cast_mul, Int.cast_natCast]
  refine le_of_eq_of_le ?_ (add_le_add a b)
  simp only [sum_range_succ, sum_range_zero, zero_add]
  have red : (reduced c).co 2 1 = c.co 2 1 - charge c := rfl
  rw [red, Int.cast_sub]
  simp only [reduced, Cert.co, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some]
  ring

def capOK (d H n : ℕ) (D : ℤ) (I : List (ℤ × ℤ)) (cs : List Cert) : Bool :=
  winOK d 3 3 D I &&
    cs.all (fun c => certOK d 3 3 n (cap n H c) D I c) &&
    cs.all (fun c => c.w.length == 3) &&
    noPoint (cs.map fun c => (c.w,c.limit)) (boxOf cs 3 n) ((n : ℤ)-1) []

theorem exclude_more {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (H : ℕ) (hp : DefE G d 3 3 → t1 G 3 2 ≤ H)
    (D : ℤ) (I : List (ℤ × ℤ)) (cs : List Cert)
    (chk : capOK d H (moore d 3 - 3) D I cs = true) :
    ¬ DefE G d 3 3 := by
  intro h
  have q : moore d 3 - 3 = Fintype.card V := by have := h.card; omega
  unfold capOK at chk
  rw [q,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at chk
  obtain ⟨⟨⟨ok,g⟩,l⟩,v⟩ := chk
  obtain ⟨N,t,f⟩ := cert_sum h.toReg h.defect_self
    (fun i hi => trace_walk h (by omega)) (cap (Fintype.card V) H)
    (cap_le h (hp h)) ok
  exact cuts_exclude cs N t (fun c hc => f c (List.all_eq_true.mp g _ hc)) l v

end LeapsInBounds.Proofs.ThreeSteps
