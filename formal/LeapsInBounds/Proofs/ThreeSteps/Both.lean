import LeapsInBounds.Proofs.ThreeSteps.Balance
import LeapsInBounds.Proofs.ThreeSteps.TracePairs
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.ThreeSteps
open Finset LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000


namespace Pairs

/-- The optional sixth integer in the first row weights the bound from ordered pairs. -/
def price (c : Cert) : ℤ := max 0 (c.co 0 5)

def takeOut (c : Cert) : Cert :=
  ⟨c.D, c.w,
   [[c.co 0 0, c.co 0 1, c.co 0 2 - 3 * price c, c.co 0 3, c.co 0 4],
    [c.co 1 0, c.co 1 1, c.co 1 2, c.co 1 3],
    [c.co 2 0, c.co 2 1, c.co 2 2 + price c, c.co 2 3]], c.limit⟩

def budget (d e n : ℕ) (c : Cert) :=
  Transport.budget d e n (takeOut c) + price c * (0 : ℤ)

lemma budget_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d e : ℕ}
    (h : DefE G d 3 e) (hd : 1 ≤ d) (c : Cert) :
    ∑ i ∈ range 3, ((c.co i 1 : ℝ) * t1 G 3 i + c.co i 2 * t2 G 3 e i +
      c.co i 3 * t3 G 3 e i) ≤ (budget d e (Fintype.card V) c : ℝ) := by
  have a := Transport.budget_le h hd (takeOut c)
  have b := mul_le_mul_of_nonneg_left (sub_nonpos.mpr (inequality h)) (show (0 : ℝ) ≤ price c by
    exact_mod_cast (show (0 : ℤ) ≤ price c from le_max_left _ _))
  rw [budget]
  push_cast
  refine le_of_eq_of_le ?_ (add_le_add a b)
  simp only [sum_range_succ, sum_range_zero, zero_add]
  simp only [takeOut, Cert.co, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some]
  push_cast
  ring

def check (d e n : ℕ) (D : ℤ) (I : List (ℤ × ℤ)) (cs : List Cert) : Bool :=
  winOK d 3 e D I &&
    cs.all (fun c => certOK d 3 e n (budget d e n c) D I c) &&
    cs.all (fun c => c.w.length == 3) &&
    noPoint (cs.map fun c => (c.w,c.limit)) (boxOf cs 3 n) ((n : ℤ)-1) []

theorem rule {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d e : ℕ} (hd : 1 ≤ d)
    (D : ℤ) (I : List (ℤ × ℤ)) (cs : List Cert)
    (chk : check d e (moore d 3 - e) D I cs = true) :
    ¬ DefE G d 3 e := by
  intro h
  have q : moore d 3 - e = Fintype.card V := by have := h.card; omega
  unfold check at chk
  rw [q,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at chk
  obtain ⟨⟨⟨ok,g⟩,l⟩,v⟩ := chk
  obtain ⟨N,t,f⟩ := cert_sum h.toReg h.defect_self
    (fun i hi => trace_walk h (by omega)) (budget d e (Fintype.card V))
    (budget_le h hd) ok
  exact cuts_exclude cs N t (fun c hc => f c (List.all_eq_true.mp g _ hc)) l v

theorem pair {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d e : ℕ} (hd : 1 ≤ d)
    (D : ℤ) (I : List (ℤ × ℤ)) (c₁ c₂ : Cert)
    (chk : pairOK d 3 e (moore d 3 - e : ℕ) (budget d e (moore d 3 - e)) D I c₁ c₂ = true) :
    ¬ DefE G d 3 e := by
  intro h
  have q : moore d 3 - e = Fintype.card V := by have := h.card; omega
  rw [q] at chk
  refine not_pairOK chk fun ok => ?_
  obtain ⟨N,_,f⟩ := cert_sum h.toReg h.defect_self
    (fun i hi => trace_walk h (by omega)) (budget d e (Fintype.card V))
    (budget_le h hd) ok
  exact ⟨N, f⟩

end Pairs
end LeapsInBounds.Proofs.ThreeSteps
