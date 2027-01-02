import LeapsInBounds.Proofs.Reach.Cost
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.Reach
open Finset LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000


def ok (d k e n : ℕ) (D : ℤ) (I : List (ℤ × ℤ)) (c : Cert) : Bool :=
  certOKF d k e n (budget d k e n c) D I c

def check (d k e n : ℕ) (D : ℤ) (I : List (ℤ × ℤ)) (cs : List Cert) : Bool :=
  winOK d k e D I &&
    cs.all (ok d k e n D I) &&
    cs.all (fun c => c.w.length == k) &&
    noPoint (cs.map fun c => (c.w,c.limit)) (boxOf cs k n) ((n : ℤ)-1) []

theorem rule {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d k e : ℕ} (hd : 1 ≤ d) (hk : 4 ≤ k)
    (D : ℤ) (I : List (ℤ × ℤ)) (cs : List Cert)
    (chk : check d k e (moore d k - e) D I cs = true) :
    ¬ DefE G d k e := by
  intro h
  have q : moore d k - e = Fintype.card V := by have := h.card; omega
  unfold check at chk
  rw [q,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at chk
  obtain ⟨⟨⟨w,g⟩,l⟩,v⟩ := chk
  obtain ⟨N,t,f⟩ := cert_sum_fast h.toReg h.defect_self
    (fun i hi => trace_walk h (by omega)) (budget d k e (Fintype.card V))
    (budget_le h hd hk) w
  exact cuts_exclude cs N t (fun c hc => f c (List.all_eq_true.mp g _ hc)) l v

theorem pair {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d k e : ℕ} (hd : 1 ≤ d) (hk : 4 ≤ k)
    (D : ℤ) (I : List (ℤ × ℤ)) (c₁ c₂ : Cert)
    (chk : (winOK d k e D I && pairF k (ok d k e (moore d k - e) D I) c₁ c₂) = true) :
    ¬ DefE G d k e := by
  intro h
  have q : moore d k - e = Fintype.card V := by have := h.card; omega
  rw [q,Bool.and_eq_true] at chk
  obtain ⟨N,_,f⟩ := cert_sum_fast h.toReg h.defect_self
    (fun i hi => trace_walk h (by omega)) (budget d k e (Fintype.card V))
    (budget_le h hd hk) chk.1
  exact false_of_pairF chk.2 N f

end LeapsInBounds.Proofs.Reach
