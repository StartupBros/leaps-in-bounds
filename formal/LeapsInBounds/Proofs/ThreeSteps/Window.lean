import LeapsInBounds.Proofs.RegularWindowSmall
import LeapsInBounds.Proofs.RegularWindowCuts
import LeapsInBounds.Proofs.RegularWindowBound
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.ThreeSteps
open Finset LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000


/-- Combine the general interval argument with several simultaneous cuts and the
small-defect walk bounds. The numerical witnesses are found outside Lean. -/
def accepted (d e n : ℕ) (D : ℤ) (I : List (ℤ × ℤ)) (cs : List Cert) : Bool :=
  winOK d 3 e D I &&
    cs.all (fun c => certOK d 3 e n (budgetSmall 3 e n c) D I c) &&
    cs.all (fun c => c.w.length == 3) &&
    noPoint (cs.map fun c => (c.w,c.limit)) (boxOf cs 3 n) ((n : ℤ)-1) []

theorem exclude {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d e : ℕ}
    (D : ℤ) (I : List (ℤ × ℤ)) (cs : List Cert)
    (chk : accepted d e (moore d 3 - e) D I cs = true) :
    ¬ DefE G d 3 e := by
  intro h
  have q : moore d 3 - e = Fintype.card V := by have := h.card; omega
  unfold accepted at chk
  rw [q,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at chk
  obtain ⟨⟨⟨ok,g⟩,l⟩,v⟩ := chk
  obtain ⟨N,t,f⟩ := cert_sum_small h ok
  exact cuts_exclude cs N t (fun c hc => f c (List.all_eq_true.mp g _ hc)) l v
