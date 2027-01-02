module
public import LeapsInBounds.Proofs.WeakShift
import Mathlib.Tactic

/-!
A certificate consists of a finite colour-prefix tree. A fresh colour
can always be called m after m colours have been seen. At a leaf we name
a forbidden sum, exhibit enough disjoint colour deficits, or refer to a
previously checked prefix. The last option just permits smaller files.
-/
@[expose] public section
namespace LeapsInBounds.Proofs.WeakTranslation
open Schur WeakWordCore
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

inductive Trie where
  | grow (kids : List Trie)
  | clash (x : ℕ)
  | block (entries : List (ℕ × Entry))
  | prior

abbrev Key := List ℕ × ℕ

def check (target : ℕ) (prior : List Key) : ℕ → List ℕ → ℕ → ℕ → Trie → Bool
  | 0, _, _, _, _ => false
  | d+1, w, n, m, .grow kids =>
      (List.range (m+1)).all fun c =>
        check target prior d (c :: w) (n+1) (if c = m then m+1 else m)
          (kids.getD c (.clash 0))
  | _+1, w, n, _, .clash x =>
      decide (n ≤ 50) && decide (0 < x) && decide (2*x < n) &&
      (getAt w x == getAt w (n-x)) && (getAt w n == getAt w x)
  | _+1, w, n, m, .block L => decide (n ≤ 50) && entriesOK w n m target L
  | _+1, w, _, m, .prior => decide ((w,m) ∈ prior)

def Reject (target : ℕ) (p : Key) : Prop :=
  ∀ {k N : ℕ} {χ : ℕ → Fin k} {φ : ℕ → Fin k},
    100 ≤ N → ¬ HasWeakMonoSum k N χ → MatchesWord p.1 p.1.length p.2 φ χ →
      N + target ≤ k * B (k-1)

theorem validate (target : ℕ) (prior : List Key) (hp : ∀ q ∈ prior, Reject target q)
    (d : ℕ) (w : List ℕ) (m : ℕ) (t : Trie)
    (ok : check target prior d w w.length m t = true) :
    Reject target (w,m) := by
  induction d generalizing w m t with
  | zero => simp [check] at ok
  | succ d ih =>
    cases t with
    | prior =>
      exact hp _ (by simpa [check] using ok)
    | clash x =>
      simp only [check,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
      obtain ⟨⟨⟨⟨hn,hx⟩,hl⟩,h₁⟩,h₂⟩ := ok
      intro k N χ φ hN H hw
      change MatchesWord w w.length m φ χ at hw
      have h := (hw.2.2 x hx (by omega)).2
      have h' := (hw.2.2 (w.length-x) (by omega) (by omega)).2
      have h'' := (hw.2.2 w.length (by omega) le_rfl).2
      exfalso
      exact H ⟨x,w.length-x,hx,by omega,by omega,by rw [h,h',h₁],
        by rw [show x+(w.length-x) = w.length by omega,h'',h,h₂]⟩
    | block L =>
      simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
      intro k N χ φ hN H hw
      exact entries_sound H hw (show 2*w.length ≤ N by omega) ok.2
    | grow kids =>
      simp only [check,List.all_eq_true,List.mem_range] at ok
      intro k N χ φ hN H hw
      change MatchesWord w w.length m φ χ at hw
      by_cases hn : ∃ c < m, χ (w.length+1) = φ c
      · obtain ⟨c,hc,e⟩ := hn
        have ok' := ok c (by omega)
        simp only [Nat.ne_of_lt hc,ite_false] at ok'
        exact ih _ _ _ ok' hN H (hw.extend_old hc e)
      · push Not at hn
        have ok' := ok m (by omega)
        simp only [ite_true] at ok'
        exact ih _ _ _ ok' hN H (hw.extend_fresh hn)

theorem from_empty {k N target : ℕ} (e : Reject target ([],0))
    (hk : 0 < k) (hn : 100 ≤ N) (big : k * B (k-1) < N + target) :
    WeakUpperBound k (N-1) := by
  intro χ
  rw [Nat.sub_add_cancel (by omega : 1 ≤ N)]
  by_contra H
  have hw : MatchesWord [] 0 0 (fun _ => ⟨0,hk⟩) χ :=
    ⟨rfl,fun _ _ h => by omega,fun _ _ _ => by omega⟩
  exact (Nat.not_le_of_gt big) (e hn H hw)

end LeapsInBounds.Proofs.WeakTranslation
