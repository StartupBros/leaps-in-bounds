module

public import LeapsInBounds.Proofs.NonOverlappingComplete

@[expose] public section
namespace LeapsInBounds.Proofs.SplitPotential
open Finset LeapsInBounds.NonOverlappingCode
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000

/- A path records left split sizes from the newest one back to index 3.
The list lets different parts of a large search be checked separately. -/

structure Place where
  k : ℕ
  x : ℕ
  y : ℕ

def descend (p : Place) (i : ℕ) : Place :=
  ⟨p.k+1,childX p.x p.k i,childX p.y p.k (mass p.x p.y p.k-i)⟩

def locate : List ℕ → Place
  | [] => ⟨2,radix,radix+radix^2⟩
  | i::is => descend (locate is) i

def Result (n goal : ℕ) (path : List ℕ) : Prop :=
  let p := locate path
  Complete n goal p.k p.x p.y

def valid (n goal : ℕ) (path : List ℕ) (data : ℕ) : Bool :=
  let p := locate path
  decide (1 ≤ p.k ∧ p.k < n ∧ n ≤ 35) && accepts n goal p.k p.x p.y data

variable {n goal i data : ℕ} {path : List ℕ}

theorem stop_here (d : ℕ) (h : valid n goal path d = true) : Result n goal path := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
  exact checked h.1.1 h.1.2.1 h.1.2.2 h.2

def Children (n goal : ℕ) (path : List ℕ) (j : ℕ) : Prop :=
  ∀ i ≤ j, Result n goal (i::path)

theorem zero_child (h : Result n goal (0::path)) : Children n goal path 0 := by
  intro u hu
  rw [show u=0 by omega]
  exact h

theorem add_child (u : Children n goal path i) (h : Result n goal ((i+1)::path)) :
    Children n goal path (i+1) := by
  intro j hj
  rcases Nat.eq_or_lt_of_le hj with e|e
  · rw [e]
    exact h
  · exact u j (by omega)

def width (n : ℕ) (path : List ℕ) (t : ℕ) : Bool :=
  let p := locate path
  decide (1 ≤ p.k ∧ p.k+1 < n ∧ n ≤ 35 ∧ mass p.x p.y p.k = t ∧ t ≤ limit)

theorem combine (h : Children n goal path i) (r : width n path i = true) :
    Result n goal path := by
  simp only [width,decide_eq_true_eq] at r
  obtain ⟨lo,hi,top,e,lim⟩ := r
  subst i
  exact divide lo hi top lim h

theorem from_root (hn : 3 ≤ n) (h : Result n goal []) : UpperBound n goal := from_complete hn h

end LeapsInBounds.Proofs.SplitPotential
