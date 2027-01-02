module

public import LeapsInBounds.Proofs.NonOverlappingWeights

@[expose] public section
namespace LeapsInBounds.Proofs.SplitPotential
open Finset LeapsInBounds.NonOverlappingCode
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000

/- Each node consumes one five-bit word. Symbols 0 through 16 select a
numerator for the majorant. A larger symbol requires all possible
integer splits to pass, in decreasing order of the new left part. -/

def childX (x k t : ℕ) := x + radix^(k+1) * t
def mass (x y k : ℕ) := digit (x*y) (k+1)

def allKids (f : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, d => f 0 d
  | j+1, d => allKids f j (f (j+1) d)

def run (n goal : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | fuel+1, k, x, y, d =>
    if d = 0 then 0 else
    if d % 32 ≤ 16 then
      if leaf n goal k x y (d % 32) then d / 32 else 0
    else
      let t := mass x y k
      if k+1 < n ∧ t ≤ limit then
        allKids (fun j => run n goal fuel (k+1) (childX x k j) (childX y k (t-j))) t (d/32)
      else 0

def accepts (n goal k x y d : ℕ) : Bool := run n goal 20 k x y d == 1

theorem allKids_zero {f : ℕ → ℕ → ℕ} (h : ∀ i, f i 0 = 0) (n : ℕ) : allKids f n 0 = 0 := by
  induction n with
  | zero => exact h _
  | succ n ih => rw [allKids,h,ih]

theorem allKids_each {f : ℕ → ℕ → ℕ} {n d : ℕ} (h : ∀ i, f i 0 = 0)
    (e : allKids f n d ≠ 0) (i : ℕ) (hi : i ≤ n) : ∃ t, f i t ≠ 0 := by
  induction n generalizing d with
  | zero =>
    rw [show i=0 by omega]
    exact ⟨d,e⟩
  | succ n ih =>
    rw [allKids] at e
    rcases Nat.eq_or_lt_of_le hi with hh|hh
    · refine ⟨d,?_⟩
      intro bad
      rw [hh] at bad
      rw [bad,allKids_zero h] at e
      exact e rfl
    · exact ih e (by omega)

theorem run_zero (n g f k x y : ℕ) : run n g f k x y 0 = 0 := by
  cases f <;> simp [run]

structure Ready (l r : Seq) (k x y : ℕ) : Prop where
  left : Rep x (front k l)
  right : Rep y (front k r)
  topL : Small (front k l)
  topR : Small (front k r)

structure Rules (l r : Seq) (n : ℕ) : Prop where
  zeroL : l 0 = 0
  zeroR : r 0 = 0
  recu : ∀ j ≤ n, 2 ≤ j → l j+r j = (l ⋆ₚ r) j

def Complete (n goal k x y : ℕ) : Prop :=
  ∀ l r : Seq, Rules l r n → Ready l r k x y → l n+r n ≤ goal

variable {x y k n goal j : ℕ} {l r : Seq}

theorem step_front (k : ℕ) (f : Seq) :
    front (k+1) f = front k f + spike (k+1) (f (k+1)) := by
  ext i
  by_cases h : i=k+1
  · simp [h,front,spike]
  · simp only [Pi.add_apply,front,spike,ite_eq_right h]
    split_ifs <;> omega

theorem short_front (k : ℕ) (f : Seq) : Short (front k f) k :=
  fun _ h => ite_eq_right (not_le_of_gt h)

theorem Ready.total (h : Ready l r k x y) (a : Rules l r n)
    (lo : 1 ≤ k) (hi : k < n) (top : n ≤ 35) :
    l (k+1)+r (k+1) = mass x y k := by
  rw [a.recu _ hi (by omega),mass,digit_pair h.topL h.topR h.left h.right (by omega)]
  unfold conv
  refine sum_congr rfl ?_
  intro i h
  rw [mem_range] at h
  by_cases z : i = 0
  · simp [z,front,a.zeroL]
  by_cases e : i=k+1
  · simp [e,front,a.zeroR]
  rw [front,front,ite_eq_left (by omega),ite_eq_left (by omega)]

theorem Ready.advance (h : Ready l r k x y) (a : Rules l r n)
    (lo : 1 ≤ k) (hi : k < n) (top : n ≤ 35) (lim : mass x y k ≤ limit) :
    Ready l r (k+1) (childX x k (l (k+1))) (childX y k (mass x y k - l (k+1))) := by
  have m := h.total a lo hi top
  rw [←m,Nat.add_sub_cancel_left]
  constructor
  · rw [step_front]
    exact h.left.plusRep (rep_spike _ _)
  · rw [step_front]
    exact h.right.plusRep (rep_spike _ _)
  · rw [step_front]
    exact h.topL.append (short_front _ _) (by omega)
  · rw [step_front]
    exact h.topR.append (short_front _ _) (by omega)

theorem divide (lo : 1 ≤ k) (hi : k+1 < n) (top : n ≤ 35) (lim : mass x y k ≤ limit)
    (all : ∀ j ≤ mass x y k, Complete n goal (k+1) (childX x k j) (childX y k (mass x y k-j))) :
    Complete n goal k x y := by
  intro l r a h
  apply all (l (k+1)) _ l r a (h.advance a lo (by omega) top lim)
  have := h.total a lo (by omega) top
  omega

theorem finish_run {fuel d : ℕ} (lo : 1 ≤ k) (hi : k < n) (top : n ≤ 35)
    (pass : run n goal fuel k x y d ≠ 0) : Complete n goal k x y := by
  induction fuel generalizing k x y d with
  | zero => exact False.elim (pass rfl)
  | succ fuel ih =>
    rw [run] at pass
    split at pass
    · contradiction
    split at pass
    · split at pass
      next ok =>
        intro l r a h
        exact leaf_ok hi top (fun i u v => a.recu i u (by omega))
          a.zeroL a.zeroR h.left h.right h.topL h.topR ok
      next => contradiction
    · dsimp only at pass
      split at pass
      next hh =>
        apply divide lo hh.1 top hh.2
        intro i u
        obtain ⟨t,ht⟩ := allKids_each (fun _ => run_zero _ _ _ _ _ _) pass i u
        exact ih (by omega) hh.1 ht
      next => contradiction

theorem checked {d : ℕ} (lo : 1 ≤ k) (hi : k < n) (top : n ≤ 35)
    (pass : accepts n goal k x y d = true) : Complete n goal k x y :=
  finish_run (fuel:=20) (d:=d) lo hi top (by
    simp only [accepts,beq_iff_eq] at pass
    exact ne_of_eq_of_ne pass (by decide))

end LeapsInBounds.Proofs.SplitPotential
