import LeapsInBounds.Proofs.Zarankiewicz17.Heavy
import LeapsInBounds.Proofs.Zarankiewicz17.Leaf

namespace LeapsInBounds.Proofs.Zarankiewicz17
/-! Helpers for the outside-column check on a complete core (16 rows). -/
namespace Karp
open Z17 Z17Core Z17Core.Rect

noncomputable def thr (sg : Nat → Nat) : List Nat → Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun x a r => Nat.lor r (Nat.land (twOf sg a) (sg x)))

/-- Choose a place `t` and a row set `I`; any choice is sound. -/
noncomputable def choose (gt Y test : Nat → Nat) (f : Nat → Nat → Bool) : Nat → Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Bool)
    (fun _ I G => isZero G (force (test I) fun G => f (gt G) I) (f (gt G) I))
    (fun _ ih U I G => cond (Nat.blt U (Nat.pow 2 64)) (isZero G (force (test I) fun G => f (gt G) I) (f (gt G) I))
      (force (Nat.sub U (Nat.pow 2 64)) fun p => force (Nat.land I (Y (Nat.xor U p))) fun J => force (Nat.land U p) fun U =>
        force (test J) fun g => isZero g (ih U I G) (ih U J g)))

theorem choose_some {gt Y test : Nat → Nat} {f : Nat → Nat → Bool} : ∀ k U I G,
    choose gt Y test f k U I G = true → ∃ t J, f t J = true := by
  intro k
  have fini : ∀ I G, isZero G (force (test I) fun G => f (gt G) I) (f (gt G) I) = true →
      ∃ t J, f t J = true := by
    intro I G h; rw [isZero_eq, force_eq] at h; split at h <;> exact ⟨_, _, h⟩
  induction k with
  | zero => intro U I G h; exact fini I G h
  | succ k ih =>
    intro U I G h
    have h : cond (Nat.blt U (Nat.pow 2 64)) (isZero G (force (test I) fun G => f (gt G) I) (f (gt G) I))
      (force (Nat.sub U (Nat.pow 2 64)) fun p => force (Nat.land I (Y (Nat.xor U p))) fun J => force (Nat.land U p) fun U =>
        force (test J) fun g => isZero g (choose gt Y test f k U I G) (choose gt Y test f k U J g)) = true := h
    cases q : Nat.blt U (Nat.pow 2 64) with
    | true => rw [q] at h; exact fini I G h
    | false =>
      rw [q, Bool.cond_false] at h
      simp only [force_eq, isZero_eq] at h; split at h <;> exact ih _ _ _ h

def card (y : Nat) : Nat := ((List.range 16).filter fun r => y.testBit r).length

def Keeps (t U y : Nat) : Prop := ∀ i (h : i < (subs 16 t).length),
  (∀ r, (subs 16 t)[i].testBit r = true → y.testBit r = true) → U.testBit (i+64) = true

theorem card_le {t U y : Nat} (ht : 1 ≤ t) (k : Keeps t U y) (z : U < 2^64) : card y ≤ t - 1 := by
  apply Nat.le_of_not_lt; intro lt
  have lt' : t ≤ ((List.range 16).filter fun r => y.testBit r).length := by unfold card at lt; omega
  obtain ⟨s, hs, c⟩ := subs_cover 16 t y lt'
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem hs
  have := k i hi fun r hr => (c r (by rw [e] at hr; exact hr)).2
  have := Nat.lt_of_le_of_lt (Nat.ge_two_pow_of_testBit this) z
  have := (Nat.pow_lt_pow_iff_right (by omega)).mp this
  omega

def drop (y r : Nat) : Nat := y ^^^ 2^r
theorem drop_bit {y r s : Nat} (h : y.testBit r = true) : (drop y r).testBit s = (y.testBit s && decide (s ≠ r)) := by
  unfold drop; rw [Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases e : r = s
  · subst e; simp [h]
  · simp [e, Ne.symm e]

theorem card_drop {y r : Nat} (h : y.testBit r = true) : card y ≤ card (drop y r) + 1 := by
  unfold card
  have aux : ∀ l : List Nat, l.Nodup → (l.filter fun s => y.testBit s).length ≤ (l.filter fun s => (drop y r).testBit s).length + 1 ∧
      (r ∉ l → (l.filter fun s => y.testBit s).length = (l.filter fun s => (drop y r).testBit s).length) := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons s l ih =>
      intro nd
      obtain ⟨n1, n2⟩ := List.nodup_cons.mp nd
      obtain ⟨a, b⟩ := ih n2
      by_cases e : s = r
      · subst e
        have b := b n1
        refine ⟨?_, fun h => (h (by simp)).elim⟩
        have : (drop y s).testBit s = false := by rw [drop_bit h]; simp
        simp only [List.filter_cons, h, this, if_true, List.length_cons]; simp; omega
      · have : (drop y r).testBit s = y.testBit s := by rw [drop_bit h]; simp [e]
        simp only [List.filter_cons, this]
        cases y.testBit s
        · simp only [Bool.false_eq_true, if_false]
          exact ⟨a, fun h => b fun m => h (by simp [m])⟩
        · simp only [if_true, List.length_cons]
          exact ⟨by omega, fun h => by rw [b fun m => h (by simp [m])]⟩
  exact (aux _ List.nodup_range).1

theorem mask_bit (p : I → Bool) (d : I) (cs : List I) (s : Nat) (h : s < cs.length) :
    (mask p cs).testBit s = p (cs.getD s d) := by
  induction cs generalizing s with
  | nil => simp at h
  | cons c cs ih =>
    cases s with
    | zero => rw [Nat.testBit_zero]; cases e : p c <;> simp [mask, e]
    | succ s =>
      have : mask p (c::cs) / 2 = mask p cs := by simp only [mask]; split <;> omega
      rw [Nat.testBit_succ, this, ih s (by simpa using h)]; simp

end Karp
end LeapsInBounds.Proofs.Zarankiewicz17
