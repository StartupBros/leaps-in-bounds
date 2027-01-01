import LeapsInBounds.Proofs.WeightedSchurMasks
import Mathlib.Tactic

/-!
# A restricted Schur threshold for four colors

There must be a monochromatic x,y,x+y with x+y+min x y ≤ 62 and
positive summands. Equivalently, order the summands so that x ≤ y and
require 2x+y ≤ 62. The restriction comes from a flat side of a partition
in FiniteUnionsSlack. Soundness is one-sided: missing exclusion bits or a
bad branching order could delay the proof but cannot prove a false bound.
-/

namespace LeapsInBounds.Proofs.WeightedSchur

open WeightedSchurMasks

variable {g : ℕ → Fin 4} {i j : Fin 4} {s f x : ℕ}

def Rule (g : ℕ → Fin 4) : Prop :=
  ∀ x y, 1 ≤ x → 1 ≤ y → x+y+min x y ≤ 62 → g x = g y → g (x+y) ≠ g x

def Marked (g : ℕ → Fin 4) (i : Fin 4) (z : ℕ) : Prop :=
  (1 ≤ z ∧ z ≤ 61 ∧ g z = i) ∨ (67 ≤ z ∧ z ≤ 127 ∧ g (128-z) = i)

structure Valid (g : ℕ → Fin 4) (i : Fin 4) (s f : ℕ) : Prop where
  mem : ∀ z, s.testBit z = true → Marked g i z
  ban : ∀ z, 1 ≤ z → z ≤ 61 → f.testBit z = true → g z ≠ i
  empty : s = 0 → f = 0

theorem blank (g : ℕ → Fin 4) (i : Fin 4) : Valid g i 0 0 := by
  constructor
  · simp
  · simp
  · simp

theorem Valid.relabel (h : Valid g i s f) (hs : s = 0) (j : Fin 4) :
    Valid g j s f := by
  rw [h.empty hs, hs]
  exact blank ..

theorem add_nonzero (s x : ℕ) : add s x ≠ 0 := by
  have hit : (add s x).testBit x = true := by
    simp [add, Nat.testBit_or, Nat.testBit_two_pow]
  intro h
  simp [h] at hit

theorem Valid.step (h : Valid g i s f) (r : Rule g)
    (h₁ : 1 ≤ x) (h₂ : x ≤ 61) (he : g x = i) :
    Valid g i (add s x) (upd s f x) := by
  have mem : ∀ z, (add s x).testBit z = true → Marked g i z := by
    intro z hz
    simp only [add, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_iff] at hz
    rcases hz with (hz | rfl) | rfl
    · exact h.mem z hz
    · exact .inl ⟨h₁, h₂, he⟩
    · exact .inr ⟨by omega, by omega, by rwa [show 128-(128-x)=x by omega]⟩
  refine ⟨mem, ?_, fun eq => False.elim (add_nonzero _ _ eq)⟩
  intro z hz hz' hf hzcol
  have front (w : ℕ) (hw : w ≤ 61) (hit : (add s x).testBit w = true) :
      1 ≤ w ∧ g w = i := by
    rcases mem _ hit with ⟨hp,_,e⟩ | ⟨hp,_,_⟩
    · exact ⟨hp,e⟩
    · omega
  simp only [upd, low, Nat.testBit_or, Nat.testBit_and, Nat.testBit_two_pow_sub_one,
    Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_iff] at hf
  rcases hf with (((hf | a) | b) | c) | d
  · exact h.ban z hz hz' hf hzcol
  · obtain ⟨⟨hge,hit⟩,hlim⟩ := a
    obtain ⟨hp,e⟩ := front (z-x) (by omega) hit
    apply r x (z-x) h₁ hp (by omega) (he.trans e.symm)
    rw [show x+(z-x)=z by omega, he, hzcol]
  · obtain ⟨hit,hlim⟩ := b
    obtain ⟨_,e⟩ := front (x+z) (by omega) hit
    exact r x z h₁ hz (by omega) (he.trans hzcol.symm) (e.trans he.symm)
  · obtain ⟨hit,hlim⟩ := c
    rcases mem _ hit with ⟨_,hle,_⟩ | ⟨_,hle,e⟩
    · omega
    have hh : z ≤ 62-x ∨ 2*x-62 ≤ z := hlim.imp (by omega) And.left
    have ey : g (x-z) = i := by rwa [show x-z=128-(128-x+z) by omega]
    apply r z (x-z) hz (by omega) (by omega) (hzcol.trans ey.symm)
    rw [show z+(x-z)=x by omega, he, hzcol]
  · split at d
    · rename_i hd
      simp only [beq_iff_eq] at hd
      simp only [Nat.testBit_two_pow, decide_eq_true_iff] at d
      apply r z z hz hz (by omega) rfl
      rw [show z+z=x by omega, he, hzcol]
    · simp at d

def Cover (i j l m : Fin 4) := ∀ t, t = i ∨ t = j ∨ t = l ∨ t = m

/-- Unused slots form a suffix. We can permute their color names freely. -/
theorem sound (r : Rule g) (k u a fa b fb c fc d fd : ℕ)
    (i j l m : Fin 4) (hcol : Cover i j l m)
    (ha : Valid g i a fa) (hb : Valid g j b fb)
    (hc : Valid g l c fc) (hd : Valid g m d fd)
    (hab : a = 0 → b = 0) (hbc : b = 0 → c = 0) (hcd : c = 0 → d = 0)
    (h : tree k u a fa b fb c fc d fd = true) : False := by
  induction k generalizing u a fa b fb c fc d fd i j l m with
  | zero => simp [tree] at h
  | succ k ih =>
    let x := choose u fa fb fc fd
    let v := u - 2^x
    have h₁ : 1 ≤ x := by unfold x choose; simp
    have h₂ : x ≤ 61 := by unfold x choose; simp
    rw [tree] at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨hA,hB⟩,hC⟩,hD⟩ := h
    have playA (i' j' l' m' : Fin 4) (cov : Cover i' j' l' m')
        (aa : Valid g i' a fa) (bb : Valid g j' b fb)
        (cc : Valid g l' c fc) (dd : Valid g m' d fd) (e : g x = i') : False := by
      rcases hA with ban | step
      · exact aa.ban x h₁ h₂ ban e
      · exact ih v _ _ _ _ _ _ _ _ _ _ _ _ cov (aa.step r h₁ h₂ e) bb cc dd
          (fun eq => False.elim (add_nonzero _ _ eq)) hbc hcd step
    have playB (j' l' m' : Fin 4) (cov : Cover i j' l' m')
        (bb : Valid g j' b fb) (cc : Valid g l' c fc) (dd : Valid g m' d fd)
        (nz : a ≠ 0) (e : g x = j') : False := by
      rcases hB with (zero | ban) | step
      · exact nz zero
      · exact bb.ban x h₁ h₂ ban e
      · exact ih v _ _ _ _ _ _ _ _ _ _ _ _ cov ha (bb.step r h₁ h₂ e) cc dd
          (fun eq => False.elim (nz eq)) (fun eq => False.elim (add_nonzero _ _ eq)) hcd step
    have playC (l' m' : Fin 4) (cov : Cover i j l' m')
        (cc : Valid g l' c fc) (dd : Valid g m' d fd)
        (nz : b ≠ 0) (e : g x = l') : False := by
      rcases hC with (zero | ban) | step
      · exact nz zero
      · exact cc.ban x h₁ h₂ ban e
      · exact ih v _ _ _ _ _ _ _ _ _ _ _ _ cov ha hb (cc.step r h₁ h₂ e) dd
          hab (fun eq => False.elim (nz eq)) (fun eq => False.elim (add_nonzero _ _ eq)) step
    rcases hcol (g x) with e|e|e|e
    · exact playA i j l m hcol ha hb hc hd e
    · by_cases h0 : a = 0
      · exact playA j i l m (fun t => (hcol t).elim (fun h => Or.inr (Or.inl h))
          (fun u' => u'.elim (fun h => Or.inl h)
            (fun v' => v'.elim (fun h => Or.inr (Or.inr (Or.inl h))) (fun h => Or.inr (Or.inr (Or.inr h))))))
          (ha.relabel h0 j) (hb.relabel (hab h0) i) hc hd e
      · exact playB j l m hcol hb hc hd h0 e
    · by_cases h0 : a = 0
      · exact playA l j i m (fun t => (hcol t).elim (fun h => Or.inr (Or.inr (Or.inl h)))
          (fun u' => u'.elim (fun h => Or.inr (Or.inl h))
            (fun v' => v'.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inr (Or.inr h))))))
          (ha.relabel h0 l) hb (hc.relabel (hbc (hab h0)) i) hd e
      by_cases h1 : b = 0
      · exact playB l j m (fun t => (hcol t).elim (fun h => Or.inl h)
          (fun u' => u'.elim (fun h => Or.inr (Or.inr (Or.inl h)))
            (fun v' => v'.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr (Or.inr h))))))
          (hb.relabel h1 l) (hc.relabel (hbc h1) j) hd h0 e
      exact playC l m hcol hc hd h1 e
    · by_cases h0 : a = 0
      · exact playA m j l i (fun t => (hcol t).elim (fun h => Or.inr (Or.inr (Or.inr h)))
          (fun u' => u'.elim (fun h => Or.inr (Or.inl h))
            (fun v' => v'.elim (fun h => Or.inr (Or.inr (Or.inl h))) (fun h => Or.inl h))))
          (ha.relabel h0 m) hb hc (hd.relabel (hcd (hbc (hab h0))) i) e
      by_cases h1 : b = 0
      · exact playB m l j (fun t => (hcol t).elim (fun h => Or.inl h)
          (fun u' => u'.elim (fun h => Or.inr (Or.inr (Or.inr h)))
            (fun v' => v'.elim (fun h => Or.inr (Or.inr (Or.inl h))) (fun h => Or.inr (Or.inl h)))))
          (hb.relabel h1 m) hc (hd.relabel (hcd (hbc h1)) j) h0 e
      by_cases h2 : c = 0
      · exact playC m l (fun t => (hcol t).elim (fun h => Or.inl h)
          (fun u' => u'.elim (fun h => Or.inr (Or.inl h))
            (fun v' => v'.elim (fun h => Or.inr (Or.inr (Or.inr h))) (fun h => Or.inr (Or.inr (Or.inl h))))))
          (hc.relabel h2 m) (hd.relabel (hcd h2) l) h1 e
      rcases hD with (zero | ban) | step
      · exact h2 zero
      · exact hd.ban x h₁ h₂ ban e
      · exact ih v _ _ _ _ _ _ _ _ _ _ _ _ hcol ha hb hc (hd.step r h₁ h₂ e)
          hab hbc (fun eq => False.elim (h2 eq)) step

theorem contradiction (r : Rule g) : False :=
  sound r 61 4611686018427387902 0 0 0 0 0 0 0 0 0 1 2 3
    (by unfold Cover; decide) (blank ..) (blank ..) (blank ..) (blank ..)
    id id id closed.result

end LeapsInBounds.Proofs.WeightedSchur
