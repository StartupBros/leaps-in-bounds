import LeapsInBounds.Proofs.FiniteUnionsMasks
import Mathlib.Tactic

/-!
# Soundness of the reflected Schur obstruction

A rank coloring on 1 through 64 satisfying reflection and avoiding a
monochromatic x + y = z is incompatible with the closed mask computation.
The proof is one-sided. Every set bit is justified, but neither the
heuristic nor the completeness of the masks is trusted.
-/

namespace LeapsInBounds.Proofs.FiniteUnionsReflected

open FiniteUnionsMasks

variable {g : ℕ → Fin 4} {i j : Fin 4} {s f x y : ℕ}

structure Rule (g : ℕ → Fin 4) : Prop where
  reflect : ∀ x, 1 ≤ x → x ≤ 32 → g (65-x) = g x
  avoid : ∀ x y, 1 ≤ x → 1 ≤ y → x+y ≤ 64 → g x = g y → g (x+y) ≠ g x

structure Valid (g : ℕ → Fin 4) (i : Fin 4) (s f : ℕ) : Prop where
  mem : ∀ z, s.testBit z = true → 1 ≤ z ∧ z ≤ 64 ∧ g z = i
  ban : ∀ z, 1 ≤ z → z ≤ 32 → f.testBit z = true → g z ≠ i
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
    (h₁ : 1 ≤ x) (h₂ : x ≤ 32) (he : g x = i) :
    Valid g i (add s x) (upd s f x) := by
  have hy : g (65-x) = i := (r.reflect x h₁ h₂).trans he
  have mem : ∀ z, (add s x).testBit z = true → 1 ≤ z ∧ z ≤ 64 ∧ g z = i := by
    intro z hz
    simp only [add, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_iff] at hz
    rcases hz with (hz | rfl) | rfl
    · exact h.mem z hz
    · exact ⟨h₁, by omega, he⟩
    · exact ⟨by omega, by omega, hy⟩
  refine ⟨mem, ?_, fun eq => False.elim (add_nonzero _ _ eq)⟩
  intro z hz hz' hf hzcol
  have shiftL (w : ℕ) (hw : 1 ≤ w) (ew : g w = i)
      (b : z ≥ w ∧ (add s x).testBit (z-w) = true) : False := by
    obtain ⟨hpos, _, hcol⟩ := mem _ b.2
    apply r.avoid w (z-w) hw hpos (by omega) (ew.trans hcol.symm)
    rw [show w + (z-w) = z by omega, hzcol, ew]
  have shiftR (w : ℕ) (hw : 1 ≤ w) (ew : g w = i)
      (b : (add s x).testBit (w+z) = true) : False := by
    obtain ⟨_, hle, hcol⟩ := mem _ b
    exact r.avoid w z hw hz hle (ew.trans hzcol.symm) (hcol.trans ew.symm)
  simp only [upd, Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_iff] at hf
  rcases hf with ((((hf | b) | b) | b) | b) | b
  · exact h.ban z hz hz' hf hzcol
  · exact shiftL x h₁ he b
  · exact shiftL (65-x) (by omega) hy b
  · exact shiftR x h₁ he b
  · exact shiftR (65-x) (by omega) hy b
  · apply r.avoid z z hz hz (by omega) rfl
    split at b
    · rename_i hp
      have hp' : x % 2 = 0 := by simpa using hp
      rw [show z+z=x by omega, he, hzcol]
    · rename_i hp
      have hp' : x % 2 ≠ 0 := by simpa using hp
      rw [show z+z=65-x by omega, hy, hzcol]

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
    have h₂ : x ≤ 32 := by unfold x choose; simp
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
  sound r 32 8589934590 0 0 0 0 0 0 0 0 0 1 2 3
    (by unfold Cover; decide) (blank ..) (blank ..) (blank ..) (blank ..)
    id id id closed.result

end LeapsInBounds.Proofs.FiniteUnionsReflected
