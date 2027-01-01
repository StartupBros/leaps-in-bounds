import Mathlib.Tactic
import Mathlib.Data.Finset.Powerset

/-!
# A two-sided exchange lemma

On the t-subsets of a 2t-set, a nonzero label cannot be present on
at least one of each complementary pair, agree across exchanges when
both labels are nonzero, and differ across intersections of size at
most one when both labels are nonzero.

In particular, for any labeling of (t-1)-subsets that distinguishes
disjoint sets, some partition into halves has no monochromatic half:
otherwise label each monochromatic half by its common label, reserving
zero for other halves.

The proof integrates an integer increment on the Johnson graph. It uses no
classification of colorings and does not enumerate subsets.
-/

namespace LeapsInBounds.Proofs.FiniteUnionsExchange

open Finset

variable {α : Type*} [DecidableEq α] {t : ℕ}

/-- A vertex in the layer of t-sets of U. -/
def Layer (U : Finset α) (t : ℕ) (A : Finset α) : Prop :=
  A ⊆ U ∧ A.card = t

/-- Equality or one exchange. -/
def Near (t : ℕ) (A B : Finset α) : Prop := (A ∪ B).card ≤ t + 1

theorem Near.symm {A B : Finset α} (h : Near t A B) : Near t B A := by
  simpa [Near, union_comm] using h

theorem Layer.refl {U A : Finset α} (h : Layer U t A) : Near t A A := by
  simp [Near, h.2]

theorem Layer.lift {U A : Finset α} (h : Layer U t A) (x : α) : Layer (insert x U) t A :=
  ⟨h.1.trans (subset_insert x U), h.2⟩

/-- Project two neighboring sets onto the old layer by dropping x, filling
one place if needed. -/
theorem common {U A B : Finset α} {x : α} (hx : x ∉ U) (ht : t ≤ U.card)
    (ha : Layer (insert x U) t A) (hb : Layer (insert x U) t B)
    (hab : Near t A B) : ∃ C, Layer U t C ∧ Near t A C ∧ Near t B C := by
  by_cases hu : x ∈ A ∪ B
  · have hsub : (A ∪ B).erase x ⊆ U := by
      intro a h
      obtain ⟨hne, hi⟩ := mem_erase.mp h
      exact (mem_insert.mp (union_subset ha.1 hb.1 hi)).resolve_left hne
    have hsize : ((A ∪ B).erase x).card ≤ t := by
      rw [card_erase_of_mem hu]
      unfold Near at hab
      omega
    obtain ⟨C, hC, hCU, hCt⟩ := exists_subsuperset_card_eq hsub hsize ht
    have h : A ∪ B ⊆ insert x C := by
      intro a he
      by_cases hax : a = x
      · exact mem_insert.mpr (.inl hax)
      exact mem_insert.mpr (.inr (hC (mem_erase.mpr ⟨hax, he⟩)))
    have hc : (insert x C).card ≤ t + 1 := by
      rw [card_insert_of_notMem (fun e => hx (hCU e)), hCt]
    exact ⟨C, ⟨hCU, hCt⟩, (card_le_card (union_subset (subset_union_left.trans h)
      (subset_insert x C))).trans hc, (card_le_card (union_subset (subset_union_right.trans h)
      (subset_insert x C))).trans hc⟩
  · refine ⟨A, ⟨?_, ha.2⟩, ha.refl, hab.symm⟩
    intro a h
    exact (mem_insert.mp (ha.1 h)).resolve_left (by
      rintro rfl
      exact hu (mem_union_left _ h))

/-- All old neighbors of a new vertex contain its (t-1)-element trace. -/
theorem old_clique {U A B C : Finset α} {x : α} (hx : x ∉ U)
    (ha : Layer (insert x U) t A) (hax : x ∈ A) (hb : Layer U t B) (hc : Layer U t C)
    (hab : Near t A B) (hac : Near t A C) : Near t B C := by
  have he : A.erase x ⊆ B ∩ C := by
    have sub : ∀ Z, Layer U t Z → Near t A Z → A.erase x ⊆ Z := by
      intro Z hz h
      have heq : insert x Z = A ∪ Z :=
        eq_of_subset_of_card_le (insert_subset (mem_union_left _ hax) subset_union_right)
          (by rw [card_insert_of_notMem (fun e => hx (hz.1 e)), hz.2]; exact h)
      intro z hzx
      obtain ⟨hne, hz'⟩ := mem_erase.mp hzx
      exact (mem_insert.mp (heq.symm ▸ (mem_union_left Z hz' : z ∈ A ∪ Z))).resolve_left hne
    exact subset_inter (sub _ hb hab) (sub _ hc hac)
  have h := card_le_card he
  rw [card_erase_of_mem hax, ha.2] at h
  have hc' := card_union_add_card_inter B C
  rw [hb.2, hc.2] at hc'
  unfold Near
  omega

/-- Vanishing around triangles suffices for an integer edge increment to
be a difference of vertex potentials. -/
theorem potential (U : Finset α) (w : Finset α → Finset α → ℤ)
    (tri : ∀ A B C, Layer U t A → Layer U t B → Layer U t C →
      Near t A B → Near t B C → Near t A C → w A B + w B C = w A C) :
    ∃ f : Finset α → ℤ, ∀ A B, Layer U t A → Layer U t B → Near t A B →
      f B = f A + w A B := by
  classical
  induction U using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0, fun A B ha hb hab => ?_⟩
    have e := (Finset.Subset.antisymm ha.1 (empty_subset _)).trans (Finset.Subset.antisymm hb.1 (empty_subset _)).symm
    subst B
    have := tri A A A ha ha ha hab hab hab
    omega
  | @insert x U hx ih =>
    by_cases ht : t ≤ U.card
    · obtain ⟨f, hf⟩ := ih fun A B C ha hb hc =>
        tri A B C (ha.lift x) (hb.lift x) (hc.lift x)
      have extend : ∀ A, Layer (insert x U) t A →
          ∃ v : ℤ, ∀ B, Layer U t B → Near t A B → v = f B + w B A := by
        intro A ha
        by_cases hax : x ∈ A
        · obtain ⟨C, hc, hac, -⟩ := common hx ht ha ha ha.refl
          refine ⟨f C + w C A, fun B hb hab => ?_⟩
          have hbc := old_clique hx ha hax hb hc hab hac
          rw [hf B C hb hc hbc, add_assoc, tri B C A (hb.lift x) (hc.lift x) ha
            hbc hac.symm hab.symm]
        · have ha' : Layer U t A := by
            refine ⟨fun a h => (mem_insert.mp (ha.1 h)).resolve_left ?_, ha.2⟩
            exact fun e => hax (e ▸ h)
          exact ⟨f A, fun B hb hab => hf B A hb ha' hab.symm⟩
      choose! g hg using extend
      refine ⟨g, fun A B ha hb hab => ?_⟩
      obtain ⟨C, hc, hac, hbc⟩ := common hx ht ha hb hab
      rw [hg A ha C hc hac, hg B hb C hc hbc, add_assoc,
        tri C A B (hc.lift x) ha hb hac.symm hab hbc.symm]
    · refine ⟨fun _ => 0, fun A B ha hb hab => ?_⟩
      have h : (insert x U).card ≤ t := by rw [card_insert_of_notMem hx]; omega
      have e := (eq_of_subset_of_card_le ha.1 (ha.2.symm ▸ h : (insert x U).card ≤ A.card)).trans
        (eq_of_subset_of_card_le hb.1 (hb.2.symm ▸ h : (insert x U).card ≤ B.card)).symm
      subst B
      have := tri A A A ha ha ha hab hab hab
      omega

/-- The same deletion proves connectivity of the layer. -/
theorem constant {β : Type*} (U : Finset α) (f : Finset α → β)
    (hf : ∀ A B, Layer U t A → Layer U t B → Near t A B → f A = f B)
    {A B : Finset α} (ha : Layer U t A) (hb : Layer U t B) : f A = f B := by
  induction U using Finset.induction_on generalizing A B with
  | empty =>
    exact congrArg f ((Finset.Subset.antisymm ha.1 (empty_subset _)).trans
      (Finset.Subset.antisymm hb.1 (empty_subset _)).symm)
  | @insert x U hx ih =>
    by_cases ht : t ≤ U.card
    · obtain ⟨C, hc, hac, -⟩ := common hx ht ha ha ha.refl
      obtain ⟨D, hd, hbd, -⟩ := common hx ht hb hb hb.refl
      rw [hf A C ha (hc.lift x) hac, hf B D hb (hd.lift x) hbd]
      exact ih (fun P Q hp hq => hf P Q (hp.lift x) (hq.lift x)) hc hd
    · apply hf _ _ ha hb
      exact (card_le_card (union_subset ha.1 hb.1)).trans (by
        rw [card_insert_of_notMem hx]; omega)

variable [Fintype α]

theorem layer_compl {A : Finset α} (hn : Fintype.card α = 2*t)
    (h : Layer univ t A) : Layer univ t Aᶜ := by
  refine ⟨subset_univ _, ?_⟩
  rw [card_compl, hn, h.2]
  omega

theorem near_compl {A B : Finset α} (hn : Fintype.card α = 2*t)
    (ha : Layer univ t A) (hb : Layer univ t B)
    (h : Near t A B) : Near t Aᶜ Bᶜ := by
  have hx := card_union_add_card_inter A B
  rw [ha.2, hb.2] at hx
  unfold Near at *
  rw [← compl_inter, card_compl, hn]
  omega

theorem small_meet {A B : Finset α} (ha : Layer univ t A)
    (hb : Layer univ t B) (h : Near t A B) : (A ∩ Bᶜ).card ≤ 1 := by
  have hx := card_union_add_card_inter A B
  rw [ha.2, hb.2] at hx
  unfold Near at h
  rw [← sdiff_eq_inter_compl, card_sdiff, ha.2, inter_comm B]
  omega

/-- There is no assignment of a nonzero label to at least one side of
each bisection in which adjacent labelled halves agree, while labelled
halves meeting in at most one point disagree. -/
theorem obstruction (hn : Fintype.card α = 2*t) (L : Finset α → ℕ)
    (cover : ∀ A, Layer univ t A → L A ≠ 0 ∨ L Aᶜ ≠ 0)
    (same : ∀ A B, Layer univ t A → Layer univ t B → Near t A B →
      L A ≠ 0 → L B ≠ 0 → L A = L B)
    (apart : ∀ A B, Layer univ t A → Layer univ t B → (A ∩ B).card ≤ 1 →
      L A ≠ 0 → L B ≠ 0 → L A ≠ L B) : False := by
  let v := fun A => max (L A) (L Aᶜ)
  let s := fun A => if L A > L Aᶜ then (1 : ℤ) else 0
  have swap (A : Finset α) : v Aᶜ = v A := by simp [v, max_comm]
  have splitSide (A : Finset α) (ha : Layer univ t A) : s A + s Aᶜ = 1 := by
    have h1 := cover A ha
    have h2 := apart A Aᶜ ha (layer_compl hn ha) (by simp)
    simp only [s, compl_compl]
    split_ifs <;> omega
  have step (A B : Finset α) (ha : Layer univ t A) (hb : Layer univ t B)
      (h : Near t A B) : v A = v B ↔ s A = s B := by
    have ha' := layer_compl hn ha
    have hb' := layer_compl hn hb
    have h₁ := same A B ha hb h
    have h₂ := same Aᶜ Bᶜ ha' hb' (near_compl hn ha hb h)
    have h₃ := apart A Bᶜ ha hb' (small_meet ha hb h)
    have h₄ := apart B Aᶜ hb ha' (small_meet hb ha h.symm)
    have ca := cover A ha
    have cb := cover B hb
    simp only [s, v]
    split_ifs <;> omega
  let w := fun A B => if v A < v B then (1 : ℤ) else if v B < v A then -1 else 0
  have tri (A B C : Finset α) (ha : Layer univ t A) (hb : Layer univ t B)
      (hc : Layer univ t C) (h : Near t A B) (g : Near t B C) (j : Near t A C) :
      w A B + w B C = w A C := by
    have h₁ := step A B ha hb h
    have h₂ := step B C hb hc g
    have h₃ := step A C ha hc j
    have hs (X) : s X = 0 ∨ s X = 1 := by unfold s; split <;> simp
    have hq : v A = v B ∨ v A = v C ∨ v B = v C := by
      have := hs A
      have := hs B
      have := hs C
      omega
    dsimp only [w]
    rcases hq with e|e|e <;> rw [e] <;> split_ifs <;> omega
  obtain ⟨f, hf⟩ := potential univ w tri
  obtain ⟨A, ha, he⟩ := exists_subset_card_eq
    (show t ≤ (univ : Finset α).card by rw [card_univ, hn]; omega)
  have hA : Layer univ t A := ⟨ha, he⟩
  have hC := layer_compl hn hA
  have hdiff : ∀ X Y, Layer univ t X → Layer univ t Y → Near t X Y →
      f X - f Xᶜ = f Y - f Yᶜ := by
    intro X Y hx hy h
    have e : w Xᶜ Yᶜ = w X Y := by simp only [w, swap]
    rw [hf X Y hx hy h, hf Xᶜ Yᶜ (layer_compl hn hx) (layer_compl hn hy)
      (near_compl hn hx hy h), e]
    omega
  have hpar : ∀ X Y, Layer univ t X → Layer univ t Y → Near t X Y →
      (f X - s X) % 2 = (f Y - s Y) % 2 := by
    intro X Y hx hy h
    have hs := step X Y hx hy h
    rw [hf X Y hx hy h]
    have hX : s X = 0 ∨ s X = 1 := by unfold s; split <;> simp
    have hY : s Y = 0 ∨ s Y = 1 := by unfold s; split <;> simp
    dsimp only [w]
    split_ifs <;> omega
  have heq := constant univ (fun Z => f Z - f Zᶜ) hdiff hA hC
  have hp := constant univ (fun Z => (f Z - s Z) % 2) hpar hA hC
  have hs := splitSide A hA
  have hsA : s A = 0 ∨ s A = 1 := by unfold s; split <;> simp
  simp only [compl_compl] at heq
  omega

end LeapsInBounds.Proofs.FiniteUnionsExchange
