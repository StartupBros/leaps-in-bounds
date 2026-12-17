module

public import LeapsInBounds.Statements.CoveringCode
public import LeapsInBounds.Proofs.TernaryCoveringSphere
import Mathlib.Tactic.FinCases
import Mathlib.Combinatorics.Pigeonhole

/-!
# `K₃(3, 1) ≥ 5`

The sphere-covering bound gives only `K₃(3, 1) ≥ 4`, since each ball of
radius 1 has 7 of the 27 words. Four balls can't cover them either: two of
four codewords agree in their first coordinate, so their balls share at least
2 words, leaving at most `4 · 7 - 2 = 26` words covered. This is Taussky and
Todd's bound (1948), and the argument follows A. Florath's CoveringCodes
library (https://github.com/florath/covering-codes-lean,
`CoveringCodes/Database/Sources/SmallLowerBounds/K_3_3_1.lean`; Copyright (c)
2026, Andreas Florath, BSD 3-Clause License).
-/

public section

namespace LeapsInBounds.Proofs.TernaryCoveringThreeOne

open LeapsInBounds.CoveringCode LeapsInBounds.Proofs.TernaryCoveringSphere Finset

lemma dist_le_one {x y : Fin 3 → Fin 3} (j : Fin 3) (h : ∀ i, i ≠ j → x i = y i) :
    hammingDist x y ≤ 1 := by
  unfold hammingDist
  calc (univ.filter fun i => x i ≠ y i).card ≤ ({j} : Finset (Fin 3)).card := by
        apply card_le_card
        intro i hi
        simp only [mem_filter, mem_univ, true_and] at hi
        simp only [mem_singleton]
        by_contra hne
        exact hi (h i hne)
    _ = 1 := card_singleton j

/-- Balls of radius 1 around two distinct words that agree in their first
coordinate share at least 2 words: `(a₀, a₁, b₂)` and `(a₀, b₁, a₂)`. -/
lemma two_le_card_inter (a b : Fin 3 → Fin 3) (hab : a ≠ b) (h : a 0 = b 0) :
    2 ≤ (ball a 1 ∩ ball b 1).card := by
  let p : Fin 3 → Fin 3 := fun i => if i = 2 then b 2 else a i
  let q : Fin 3 → Fin 3 := fun i => if i = 1 then b 1 else a i
  have hp : p ∈ ball a 1 ∩ ball b 1 := by
    simp only [mem_inter, mem_ball]
    constructor
    · exact dist_le_one 2 fun i hi => by simp [p, hi]
    · refine dist_le_one 1 fun i hi => ?_
      fin_cases i <;> simp_all [p]
  have hq : q ∈ ball a 1 ∩ ball b 1 := by
    simp only [mem_inter, mem_ball]
    constructor
    · exact dist_le_one 1 fun i hi => by simp [q, hi]
    · refine dist_le_one 2 fun i hi => ?_
      fin_cases i <;> simp_all [q]
  have hpq : p ≠ q := by
    intro hpq
    apply hab
    funext i
    have h1 : a 1 = b 1 := by simpa [p, q] using congrFun hpq 1
    have h2 : a 2 = b 2 := by simpa [p, q] using (congrFun hpq 2).symm
    fin_cases i
    · exact h
    · exact h1
    · exact h2
  calc 2 = ({p, q} : Finset _).card := (card_pair hpq).symm
    _ ≤ _ := card_le_card (by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption)

lemma card_ball_one (a : Fin 3 → Fin 3) : (ball a 1).card = 7 := by
  rw [card_ball]; decide

/-- `K₃(3, 1) ≥ 5`. -/
theorem lower : LowerBound 3 3 1 5 := by
  intro C hC
  by_contra hlt
  have hsphere := sphere_covering C hC
  have hvol : volume 3 1 = 7 := by decide
  rw [hvol] at hsphere
  have h4 : C.card = 4 := by norm_num at hsphere; omega
  -- two codewords agree in the first coordinate
  obtain ⟨a, ha, b, hb, hab, h0⟩ : ∃ a ∈ C, ∃ b ∈ C, a ≠ b ∧ a 0 = b 0 :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (t := (univ : Finset (Fin 3)))
      (by simp [h4]) (fun _ _ => mem_univ _)
  have hcover : (univ : Finset (Fin 3 → Fin 3)) ⊆
      (ball a 1 ∪ ball b 1) ∪ ((C.erase a).erase b).biUnion fun c => ball c 1 := by
    intro x _
    obtain ⟨c, hc, hd⟩ := hC x
    by_cases hca : c = a
    · subst hca; simp [mem_ball, hd]
    by_cases hcb : c = b
    · subst hcb; simp [mem_ball, hd]
    refine mem_union_right _ (mem_biUnion.mpr ⟨c, ?_, (mem_ball x c 1).mpr hd⟩)
    simp [hca, hcb, hc]
  have hrest : ((C.erase a).erase b).card = 2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hab.symm, hb⟩), card_erase_of_mem ha, h4]
  have h1 := card_le_card hcover
  have h2 := card_union_le (ball a 1 ∪ ball b 1) (((C.erase a).erase b).biUnion fun c => ball c 1)
  have h3 : (((C.erase a).erase b).biUnion fun c => ball c 1).card ≤ 14 := by
    refine card_biUnion_le.trans ?_
    simp [card_ball_one, hrest]
  have h4' := card_union_add_card_inter (ball a 1) (ball b 1)
  have h5 := two_le_card_inter a b hab h0
  rw [card_ball_one, card_ball_one] at h4'
  have huniv : (univ : Finset (Fin 3 → Fin 3)).card = 27 := by simp
  omega

end LeapsInBounds.Proofs.TernaryCoveringThreeOne
