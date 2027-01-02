import LeapsInBounds.Proofs.Zarankiewicz17.Caps181
import LeapsInBounds.Proofs.Zarankiewicz17.RunsB0
import LeapsInBounds.Proofs.Zarankiewicz17.RunsA0

namespace LeapsInBounds.Proofs.Zarankiewicz17
/-! The bound z(17;4) ≤ 180. -/
namespace Karp
open Z17 Z17Core LeapsInBounds.Zarankiewicz

theorem done10 : Done10 := fun f h => K10.up8 f (Nat.zero_le _) h
theorem done11 : Done11 := fun f h => K11.up3 f (Nat.zero_le _) h

theorem anti181 : ∀ d ≤ 17, ∀ c ≤ 17, entry W181.g d c + entry W181.g c d = 2 * W181.off := by decide +kernel
theorem mn181 : ∀ d ≤ 17, ∀ c ≤ 17, ∀ c' ≤ c, entry W181.mn d c ≤ entry W181.g d c' := by decide +kernel
theorem run181 : ∀ d ≤ 17, scan (W181.g.getD d []) (W181.mn.getD d []) (W181.cap.getD d []) ((W181.off+17*W181.m)*d) d 40 17 d 0
    (W181.m*181) = true := by decide +kernel

theorem flat_weight (M : Square) : ((List.finRange 17).flatMap fun r => (List.finRange 17).filter fun c => M r c).length = weight M := by
  have len {α β : Type} (l : List α) (f : α → List β) : (l.flatMap f).length = (l.map fun a => (f a).length).sum := by
    induction l with
    | nil => rfl
    | cons a l ih => simp [List.flatMap_cons,ih]
  rw [len]; rfl

theorem upper180 : UpperBound 17 4 180 := by
  have list : ∀ M : Fin 17 → Fin 17 → Bool, (¬ ∃ rows cols : List (Fin 17), rows.Nodup ∧ rows.length = 4 ∧ cols.Nodup ∧ cols.length = 4 ∧
      ∀ r ∈ rows, ∀ c ∈ cols, M r c = true) →
      ((List.finRange 17).flatMap fun r => (List.finRange 17).filter fun c => M r c).length ≤ 180 := by
    intro M hf
    refine Nat.le_trans (Nat.le_of_eq (flat_weight M)) ?_
    have free : Free M := by
      intro r c nr nc hr h
      apply Nat.le_of_not_lt; intro gt
      exact hf ⟨r.take 4, c.take 4, nr.sublist (List.take_sublist _ _), by rw [List.length_take]; omega,
        nc.sublist (List.take_sublist _ _), by rw [List.length_take]; omega,
        fun i hi j hj => h i (List.mem_of_mem_take hi) j (List.mem_of_mem_take hj)⟩
    refine below 180 (fun N fN wN => ?_) M ?_
    · exact reduce (W := 181) anti181 mn181 run181 N wN (capped181 done10 done11 N fN wN)
        (capped181 done10 done11 (tr N) (flipFree fN) ((transposeWeight N).trans wN))
    · intro a b c d h1 h2 h3
      refine free [a,b,c,d] _ ?_ ((List.nodup_finRange 17).filter _) (by simp) ?_
      · have ne : ∀ x y : Fin 17, x < y → x ≠ y := fun x y h e => by subst e; exact Nat.lt_irrefl _ h
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
        exact ⟨⟨ne _ _ h1, ne _ _ (Nat.lt_trans h1 h2), ne _ _ (Nat.lt_trans (Nat.lt_trans h1 h2) h3)⟩,
          ⟨ne _ _ h2, ne _ _ (Nat.lt_trans h2 h3)⟩, ne _ _ h3, not_false⟩
      · intro r hr j hj
        have h4 := (List.mem_filter.mp hj).2
        simp only [Bool.and_eq_true] at h4
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · exact h4.1.1.1
        · exact h4.1.1.2
        · exact h4.1.2
        · exact h4.2
  simp only [UpperBound, rectangle_iff, count_eq]
  exact list
end Karp
theorem upper180 : LeapsInBounds.Zarankiewicz.UpperBound 17 4 180 := Karp.upper180
end LeapsInBounds.Proofs.Zarankiewicz17
