import LeapsInBounds.Proofs.Zarankiewicz18.Nine
import LeapsInBounds.Proofs.Zarankiewicz18.Match
import LeapsInBounds.Proofs.Zarankiewicz18.Reduce
import LeapsInBounds.Proofs.Zarankiewicz18.Weights201
import LeapsInBounds.Proofs.Zarankiewicz18.Ten
import LeapsInBounds.Proofs.Zarankiewicz18.Cap11

namespace LeapsInBounds.Proofs.Zarankiewicz18
/-! The bound z(18;4) ≤ 200. -/
namespace Karp
open Z18 Z18Eq196 LeapsInBounds.Zarankiewicz

theorem capped201 (M : Square) (free : Free M) (w : weight M = 201) : Capped W201.cap M := by
  intro i c nd hit pos
  have hd := deg_le M i
  have le : c.length ≤ 18 := by
    have := (List.subperm_of_subset nd (fun j _ => allIds j : c ⊆ ids)).length_le
    simpa [ids] using this
  have big : (c.map (deg (tr M))).sum ≤ 18 * c.length := by
    clear hit pos nd le
    induction c with
    | nil => simp
    | cons j c ih => have := deg_le (tr M) j; simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
  have t : ∀ d : Fin 19, ∀ k : Fin 19, 1 ≤ k.val →
      (if h : k.val ≤ 8 then cap k.val + k.val else if k.val = 9 then 106 else if k.val = 10 then 116 else
        if k.val = 11 ∧ d.val ≤ 13 then 122 else 18 * k.val) ≤ entry W201.cap d.val k.val := by decide +kernel
  refine Nat.le_trans ?_ (t ⟨deg M i, by omega⟩ ⟨c.length, by omega⟩ pos)
  show _ ≤ (if h : c.length ≤ 8 then cap c.length + c.length else if c.length = 9 then 106 else if c.length = 10 then 116 else
        if c.length = 11 ∧ deg M i ≤ 13 then 122 else 18 * c.length)
  split
  · exact smallBound M free i c nd hit (by assumption)
  split
  · exact Quad.width9 M free i c nd hit (by assumption)
  split
  · exact K10.cap10 M free i c nd hit (by assumption)
  split
  · rename_i h; exact K11.cap11 M free w i h.2 c nd hit h.1
  · exact big

theorem anti201 : ∀ d ≤ 18, ∀ c ≤ 18, entry W201.g d c + entry W201.g c d = 2 * W201.off := by decide +kernel
theorem mn201 : ∀ d ≤ 18, ∀ c ≤ 18, ∀ c' ≤ c, entry W201.mn d c ≤ entry W201.g d c' := by decide +kernel
theorem run201 : ∀ d ≤ 18, scan (W201.g.getD d []) (W201.mn.getD d []) (W201.cap.getD d []) ((W201.off+18*W201.m)*d) d 40 18 d 0
    (W201.m*201) = true := by decide +kernel

theorem flat_weight (M : Square) : ((List.finRange 18).flatMap fun r => (List.finRange 18).filter fun c => M r c).length = weight M := by
  have len {α β : Type} (l : List α) (f : α → List β) : (l.flatMap f).length = (l.map fun a => (f a).length).sum := by
    induction l with
    | nil => rfl
    | cons a l ih => simp [List.flatMap_cons,ih]
  rw [len]; rfl

theorem upper200 : UpperBound 18 4 200 := by
  have list : ∀ M : Fin 18 → Fin 18 → Bool, (¬ ∃ rows cols : List (Fin 18), rows.Nodup ∧ rows.length = 4 ∧ cols.Nodup ∧ cols.length = 4 ∧
      ∀ r ∈ rows, ∀ c ∈ cols, M r c = true) →
      ((List.finRange 18).flatMap fun r => (List.finRange 18).filter fun c => M r c).length ≤ 200 := by
    intro M hf
    refine Nat.le_trans (Nat.le_of_eq (flat_weight M)) ?_
    have free : Free M := by
      intro r c nr nc hr h
      apply Nat.le_of_not_lt; intro gt
      exact hf ⟨r.take 4, c.take 4, nr.sublist (List.take_sublist _ _), by rw [List.length_take]; omega,
        nc.sublist (List.take_sublist _ _), by rw [List.length_take]; omega,
        fun i hi j hj => h i (List.mem_of_mem_take hi) j (List.mem_of_mem_take hj)⟩
    refine below 200 (fun N fN wN => ?_) M ?_
    · exact reduce (W := 201) anti201 mn201 run201 N wN (capped201 N fN wN)
        (capped201 (tr N) (flipFree fN) ((transposeWeight N).trans wN))
    · intro a b c d h1 h2 h3
      refine free [a,b,c,d] _ ?_ ((List.nodup_finRange 18).filter _) (by simp) ?_
      · have ne : ∀ x y : Fin 18, x < y → x ≠ y := fun x y h e => by subst e; exact Nat.lt_irrefl _ h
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
theorem upper200 : LeapsInBounds.Zarankiewicz.UpperBound 18 4 200 := Karp.upper200
end LeapsInBounds.Proofs.Zarankiewicz18
