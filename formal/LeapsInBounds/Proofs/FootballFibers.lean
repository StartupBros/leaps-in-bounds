module

public import LeapsInBounds.Proofs.TernaryCoveringSphere
public import LeapsInBounds.Proofs.FootballAdjacency
public import Mathlib.Algebra.BigOperators.Fin

/-!
# From covering codes to four-coordinate occupancy counts

Split a ticket into one free prediction and four fixed predictions. A ticket
with the same four predictions covers three possible outcomes in the fibre.
A ticket in a neighbouring fibre covers at most one. We express the resulting
inequalities using base-three indices for the finite prefix search.
-/

public section

namespace LeapsInBounds.Proofs.FootballFibers

open Finset LeapsInBounds.CoveringCode LeapsInBounds.Proofs.TernaryCoveringSphere

abbrev Word (n : Nat) := Fin n → Fin 3

/-- Number of tickets with the specified four-symbol projection. -/
def count (C : Finset (Word 5)) (v : Word 4) : Nat :=
  ∑ c ∈ C, if Fin.tail c = v then 1 else 0

theorem total (C : Finset (Word 5)) : ∑ v, count C v = C.card := by
  unfold count
  rw [sum_comm]
  simp

theorem capacity (C : Finset (Word 5)) (v : Word 4) : count C v ≤ 3 := by
  have h : (C.filter fun c => Fin.tail c = v) ⊆
      (univ : Finset (Fin 3)).image (fun a => Fin.cons a v) := by
    intro c hc
    exact mem_image.mpr ⟨c 0, mem_univ _, (mem_filter.mp hc).2 ▸ Fin.cons_self_tail c⟩
  calc count C v = (C.filter fun c => Fin.tail c = v).card := by simp [count]
       _ ≤ _ := card_le_card h
       _ ≤ (univ : Finset (Fin 3)).card := card_image_le
       _ = 3 := by simp

private def heads (u : Word 4) (c : Word 5) : Finset (Fin 3) :=
  if Fin.tail c = u then univ else if hammingDist u (Fin.tail c) ≤ 1 then {c 0} else ∅

private theorem mem_heads {a : Fin 3} {u : Word 4} {c : Word 5}
    (h : hammingDist (Fin.cons a u) c ≤ 1) : a ∈ heads u c := by
  rw [hammingDist_eq_tail, Fin.cons_zero, Fin.tail_cons] at h
  by_cases he : Fin.tail c = u
  · simp [heads, he]
  have hpos : hammingDist u (Fin.tail c) ≠ 0 := fun hz => he (eq_of_hammingDist_eq_zero hz).symm
  by_cases ha : a = c 0
  · simp [ha] at h
    simp [heads, he, h, ha]
  · simp only [ite_eq_right ha] at h
    omega

/-- Any smaller covering extends to exactly 26 distinct tickets. -/
theorem pad (C : Finset (Word 5)) (hc : IsCovering 1 C) (h : C.card ≤ 26) :
    ∃ D : Finset (Word 5), C ⊆ D ∧ IsCovering 1 D ∧ D.card = 26 := by
  have ht : 26 ≤ (univ : Finset (Word 5)).card := by simp [Word]
  obtain ⟨D, hCD, _, hsize⟩ := exists_subsuperset_card_eq (subset_univ C) h ht
  refine ⟨D, hCD, ?_, hsize⟩
  intro x
  obtain ⟨c, hmem, hd⟩ := hc x
  exact ⟨c, hCD hmem, hd⟩


open LeapsInBounds.Proofs.TernaryPoolSearch

abbrev encoding : Word 4 ≃ Fin 81 := finFunctionFinEquiv

def numeric (C : Finset (Word 5)) (i : Fin 81) : Nat := count C (encoding.symm i)

theorem numTotal (C : Finset (Word 5)) : ∑ i, numeric C i = C.card :=
  (Equiv.sum_comp encoding.symm (count C)).trans (total C)

theorem numCap (C : Finset (Word 5)) (i : Fin 81) : numeric C i ≤ 3 :=
  capacity C _

private def digits (x y : Nat) := ((List.range 4).filter fun k => x / 3^k % 3 != y / 3^k % 3).length
private theorem hamDigit (x y : Fin 81) : hammingDist (encoding.symm x) (encoding.symm y) = digits x y := by
  unfold hammingDist
  simp only [ne_eq, Fin.ext_iff]
  change (univ.filter (fun k : Fin 4 => (x.val / 3^k.val %3 : Nat) ≠ y.val / 3^k.val %3)).card = _
  have r4 : List.range 4 = [0, 1, 2, 3] := rfl
  simp [digits, r4, Fin.card_filter_univ_succ', List.filter_cons, Fin.val_succ]
  split_ifs <;> simp_all

private theorem numericAdj (i j : Fin 81) (hne : i ≠ j)
    (hd : hammingDist (encoding.symm i) (encoding.symm j) ≤ 1) :
    j.val ∈ adj 4 i.val := by
  have hz : hammingDist (encoding.symm i) (encoding.symm j) ≠ 0 :=
    fun h => hne (encoding.symm.injective (eq_of_hammingDist_eq_zero h))
  have hone : hammingDist (encoding.symm i) (encoding.symm j) = 1 := by omega
  simp only [adj, List.mem_filter, List.mem_range, beq_iff_eq]
  refine ⟨j.isLt, ?_⟩
  exact (hamDigit i j).symm.trans hone

private lemma list_sum_comm {α : Type} (s : Finset α) (l : List Nat) (g : α → Nat → Nat) :
    (l.map fun i => ∑ t ∈ s, g t i).sum = ∑ t ∈ s, (l.map (g t)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, sum_add_distrib]

private lemma hit_le {α : Type} (l : List α) (i : α) (h : i ∈ l) (f : α → Nat) :
    f i ≤ (l.map f).sum := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rcases List.mem_cons.mp h with rfl | h'
    · simp
    · simpa using (ih h').trans (Nat.le_add_left _ (f a))

theorem numCover (C : Finset (Word 5)) (hc : IsCovering 1 C) (i : Fin 81) :
    3 ≤ 3 * numeric C i + ((adj 4 i.val).map fun y =>
      numeric C ⟨y % 81, Nat.mod_lt _ (by decide)⟩).sum := by
  let u := encoding.symm i
  have hsub : (univ : Finset (Fin 3)) ⊆ C.biUnion (heads u) := by
    intro a _
    obtain ⟨c, hc', hd⟩ := hc (Fin.cons a u)
    exact mem_biUnion.mpr ⟨c, hc', mem_heads hd⟩
  calc 3 = (univ : Finset (Fin 3)).card := by simp
       _ ≤ _ := card_le_card hsub
       _ ≤ ∑ c ∈ C, (heads u c).card := card_biUnion_le
       _ ≤ _ := by
         unfold numeric count
         rw [mul_sum, list_sum_comm, ← sum_add_distrib]
         apply sum_le_sum
         intro c _
         by_cases he : Fin.tail c = u
         · simp [heads, he, u]
         by_cases hd : hammingDist u (Fin.tail c) ≤ 1
         · let j := encoding (Fin.tail c)
           have hj : encoding.symm j = Fin.tail c := encoding.symm_apply_apply _
           have hij : i ≠ j := by
             intro h
             exact he (by simpa [u, h] using hj.symm)
           have hm := numericAdj i j hij (by simpa [hj, u] using hd)
           let g := fun y : Nat =>
             if Fin.tail c = encoding.symm ⟨y % 81, Nat.mod_lt _ (by decide)⟩ then 1 else 0
           have hg : g j.val = 1 := by
             have hj' : (⟨j.val % 81, Nat.mod_lt _ (by decide)⟩ : Fin 81) = j :=
               Fin.ext (Nat.mod_eq_of_lt j.isLt)
             simp [g, hj', hj]
           have hle := hit_le (adj 4 i.val) j.val hm g
           rw [hg] at hle
           simpa [heads, he, hd, g, u] using (show 1 ≤
             3 * (if Fin.tail c = u then 1 else 0) + ((adj 4 i.val).map g).sum by
               simpa [he] using hle)
         · simp [heads, he, hd]

end LeapsInBounds.Proofs.FootballFibers
