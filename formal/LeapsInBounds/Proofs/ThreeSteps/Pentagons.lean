import LeapsInBounds.Proofs.ThreeSteps.Paths
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.ThreeSteps
open Finset LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

open SimpleGraph LeapsInBounds.Proofs.CubicWalks LeapsInBounds.Proofs.RegularDefectTwo
  LeapsInBounds.Proofs.RegularDefectOne
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {d : ℕ} {x y z a b c v w : V}

/-- Distance-two repeats, in a graph of diameter three and defect three. -/
def links (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :=
    univ.filter (fun z => walkNum G 2 x z ≠ 0 ∧ defect G 3 x z ≠ 0)

def cyc (G : SimpleGraph V) [DecidableRel G.Adj] :=
    univ.filter fun x => (links G x).Nonempty

lemma linked : y ∈ links G x ↔ walkNum G 2 x y ≠ 0 ∧ defect G 3 x y ≠ 0 := by
  simp [links]

lemma atCyc : x ∈ cyc G ↔ (links G x).Nonempty := by simp [cyc]

variable (h : DefE G d 3 3)
include h

lemma row_two (hx : x ∈ cyc G) : ∑ z ∈ links G x, defect G 3 x z = 2 := by
  obtain ⟨a, ha⟩ := atCyc.mp hx
  have h1 := (linked.mp ha).2
  have h2 := single_le_sum (f := fun z => defect G 3 x z) (fun _ _ => Nat.zero_le _) ha
  have h3 := (sum_le_sum_of_subset (f := fun z => defect G 3 x z)
    (subset_univ (links G x))).trans_eq (h.toReg.sum_defect x)
  have h4 : Even (∑ z ∈ links G x, defect G 3 x z) := even_row h x
  obtain ⟨k, hk⟩ := h4
  omega

lemma pair_link (hx : x ∈ cyc G) :
    ∃ a b, a ∈ links G x ∧ b ∈ links G x ∧ G.Adj a b ∧
      defect G 3 x a = 1 ∧ defect G 3 x b = 1 ∧
      ∀ z ∈ links G x, z = a ∨ z = b := by
  obtain ⟨a, ha⟩ := atCyc.mp hx
  obtain ⟨h0, h1⟩ := linked.mp ha
  obtain ⟨c, rest⟩ := predecessors h (x := x) (y := a) h0
  obtain ⟨b, hb⟩ := card_ne_zero.mp (c.trans_ne h1)
  obtain ⟨ba, wb, eb, -⟩ := rest b hb
  have bl : b ∈ links G x := linked.mpr ⟨wb, eb⟩
  have sub : ({a,b} : Finset V) ⊆ links G x := insert_subset ha (singleton_subset_iff.mpr bl)
  have le := sum_le_sum_of_subset (f := fun z => defect G 3 x z) sub
  rw [row_two h hx, sum_pair ba.ne.symm] at le
  refine ⟨a, b, ha, bl, ba.symm, by omega, by omega, fun z hz => ?_⟩
  by_contra! hne
  have sub' : ({z,a,b} : Finset V) ⊆ links G x := insert_subset hz sub
  have le' := sum_le_sum_of_subset (f := fun z => defect G 3 x z) sub'
  rw [row_two h hx, sum_insert (by simp [hne]), sum_pair ba.ne.symm] at le'
  have := (linked.mp hz).2
  omega

/-- The two links account for two of the three units. A single other repeat has weight one. -/
lemma spare (hx : x ∈ cyc G) :
    ∃ r, r ∉ links G x ∧ defect G 3 x r = 1 ∧
      ∀ z, defect G 3 x z ≠ 0 → z ∈ links G x ∨ z = r := by
  have e : ∑ z ∈ (links G x)ᶜ, defect G 3 x z = 1 := by
    have eq := sum_add_sum_compl (links G x) (fun z => defect G 3 x z)
    rw [h.toReg.sum_defect, row_two h hx] at eq
    omega
  obtain ⟨r, hr, er⟩ := exists_ne_zero_of_sum_ne_zero (e.trans_ne one_ne_zero)
  have le := single_le_sum (f := fun z => defect G 3 x z) (fun _ _ => Nat.zero_le _) hr
  refine ⟨r, mem_compl.mp hr, by omega, fun z ez => ?_⟩
  by_contra! bad
  have hz : z ∈ (links G x)ᶜ := mem_compl.mpr bad.1
  have sub : ({z,r} : Finset V) ⊆ (links G x)ᶜ := by
    exact insert_subset hz (singleton_subset_iff.mpr hr)
  have le' := sum_le_sum_of_subset (f := fun v => defect G 3 x v) sub
  rw [sum_pair bad.2, e] at le'
  omega

lemma weight_one (hx : x ∈ cyc G) (hy : y ∈ links G x) : defect G 3 x y = 1 := by
  obtain ⟨a, b, _, _, _, e1, e2, rest⟩ := pair_link h hx
  rcases rest y hy with rfl | rfl
  · exact e1
  · exact e2

lemma cyc_trace : t1 G 3 2 = ((2 * #(cyc G) : ℕ) : ℝ) := by
  have e2 : t1 G 3 2 = ((∑ x : V, ∑ y, walkNum G 2 x y * defect G 3 x y : ℕ) : ℝ) := by
    rw [t1, tr_mul_eq, Nat.cast_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [Nat.cast_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [def_symm y x, Nat.cast_mul]
    rfl
  rw [e2]
  congr 1
  rw [mul_comm, ← smul_eq_mul, ← sum_const]
  conv_rhs => unfold cyc; rw [sum_filter]
  refine sum_congr rfl fun x _ => ?_
  have e1 : ∑ y, walkNum G 2 x y * defect G 3 x y =
      ∑ y ∈ links G x, defect G 3 x y := by
    rw [links, sum_filter]
    refine sum_congr rfl fun y _ => ?_
    have one : walkNum G 2 x y ≤ 1 := by
      have := walk_le_one h (show 2 < 3 by decide) x y
      simp only [walkMat, Matrix.of_apply] at this
      exact_mod_cast this
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp one with c | c
    · simp [c]
    · by_cases hb : defect G 3 x y = 0
      · simp [hb]
      · simp [c, hb]
  rw [e1]
  split_ifs with hP
  · exact row_two h (atCyc.mpr hP)
  · simp [not_nonempty_iff_eq_empty.mp hP]

end
end LeapsInBounds.Proofs.ThreeSteps
