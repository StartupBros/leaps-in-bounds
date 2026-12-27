module

public import LeapsInBounds.Proofs.CageFiveCount
import Mathlib.Tactic

/-!
# Girth 5, excess 4: `tr (A B²) ≤ 6 n`

`tr (A B²)` counts, twice, the edges inside the sets of the `e` vertices far from a vertex. A graph of
girth 5 on four vertices has at most three edges.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.CageFiveCount

set_option linter.unusedSectionVars false

open SimpleGraph Finset Matrix LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.CageWindow

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {d e : ℕ}

theorem six_bool : ∀ p₁ p₂ p₃ p₄ p₅ p₆ : Bool,
    (p₁ = true → p₄ = true → p₂ = true → False) → (p₁ = true → p₅ = true → p₃ = true → False) →
    (p₂ = true → p₆ = true → p₃ = true → False) → (p₄ = true → p₆ = true → p₅ = true → False) →
    (p₁ = true → p₄ = true → p₆ = true → p₃ = true → False) →
    (p₁ = true → p₅ = true → p₆ = true → p₂ = true → False) →
    (p₂ = true → p₄ = true → p₅ = true → p₃ = true → False) →
    p₁.toNat + p₂.toNat + p₃.toNat + p₄.toNat + p₅.toNat + p₆.toNat ≤ 3 := by
  intro p₁ p₂ p₃ p₄ p₅ p₆
  cases p₁ <;> cases p₂ <;> cases p₃ <;> cases p₄ <;> cases p₅ <;> cases p₆ <;> simp

theorem adj_toNat (x y : V) : G.adjMatrix ℝ x y = ((decide (G.Adj x y)).toNat : ℝ) := by
  rw [adjMatrix_apply]
  by_cases h : G.Adj x y <;> simp [h]

/-- Four vertices of a graph of girth 5 span at most three edges. -/
theorem four_edges (h : Excess G d 2 e) {S : Finset V} (hS : S.card = 4) :
    ∑ x ∈ S, ∑ y ∈ S, G.adjMatrix ℝ x y ≤ 6 := by
  obtain ⟨a, T, ha, rfl, hT⟩ := card_eq_succ.mp hS
  obtain ⟨b, c, f, bc, bf, cf, rfl⟩ := card_eq_three.mp hT
  have nb : b ∉ ({c, f} : Finset V) := by
    rw [mem_insert, mem_singleton]; exact fun q => q.elim bc bf
  have nc : c ∉ ({f} : Finset V) := by rw [mem_singleton]; exact cf
  have ab : a ≠ b := fun q => ha (by rw [q]; exact mem_insert_self _ _)
  have ac : a ≠ c := fun q => ha (by rw [q]; exact mem_insert_of_mem (mem_insert_self _ _))
  have af : a ≠ f := fun q => ha (by
    rw [q]; exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
  have S4 : ∀ g : V → ℝ, ∑ x ∈ insert a ({b, c, f} : Finset V), g x = g a + g b + g c + g f :=
    fun g => by rw [sum_insert ha, sum_insert nb, sum_insert nc, sum_singleton]; ring
  have sy : ∀ x y, G.adjMatrix ℝ x y = G.adjMatrix ℝ y x := fun x y => by
    simp only [adjMatrix_apply, G.adj_comm x y]
  have di : ∀ x, G.adjMatrix ℝ x x = 0 := fun x => by simp [adjMatrix_apply]
  have key := six_bool (decide (G.Adj a b)) (decide (G.Adj a c)) (decide (G.Adj a f))
    (decide (G.Adj b c)) (decide (G.Adj b f)) (decide (G.Adj c f))
    (fun x y z => no_triangle h (of_decide_eq_true x) (of_decide_eq_true y) (of_decide_eq_true z))
    (fun x y z => no_triangle h (of_decide_eq_true x) (of_decide_eq_true y) (of_decide_eq_true z))
    (fun x y z => no_triangle h (of_decide_eq_true x) (of_decide_eq_true y) (of_decide_eq_true z))
    (fun x y z => no_triangle h (of_decide_eq_true x) (of_decide_eq_true y) (of_decide_eq_true z))
    (fun x y z w => no_square h (of_decide_eq_true x) (of_decide_eq_true y) (of_decide_eq_true z)
      (of_decide_eq_true w).symm ac bf)
    (fun x y z w => no_square h (of_decide_eq_true x) (of_decide_eq_true y)
      (of_decide_eq_true z).symm (of_decide_eq_true w).symm af bc)
    (fun x y z w => no_square h (of_decide_eq_true x) (of_decide_eq_true y).symm
      (of_decide_eq_true z) (of_decide_eq_true w).symm ab cf)
  have six : G.adjMatrix ℝ a b + G.adjMatrix ℝ a c + G.adjMatrix ℝ a f + G.adjMatrix ℝ b c +
      G.adjMatrix ℝ b f + G.adjMatrix ℝ c f ≤ 3 := by
    simp only [adj_toNat]
    exact_mod_cast key
  rw [S4]
  simp only [S4]
  linarith [sy b a, sy c a, sy f a, sy c b, sy f b, sy f c, di a, di b, di c, di f]

theorem tau_four (h : Excess G d 2 4) : tau G ≤ 6 * Fintype.card V := by
  have swap : tau G = ∑ z, ∑ x, ∑ y, farMat G 2 z x * farMat G 2 z y * G.adjMatrix ℝ x y := by
    rw [tau, tr_mul_eq]
    simp only [Matrix.mul_apply, mul_sum]
    rw [sum_congr rfl fun x _ => sum_comm, sum_comm]
    refine sum_congr rfl fun z _ => sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [farMat_symm y z]
    ring
  have each : ∀ z, ∑ x, ∑ y, farMat G 2 z x * farMat G 2 z y * G.adjMatrix ℝ x y ≤ 6 := fun z => by
    set S := univ.filter fun x => far G 2 z x = 1 with hS
    have val : ∀ x, farMat G 2 z x = if x ∈ S then 1 else 0 := fun x => by
      have := far_le_one (G := G) 2 z x
      simp only [hS, mem_filter, mem_univ, true_and, farMat, Matrix.of_apply]
      split_ifs with c
      · rw [c, Nat.cast_one]
      · rw [show far G 2 z x = 0 by omega, Nat.cast_zero]
    have card : S.card = 4 := by
      have := farMat_row h z
      simp only [val, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one] at this
      exact_mod_cast this
    have : ∑ x, ∑ y, farMat G 2 z x * farMat G 2 z y * G.adjMatrix ℝ x y =
        ∑ x ∈ S, ∑ y ∈ S, G.adjMatrix ℝ x y := by
      have inner : ∀ x, ∑ y, farMat G 2 z x * farMat G 2 z y * G.adjMatrix ℝ x y =
          if x ∈ S then ∑ y ∈ S, G.adjMatrix ℝ x y else 0 := fun x => by
        split_ifs with c
        · simp only [val x, c, ite_true, one_mul, val, ite_mul, zero_mul, sum_ite_mem, univ_inter]
        · simp only [val x, c, ite_false, zero_mul, sum_const_zero]
      simp only [inner, sum_ite_mem, univ_inter]
    rw [this]
    exact four_edges h card
  rw [swap]
  refine (sum_le_sum fun z _ => each z).trans (le_of_eq ?_)
  rw [sum_const, card_univ, nsmul_eq_mul]
  ring

end LeapsInBounds.Proofs.CageFiveCount
