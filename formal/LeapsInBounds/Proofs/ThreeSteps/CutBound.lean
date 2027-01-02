import LeapsInBounds.Proofs.ThreeSteps.Spectral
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

open Matrix
def indic (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) : ℝ :=
  if x ∈ cyc G then 1 else 0

lemma int_edges (h : DefE G d 3 3) :
    indic G ⬝ᵥ (G.adjMatrix ℝ *ᵥ indic G) ≤ 3 * #(cyc G) := by
  have goal : indic G ⬝ᵥ (G.adjMatrix ℝ *ᵥ indic G) =
      ∑ x ∈ cyc G, (#(inside G x) : ℝ) := by
    rw [dotProduct, ← sum_filter_of_ne (s := univ) (p := fun x => x ∈ cyc G)
      (by intro x _ h1; by_contra h2; simp [indic, h2] at h1)]
    rw [filter_mem_eq_inter, univ_inter]
    refine sum_congr rfl fun x hx => ?_
    rw [adjMatrix_mulVec_apply]
    have s : ∑ y ∈ G.neighborFinset x, indic G y = #(inside G x) := by
      unfold indic inside
      rw [← filter_mem_eq_inter, ← sum_filter]
      simp
    rw [s]
    simp [indic, hx]
  rw [goal]
  calc
    _ ≤ ∑ _x ∈ cyc G, (3 : ℝ) := sum_le_sum fun x hx => by exact_mod_cast vertex_bound h hx
    _ = _ := by simp [mul_comm]

lemma cut_identity (h : DefE G d 3 3) (c : ℝ) :
    let f : V → ℝ := (1 : V → ℝ) - c • indic G
    f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f) ≤
      d * (Fintype.card V : ℝ) - 2 * c * d * #(cyc G) + c^2 * 3 * #(cyc G) := by
  have deg : G.adjMatrix ℝ *ᵥ (1 : V → ℝ) = (d : ℝ) • (1 : V → ℝ) := by
    ext x
    simp [adjMatrix_mulVec_apply, h.regular.degree_eq]
  have count : indic G ⬝ᵥ (1 : V → ℝ) = #(cyc G) := by
    simp [dotProduct, indic]
  have count' : (1 : V → ℝ) ⬝ᵥ (G.adjMatrix ℝ *ᵥ indic G) = d * (#(cyc G) : ℝ) := by
    rw [transpose_dot, deg, smul_dotProduct, dotProduct_comm, count, smul_eq_mul]
  have sz : (1 : V → ℝ) ⬝ᵥ (1 : V → ℝ) = Fintype.card V := by simp [dotProduct]
  dsimp only
  rw [mulVec_sub, sub_dotProduct, mulVec_smul, dotProduct_sub, dotProduct_sub,
    dotProduct_smul, dotProduct_smul, smul_dotProduct, smul_dotProduct, deg,
    dotProduct_smul, dotProduct_smul, count, count', sz]
  simp only [smul_eq_mul]
  nlinarith only [mul_le_mul_of_nonneg_left (int_edges h) (sq_nonneg c)]

lemma six (h : DefE G 6 3 3) : t1 G 3 2 ≤ 245 := by
  have i := cut_identity h 1
  let f := (1 : V → ℝ) - (1 : ℝ) • indic G
  have low : 0 ≤ f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f) := by
    have all (x : V) : 0 ≤ f x := by simp [f, indic]; split <;> norm_num
    rw [dotProduct_mulVec_adjMatrix]
    exact sum_nonneg fun x _ => sum_nonneg fun y _ =>
      ite_nonneg (mul_nonneg (all x) (all y)) le_rfl
  have sz : Fintype.card V = 184 := by
    have := h.card
    rw [show moore 6 3 = 187 by decide] at this
    omega
  have hi := low.trans i
  rw [sz] at hi
  norm_num at hi
  have lim : 3 * #(cyc G) ≤ 368 := by
    have : (3 : ℝ) * #(cyc G) ≤ 368 := by linarith
    exact_mod_cast this
  rw [cyc_trace h]
  exact_mod_cast (show 2 * #(cyc G) ≤ 245 by omega)

lemma ten (h : DefE G 10 3 3) : t1 G 3 2 ≤ 972 := by
  have i := cut_identity h 2
  let f := (1 : V → ℝ) - (2 : ℝ) • indic G
  have norm : f ⬝ᵥ f = Fintype.card V := by
    have all (x : V) : f x * f x = 1 := by simp [f, indic]; split <;> norm_num
    simp [dotProduct, all]
  have hi := (cut_spectrum h f).trans i
  have sz : Fintype.card V = 908 := by
    have := h.card
    rw [show moore 10 3 = 911 by decide] at this
    omega
  rw [norm, sz] at hi
  norm_num at hi
  have lim : 14 * (2 * #(cyc G)) ≤ 15 * 908 := by
    have : (14 : ℝ) * (2 * #(cyc G)) ≤ 15 * 908 := by linarith
    exact_mod_cast this
  rw [cyc_trace h]
  exact_mod_cast (show 2 * #(cyc G) ≤ 972 by omega)

end
end LeapsInBounds.Proofs.ThreeSteps
