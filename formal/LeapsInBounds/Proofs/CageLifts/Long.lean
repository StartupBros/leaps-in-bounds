import LeapsInBounds.Proofs.CageLifts.Tight
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.CageLifts
open Finset LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

open SimpleGraph Matrix Polynomial LeapsInBounds.Proofs.CubicWalks
  LeapsInBounds.Proofs.RegularDefectTwo LeapsInBounds.Proofs.RegularDefectOne
  LeapsInBounds.Proofs.CageWindow LeapsInBounds.Proofs.CageWindowThree
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {d k e : ℕ} {x y z u a b p q : V}
local notation "A" => G.adjMatrix ℝ
local notation "B" => farMat G k
local notation "L" => (G.adjMatrix ℝ * farMat G k)

section OtherProof

variable (h : Excess G d k e)
include h

variable {c : V}

lemma other (hac : G.Adj a c) (hbc : G.Adj b c) (x : V) :
    meet G k x a b ≤ (L x a - B x c) * (L x b - B x c) + B x c * meet G k x a b := by
  have n := mul_nonneg (sub_nonneg.mpr (neighbour_weight h hac x))
    (sub_nonneg.mpr (neighbour_weight h hbc x))
  by_cases zero : far G k x c = 0
  · have z : B x c = 0 := by simp only [farMat, Matrix.of_apply, zero, Nat.cast_zero]
    rw [z, zero_mul, add_zero, sub_zero, sub_zero, adjMatrix_mul_apply, adjMatrix_mul_apply, sum_mul]
    exact sum_le_sum fun u hu => mul_le_mul_of_nonneg_left
      (single_le_sum (f := fun v => B v b) (fun v _ => farMat_nonneg v b) hu) (farMat_nonneg u a)
  · have one : 1 ≤ B x c := by
      simp only [farMat, Matrix.of_apply]
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr zero
    exact le_add_of_nonneg_of_le n (le_mul_of_one_le_left (meet_nonneg (G := G) (k := k) x a b) one)

omit h in
lemma cash_center (a b c : V) :
    ∑ x, B x c * meet G k x a b = ∑ u, L u c * (B u a * B u b) := by
  unfold meet
  simp only [mul_sum]
  rw [flip G (fun x u => B x c * (B u a * B u b))]
  exact sum_congr rfl fun u _ => by rw [← sum_mul, adjMatrix_mul_apply]

lemma cover (a b c : V) :
    ∑ x, B x c * meet G k x a b ≤ e * (B * B) a b := by
  rw [cash_center, Matrix.mul_apply, mul_sum]
  refine sum_le_sum fun u _ => ?_
  rw [farMat_symm u a]
  have bound : L u c ≤ e := by
    rw [commute h, mul_adjMatrix_apply]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun x _ _ => farMat_nonneg u x)).trans_eq (farMat_row h u)
  exact mul_le_mul_of_nonneg_right bound (mul_nonneg (farMat_nonneg a u) (farMat_nonneg u b))

lemma other_edge (hac : G.Adj a c) (hbc : G.Adj b c) :
    ((d : ℝ) - e) * (B * B) a b ≤
    (L * L) a b - (L * B) a c - (L * B) b c + (B * B) c c := by
  have est := sum_le_sum (s := univ) fun x _ => other h hac hbc x
  have split (x : V) : (L x a - B x c) * (L x b - B x c) =
      L a x * L x b - L a x * B x c - L b x * B x c + B c x * B x c := by
    rw [symL h a x, symL h b x, farMat_symm c x]
    ring
  rw [meeting h, sum_add_distrib] at est
  have lead : ∑ x, (L x a - B x c) * (L x b - B x c) =
      (L * L) a b - (L * B) a c - (L * B) b c + (B * B) c c := by
    simp only [split, sum_add_distrib, sum_sub_distrib]
    rfl
  rw [lead] at est
  linarith only [est, cover h a b c]

end OtherProof

section SumsProof

variable (h : Excess G d k e)
include h

lemma outer_sum (X : Matrix V V ℝ) :
    ∑ c, ∑ a ∈ G.neighborFinset c, ∑ b ∈ (G.neighborFinset c).erase a, X a b =
    (walkMat G ℝ 2 * X).trace := by
  have full : ∑ c, ∑ a ∈ G.neighborFinset c, ∑ b ∈ G.neighborFinset c, X a b =
      (A * A * X).trace := by
    simp only [← mul_adjMatrix_apply, ← trace_adj]
    rw [← Matrix.mul_assoc, trace_mul_comm (A * X), ← Matrix.mul_assoc]
  have tilt (c a : V) (ha : a ∈ G.neighborFinset c) :
      ∑ b ∈ (G.neighborFinset c).erase a, X a b =
      (∑ b ∈ G.neighborFinset c, X a b) - X a a := by
    exact eq_sub_of_add_eq (sum_erase_add _ _ ha)
  rw [walkMat_two h.regular, Matrix.sub_mul, Matrix.smul_mul, one_mul, trace_sub,
    trace_smul, smul_eq_mul, ← full, show X.trace = ∑ u, X u u from rfl, ← col_adj h (fun a => X a a)]
  simp only [← sum_sub_distrib]
  exact sum_congr rfl fun c _ => sum_congr rfl fun a ha => tilt c a ha

lemma middle_sum (X : Matrix V V ℝ) :
    ∑ c, ∑ a ∈ G.neighborFinset c, ∑ _b ∈ (G.neighborFinset c).erase a, X a c =
    ((d : ℝ) - 1) * (A * X).trace := by
  rw [trace_adj]
  simp only [mul_sum]
  refine sum_congr rfl fun c _ => sum_congr rfl fun a ha => ?_
  have pos : 1 ≤ #(G.neighborFinset c) := card_pos.mpr ⟨a, ha⟩
  rw [sum_const, nsmul_eq_mul, card_erase_of_mem ha, Nat.cast_sub pos,
      card_neighborFinset_eq_degree, h.regular.degree_eq, Nat.cast_one]

lemma middle_sum' (X : Matrix V V ℝ) :
    ∑ c, ∑ a ∈ G.neighborFinset c, ∑ b ∈ (G.neighborFinset c).erase a, X b c =
    ((d : ℝ) - 1) * (A * X).trace := by
  rw [trace_adj, mul_sum]
  refine sum_congr rfl fun c _ => ?_
  calc
    _ = ∑ a ∈ G.neighborFinset c, ((∑ b ∈ G.neighborFinset c, X b c) - X a c) :=
      sum_congr rfl fun a ha => eq_sub_of_add_eq (sum_erase_add _ _ ha)
    _ = _ := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_neighborFinset_eq_degree,
        h.regular.degree_eq, sub_mul, one_mul]

lemma center_sum (X : Matrix V V ℝ) :
    ∑ c, ∑ a ∈ G.neighborFinset c, ∑ _b ∈ (G.neighborFinset c).erase a, X c c =
    ((d : ℝ) - 1) * (d * X.trace) := by
  have key := middle_sum h (Matrix.of fun _ c => X c c)
  rw [trace_adj] at key
  simp only [Matrix.of_apply] at key
  rw [key]
  exact congrArg (((d : ℝ) - 1) * ·) (row_adj h (fun c => X c c))

end SumsProof

section LongProof

variable (h : Excess G d k e)
include h

lemma fourth (hd : 1 ≤ d) : walkMat G ℝ 4 =
    A * A * A * A - (d : ℝ) • (A * A) - ((d : ℝ) - 1) • (A * A) -
    ((d : ℝ) - 1) • (A * A - (d : ℝ) • 1) := by
  rw [← aeval_wp h.regular]
  simp only [wp, aeval_X, map_sub, map_mul, aeval_C,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, mul_one, one_mul, Matrix.mul_sub,
    Matrix.mul_smul, ← Matrix.mul_assoc]
  norm_num [Nat.cast_sub hd]

theorem long (hd : 1 ≤ d) (hk : 4 ≤ k) :
    ((d : ℝ) - e) * s2 G k e 2 ≤ s2 G k e 4 := by
  have key := sum_le_sum (s := univ) fun c _ => sum_le_sum (s := G.neighborFinset c) fun a ha =>
    sum_le_sum (s := (G.neighborFinset c).erase a) fun b hb =>
      other_edge h ((G.mem_neighborFinset _ _).mp ha).symm
        ((G.mem_neighborFinset _ _).mp (mem_of_mem_erase hb)).symm
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum] at key
  rw [outer_sum h, outer_sum h, middle_sum h, middle_sum' h, center_sum h] at key
  have eq : A * (L * B) = L * L := by
    rw [pair h]
    simp only [Matrix.mul_assoc]
  rw [eq, pair h] at key
  rw [second_trace h (by decide) (by omega), second_trace h (by decide) hk]
  apply le_trans key
  rw [fourth h hd, walkMat_two h.regular]
  simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, trace_sub,
    trace_smul, smul_eq_mul, Matrix.mul_assoc]
  exact le_of_eq (by ring)

end LongProof

end
end LeapsInBounds.Proofs.CageLifts
