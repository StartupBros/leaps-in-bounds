import LeapsInBounds.Proofs.CageWindowThree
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

section LocalProof

lemma line1 (hxy : G.Adj x y) : [y,x] ∈ nbw G x 1 := by
  exact mem_nbw_succ.mpr ⟨y, [x], rfl, mem_nbw_zero.mpr rfl, hxy, by simp⟩

lemma line2 (hxy : G.Adj x y) (hyz : G.Adj y z) (hxz : x ≠ z) :
    [z,y,x] ∈ nbw G x 2 :=
  mem_nbw_succ.mpr ⟨z, [y,x], rfl, line1 hxy, hyz, by simp [Ne.symm hxz]⟩

variable (h : Excess G d k e)
include h

lemma commute : A * B = B * A := by
  ext x a
  rw [adjMatrix_mul_apply, mul_adjMatrix_apply]
  have key := mult_commute (G := G) h.regular k x a
  have p := sum_congr (show G.neighborFinset x = G.neighborFinset x from rfl) fun y _ => h.mult_add_far y a
  have q := sum_congr (show G.neighborFinset a = G.neighborFinset a from rfl) fun y _ => h.mult_add_far x y
  simp only [sum_add_distrib,sum_const,smul_eq_mul,mul_one,card_neighborFinset_eq_degree,
    h.regular.degree_eq] at p q
  simp only [farMat, Matrix.of_apply]
  rw [← Nat.cast_sum, ← Nat.cast_sum]
  exact congrArg (fun i : ℕ => (i : ℝ)) (by omega)

lemma symL (x a : V) : L x a = L a x := by
  calc
    _ = ∑ u ∈ G.neighborFinset x, B u a := by rw [adjMatrix_mul_apply]
    _ = ∑ u ∈ G.neighborFinset x, B a u := sum_congr rfl fun u _ => farMat_symm u a
    _ = L a x := by rw [commute h, mul_adjMatrix_apply]

/-- Endpoints of an edge have disjoint neighbourhoods. -/
lemma disj (hk : 3 ≤ k) (hab : G.Adj a b) :
    Disjoint (G.neighborFinset a) (G.neighborFinset b) := by
  refine disjoint_left.mpr fun z ha hb => ?_
  have az := (G.mem_neighborFinset _ _).mp ha
  have bz := (G.mem_neighborFinset _ _).mp hb
  have := nbwLE_unique h.girth (mem_nbwLE (line1 hab) (by omega))
    (mem_nbwLE (line2 az bz.symm hab.ne) (by omega)) rfl
  simp at this

lemma cost (hk : 3 ≤ k) (hab : G.Adj a b) (u : V) :
    ∑ x ∈ G.neighborFinset u, (B x a + B x b) ≤ e := by
  rw [sum_add_distrib, ← adjMatrix_mul_apply, ← adjMatrix_mul_apply, commute h,
    mul_adjMatrix_apply, mul_adjMatrix_apply, ← sum_union (disj h hk hab)]
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => farMat_nonneg u x).trans_eq
    (farMat_row h u)

lemma neighbour_weight (hab : G.Adj a b) (x : V) : B x b ≤ L x a := by
  rw [commute h, mul_adjMatrix_apply]
  exact single_le_sum (fun y _ => farMat_nonneg x y) ((G.mem_neighborFinset _ _).mpr hab)

variable (G k) in
def meet (x a b : V) : ℝ :=
  ∑ u ∈ G.neighborFinset x, B u a * B u b

omit h in
lemma meet_nonneg (x a b : V) : 0 ≤ meet G k x a b :=
  sum_nonneg fun u _ => mul_nonneg (farMat_nonneg u a) (farMat_nonneg u b)

/-- A charged pair is paid for by the integer mass on the two endpoints.
When neither endpoint is charged we bound the sum of products by the product of sums. -/
lemma local_estimate (hab : G.Adj a b) (x : V) :
    meet G k x a b ≤ (L x a - B x b) * (L x b - B x a) +
      (B x a + B x b) * meet G k x a b := by
  have n := mul_nonneg (sub_nonneg.mpr (neighbour_weight h hab x))
    (sub_nonneg.mpr (neighbour_weight h hab.symm x))
  by_cases zero : far G k x a + far G k x b = 0
  · have za : B x a = 0 := by
      simp only [farMat, Matrix.of_apply, Nat.cast_eq_zero]; omega
    have zb : B x b = 0 := by
      simp only [farMat, Matrix.of_apply, Nat.cast_eq_zero]; omega
    rw [za, zb, zero_add, zero_mul, add_zero, sub_zero, sub_zero,
      adjMatrix_mul_apply, adjMatrix_mul_apply, sum_mul]
    exact sum_le_sum fun u hu => mul_le_mul_of_nonneg_left
      (single_le_sum (f := fun v => B v b) (fun v _ => farMat_nonneg v b) hu) (farMat_nonneg u a)
  · have one : 1 ≤ B x a + B x b := by
      simp only [farMat, Matrix.of_apply]
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr zero
    exact le_add_of_nonneg_of_le n (le_mul_of_one_le_left (meet_nonneg (G := G) (k := k) x a b) one)

end LocalProof

section EdgeProof

/- Interchange the two ends of ordered edges. -/
omit [DecidableEq V] in
lemma flip (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → V → ℝ) :
    ∑ x, ∑ u ∈ G.neighborFinset x, f x u =
    ∑ u, ∑ x ∈ G.neighborFinset u, f x u := by
  have eq (x : V) : G.neighborFinset x = univ.filter (G.Adj x) := by ext; simp
  simp only [eq, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun u _ => ?_
  simp only [@adj_comm V G u x]

variable (h : Excess G d k e)
include h

omit [DecidableEq V] in
lemma row_adj (f : V → ℝ) :
    ∑ x, ∑ _u ∈ G.neighborFinset x, f x = d * ∑ x, f x := by
  simp [h.regular.degree_eq, mul_sum]

omit [DecidableEq V] in
lemma col_adj (f : V → ℝ) :
    ∑ x, ∑ u ∈ G.neighborFinset x, f u = d * ∑ u, f u := by
  rw [flip G (fun _ u => f u)]
  exact row_adj h f

lemma meeting (a b : V) : ∑ x, meet G k x a b = d * (B * B) a b := by
  unfold meet
  rw [col_adj h (fun u => B u a * B u b), Matrix.mul_apply]
  exact congrArg ((d : ℝ) * ·) (sum_congr rfl fun u _ => by rw [farMat_symm u a])

lemma paid (hk : 3 ≤ k) (hab : G.Adj a b) :
    ∑ x, (B x a + B x b) * meet G k x a b ≤ e * (B * B) a b := by
  unfold meet
  simp only [mul_sum]
  rw [flip G (fun x u => (B x a + B x b) * (B u a * B u b)), Matrix.mul_apply, mul_sum]
  refine sum_le_sum fun u _ => ?_
  rw [← sum_mul, farMat_symm u a]
  exact mul_le_mul_of_nonneg_right (cost h hk hab u) (mul_nonneg (farMat_nonneg a u) (farMat_nonneg u b))

lemma leading (a b : V) :
    ∑ x, (L x a - B x b) * (L x b - B x a) =
    (L * L) a b - (L * B) a a - (L * B) b b + (B * B) a b := by
  have split (x : V) : (L x a - B x b) * (L x b - B x a) =
      L a x * L x b - L a x * B x a - L b x * B x b + B a x * B x b := by
    rw [symL h a x, symL h b x, farMat_symm a x]
    ring
  simp only [split, sum_add_distrib, sum_sub_distrib]
  rfl

/-- The key inequality holds for each edge separately. -/
lemma edge (hk : 3 ≤ k) (hab : G.Adj a b) :
    ((d : ℝ) - e - 1) * (B * B) a b + (L * B) a a + (L * B) b b ≤ (L * L) a b := by
  have est := sum_le_sum (s := univ) fun x _ => local_estimate h hab x
  rw [meeting h, sum_add_distrib, leading h] at est
  linarith only [est, paid h hk hab]

end EdgeProof

section CountProof

variable (h : Excess G d k e)
include h

lemma second_trace {i : ℕ} (hi : i ≠ 0) (lim : i ≤ k) :
    s2 G k e i = (walkMat G ℝ i * (B * B)).trace := by
  have z : t0 G i = 0 := by rw [t0_cage h (by omega)]; simp [hi]
  rw [s2_eq, z, mul_zero, sub_zero]

lemma pair : L * L = A * A * (B * B) := by
  rw [← Matrix.mul_assoc, Matrix.mul_assoc A B A, ← commute h]
  simp only [Matrix.mul_assoc]

omit h [DecidableEq V] in
lemma trace_adj (G : SimpleGraph V) [DecidableRel G.Adj] (X : Matrix V V ℝ) :
    (G.adjMatrix ℝ * X).trace = ∑ a, ∑ b ∈ G.neighborFinset a, X b a := by
  simp only [Matrix.trace, Matrix.diag, adjMatrix_mul_apply]

lemma total (hk : 3 ≤ k) :
    (3 * (d : ℝ) - e - 1) * (A * (B * B)).trace ≤ (A * (L * L)).trace := by
  have all : ∑ a, ∑ b ∈ G.neighborFinset a,
      (((d : ℝ) - e - 1) * (B * B) b a + (L * B) b b + (L * B) a a)
      ≤ ∑ a, ∑ b ∈ G.neighborFinset a, (L * L) b a := by
    exact sum_le_sum fun a _ => sum_le_sum fun b hb =>
      edge h hk ((G.mem_neighborFinset _ _).mp hb).symm
  simp only [sum_add_distrib, ← mul_sum] at all
  rw [← trace_adj, ← trace_adj, col_adj h (fun b => (L * B) b b),
    row_adj h (fun a => (L * B) a a)] at all
  change ((d : ℝ) - e - 1) * (A * (B * B)).trace +
    d * (L * B).trace + d * (L * B).trace ≤ _ at all
  have eq : L * B = A * (B * B) := Matrix.mul_assoc _ _ _
  rw [eq] at all
  linarith only [all]

lemma triple : A * (L * L) = A * A * A * (B * B) := by
  have eq : A * B * (A * B) = A * A * (B * B) := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc A B A, ← commute h]
    simp only [Matrix.mul_assoc]
  rw [eq]
  simp only [Matrix.mul_assoc]

lemma third (hd : 1 ≤ d) : walkMat G ℝ 3 =
    A * A * A - (d : ℝ) • A - ((d : ℝ) - 1) • A := by
  rw [← aeval_wp h.regular]
  simp only [wp, aeval_X, map_sub, map_mul, aeval_C,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, mul_one, one_mul, Matrix.mul_sub,
    Matrix.mul_smul, ← Matrix.mul_assoc]
  norm_num [Nat.cast_sub hd]


theorem count (hd : 1 ≤ d) (hk : 3 ≤ k) :
    ((d : ℝ) - e) * s2 G k e 1 ≤ s2 G k e 3 := by
  rw [second_trace h (by decide) (by omega), second_trace h (by decide) hk,
    walkMat_one h.regular, third h hd, Matrix.sub_mul, Matrix.sub_mul, Matrix.smul_mul,
    Matrix.smul_mul, trace_sub, trace_sub, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul]
  have est := total h hk
  rw [triple h] at est
  linarith only [est]

end CountProof

section ChargesProof

variable (h : Excess G d k e)
include h

omit h in
lemma cash (a b : V) :
    ∑ x, B x a * meet G k x a b = ∑ u, L u a * (B u a * B u b) := by
  unfold meet
  simp only [mul_sum]
  rw [flip G (fun x u => B x a * (B u a * B u b))]
  exact sum_congr rfl fun u _ => by rw [← sum_mul, adjMatrix_mul_apply]

omit h in
lemma meet_sym (x a b : V) : meet G k x b a = meet G k x a b :=
  sum_congr rfl fun _ _ => mul_comm _ _

lemma charge :
    ∑ a, ∑ b ∈ G.neighborFinset a, ∑ x, (B x a + B x b) * meet G k x a b =
      2 * ∑ a, ∑ u, B u a * (L u a * L u a) := by
  have swap : ∑ a, ∑ b ∈ G.neighborFinset a, ∑ x, B x b * meet G k x a b =
      ∑ a, ∑ b ∈ G.neighborFinset a, ∑ x, B x a * meet G k x a b := by
    rw [flip G (fun a b => ∑ x, B x b * meet G k x a b)]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun x _ => ?_
    rw [meet_sym x a b]
  simp only [add_mul,sum_add_distrib]
  rw [swap,← two_mul]
  refine congrArg (2 * ·) (sum_congr rfl fun a _ => ?_)
  simp only [cash]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [← mul_sum, ← mul_sum, ← mul_adjMatrix_apply, ← commute h]
  ring

lemma local_cash (u a : V) : B u a * (L u a * L u a) ≤
    L a u * L u a - L u a + B a u * L u a := by
  rw [symL h a u, farMat_symm a u]
  obtain ⟨p,hp⟩ := adj_far_nat (G := G) (D := k) u a
  have t : 0 ≤ L u a * L u a - L u a := by
    rw [hp]
    exact sub_nonneg.mpr (by exact_mod_cast (Nat.le_mul_self p))
  linarith only [mul_le_of_le_one_left t (farMat_le_one (G := G) (D := k) u a)]

lemma charges (hk : 3 ≤ k) :
    ∑ a, ∑ b ∈ G.neighborFinset a, ∑ x, (B x a + B x b) * meet G k x a b ≤
    2 * (s2 G k e 2 + s2 G k e 1) := by
  obtain ⟨-, BJ, -⟩ := products_cage h
  have AJ : G.adjMatrix ℝ * ones ℝ = (d : ℝ) • ones ℝ := by
    have h1 := aeval_mul_ones (G := G) h.regular (X : ℝ[X])
    simpa using h1
  have z1 : t0 G 1 = 0 := by rw [t0_cage h (by omega)]; simp
  have z2 : t0 G 2 = 0 := by rw [t0_cage h (by omega)]; simp
  have sumP : ∑ w, ∑ z, (G.adjMatrix ℝ * farMat G k) w z =
      (d : ℝ) * e * (Fintype.card V : ℝ) := by
    have h1 : (G.adjMatrix ℝ * farMat G k * ones ℝ).trace =
        (d : ℝ) * e * (Fintype.card V : ℝ) := by
      rw [Matrix.mul_assoc, BJ, Matrix.mul_smul, AJ, smul_smul, trace_smul, tr_J, smul_eq_mul]
      ring
    rw [← h1, tr_mul_eq]
    simp [ones]
  have trBB : (farMat G k * farMat G k).trace = (e : ℝ) * (Fintype.card V : ℝ) := by
    rw [tr_mul_eq]
    have sq : ∀ x y, farMat G k x y * farMat G k y x = farMat G k x y := fun x y => by
      rw [farMat_symm y x, farMat_sq]
    simp only [sq, farMat_row h, sum_const, card_univ, nsmul_eq_mul]
    ring

  rw [charge h]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply le_trans (sum_le_sum fun a _ => sum_le_sum fun u _ => local_cash h u a)
  simp only [sum_add_distrib, sum_sub_distrib]
  rw [← tr_mul_eq, sum_comm (f := fun a u => L u a), sumP, ← tr_mul_eq, s2_eq, s2_eq,
    z1, z2, mul_zero, sub_zero, sub_zero, walkMat_two h.regular,
    walkMat_one h.regular, Matrix.sub_mul, Matrix.smul_mul, one_mul, trace_sub,
    trace_smul, smul_eq_mul, trBB, pair h]
  have move : (B * L).trace = (A * (B * B)).trace := by
    rw [Matrix.trace_mul_comm B, Matrix.mul_assoc]
  rw [move]
  exact le_of_eq (by ring)

end ChargesProof

section TightProof

variable (h : Excess G d k e)
include h

theorem tight (hd : 1 ≤ d) (hk : 3 ≤ k) :
    ((d : ℝ) - 2) * s2 G k e 1 ≤ s2 G k e 3 + 2 * s2 G k e 2 := by
  have key (a b : V) (ab : G.Adj a b) :
      d * (B * B) b a ≤ (L * L) b a - (L * B) b b - (L * B) a a + (B * B) b a +
        ∑ x, (B x a + B x b) * meet G k x a b := by
    have est := sum_le_sum (s := univ) fun x _ => local_estimate h ab.symm x
    rw [meeting h, sum_add_distrib, leading h] at est
    simp only [meet_sym _ a b, add_comm (B _ b) (B _ a)] at est
    exact est
  have all := sum_le_sum (s := univ) fun a _ => sum_le_sum (s := G.neighborFinset a) fun b hb =>
    key a b ((G.mem_neighborFinset _ _).mp hb)
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum] at all
  rw [← trace_adj, ← trace_adj, col_adj h (fun b => (L * B) b b),
    row_adj h (fun a => (L * B) a a)] at all
  have eq : ∑ a, (L * B) a a = (A * (B * B)).trace := by
    rw [← Matrix.mul_assoc]
    rfl
  rw [eq, triple h] at all
  have costAll := charges h hk
  have one := second_trace h (i := 1) (by decide) (by omega)
  rw [walkMat_one h.regular] at one
  have three := second_trace h (i := 3) (by decide) hk
  rw [third h hd, Matrix.sub_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul,
    trace_sub, trace_sub, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul] at three
  rw [one, three]
  rw [one] at costAll
  linarith only [all,costAll]

end TightProof

end
end LeapsInBounds.Proofs.CageLifts
