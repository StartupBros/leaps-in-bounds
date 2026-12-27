module

public import LeapsInBounds.Proofs.BookRamsey613.Verifier
public import LeapsInBounds.Proofs.BookRamsey613.Signature
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

@[expose] public section

/-!
For maximum degree at most 17 put tᵢ = 17 - dᵢ. The row sum of unused
pages is 2 - tᵢ² - ∑ tⱼ + 2 ∑ Aᵢⱼ tⱼ. At a vertex of degree 17 the
red part alone is odd, by counting edges in its neighbourhood twice.
-/

open Finset LeapsInBounds.BookRamsey
namespace LeapsInBounds.Proofs.BookRamsey613
open Flags

noncomputable section
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def A (i j : V) : ℝ := if G.Adj i j then 1 else 0
def t (i : V) : ℝ := 17 - G.degree i
def pages (i j : V) : ℕ := #{k | G.Adj i k ∧ G.Adj j k}
def E (i j : V) : ℝ :=
  9 - t G i - t G j - pages G i j - (4 - t G i - t G j)*A G i j +
    if j = i then 8 + t G i else 0

theorem A_symm (i j : V) : A G i j = A G j i := by simp only [A, G.adj_comm]
@[simp] theorem A_self (i : V) : A G i i = 0 := by simp [A]

theorem A_sum (i : V) : ∑ j, A G i j = 17 - t G i := by
  simp [A, t, degree_eq]

theorem AA_sum (i j : V) : ∑ k, A G i k * A G j k = (pages G i j : ℝ) := by
  unfold pages
  rw [natCast_card_filter]
  refine sum_congr rfl fun k _ => ?_
  by_cases a : G.Adj i k <;> by_cases b : G.Adj j k <;> simp [A, a, b]

theorem E_symm (i j : V) : E G i j = E G j i := by
  have eq : pages G i j = pages G j i := by simp only [pages, and_comm]
  unfold E
  rw [eq, A_symm G i j]
  by_cases h : j = i
  · subst j
    rfl
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
    ring

@[simp] theorem E_self (i : V) : E G i i = 0 := by
  have e : pages G i i = G.degree i := by simp [pages, degree_eq]
  rw [E, e, A_self, t, ite_eq_left rfl]
  ring

theorem red_E {i j : V} (h : G.Adj i j) : E G i j = 5 - pages G i j := by
  rw [E, A, ite_eq_left h, ite_eq_right h.ne']
  ring

theorem E_nonneg (hr : ¬ HasBook G 6) (hb : ¬ HasBook Gᶜ 13) (i j : V) :
    0 ≤ E G i j := by
  by_cases e : j = i
  · simp [e]
  by_cases a : G.Adj i j
  · rw [red_E G a]
    have p : pages G i j ≤ 5 := Nat.le_of_lt_succ (pages_lt G hr a)
    exact sub_nonneg.mpr (by exact_mod_cast p)
  have f (k : V) :
      A G i k + A G j k - A G i k * A G j k +
        (if Gᶜ.Adj i k ∧ Gᶜ.Adj j k then (1 : ℝ) else 0)
      = 1 - (if k = i then (1 : ℝ) else 0) - (if k = j then (1 : ℝ) else 0) := by
    by_cases h : k = i
    · subst k
      simp [A, Ne.symm e, show ¬ G.Adj j i from fun h => a h.symm]
    by_cases l : k = j
    · subst k
      simp [A, e, a]
    by_cases u : G.Adj i k <;> by_cases v : G.Adj j k <;>
      norm_num [SimpleGraph.compl_adj, A, h, l, Ne.symm h, Ne.symm l, u, v]
  have sum := sum_congr (s₁ := univ) rfl (fun k _ => f k)
  simp only [sum_add_distrib, sum_sub_distrib, A_sum, AA_sum, sum_const, card_univ,
    nsmul_eq_mul, sum_ite_eq', mem_univ, ite_true] at sum
  rw [sum_boole, show Fintype.card V = 39 by simp [V]] at sum
  push_cast at sum
  have q : (#{k | Gᶜ.Adj i k ∧ Gᶜ.Adj j k} : ℝ) ≤ 12 := by
    exact_mod_cast (Nat.le_of_lt_succ (pages_lt Gᶜ hb (show Gᶜ.Adj i j from ⟨Ne.symm e, a⟩)))
  rw [E, A, ite_eq_right a, ite_eq_right e]
  linarith

theorem row (i : V) :
    ∑ j, E G i j = 2 - t G i ^ 2 - ∑ j, t G j + 2 * ∑ j, A G i j * t G j := by
  have p : ∑ j, (pages G i j : ℝ) = 17*(17-t G i) - ∑ j, A G i j * t G j := by
    simp_rw [← AA_sum]
    rw [sum_comm]
    simp_rw [← mul_sum, fun j k => A_symm G j k]
    simp_rw [A_sum, mul_sub, sum_sub_distrib, ← sum_mul, A_sum]
    ring
  unfold E
  simp only [sub_mul, sum_add_distrib, sum_sub_distrib, ← mul_sum, p, A_sum,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_ite_eq', mem_univ, ite_true]
  simp_rw [mul_comm (t G _) (A G i _)]
  norm_num [V]
  ring

theorem red_row (i : V) (hi : G.degree i = 17) : 1 ≤ ∑ j, A G i j * E G i j ∨
    ∑ j, A G i j * E G i j < 0 := by
  let L : SimpleGraph V :=
    { Adj := fun j k => G.Adj i j ∧ G.Adj i k ∧ G.Adj j k
      symm := ⟨fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩
      loopless := ⟨fun _ h => h.2.2.ne rfl⟩ }
  let _ : DecidableRel L.Adj := fun j k => inferInstanceAs
    (Decidable (G.Adj i j ∧ G.Adj i k ∧ G.Adj j k))
  have eq (j : V) : A G i j * E G i j = 5 * A G i j - L.degree j := by
    rw [degree_eq]
    by_cases h : G.Adj i j
    · rw [red_E G h]
      simp [L, h, A, pages]
    · simp [L, h, A]
  simp_rw [eq, sum_sub_distrib, ← mul_sum, A_sum, ← Nat.cast_sum,
    L.sum_degrees_eq_twice_card_edges, t, hi]
  push_cast
  rcases le_or_gt L.edgeFinset.card 42 with c | c
  · left
    linarith [show (L.edgeFinset.card : ℝ) ≤ 42 by exact_mod_cast c]
  · right
    linarith [show (43 : ℝ) ≤ L.edgeFinset.card by exact_mod_cast
      (show 43 ≤ L.edgeFinset.card by omega)]

theorem budgets (hr : ¬ HasBook G 6) (hb : ¬ HasBook Gᶜ 13)
    (hD : ∀ i, G.degree i ≤ 17) (i : V) :
    1 - t G i ≤ ∑ j, A G i j * E G i j ∧
      ∑ j, A G i j * E G i j ≤ ∑ j, E G i j := by
  have h0 : 0 ≤ ∑ j, A G i j * E G i j :=
    sum_nonneg fun j _ => mul_nonneg (by unfold A; split <;> norm_num) (E_nonneg G hr hb i j)
  constructor
  · by_cases hi : G.degree i = 17
    · have h := (red_row G i hi).resolve_right (not_lt.mpr h0)
      simpa [t, hi] using h
    · have h : G.degree i ≤ 16 := by have := hD i; omega
      unfold t
      linarith [show (G.degree i : ℝ) ≤ 16 by exact_mod_cast h]
  · refine sum_le_sum fun j _ => ?_
    exact mul_le_of_le_one_left (E_nonneg G hr hb i j) (by unfold A; split <;> norm_num)

theorem degree_cases (hr : ¬ HasBook G 6) (hb : ¬ HasBook Gᶜ 13)
    (hD : ∀ i, G.degree i ≤ 17) :
    (∀ i, 16 ≤ G.degree i) ∧
      (#{i | G.degree i < 17} = 1 ∨ #{i | G.degree i < 17} = 3 ∨
        #{i | G.degree i < 17} = 5) := by
  have t0 (i : V) : 0 ≤ t G i := sub_nonneg.mpr (by exact_mod_cast hD i)
  have sqt (i : V) : t G i ≤ t G i ^ 2 := by
    by_cases h : G.degree i = 17
    · norm_num [t, h]
    have a : G.degree i ≤ 16 := by have := hD i; omega
    have b : 1 ≤ t G i := by
      unfold t
      linarith [show (G.degree i : ℝ) ≤ 16 by exact_mod_cast a]
    nlinarith
  have cross : ∑ i, ∑ j, A G i j * t G j =
      17 * ∑ j, t G j - ∑ j, t G j ^ 2 := by
    rw [sum_comm, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp_rw [fun i => A_symm G i j, ← sum_mul, A_sum]
    ring
  have h := sum_le_sum (s := univ) fun i _ =>
    (show 1 - t G i ≤ 2 - t G i ^ 2 - ∑ j, t G j + 2 * ∑ j, A G i j * t G j by
      rw [← row]
      exact (budgets G hr hb hD i).1.trans (budgets G hr hb hD i).2)
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, cross, sum_const,
    card_univ, show Fintype.card V = 39 by simp [V], nsmul_eq_mul] at h
  push_cast at h
  have cap : 7 * ∑ i, t G i ≤ 39 := by
    linarith [sum_le_sum (s := univ) fun i _ => sqt i]
  have lower (i : V) : 16 ≤ G.degree i := by
    by_contra! hlow
    have big : 2 ≤ t G i := by
      have a : G.degree i ≤ 15 := by omega
      unfold t
      linarith [show (G.degree i : ℝ) ≤ 15 by exact_mod_cast a]
    have lim : (∑ j, A G i j * t G j) + t G i ≤ ∑ j, t G j := by
      rw [show t G i = ∑ j, if j = i then t G i else 0 by simp, ← sum_add_distrib]
      refine sum_le_sum fun j _ => ?_
      by_cases e : j = i
      · simp [e]
      · rw [ite_eq_right e, add_zero]
        exact mul_le_of_le_one_left (t0 j) (by unfold A; split <;> norm_num)
    have nonneg := sum_nonneg (s := univ) fun j _ => E_nonneg G hr hb i j
    rw [row] at nonneg
    nlinarith
  refine ⟨lower, ?_⟩
  have eq : ∑ i, t G i = (#{i | G.degree i < 17} : ℝ) := by
    rw [natCast_card_filter]
    refine sum_congr rfl fun i _ => ?_
    have : G.degree i = 16 ∨ G.degree i = 17 := by have := lower i; have := hD i; omega
    rcases this with a | a <;> norm_num [t, a]
  rw [eq] at cap
  have k : 7 * #{i | G.degree i < 17} ≤ 39 := by exact_mod_cast cap
  unfold t at eq
  rw [sum_sub_distrib, ← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges,
    sum_const, card_univ, show Fintype.card V = 39 by simp [V], nsmul_eq_mul] at eq
  have mass : 663 = #{i | G.degree i < 17} + 2 * G.edgeFinset.card := by
    push_cast at eq
    exact_mod_cast (show (663 : ℝ) = (#{i | G.degree i < 17} : ℝ) +
      2 * G.edgeFinset.card by linarith)
  omega

end
end LeapsInBounds.Proofs.BookRamsey613
