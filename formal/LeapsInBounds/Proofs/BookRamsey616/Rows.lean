module

public import LeapsInBounds.Proofs.BookRamsey616.Verifier
public import LeapsInBounds.Proofs.BookRamsey616.Signature
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

@[expose] public section

/-!
Let tᵢ = 19 − dᵢ. For each pair E counts unused pages in the colour
of that pair. For odd degree, parity forces at least one unused page
in each colour. The row identity also bounds the degree extremes.
-/

open Finset LeapsInBounds.BookRamsey
namespace LeapsInBounds.Proofs.BookRamsey616
open Flags

noncomputable section
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def A (i j : V) : ℝ := if G.Adj i j then 1 else 0
def t (i : V) : ℝ := 19 - G.degree i
def pages (i j : V) : ℕ := #{k | G.Adj i k ∧ G.Adj j k}
def E (i j : V) : ℝ :=
  10 - t G i - t G j - pages G i j - (5 - t G i - t G j)*A G i j +
    if j = i then 9 + t G i else 0

theorem A_symm (i j : V) : A G i j = A G j i := by simp only [A, G.adj_comm]
@[simp] theorem A_self (i : V) : A G i i = 0 := by simp [A]

theorem A_sum (i : V) : ∑ j, A G i j = 19 - t G i := by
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

theorem blue_E {i j : V} (h : Gᶜ.Adj i j) : E G i j = 15 - pages Gᶜ i j := by
  have e := h.ne'
  have a : ¬ G.Adj i j := h.2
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
  rw [sum_boole, show Fintype.card V = 45 by simp [V]] at sum
  push_cast at sum
  rw [E, A, ite_eq_right a, ite_eq_right e]
  unfold pages
  unfold pages at sum
  linarith

theorem E_nonneg (hr : ¬ HasBook G 6) (hb : ¬ HasBook Gᶜ 16) (i j : V) :
    0 ≤ E G i j := by
  by_cases e : i = j
  · simp [e]
  by_cases a : G.Adj i j
  · rw [red_E G a]
    exact sub_nonneg.mpr (by exact_mod_cast (Nat.le_of_lt_succ (pages_lt G hr a)))
  have b : Gᶜ.Adj i j := ⟨e, a⟩
  rw [blue_E G b]
  exact sub_nonneg.mpr (by exact_mod_cast (Nat.le_of_lt_succ (pages_lt Gᶜ hb b)))

theorem row (i : V) :
    ∑ j, E G i j = 3 - t G i - t G i ^ 2 - ∑ j, t G j + 2 * ∑ j, A G i j * t G j := by
  have p : ∑ j, (pages G i j : ℝ) = 19*(19-t G i) - ∑ j, A G i j * t G j := by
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

private theorem odd_budget (H : SimpleGraph V) [DecidableRel H.Adj] (i : V)
    (b k : ℕ) (odd : b * H.degree i = 2*k + 1)
    (he : ∀ j, H.Adj i j → E G i j = b - (pages H i j : ℝ))
    (nn : ∀ j, 0 ≤ E G i j) : 1 ≤ ∑ j, A H i j * E G i j := by
  let L : SimpleGraph V :=
    { Adj := fun j k => H.Adj i j ∧ H.Adj i k ∧ H.Adj j k
      symm := ⟨fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩
      loopless := ⟨fun _ h => h.2.2.ne rfl⟩ }
  let _ : DecidableRel L.Adj := fun j k => inferInstanceAs
    (Decidable (H.Adj i j ∧ H.Adj i k ∧ H.Adj j k))
  have eq (j : V) : A H i j * E G i j = b * A H i j - L.degree j := by
    rw [degree_eq]
    by_cases h : H.Adj i j
    · rw [he j h]
      simp [L, h, A, pages]
    · simp [L, h, A]
  have z : 0 ≤ ∑ j, A H i j * E G i j :=
    sum_nonneg fun j _ => mul_nonneg (by unfold A; split <;> norm_num) (nn j)
  simp_rw [eq, sum_sub_distrib, ← mul_sum, A_sum, ← Nat.cast_sum,
    L.sum_degrees_eq_twice_card_edges, t] at z ⊢
  have o : (b : ℝ) * H.degree i = 2*k + 1 := by exact_mod_cast odd
  push_cast at z ⊢
  have le : 2 * L.edgeFinset.card ≤ 2*k + 1 := by
    exact_mod_cast (show 2 * (L.edgeFinset.card : ℝ) ≤ 2*k + 1 by linarith)
  have : (L.edgeFinset.card : ℝ) ≤ k := by exact_mod_cast (show L.edgeFinset.card ≤ k by omega)
  linarith

theorem budgets (hr : ¬ HasBook G 6) (hb : ¬ HasBook Gᶜ 16)
    (hD : ∀ i, G.degree i ≤ 19) (i : V) :
    let r := ∑ j, A G i j * E G i j
    1 - t G i ≤ r ∧ r ≤ (∑ j, E G i j) - (1 - t G i) ∧
      ∀ j, E G i j ≤ (∑ j, E G i j) - (1 - t G i) := by
  let R := fun j => A G i j * E G i j
  let B := fun j => A Gᶜ i j * E G i j
  have nn := E_nonneg G hr hb i
  have rn (j) : 0 ≤ R j := mul_nonneg (by unfold A; split <;> norm_num) (nn j)
  have bn (j) : 0 ≤ B j := mul_nonneg (by unfold A; split <;> norm_num) (nn j)
  have total : ∑ j, E G i j = ∑ j, R j + ∑ j, B j := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases e : i = j
    · simp [R, B, e]
    by_cases a : G.Adj i j <;> simp [R, B, A, SimpleGraph.compl_adj, e, a]
  have both : 1 - t G i ≤ ∑ j, R j ∧ 1 - t G i ≤ ∑ j, B j := by
    by_cases hi : G.degree i = 19
    · have h' : Gᶜ.degree i = 25 := by rw [SimpleGraph.degree_compl, hi]; norm_num [V]
      norm_num [t, hi]
      exact ⟨odd_budget G G i 5 47 (by rw [hi]) (fun _ a => red_E G a) nn,
        odd_budget G Gᶜ i 15 187 (by rw [h']) (fun _ a => blue_E G a) nn⟩
    have d : G.degree i ≤ 18 := by have := hD i; omega
    have z : 1 - t G i ≤ 0 := by
      unfold t
      linarith [show (G.degree i : ℝ) ≤ 18 by exact_mod_cast d]
    exact ⟨z.trans (sum_nonneg fun j _ => rn j), z.trans (sum_nonneg fun j _ => bn j)⟩
  have r : ∑ j, R j ≤ (∑ j, E G i j) - (1 - t G i) := by linarith [both.2]
  refine ⟨both.1, r, fun j => ?_⟩
  by_cases a : G.Adj i j
  · have := (single_le_sum (f := R) (fun k _ => rn k) (mem_univ j)).trans r
    simpa only [R, A, ite_eq_left a, one_mul] using this
  by_cases e : i = j
  · subst j
    rw [E_self]
    exact (sum_nonneg (s := univ) (fun k _ => rn k)).trans r
  have b : Gᶜ.Adj i j := ⟨e, a⟩
  have bj := single_le_sum (f := B) (fun k _ => bn k) (mem_univ j)
  have : B j = E G i j := by simp only [B, A, ite_eq_left b, one_mul]
  linarith [both.1]

private theorem cross : ∑ i, ∑ j, A G i j * t G j =
    19 * ∑ j, t G j - ∑ j, t G j ^ 2 := by
  rw [sum_comm, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp_rw [fun i => A_symm G i j, ← sum_mul, A_sum]
  ring

/- The total unused pages are the sum of f(t) = 3 − 8t − 3t².
Add a times the row inequality at i. For every other vertex bound
f(t) + at by 3 on neighbours, and f(t) − at by b on non-neighbours. -/
private theorem local_bound (hr : ¬ HasBook G 6) (hb : ¬ HasBook Gᶜ 16)
    (i : V) (a b : ℝ) (ha : 0 ≤ a)
    (plus : ∀ j, 3 - 8*t G j - 3*t G j^2 + a*t G j ≤ 3)
    (minus : ∀ j, 3 - 8*t G j - 3*t G j^2 - a*t G j ≤ b) :
    a*(t G i^2 + t G i - 3) ≤
      3 - 8*t G i - 3*t G i^2 - a*t G i + 44*b + (3-b)*(19-t G i) := by
  have nn := E_nonneg G hr hb
  have all := sum_nonneg (s := univ) fun j _ =>
    sum_nonneg (s := univ) fun k _ => nn j k
  simp only [row, sum_sub_distrib, sum_add_distrib, ← mul_sum, cross, sum_const,
    card_univ, show Fintype.card V = 45 by simp [V], nsmul_eq_mul] at all
  push_cast at all
  have one := sum_nonneg (s := univ) fun j _ => nn i j
  rw [row] at one
  have point (j : V) :
      3 - 8*t G j - 3*t G j^2 + a*(2*(A G i j * t G j) - t G j) ≤
        b + (3-b)*A G i j +
          if j = i then 3 - 8*t G i - 3*t G i^2 - a*t G i - b else 0 := by
    by_cases h : j = i
    · subst j
      rw [A_self, ite_eq_left rfl]
      exact le_of_eq (by ring)
    rw [ite_eq_right h]
    unfold A
    split
    · linarith [plus j]
    · linarith [minus j]
  have total := sum_le_sum (s := univ) fun j _ => point j
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, A_sum, sum_const,
    sum_ite_eq', mem_univ, ite_true, card_univ, show Fintype.card V = 45 by simp [V],
    nsmul_eq_mul] at total
  push_cast at total
  linarith only [all, total, mul_nonneg ha one]

private theorem gap (j : V) (n : ℕ) :
    0 ≤ (t G j + n) * (t G j + n + 1) := by
  unfold t
  rcases le_or_gt (G.degree j) (19+n) with h | h
  · have hh : (G.degree j : ℝ) ≤ 19 + n := by exact_mod_cast h
    exact mul_nonneg (by linarith) (by linarith)
  · have hh : 19 + (n : ℝ) + 1 ≤ G.degree j := by exact_mod_cast h
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)

theorem degree_range (hr : ¬ HasBook G 6) (hb : ¬ HasBook Gᶜ 16) (i : V) :
    12 ≤ G.degree i ∧ G.degree i ≤ 26 := by
  have bound := local_bound G hr hb i 7 21 (by norm_num)
    (fun j => by
      have h := gap G j 0
      norm_num at h
      nlinarith [sq_nonneg (t G j)])
    (fun j => by have h := gap G j 2; norm_num at h; nlinarith)
  constructor
  · by_contra! h
    have a : (G.degree i : ℝ) ≤ 11 := by exact_mod_cast (show G.degree i ≤ 11 by omega)
    have : 8 ≤ t G i := by unfold t; linarith
    nlinarith
  · by_contra! h
    have a : 27 ≤ (G.degree i : ℝ) := by exact_mod_cast (show 27 ≤ G.degree i by omega)
    have : t G i ≤ -8 := by unfold t; linarith
    nlinarith [sq_nonneg (t G i + 8)]

theorem degree_min20 (hr : ¬ HasBook G 6) (hb : ¬ HasBook Gᶜ 16)
    (hi : ∀ j, G.degree j ≤ 20) (i : V) : 14 ≤ G.degree i := by
  have bound := local_bound G hr hb i 11 19 (by norm_num)
    (fun j => by
      by_cases h : G.degree j ≤ 18
      · have : (G.degree j : ℝ) ≤ 18 := by exact_mod_cast h
        unfold t
        nlinarith
      · have : 19 ≤ (G.degree j : ℝ) := by exact_mod_cast (show 19 ≤ G.degree j by omega)
        unfold t
        nlinarith)
    (fun j => by
      have h : (G.degree j : ℝ) ≤ 20 := by exact_mod_cast hi j
      unfold t
      nlinarith [sq_nonneg ((G.degree j : ℝ) - 20)])
  by_contra! h
  have a : (G.degree i : ℝ) ≤ 13 := by exact_mod_cast (show G.degree i ≤ 13 by omega)
  have : 6 ≤ t G i := by unfold t; linarith
  nlinarith

theorem degree_cases (hr : ¬ HasBook G 6) (hb : ¬ HasBook Gᶜ 16)
    (hD : ∀ i, G.degree i ≤ 19) :
    (∀ i, 18 ≤ G.degree i) ∧
      (#{i | G.degree i < 19} = 1 ∨ #{i | G.degree i < 19} = 3 ∨
        #{i | G.degree i < 19} = 5) := by
  have t0 (i : V) : 0 ≤ t G i := sub_nonneg.mpr (by exact_mod_cast hD i)
  have sqt (i : V) : t G i ≤ t G i ^ 2 := by
    by_cases h : G.degree i = 19
    · norm_num [t, h]
    have a : G.degree i ≤ 18 := by have := hD i; omega
    have b : 1 ≤ t G i := by
      unfold t
      linarith [show (G.degree i : ℝ) ≤ 18 by exact_mod_cast a]
    nlinarith
  have h := sum_le_sum (s := univ) fun i _ =>
    (show 2 - 2*t G i ≤ 3 - t G i - t G i ^ 2 - ∑ j, t G j + 2 * ∑ j, A G i j * t G j by
      rw [← row]
      obtain ⟨a, b, _⟩ := budgets G hr hb hD i
      linarith)
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, cross, sum_const,
    card_univ, show Fintype.card V = 45 by simp [V], nsmul_eq_mul] at h
  push_cast at h
  have cap : 9 * ∑ i, t G i ≤ 45 := by
    linarith [sum_le_sum (s := univ) fun i _ => sqt i]
  have lower (i : V) : 18 ≤ G.degree i := by
    by_contra! hlow
    have big : 2 ≤ t G i := by
      have a : G.degree i ≤ 17 := by omega
      unfold t
      linarith [show (G.degree i : ℝ) ≤ 17 by exact_mod_cast a]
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
  have eq : ∑ i, t G i = (#{i | G.degree i < 19} : ℝ) := by
    rw [natCast_card_filter]
    refine sum_congr rfl fun i _ => ?_
    have : G.degree i = 18 ∨ G.degree i = 19 := by have := lower i; have := hD i; omega
    rcases this with a | a <;> norm_num [t, a]
  rw [eq] at cap
  have k : 9 * #{i | G.degree i < 19} ≤ 45 := by exact_mod_cast cap
  unfold t at eq
  rw [sum_sub_distrib, ← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges,
    sum_const, card_univ, show Fintype.card V = 45 by simp [V], nsmul_eq_mul] at eq
  have mass : 855 = #{i | G.degree i < 19} + 2 * G.edgeFinset.card := by
    push_cast at eq
    exact_mod_cast (show (855 : ℝ) = (#{i | G.degree i < 19} : ℝ) +
      2 * G.edgeFinset.card by linarith)
  omega

end
end LeapsInBounds.Proofs.BookRamsey616
