module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Data.Fintype.Card
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Tactic

/-!
# Eigenvalues of a union of cycles

`W` is a symmetric matrix of natural numbers with zero diagonal and all row sums 2, so a union of
cycles and double edges. Every eigenvalue is `z + 1/z` with `z ^ l = 1` for some `l` between 1 and
the number of points. The walk lemmas are those of `BookRamsey717.Cycle`, without its bound on the
number of points.
-/

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace LeapsInBounds.Proofs.DefectTwoCycle

variable {β : Type*} [Fintype β] [DecidableEq β]

structure Two (W : β → β → ℕ) : Prop where
  symm : ∀ u v, W u v = W v u
  diag : ∀ u, W u u = 0
  sum : ∀ u, ∑ v, W u v = 2

def ind (a x : β) : ℕ := if x = a then 1 else 0

/-- `s` walks along the cycle: the neighbours of `s (k+1)` are `s k` and `s (k+2)`. -/
def IsWalk (W : β → β → ℕ) (s : ℤ → β) : Prop :=
  ∀ k x, W (s (k + 1)) x = ind (s k) x + ind (s (k + 2)) x

variable {W : β → β → ℕ}

theorem two_nbrs (h : Two W) (u : β) : ∃ a b, ∀ x, W u x = ind a x + ind b x := by
  set m : Multiset β := ∑ v, Multiset.replicate (W u v) v with hm
  have c : ∀ x, m.count x = W u x := fun x => by
    rw [hm, Multiset.count_sum']
    simp only [Multiset.count_replicate]
    rw [sum_ite_eq']
    simp
  have card : m.card = 2 := by
    rw [hm, Multiset.card_sum]
    simp only [Multiset.card_replicate]
    exact h.sum u
  obtain ⟨a, b, e⟩ := Multiset.card_eq_two.mp card
  refine ⟨a, b, fun x => ?_⟩
  rw [← c, e, Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton, add_comm]
  rfl

theorem ind_inj {a b : β} (h : ∀ x, ind a x = ind b x) : a = b := by
  have := h a
  unfold ind at this
  rw [ite_eq_left rfl] at this
  split at this
  · assumption
  · omega

theorem walk_exists (h : Two W) (u : β) : ∃ s, IsWalk W s ∧ s 0 = u := by
  choose n1 n2 hn using two_nbrs h
  let other : β → β → β := fun q p => if p = n1 q then n2 q else n1 q
  have row : ∀ q p, W q p ≠ 0 → ∀ x, W q x = ind p x + ind (other q p) x := by
    intro q p ne x
    by_cases e : p = n1 q
    · simp only [other, ite_eq_left e]
      rw [hn q x, e]
    · have : p = n2 q := by
        rw [hn q p] at ne
        unfold ind at ne
        rw [ite_eq_right e] at ne
        by_contra c
        rw [ite_eq_right c] at ne
        exact ne rfl
      simp only [other, ite_eq_right e]
      rw [hn q x, this, add_comm]
  have back : ∀ q p, W q p ≠ 0 → other q (other q p) = p := by
    intro q p ne
    have ne' : W q (other q p) ≠ 0 := by
      rw [row q p ne]
      simp [ind]
    refine ind_inj fun x => ?_
    have a := row q _ ne' x
    rw [row q p ne] at a
    omega
  let D := {d : β × β // W d.1 d.2 ≠ 0}
  have nx : ∀ d : D, W d.1.2 (other d.1.2 d.1.1) ≠ 0 := by
    intro d
    have a : W d.1.2 d.1.1 ≠ 0 := by rw [h.symm]; exact d.2
    rw [row _ _ a]
    simp [ind]
  let next : D → D := fun d => ⟨(d.1.2, other d.1.2 d.1.1), nx d⟩
  have inj : Function.Injective next := by
    intro d e q
    have q1 : d.1.2 = e.1.2 := congrArg (fun z : D => z.1.1) q
    have q2 : other d.1.2 d.1.1 = other e.1.2 e.1.1 := congrArg (fun z : D => z.1.2) q
    have a : W d.1.2 d.1.1 ≠ 0 := by rw [h.symm]; exact d.2
    have b : W d.1.2 e.1.1 ≠ 0 := by rw [q1, h.symm]; exact e.2
    have : d.1.1 = e.1.1 := by
      rw [← q1] at q2
      rw [← back _ _ a, ← back _ _ b, q2]
    exact Subtype.ext (Prod.ext this q1)
  let σ : Equiv.Perm D := Equiv.ofBijective next (Finite.injective_iff_bijective.mp inj)
  have first : W u (n1 u) ≠ 0 := by
    rw [hn u]
    simp [ind]
  let d0 : D := ⟨(u, n1 u), first⟩
  refine ⟨fun k => ((σ ^ k) d0).1.1, fun k x => ?_, rfl⟩
  have step : ∀ k : ℤ, (σ ^ (k + 1)) d0 = next ((σ ^ k) d0) := fun k => by
    rw [add_comm, zpow_add, zpow_one]; rfl
  set d := (σ ^ k) d0 with hd
  have a : W d.1.2 d.1.1 ≠ 0 := by rw [h.symm]; exact d.2
  have e1 : ((σ ^ (k + 1)) d0).1.1 = d.1.2 := by rw [step]
  have e2 : ((σ ^ (k + 2)) d0).1.1 = other d.1.2 d.1.1 := by
    rw [show k + 2 = (k + 1) + 1 by ring, step, step]
  dsimp only
  rw [e1, e2, ← hd]
  exact row _ _ a x

theorem walk_unique {s t : ℤ → β} (hs : IsWalk W s) (ht : IsWalk W t) (h0 : s 0 = t 0)
    (h1 : s 1 = t 1) : ∀ k, s k = t k := by
  have both : ∀ k : ℤ, s k = t k ∧ s (k + 1) = t (k + 1) := by
    intro k
    induction k with
    | zero => exact ⟨h0, h1⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [add_assoc]
      refine ind_inj fun x => ?_
      have a := hs k x
      rw [ih.2, ht k x, ← ih.1] at a
      exact (Nat.add_left_cancel a).symm
    | pred k ih =>
      have c : -(k : ℤ) - 1 + 1 = -(k : ℤ) := by ring
      refine ⟨?_, by rw [c]; exact ih.1⟩
      refine ind_inj fun x => ?_
      have a := hs (-(k : ℤ) - 1) x
      have b := ht (-(k : ℤ) - 1) x
      have e : -(k : ℤ) - 1 + 2 = -(k : ℤ) + 1 := by ring
      rw [c, e, ih.1, ih.2] at a
      rw [c, e, a] at b
      exact Nat.add_right_cancel b
  exact fun k => (both k).1

theorem walk_shift {s : ℤ → β} (hs : IsWalk W s) (c : ℤ) : IsWalk W fun k => s (k + c) := by
  intro k x
  have := hs (k + c) x
  simpa only [add_right_comm] using this

theorem walk_rev {s : ℤ → β} (hs : IsWalk W s) (c : ℤ) : IsWalk W fun k => s (c - k) := by
  intro k x
  have := hs (c - k - 2) x
  have a : c - k - 2 + 1 = c - (k + 1) := by ring
  have b : c - k - 2 + 2 = c - k := by ring
  have d : c - k - 2 = c - (k + 2) := by ring
  rw [a, b, d] at this
  rw [this, add_comm]

/-- A walk has a period, at most the number of points, over which its points differ. -/
theorem walk_period (h : Two W) {s : ℤ → β} (hs : IsWalk W s) :
    ∃ l : ℕ, 2 ≤ l ∧ l ≤ Fintype.card β ∧ (∀ k, s (k + l) = s k) ∧
      Set.InjOn (fun i : ℕ => s i) (range l) := by
  have ex : ∃ n : ℕ, 0 < n ∧ ∃ i : ℤ, s (i + n) = s i := by
    obtain ⟨i, j, ne, e⟩ := Finite.exists_ne_map_eq_of_infinite fun i : ℕ => s i
    rcases lt_or_gt_of_ne ne with l | l
    · exact ⟨j - i, by omega, i, by rw [show (i : ℤ) + ((j - i : ℕ) : ℤ) = j by omega, e]⟩
    · exact ⟨i - j, by omega, j, by rw [show (j : ℤ) + ((i - j : ℕ) : ℤ) = i by omega, e]⟩
  classical
  set m := Nat.find ex with hm
  obtain ⟨mpos, i, e⟩ := Nat.find_spec ex
  rw [← hm] at mpos e
  have least : ∀ n : ℕ, 0 < n → ∀ j : ℤ, s (j + n) = s j → m ≤ n :=
    fun n np j q => Nat.find_min' ex ⟨np, j, q⟩
  have adj : ∀ k : ℤ, W (s (k + 1)) (s k) ≠ 0 := fun k => by
    rw [hs k]; simp [ind]
  have nel : ∀ k : ℤ, s (k + 1) ≠ s k := fun k q => by
    have := adj k
    rw [q, h.diag] at this
    exact this rfl
  -- the period
  have per : ∀ k, s (k + m) = s k := by
    have r : ∀ x, ind (s (i - 1)) x + ind (s (i + 1)) x
        = ind (s (i + m - 1)) x + ind (s (i + m + 1)) x := by
      intro x
      have a := hs (i - 1) x
      have b := hs (i + m - 1) x
      rw [show i - 1 + 1 = i by ring, show i - 1 + 2 = i + 1 by ring] at a
      rw [show i + m - 1 + 1 = i + m by ring, show i + m - 1 + 2 = i + m + 1 by ring, e] at b
      rw [← a, b]
    have next : s (i + m + 1) = s (i + 1) := by
      by_contra c
      have m1 : m ≠ 1 := fun q => by
        rw [q] at e
        exact nel i (by simpa using e)
      have o : s (i + m + 1) = s (i - 1) := by
        have := r (s (i + m + 1))
        unfold ind at this
        rw [ite_eq_right c, ite_eq_left rfl] at this
        split_ifs at this <;> first | assumption | omega
      have o' : s (i + m - 1) = s (i + 1) := by
        have := r (s (i + 1))
        unfold ind at this
        rw [ite_eq_left rfl, ite_eq_right (Ne.symm c)] at this
        split_ifs at this <;> first | (symm; assumption) | omega
      rcases (show m = 2 ∨ 3 ≤ m by omega) with q | q
      · have two : W (s (i + 1)) (s i) = 2 := by
          have a := hs i (s i)
          have e2 : s (i + 2) = s i := by rw [q] at e; simpa using e
          rw [e2] at a
          simpa [ind] using a
        have full : ∀ x, W (s i) x = ind (s (i + 1)) x + ind (s (i + 1)) x := by
          intro x
          rw [h.symm] at two
          by_cases z : x = s (i + 1)
          · rw [z, two]; simp [ind]
          · have le : W (s i) x + W (s i) (s (i + 1)) ≤ ∑ v, W (s i) v := by
              rw [← sum_pair (f := fun v => W (s i) v) z]
              exact sum_le_sum_of_subset (subset_univ _)
            rw [h.sum, two] at le
            simp only [ind, ite_eq_right z]
            omega
        have b := hs (i - 1) (s (i + 1))
        rw [show i - 1 + 1 = i by ring, show i - 1 + 2 = i + 1 by ring, full] at b
        have : s (i - 1) = s (i + 1) := by
          unfold ind at b
          rw [ite_eq_left rfl] at b
          split_ifs at b <;> first | (symm; assumption) | omega
        exact c (o.trans this)
      · have := least (m - 2) (by omega) (i + 1) (by
          rw [show i + 1 + ((m - 2 : ℕ) : ℤ) = i + m - 1 by omega]
          exact o')
        omega
    have all := walk_unique (walk_shift hs (i + m)) (walk_shift hs i)
      (by simp only [zero_add]; exact e)
      (by
        rw [show (1 : ℤ) + (i + m) = i + m + 1 by ring, add_comm 1 i]
        exact next)
    intro k
    have := all (k - i)
    rwa [show k - i + (i + m) = k + m by ring, show k - i + i = k by ring] at this
  have inj : Set.InjOn (fun i : ℕ => s i) (range m) := by
    intro a ha b hb q
    rw [coe_range, Set.mem_Iio] at ha hb
    rcases lt_trichotomy a b with l | l | l
    · have := least (b - a) (by omega) a
        (by rw [show (a : ℤ) + ((b - a : ℕ) : ℤ) = b by omega]; exact q.symm)
      omega
    · exact l
    · have := least (a - b) (by omega) b
        (by rw [show (b : ℤ) + ((a - b : ℕ) : ℤ) = a by omega]; exact q)
      omega
  refine ⟨m, ?_, ?_, per, inj⟩
  · rcases (show m = 1 ∨ 2 ≤ m by omega) with q | q
    · exact absurd (per 0) (by rw [q]; exact nel 0)
    · exact q
  · have := card_le_card_of_injOn (s := range m) (t := univ) (fun i : ℕ => s i)
      (fun _ _ => mem_univ _) inj
    rw [card_range, card_univ] at this
    exact this

/-- Every eigenvalue `t` of `W` is `z + 1/z` with `z` a root of unity of small order. -/
theorem pow_eq_one_of_eigen {K : Type*} [Field K] (h : Two W) {v : β → K} {t z : K}
    (hv : ∀ u, ∑ x, (W u x : K) * v x = t * v u) (hz : t * z = z ^ 2 + 1) {u : β}
    (hu : v u ≠ 0) : ∃ l : ℕ, 1 ≤ l ∧ l ≤ Fintype.card β ∧ z ^ l = 1 := by
  obtain ⟨s, hs, s0⟩ := walk_exists h u
  obtain ⟨l, l2, lc, per, -⟩ := walk_period h hs
  refine ⟨l, by omega, lc, ?_⟩
  have rc : ∀ k : ℕ, v (s k) + v (s (k + 2 : ℕ)) = t * v (s (k + 1 : ℕ)) := by
    intro k
    rw [← hv]
    push_cast
    simp only [hs (k : ℤ), Nat.cast_add, add_mul, sum_add_distrib, ind, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  have per0 : v (s (l : ℕ)) = v (s (0 : ℕ)) := by
    have := per 0
    rw [zero_add] at this
    rw [this, Nat.cast_zero]
  have per1 : v (s (l + 1 : ℕ)) = v (s (1 : ℕ)) := by
    have := per 1
    rw [add_comm] at this
    rw [Nat.cast_add, Nat.cast_one, this]
  have f0 : v (s (0 : ℕ)) ≠ 0 := by rwa [Nat.cast_zero, s0]
  by_cases g : v (s (1 : ℕ)) = z * v (s (0 : ℕ))
  · have all : ∀ k : ℕ, v (s k) = z ^ k * v (s (0 : ℕ)) ∧
        v (s (k + 1 : ℕ)) = z ^ (k + 1) * v (s (0 : ℕ)) := by
      intro k
      induction k with
      | zero => exact ⟨by rw [pow_zero, one_mul], by rw [zero_add, pow_one]; exact g⟩
      | succ k ih =>
        refine ⟨ih.2, ?_⟩
        have := rc k
        rw [ih.1, ih.2] at this
        rw [show k + 1 + 1 = k + 2 by ring]
        linear_combination this + z ^ k * v (s (0 : ℕ)) * hz
    have := (all l).1
    rw [per0] at this
    exact mul_right_cancel₀ f0 (by rw [one_mul]; exact this.symm)
  · have all : ∀ k : ℕ, z ^ k * (v (s (k + 1 : ℕ)) - z * v (s k)) =
        v (s (1 : ℕ)) - z * v (s (0 : ℕ)) := by
      intro k
      induction k with
      | zero => rw [pow_zero, one_mul, zero_add]
      | succ k ih =>
        rw [← ih, show k + 1 + 1 = k + 2 by ring]
        linear_combination z ^ (k + 1) * rc k + z ^ k * v (s (k + 1 : ℕ)) * hz
    have := all l
    rw [per0, per1] at this
    exact mul_right_cancel₀ (sub_ne_zero.mpr g) (by rw [one_mul]; exact this)

end LeapsInBounds.Proofs.DefectTwoCycle
