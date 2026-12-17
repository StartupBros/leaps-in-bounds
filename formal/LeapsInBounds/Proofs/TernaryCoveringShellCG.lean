module

public import LeapsInBounds.Statements.CoveringCode
public import LeapsInBounds.Proofs.TernaryCoveringSphere
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

/-!
# Iterated Shell-Convolution Chvátal–Gomory Lower Bounds for Ternary Covering Codes

We formalize two-point Hamming sphere intersection volumes `shellInterVol`, integer
Chvátal–Gomory ceiling rounding `chvatal_gomory_round`, and the iterated shell-convolution
hierarchy `shell_convolution_cg_step` / `lowerBound_of_twoRoundCG` over `Fin n → Fin 3`.
Combined with `TernaryCoveringSphere.lowerBound_of_volume`, this module certifies pure-kernel
lower bounds (`0 sorry`, `0 native_decide`) for all 48 remaining constants of
`covering-code` with `q = 3`.
-/

@[expose] public section

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.TernaryCoveringShellCG

open LeapsInBounds.CoveringCode LeapsInBounds.Proofs.TernaryCoveringSphere Finset

abbrev Word3 (n : ℕ) := Fin n → Fin 3

/-- Exact cardinality `C(n, i) * 2^i` of a ternary Hamming sphere of radius `i`. -/
def sphereVol3 (n i : ℕ) : ℕ :=
  n.choose i * 2 ^ i

/-- Ternary Hamming sphere `{x | hammingDist x c = i}`. -/
def sphere3 {n : ℕ} (c : Word3 n) (i : ℕ) : Finset (Word3 n) :=
  univ.filter fun x => hammingDist x c = i

lemma mem_sphere3 {n : ℕ} (x c : Word3 n) (i : ℕ) :
    x ∈ sphere3 c i ↔ hammingDist x c = i := by
  simp [sphere3]

/-- Number of codewords of `C` at exact Hamming distance `i` from `u`. -/
def sphereCount3 {n : ℕ} (C : Finset (Word3 n)) (u : Word3 n) (i : ℕ) : ℕ :=
  (C.filter fun c => hammingDist u c = i).card

/-- Total integer ceiling division `⌈a / D⌉ = (a + D - 1) / D` for `D ≥ 1`. -/
def ceilDiv (a D : ℕ) : ℕ :=
  (a + D - 1) / D

theorem le_mul_ceilDiv (a : ℕ) {D : ℕ} (hD : 1 ≤ D) : a ≤ D * ceilDiv a D := by
  unfold ceilDiv
  have hmod := Nat.div_add_mod (a + D - 1) D
  have hlt : (a + D - 1) % D < D := Nat.mod_lt _ (by omega)
  omega

theorem ceilDiv_le_of_le_mul {B Y D : ℕ} (hD : 1 ≤ D) (h : B ≤ D * Y) :
    ceilDiv B D ≤ Y := by
  unfold ceilDiv
  have h1 : B + D - 1 ≤ D * Y + (D - 1) := by omega
  have h2 : (B + D - 1) / D ≤ (D * Y + (D - 1)) / D := Nat.div_le_div_right h1
  have h3 : (D * Y + (D - 1)) / D = Y + (D - 1) / D :=
    Nat.mul_add_div hD Y (D - 1)
  have h4 : (D - 1) / D = 0 := Nat.div_eq_of_lt (by omega)
  omega

theorem chvatal_gomory_round {ι : Type*} (s : Finset ι) (w A : ι → ℕ) (B : ℕ)
    {D : ℕ} (hD : 1 ≤ D) (hineq : B ≤ ∑ i ∈ s, w i * A i) :
    ceilDiv B D ≤ ∑ i ∈ s, ceilDiv (w i) D * A i := by
  apply ceilDiv_le_of_le_mul hD
  calc B ≤ ∑ i ∈ s, w i * A i := hineq
    _ ≤ ∑ i ∈ s, (D * ceilDiv (w i) D) * A i := by
        refine sum_le_sum fun i _ => Nat.mul_le_mul_right (A i) (le_mul_ceilDiv (w i) hD)
    _ = D * ∑ i ∈ s, ceilDiv (w i) D * A i := by
        rw [mul_sum]
        refine sum_congr rfl fun i _ => by ring

private lemma card_ne_three (a : Fin 3) :
    (univ.filter fun v : Fin 3 => v ≠ a).card = 2 := by
  rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin]

theorem card_sphere3 {n : ℕ} (c : Word3 n) (i : ℕ) :
    (sphere3 c i).card = sphereVol3 n i := by
  induction n generalizing i with
  | zero =>
    cases i with
    | zero =>
      have h1 : sphere3 c 0 = {c} := by
        ext x; simp [mem_sphere3, hammingDist_eq_zero]
      rw [h1, card_singleton, sphereVol3]
      simp
    | succ i =>
      have h0 : sphere3 c (i + 1) = ∅ := by
        ext x
        simp only [mem_sphere3, notMem_empty, iff_false]
        rw [Subsingleton.elim x c, hammingDist_self]
        omega
      rw [h0, card_empty, sphereVol3, Nat.choose_zero_succ, zero_mul]
  | succ n ih =>
    cases i with
    | zero =>
      have h1 : sphere3 c 0 = {c} := by
        ext x; simp [mem_sphere3, hammingDist_eq_zero]
      rw [h1, card_singleton, sphereVol3]
      simp
    | succ i =>
      rw [← Finset.card_filter_add_card_filter_not (s := sphere3 c (i + 1)) (fun x => x 0 = c 0)]
      have h_eq : ((sphere3 c (i + 1)).filter fun x => x 0 = c 0).card =
          (sphere3 (Fin.tail c) (i + 1)).card := by
        refine Finset.card_bij (fun x _ => Fin.tail x) ?_ ?_ ?_
        · intro x hx
          simp only [mem_filter, mem_sphere3] at hx ⊢
          have h := hx.1
          rw [hammingDist_eq_tail, ite_eq_left hx.2, zero_add] at h
          exact h
        · intro x₁ hx₁ x₂ hx₂ h
          simp only [mem_filter] at hx₁ hx₂
          rw [← Fin.cons_self_tail x₁, ← Fin.cons_self_tail x₂, hx₁.2, hx₂.2, h]
        · intro y hy
          refine ⟨Fin.cons (c 0) y, ?_, Fin.tail_cons _ _⟩
          simp only [mem_filter, mem_sphere3, Fin.cons_zero, and_true]
          rw [hammingDist_eq_tail, Fin.cons_zero, ite_eq_left rfl, zero_add, Fin.tail_cons]
          simpa [mem_sphere3] using hy
      have h_ne : ((sphere3 c (i + 1)).filter fun x => ¬x 0 = c 0).card =
          ((univ.filter fun v : Fin 3 => v ≠ c 0) ×ˢ sphere3 (Fin.tail c) i).card := by
        refine Finset.card_bij (fun x _ => (x 0, Fin.tail x)) ?_ ?_ ?_
        · intro x hx
          simp only [mem_filter, mem_sphere3] at hx
          simp only [mem_product, mem_filter, mem_univ, true_and, mem_sphere3]
          refine ⟨hx.2, ?_⟩
          have h := hx.1
          rw [hammingDist_eq_tail, ite_eq_right hx.2] at h
          omega
        · intro x₁ _ x₂ _ h
          simp only [Prod.mk.injEq] at h
          rw [← Fin.cons_self_tail x₁, ← Fin.cons_self_tail x₂, h.1, h.2]
        · rintro ⟨v, y⟩ hvy
          simp only [mem_product, mem_filter, mem_univ, true_and, mem_sphere3] at hvy
          refine ⟨Fin.cons v y, ?_, by simp⟩
          simp only [mem_filter, Fin.cons_zero, mem_sphere3]
          refine ⟨?_, hvy.1⟩
          rw [hammingDist_eq_tail, Fin.cons_zero, ite_eq_right hvy.1, Fin.tail_cons, hvy.2]
          omega
      rw [h_eq, h_ne, card_product, card_ne_three, ih, ih]
      simp only [sphereVol3, Nat.choose_succ_succ, pow_succ]
      ring

theorem sum_sphereCount3_eq {n : ℕ} (C : Finset (Word3 n)) (i : ℕ) :
    (∑ u : Word3 n, sphereCount3 C u i) = C.card * sphereVol3 n i := by
  have h1 : (∑ u : Word3 n, sphereCount3 C u i) =
      ∑ u : Word3 n, ∑ c ∈ C, (if hammingDist u c = i then 1 else 0) := by
    refine sum_congr rfl fun u _ => ?_
    unfold sphereCount3
    rw [card_filter]
  rw [h1, sum_comm]
  have h2 : (∑ c ∈ C, ∑ u : Word3 n, (if hammingDist u c = i then 1 else 0)) =
      ∑ c ∈ C, (sphere3 c i).card := by
    refine sum_congr rfl fun c _ => ?_
    unfold sphere3
    rw [card_filter]
  rw [h2]
  simp_rw [card_sphere3]
  rw [sum_const, smul_eq_mul]

theorem card_mul_ge_of_linear_ineq3 {n : ℕ} (C : Finset (Word3 n)) (lam : ℕ → ℕ) (beta : ℕ)
    (hvalid : ∀ u : Word3 n, beta ≤ ∑ i ∈ range (n + 1), lam i * sphereCount3 C u i) :
    beta * 3 ^ n ≤ C.card * ∑ i ∈ range (n + 1), lam i * sphereVol3 n i := by
  have huniv : (univ : Finset (Word3 n)).card = 3 ^ n := by simp
  calc beta * 3 ^ n
      = ∑ _u : Word3 n, beta := by rw [sum_const, huniv, smul_eq_mul, mul_comm]
    _ ≤ ∑ u : Word3 n, ∑ i ∈ range (n + 1), lam i * sphereCount3 C u i :=
        sum_le_sum fun u _ => hvalid u
    _ = ∑ i ∈ range (n + 1), ∑ u : Word3 n, lam i * sphereCount3 C u i := sum_comm
    _ = ∑ i ∈ range (n + 1), lam i * (∑ u : Word3 n, sphereCount3 C u i) := by
        refine sum_congr rfl fun i _ => (mul_sum univ (fun u => sphereCount3 C u i) (lam i)).symm
    _ = ∑ i ∈ range (n + 1), lam i * (C.card * sphereVol3 n i) := by
        refine sum_congr rfl fun i _ => by rw [sum_sphereCount3_eq]
    _ = C.card * ∑ i ∈ range (n + 1), lam i * sphereVol3 n i := by
        rw [mul_sum]
        refine sum_congr rfl fun i _ => by ring

def sameVol3 : ℕ → ℕ → ℕ → ℕ
  | 0, ks, js => if ks = 0 ∧ js = 0 then 1 else 0
  | s + 1, ks, js =>
      sameVol3 s ks js +
      (if 0 < ks ∧ 0 < js then 2 * sameVol3 s (ks - 1) (js - 1) else 0)

def diffVol3 : ℕ → ℕ → ℕ → ℕ
  | 0, kd, jd => if kd = 0 ∧ jd = 0 then 1 else 0
  | d + 1, kd, jd =>
      (if 0 < jd then diffVol3 d kd (jd - 1) else 0) +
      (if 0 < kd then diffVol3 d (kd - 1) jd else 0) +
      (if 0 < kd ∧ 0 < jd then diffVol3 d (kd - 1) (jd - 1) else 0)

def twoPtVol3 (s d k j : ℕ) : ℕ :=
  ∑ ks ∈ range (k + 1), ∑ js ∈ range (j + 1),
    sameVol3 s ks js * diffVol3 d (k - ks) (j - js)

def shellInterVol3 (n i k j : ℕ) : ℕ :=
  twoPtVol3 (n - i) i k j

private lemma twoPtVol3_succ_same (s d k j : ℕ) :
    twoPtVol3 (s + 1) d k j =
      twoPtVol3 s d k j +
      (if 0 < k ∧ 0 < j then 2 * twoPtVol3 s d (k - 1) (j - 1) else 0) := by
  unfold twoPtVol3
  have hsplit : (∑ ks ∈ range (k + 1), ∑ js ∈ range (j + 1),
      sameVol3 (s + 1) ks js * diffVol3 d (k - ks) (j - js)) =
      (∑ ks ∈ range (k + 1), ∑ js ∈ range (j + 1),
        sameVol3 s ks js * diffVol3 d (k - ks) (j - js)) +
      (∑ ks ∈ range (k + 1), ∑ js ∈ range (j + 1),
        (if 0 < ks ∧ 0 < js then 2 * sameVol3 s (ks - 1) (js - 1) else 0) *
          diffVol3 d (k - ks) (j - js)) := by
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun ks _ => sum_congr rfl fun js _ => ?_
    simp [sameVol3, add_mul]
  rw [hsplit]
  congr 1
  cases k with
  | zero => simp
  | succ k =>
    cases j with
    | zero => simp
    | succ j =>
      simp only [Nat.zero_lt_succ, and_self, ↓reduceIte, Nat.add_sub_cancel]
      rw [sum_range_succ' _ (k + 1)]
      simp only [lt_self_iff_false, false_and, ↓reduceIte, zero_mul, sum_const_zero, add_zero]
      rw [mul_sum]
      refine sum_congr rfl fun ks _ => ?_
      rw [sum_range_succ' _ (j + 1)]
      simp only [Nat.zero_lt_succ, lt_self_iff_false, and_false, ↓reduceIte, zero_mul, add_zero,
        and_self, Nat.add_sub_cancel, mul_sum]
      refine sum_congr rfl fun js _ => ?_
      have hsubk : k + 1 - (ks + 1) = k - ks := by omega
      have hsubj : j + 1 - (js + 1) = j - js := by omega
      rw [hsubk, hsubj]
      ring

private lemma twoPtVol3_succ_diff (s d k j : ℕ) :
    twoPtVol3 s (d + 1) k j =
      (if 0 < j then twoPtVol3 s d k (j - 1) else 0) +
      (if 0 < k then twoPtVol3 s d (k - 1) j else 0) +
      (if 0 < k ∧ 0 < j then twoPtVol3 s d (k - 1) (j - 1) else 0) := by
  unfold twoPtVol3
  have hsplit : (∑ ks ∈ range (k + 1), ∑ js ∈ range (j + 1),
      sameVol3 s ks js * diffVol3 (d + 1) (k - ks) (j - js)) =
      (∑ ks ∈ range (k + 1), ∑ js ∈ range (j + 1),
        sameVol3 s ks js * (if 0 < j - js then diffVol3 d (k - ks) (j - js - 1) else 0)) +
      (∑ ks ∈ range (k + 1), ∑ js ∈ range (j + 1),
        sameVol3 s ks js * (if 0 < k - ks then diffVol3 d (k - ks - 1) (j - js) else 0)) +
      (∑ ks ∈ range (k + 1), ∑ js ∈ range (j + 1),
        sameVol3 s ks js * (if 0 < k - ks ∧ 0 < j - js then diffVol3 d (k - ks - 1) (j - js - 1) else 0)) := by
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun ks _ => sum_congr rfl fun js _ => ?_
    simp [diffVol3, mul_add]
  rw [hsplit]
  congr 1
  · congr 1
    · cases j with
      | zero => simp
      | succ j =>
        simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.add_sub_cancel]
        refine sum_congr rfl fun ks _ => ?_
        rw [sum_range_succ _ (j + 1)]
        simp only [Nat.sub_self, lt_self_iff_false, ↓reduceIte, mul_zero, add_zero]
        refine sum_congr rfl fun js hjs => ?_
        rw [mem_range] at hjs
        have hp : 0 < j + 1 - js := by omega
        have he : j + 1 - js - 1 = j - js := by omega
        rw [ite_eq_left hp, he]
    · cases k with
      | zero => simp
      | succ k =>
        simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.add_sub_cancel]
        rw [sum_range_succ _ (k + 1)]
        have hzero : (∑ js ∈ range (j + 1),
            sameVol3 s (k + 1) js *
              (if 0 < k + 1 - (k + 1) then diffVol3 d (k + 1 - (k + 1) - 1) (j - js) else 0)) = 0 := by
          simp
        rw [hzero, add_zero]
        refine sum_congr rfl fun ks hks => sum_congr rfl fun js _ => ?_
        rw [mem_range] at hks
        have hp : 0 < k + 1 - ks := by omega
        have he : k + 1 - ks - 1 = k - ks := by omega
        rw [ite_eq_left hp, he]
  · cases k with
    | zero => simp
    | succ k =>
      cases j with
      | zero => simp
      | succ j =>
        simp only [Nat.zero_lt_succ, and_self, ↓reduceIte, Nat.add_sub_cancel]
        rw [sum_range_succ _ (k + 1)]
        have hz : (∑ js ∈ range (j + 2),
            sameVol3 s (k + 1) js *
              (if 0 < k + 1 - (k + 1) ∧ 0 < j + 1 - js then
                diffVol3 d (k + 1 - (k + 1) - 1) (j + 1 - js - 1) else 0)) = 0 := by
          simp
        rw [hz, add_zero]
        refine sum_congr rfl fun ks hks => ?_
        rw [mem_range] at hks
        rw [sum_range_succ _ (j + 1)]
        simp only [Nat.sub_self, lt_self_iff_false, and_false, ↓reduceIte, mul_zero, add_zero]
        refine sum_congr rfl fun js hjs => ?_
        rw [mem_range] at hjs
        have hpk : 0 < k + 1 - ks := by omega
        have hpj : 0 < j + 1 - js := by omega
        have hek : k + 1 - ks - 1 = k - ks := by omega
        have hej : j + 1 - js - 1 = j - js := by omega
        rw [ite_eq_left ⟨hpk, hpj⟩, hek, hej]

private lemma card_ne_two_fin3 {a b : Fin 3} (hab : a ≠ b) :
    (univ.filter fun v : Fin 3 => v ≠ a ∧ v ≠ b).card = 1 := by
  have hsub : (univ.filter fun v : Fin 3 => v ≠ a ∧ v ≠ b) = (univ.erase a).erase b := by
    ext v; simp [and_comm]
  rw [hsub, card_erase_of_mem (mem_erase.mpr ⟨hab.symm, mem_univ b⟩),
    card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin]

theorem card_sphere3_inter {n : ℕ} (u c : Word3 n) (k j : ℕ) :
    (sphere3 u k ∩ sphere3 c j).card = shellInterVol3 n (hammingDist u c) k j := by
  unfold shellInterVol3
  induction n generalizing k j with
  | zero =>
    have huc : hammingDist u c = 0 := by
      rw [Subsingleton.elim u c, hammingDist_self]
    rw [huc]
    simp only [Nat.sub_zero, twoPtVol3]
    cases k with
    | zero =>
      cases j with
      | zero =>
        have h1 : sphere3 u 0 ∩ sphere3 c 0 = {u} := by
          ext v
          simp only [mem_inter, mem_sphere3, mem_singleton]
          constructor
          · intro _; exact Subsingleton.elim v u
          · intro hv; rw [hv]
            exact ⟨hammingDist_self u, by rw [Subsingleton.elim u c, hammingDist_self]⟩
        rw [h1, card_singleton]
        simp only [sameVol3, diffVol3]
        rfl
      | succ j =>
        have h0 : sphere3 u 0 ∩ sphere3 c (j + 1) = ∅ := by
          ext v
          simp only [mem_inter, mem_sphere3, notMem_empty, iff_false, not_and]
          intro _ hj
          rw [Subsingleton.elim v c, hammingDist_self] at hj
          omega
        rw [h0, card_empty]
        symm
        apply sum_eq_zero; intro x _; apply sum_eq_zero; intro y _
        simp only [sameVol3, diffVol3]; split_ifs <;> omega
    | succ k =>
      have h0 : sphere3 u (k + 1) ∩ sphere3 c j = ∅ := by
        ext v
        simp only [mem_inter, mem_sphere3, notMem_empty, iff_false, not_and]
        intro hk _
        rw [Subsingleton.elim v u, hammingDist_self] at hk
        omega
      rw [h0, card_empty]
      symm
      apply sum_eq_zero; intro x _; apply sum_eq_zero; intro y _
      simp only [sameVol3, diffVol3]; split_ifs <;> omega
  | succ n ih =>
    set S := sphere3 u k ∩ sphere3 c j
    by_cases h0 : u 0 = c 0
    · have hd_eq : hammingDist u c = hammingDist (Fin.tail u) (Fin.tail c) := by
        rw [hammingDist_eq_tail, ite_eq_left h0, zero_add]
      have hle_tail : hammingDist (Fin.tail u) (Fin.tail c) ≤ n := by
        simpa using hammingDist_le_card_fintype (x := Fin.tail u) (y := Fin.tail c)
      rw [hd_eq, show n + 1 - hammingDist (Fin.tail u) (Fin.tail c) =
          (n - hammingDist (Fin.tail u) (Fin.tail c)) + 1 by omega, twoPtVol3_succ_same]
      rw [← card_filter_add_card_filter_not (s := S) (fun v => v 0 = u 0)]
      congr 1
      · rw [← ih (Fin.tail u) (Fin.tail c) k j]
        refine card_bij (fun v _ => Fin.tail v) ?_ ?_ ?_
        · intro v hv
          simp only [mem_filter, S, mem_inter, mem_sphere3] at hv ⊢
          have hk' := hv.1.1; have hj' := hv.1.2
          rw [hammingDist_eq_tail, ite_eq_left hv.2, zero_add] at hk'
          rw [hammingDist_eq_tail, ite_eq_left (hv.2.trans h0), zero_add] at hj'
          exact ⟨hk', hj'⟩
        · intro v₁ hv₁ v₂ hv₂ ht
          simp only [mem_filter] at hv₁ hv₂
          rw [← Fin.cons_self_tail v₁, ← Fin.cons_self_tail v₂, hv₁.2, hv₂.2, ht]
        · intro w hw
          simp only [mem_inter, mem_sphere3] at hw
          refine ⟨Fin.cons (u 0) w, ?_, Fin.tail_cons _ _⟩
          simp only [mem_filter, S, mem_inter, mem_sphere3, Fin.cons_zero, and_true]
          constructor
          · rw [hammingDist_eq_tail, Fin.cons_zero, ite_eq_left rfl, zero_add, Fin.tail_cons]; exact hw.1
          · rw [hammingDist_eq_tail, Fin.cons_zero, ite_eq_left h0, zero_add, Fin.tail_cons]; exact hw.2
      · by_cases hkj : 0 < k ∧ 0 < j
        · rw [ite_eq_left hkj, ← ih (Fin.tail u) (Fin.tail c) (k - 1) (j - 1)]
          have hbij : (S.filter fun v => ¬v 0 = u 0).card =
              ((univ.filter fun a : Fin 3 => a ≠ u 0) ×ˢ
                (sphere3 (Fin.tail u) (k - 1) ∩ sphere3 (Fin.tail c) (j - 1))).card := by
            refine card_bij (fun v _ => (v 0, Fin.tail v)) ?_ ?_ ?_
            · intro v hv
              simp only [mem_filter, S, mem_inter, mem_sphere3] at hv
              simp only [mem_product, mem_filter, mem_univ, true_and, mem_inter, mem_sphere3]
              have hk' := hv.1.1; have hj' := hv.1.2
              have hvc0 : v 0 ≠ c 0 := by rw [← h0]; exact hv.2
              rw [hammingDist_eq_tail, ite_eq_right hv.2] at hk'
              rw [hammingDist_eq_tail, ite_eq_right hvc0] at hj'
              exact ⟨hv.2, by omega, by omega⟩
            · intro v₁ _ v₂ _ hp
              simp only [Prod.mk.injEq] at hp
              rw [← Fin.cons_self_tail v₁, ← Fin.cons_self_tail v₂, hp.1, hp.2]
            · rintro ⟨a, w⟩ haw
              simp only [mem_product, mem_filter, mem_univ, true_and, mem_inter, mem_sphere3] at haw
              refine ⟨Fin.cons a w, ?_, by simp⟩
              simp only [mem_filter, S, mem_inter, mem_sphere3, Fin.cons_zero]
              have hac0 : a ≠ c 0 := by rw [← h0]; exact haw.1
              refine ⟨⟨?_, ?_⟩, haw.1⟩
              · rw [hammingDist_eq_tail, Fin.cons_zero, ite_eq_right haw.1, Fin.tail_cons]; have := haw.2.1; omega
              · rw [hammingDist_eq_tail, Fin.cons_zero, ite_eq_right hac0, Fin.tail_cons]; have := haw.2.2; omega
          rw [hbij, card_product, card_ne_three]
        · rw [ite_eq_right hkj]
          apply card_eq_zero.mpr; ext v
          simp only [mem_filter, S, mem_inter, mem_sphere3, notMem_empty, iff_false, not_and]
          intro hS hne
          have hvc0 : v 0 ≠ c 0 := by rw [← h0]; exact hne
          have hk' := hS.1; have hj' := hS.2
          rw [hammingDist_eq_tail, ite_eq_right hne] at hk'
          rw [hammingDist_eq_tail, ite_eq_right hvc0] at hj'
          omega
    · have hd_eq : hammingDist u c = hammingDist (Fin.tail u) (Fin.tail c) + 1 := by
        rw [hammingDist_eq_tail, ite_eq_right h0]; omega
      have hle_tail : hammingDist (Fin.tail u) (Fin.tail c) ≤ n := by
        simpa using hammingDist_le_card_fintype (x := Fin.tail u) (y := Fin.tail c)
      have hsub_eq : n + 1 - hammingDist u c = n - hammingDist (Fin.tail u) (Fin.tail c) := by omega
      rw [hsub_eq, hd_eq, twoPtVol3_succ_diff]
      set S₁ := S.filter fun v => v 0 = u 0
      set S₂ := S.filter fun v => v 0 = c 0
      set S₃ := S.filter fun v => v 0 ≠ u 0 ∧ v 0 ≠ c 0
      have hunion : S = (S₁ ∪ S₂) ∪ S₃ := by
        ext v; simp only [S₁, S₂, S₃, mem_union, mem_filter]
        by_cases hvu : v 0 = u 0 <;> by_cases hvc : v 0 = c 0 <;> tauto
      have hdisj12 : Disjoint S₁ S₂ := by
        refine Finset.disjoint_left.mpr fun v hv1 hv2 => ?_
        simp only [S₁, S₂, mem_filter] at hv1 hv2; exact h0 (hv1.2.symm.trans hv2.2)
      have hdisj12_3 : Disjoint (S₁ ∪ S₂) S₃ := by
        refine Finset.disjoint_left.mpr fun v hv12 hv3 => ?_
        simp only [S₁, S₂, S₃, mem_union, mem_filter] at hv12 hv3
        rcases hv12 with h1 | h2
        · exact hv3.2.1 h1.2
        · exact hv3.2.2 h2.2
      have hcard_split : S.card = S₁.card + S₂.card + S₃.card := by
        conv_lhs => rw [hunion]
        rw [card_union_of_disjoint hdisj12_3, card_union_of_disjoint hdisj12]
      rw [hcard_split]
      congr 1
      · congr 1
        · by_cases hj0 : 0 < j
          · rw [ite_eq_left hj0, ← ih (Fin.tail u) (Fin.tail c) k (j - 1)]
            refine card_bij (fun v _ => Fin.tail v) ?_ ?_ ?_
            · intro v hv
              simp only [S₁, S, mem_filter, mem_inter, mem_sphere3] at hv ⊢
              have hk' := hv.1.1; have hj' := hv.1.2
              have hvc : v 0 ≠ c 0 := by rw [hv.2]; exact h0
              rw [hammingDist_eq_tail, ite_eq_left hv.2, zero_add] at hk'
              rw [hammingDist_eq_tail, ite_eq_right hvc] at hj'
              exact ⟨hk', by omega⟩
            · intro v₁ hv₁ v₂ hv₂ ht
              simp only [S₁, mem_filter] at hv₁ hv₂
              rw [← Fin.cons_self_tail v₁, ← Fin.cons_self_tail v₂, hv₁.2, hv₂.2, ht]
            · intro w hw
              simp only [mem_inter, mem_sphere3] at hw
              refine ⟨Fin.cons (u 0) w, ?_, Fin.tail_cons _ _⟩
              simp only [S₁, S, mem_filter, mem_inter, mem_sphere3, Fin.cons_zero, and_true]
              refine ⟨?_, ?_⟩
              · rw [hammingDist_eq_tail, Fin.cons_zero, ite_eq_left rfl, zero_add, Fin.tail_cons]; exact hw.1
              · rw [hammingDist_eq_tail, Fin.cons_zero, ite_eq_right h0, Fin.tail_cons]; have := hw.2; omega
          · rw [ite_eq_right hj0]
            apply card_eq_zero.mpr; ext v
            simp only [S₁, S, mem_filter, mem_inter, mem_sphere3, notMem_empty, iff_false, not_and]
            intro hS hvu
            have hvc : v 0 ≠ c 0 := by rw [hvu]; exact h0
            have hj' := hS.2; rw [hammingDist_eq_tail, ite_eq_right hvc] at hj'; omega
        · by_cases hk0 : 0 < k
          · rw [ite_eq_left hk0, ← ih (Fin.tail u) (Fin.tail c) (k - 1) j]
            refine card_bij (fun v _ => Fin.tail v) ?_ ?_ ?_
            · intro v hv
              simp only [S₂, S, mem_filter, mem_inter, mem_sphere3] at hv ⊢
              have hk' := hv.1.1; have hj' := hv.1.2
              have hvu : v 0 ≠ u 0 := by rw [hv.2]; exact Ne.symm h0
              rw [hammingDist_eq_tail, ite_eq_right hvu] at hk'
              rw [hammingDist_eq_tail, ite_eq_left hv.2, zero_add] at hj'
              exact ⟨by omega, hj'⟩
            · intro v₁ hv₁ v₂ hv₂ ht
              simp only [S₂, mem_filter] at hv₁ hv₂
              rw [← Fin.cons_self_tail v₁, ← Fin.cons_self_tail v₂, hv₁.2, hv₂.2, ht]
            · intro w hw
              simp only [mem_inter, mem_sphere3] at hw
              refine ⟨Fin.cons (c 0) w, ?_, Fin.tail_cons _ _⟩
              simp only [S₂, S, mem_filter, mem_inter, mem_sphere3, Fin.cons_zero, and_true]
              refine ⟨?_, ?_⟩
              · rw [hammingDist_eq_tail, Fin.cons_zero, ite_eq_right (Ne.symm h0), Fin.tail_cons]; have := hw.1; omega
              · rw [hammingDist_eq_tail, Fin.cons_zero, ite_eq_left rfl, zero_add, Fin.tail_cons]; exact hw.2
          · rw [ite_eq_right hk0]
            apply card_eq_zero.mpr; ext v
            simp only [S₂, S, mem_filter, mem_inter, mem_sphere3, notMem_empty, iff_false, not_and]
            intro hS hvc
            have hvu : v 0 ≠ u 0 := by rw [hvc]; exact Ne.symm h0
            have hk' := hS.1; rw [hammingDist_eq_tail, ite_eq_right hvu] at hk'; omega
      · by_cases hkj : 0 < k ∧ 0 < j
        · rw [ite_eq_left hkj, ← ih (Fin.tail u) (Fin.tail c) (k - 1) (j - 1)]
          have hbij : S₃.card =
              ((univ.filter fun a : Fin 3 => a ≠ u 0 ∧ a ≠ c 0) ×ˢ
                (sphere3 (Fin.tail u) (k - 1) ∩ sphere3 (Fin.tail c) (j - 1))).card := by
            refine card_bij (fun v _ => (v 0, Fin.tail v)) ?_ ?_ ?_
            · intro v hv
              simp only [S₃, S, mem_filter, mem_inter, mem_sphere3] at hv
              simp only [mem_product, mem_filter, mem_univ, true_and, mem_inter, mem_sphere3]
              have hk' := hv.1.1; have hj' := hv.1.2
              rw [hammingDist_eq_tail, ite_eq_right hv.2.1] at hk'
              rw [hammingDist_eq_tail, ite_eq_right hv.2.2] at hj'
              exact ⟨hv.2, by omega, by omega⟩
            · intro v₁ _ v₂ _ hp
              simp only [Prod.mk.injEq] at hp
              rw [← Fin.cons_self_tail v₁, ← Fin.cons_self_tail v₂, hp.1, hp.2]
            · rintro ⟨a, w⟩ haw
              simp only [mem_product, mem_filter, mem_univ, true_and, mem_inter, mem_sphere3] at haw
              refine ⟨Fin.cons a w, ?_, by simp⟩
              simp only [S₃, S, mem_filter, mem_inter, mem_sphere3, Fin.cons_zero]
              refine ⟨⟨?_, ?_⟩, haw.1⟩
              · rw [hammingDist_eq_tail, Fin.cons_zero, ite_eq_right haw.1.1, Fin.tail_cons]; have := haw.2.1; omega
              · rw [hammingDist_eq_tail, Fin.cons_zero, ite_eq_right haw.1.2, Fin.tail_cons]; have := haw.2.2; omega
          rw [hbij, card_product, card_ne_two_fin3 h0, one_mul]
        · rw [ite_eq_right hkj]
          apply card_eq_zero.mpr; ext v
          simp only [S₃, S, mem_filter, mem_inter, mem_sphere3, notMem_empty, iff_false]
          rintro ⟨hS, hvu, hvc⟩
          have hk' := hS.1; have hj' := hS.2
          rw [hammingDist_eq_tail, ite_eq_right hvu] at hk'
          rw [hammingDist_eq_tail, ite_eq_right hvc] at hj'
          omega

def shellConvCoeff3 (n s : ℕ) (w lam : ℕ → ℕ) (i : ℕ) : ℕ :=
  ∑ k ∈ range (s + 1), w k * ∑ j ∈ range (n + 1), lam j * shellInterVol3 n i k j

def shellConvRHS3 (n s : ℕ) (w : ℕ → ℕ) (β : ℕ) : ℕ :=
  ∑ k ∈ range (s + 1), w k * (β * sphereVol3 n k)

theorem shell_convolution_cg_step3 {n s : ℕ} (C : Finset (Word3 n))
    (w lam : ℕ → ℕ) (β : ℕ) {D : ℕ} (hD : 1 ≤ D)
    (hvalid : ∀ v : Word3 n, β ≤ ∑ j ∈ range (n + 1), lam j * sphereCount3 C v j)
    (u : Word3 n) :
    ceilDiv (shellConvRHS3 n s w β) D ≤
      ∑ i ∈ range (n + 1), ceilDiv (shellConvCoeff3 n s w lam i) D * sphereCount3 C u i := by
  apply chvatal_gomory_round (range (n + 1)) (shellConvCoeff3 n s w lam) (sphereCount3 C u)
    (shellConvRHS3 n s w β) hD
  have h1 : shellConvRHS3 n s w β ≤
      ∑ k ∈ range (s + 1), w k * (∑ v ∈ sphere3 u k, ∑ j ∈ range (n + 1), lam j * sphereCount3 C v j) := by
    unfold shellConvRHS3
    refine sum_le_sum fun k _ => Nat.mul_le_mul_left (w k) ?_
    calc β * sphereVol3 n k
        = (sphere3 u k).card * β := by rw [card_sphere3 u k, mul_comm]
      _ = ∑ _v ∈ sphere3 u k, β := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ v ∈ sphere3 u k, ∑ j ∈ range (n + 1), lam j * sphereCount3 C v j :=
            sum_le_sum fun v _ => hvalid v
  have h2 : ∀ k, (∑ v ∈ sphere3 u k, ∑ j ∈ range (n + 1), lam j * sphereCount3 C v j) =
      ∑ c ∈ C, ∑ j ∈ range (n + 1), lam j * shellInterVol3 n (hammingDist u c) k j := by
    intro k; rw [sum_comm]
    calc (∑ j ∈ range (n + 1), ∑ v ∈ sphere3 u k, lam j * sphereCount3 C v j)
        = ∑ j ∈ range (n + 1), lam j * (∑ v ∈ sphere3 u k, sphereCount3 C v j) := by
            refine sum_congr rfl fun j _ => by rw [mul_sum]
      _ = ∑ j ∈ range (n + 1), lam j * (∑ c ∈ C, shellInterVol3 n (hammingDist u c) k j) := by
            refine sum_congr rfl fun j _ => congrArg (lam j * ·) ?_
            unfold sphereCount3; simp_rw [card_filter]; rw [sum_comm]
            refine sum_congr rfl fun c _ => ?_
            rw [← card_filter]
            have hf : (sphere3 u k).filter (fun v => hammingDist v c = j) =
                sphere3 u k ∩ sphere3 c j := by
              ext v; simp [mem_sphere3]
            rw [hf, card_sphere3_inter u c k j]
      _ = ∑ c ∈ C, ∑ j ∈ range (n + 1), lam j * shellInterVol3 n (hammingDist u c) k j := by
            simp_rw [mul_sum]; rw [sum_comm]
  have h3 : (∑ k ∈ range (s + 1), w k *
      (∑ c ∈ C, ∑ j ∈ range (n + 1), lam j * shellInterVol3 n (hammingDist u c) k j)) =
      ∑ i ∈ range (n + 1), shellConvCoeff3 n s w lam i * sphereCount3 C u i := by
    have hswap : (∑ k ∈ range (s + 1), w k *
        (∑ c ∈ C, ∑ j ∈ range (n + 1), lam j * shellInterVol3 n (hammingDist u c) k j)) =
        ∑ c ∈ C, shellConvCoeff3 n s w lam (hammingDist u c) := by
      simp_rw [mul_sum]; rw [sum_comm]
      refine sum_congr rfl fun c _ => ?_
      unfold shellConvCoeff3
      refine sum_congr rfl fun k _ => ?_; rw [mul_sum]
    rw [hswap]
    have hbi : C = (range (n + 1)).biUnion fun i => C.filter fun c => hammingDist u c = i := by
      ext c; simp only [mem_biUnion, mem_range, mem_filter]
      constructor
      · intro hc; refine ⟨hammingDist u c, ?_, hc, rfl⟩
        have hle : hammingDist u c ≤ n := by
          simpa using hammingDist_le_card_fintype (x := u) (y := c)
        omega
      · rintro ⟨_, _, hc, _⟩; exact hc
    conv_lhs => rw [hbi]
    rw [sum_biUnion]
    · refine sum_congr rfl fun i _ => ?_
      have hconst : ∀ c ∈ C.filter (fun c => hammingDist u c = i),
          shellConvCoeff3 n s w lam (hammingDist u c) = shellConvCoeff3 n s w lam i := by
        intro c hc; rw [(mem_filter.mp hc).2]
      rw [sum_congr rfl hconst, sum_const, smul_eq_mul, mul_comm]; rfl
    · intro i₁ _ i₂ _ hne
      refine Finset.disjoint_left.mpr fun c hc1 hc2 =>
        hne ((mem_filter.mp hc1).2.symm.trans (mem_filter.mp hc2).2)
  calc shellConvRHS3 n s w β
      ≤ ∑ k ∈ range (s + 1), w k * (∑ v ∈ sphere3 u k, ∑ j ∈ range (n + 1), lam j * sphereCount3 C v j) := h1
    _ = ∑ k ∈ range (s + 1), w k * (∑ c ∈ C, ∑ j ∈ range (n + 1), lam j * shellInterVol3 n (hammingDist u c) k j) := by
          refine sum_congr rfl fun k _ => by rw [h2 k]
    _ = ∑ i ∈ range (n + 1), shellConvCoeff3 n s w lam i * sphereCount3 C u i := h3

def sphereInd3 (R j : ℕ) : ℕ :=
  if j ≤ R then 1 else 0

def twoRoundCoeff3 (n R s₁ s₂ D₁ D₂ : ℕ) (w₁ w₂ : ℕ → ℕ) (i : ℕ) : ℕ :=
  ceilDiv
    (shellConvCoeff3 n s₂ w₂
      (fun j => ceilDiv (shellConvCoeff3 n s₁ w₁ (sphereInd3 R) j) D₁) i)
    D₂

def twoRoundRHS3 (n s₁ s₂ D₁ D₂ : ℕ) (w₁ w₂ : ℕ → ℕ) : ℕ :=
  ceilDiv (shellConvRHS3 n s₂ w₂ (ceilDiv (shellConvRHS3 n s₁ w₁ 1) D₁)) D₂

theorem lowerBound_of_twoRoundCG3 {n R k s₁ s₂ D₁ D₂ : ℕ}
    (w₁ w₂ : ℕ → ℕ) (hD₁ : 1 ≤ D₁) (hD₂ : 1 ≤ D₂)
    (h : (k - 1) * (∑ i ∈ range (n + 1), twoRoundCoeff3 n R s₁ s₂ D₁ D₂ w₁ w₂ i * sphereVol3 n i) <
          twoRoundRHS3 n s₁ s₂ D₁ D₂ w₁ w₂ * 3 ^ n) :
    LowerBound 3 n R k := by
  intro C hC
  have hv₀ : ∀ v : Word3 n, 1 ≤ ∑ j ∈ range (n + 1), sphereInd3 R j * sphereCount3 C v j := by
    intro v
    obtain ⟨c, hc, hd⟩ := hC v
    have hle_n : hammingDist v c ≤ n := by
      simpa using hammingDist_le_card_fintype (x := v) (y := c)
    have hpos : 1 ≤ sphereInd3 R (hammingDist v c) * sphereCount3 C v (hammingDist v c) := by
      have hl : sphereInd3 R (hammingDist v c) = 1 := by simp [sphereInd3, hd]
      have hs : 1 ≤ sphereCount3 C v (hammingDist v c) := by
        unfold sphereCount3; exact card_pos.mpr ⟨c, mem_filter.mpr ⟨hc, rfl⟩⟩
      rw [hl, one_mul]; exact hs
    exact hpos.trans
      (single_le_sum (f := fun j => sphereInd3 R j * sphereCount3 C v j)
        (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega)))
  have hv₁ : ∀ v : Word3 n,
      ceilDiv (shellConvRHS3 n s₁ w₁ 1) D₁ ≤
        ∑ i ∈ range (n + 1),
          ceilDiv (shellConvCoeff3 n s₁ w₁ (sphereInd3 R) i) D₁ * sphereCount3 C v i :=
    fun v => shell_convolution_cg_step3 C w₁ (sphereInd3 R) 1 hD₁ hv₀ v
  have hv₂ : ∀ u : Word3 n,
      twoRoundRHS3 n s₁ s₂ D₁ D₂ w₁ w₂ ≤
        ∑ i ∈ range (n + 1), twoRoundCoeff3 n R s₁ s₂ D₁ D₂ w₁ w₂ i * sphereCount3 C u i :=
    fun u => shell_convolution_cg_step3 C w₂
      (fun j => ceilDiv (shellConvCoeff3 n s₁ w₁ (sphereInd3 R) j) D₁)
      (ceilDiv (shellConvRHS3 n s₁ w₁ 1) D₁) hD₂ hv₁ u
  have hmain := card_mul_ge_of_linear_ineq3 C
    (twoRoundCoeff3 n R s₁ s₂ D₁ D₂ w₁ w₂) (twoRoundRHS3 n s₁ s₂ D₁ D₂ w₁ w₂) hv₂
  by_contra hlt
  have hle : C.card * (∑ i ∈ range (n + 1), twoRoundCoeff3 n R s₁ s₂ D₁ D₂ w₁ w₂ i * sphereVol3 n i) ≤
      (k - 1) * (∑ i ∈ range (n + 1), twoRoundCoeff3 n R s₁ s₂ D₁ D₂ w₁ w₂ i * sphereVol3 n i) :=
    Nat.mul_le_mul_right _ (by omega)
  omega


/-- `K₃(5, 1) ≥ 23`. -/
theorem lower_5_1 : LowerBound 3 5 1 23 := lowerBound_of_volume (by decide)

/-- `K₃(6, 1) ≥ 58`. -/
theorem lower_6_1 : LowerBound 3 6 1 58 :=
  lowerBound_of_twoRoundCG3 (s₁ := 2) (s₂ := 1) (D₁ := 3) (D₂ := 4)
    (fun | 0 => 1 | 2 => 1 | _ => 0) (fun | 0 => 2 | 1 => 1 | _ => 0) (by decide) (by decide) (by decide)

/-- `K₃(7, 1) ≥ 146`. -/
theorem lower_7_1 : LowerBound 3 7 1 146 := lowerBound_of_volume (by decide)

/-- `K₃(8, 1) ≥ 390`. -/
theorem lower_8_1 : LowerBound 3 8 1 390 :=
  lowerBound_of_twoRoundCG3 (s₁ := 2) (s₂ := 1) (D₁ := 3) (D₂ := 4)
    (fun | 0 => 3 | 2 => 1 | _ => 0) (fun | 0 => 2 | 1 => 3 | _ => 0) (by decide) (by decide) (by decide)

/-- `K₃(9, 1) ≥ 1043`. -/
theorem lower_9_1 : LowerBound 3 9 1 1043 :=
  lowerBound_of_twoRoundCG3 (s₁ := 2) (s₂ := 2) (D₁ := 3) (D₂ := 5)
    (fun | 0 => 1 | 2 => 2 | _ => 0) (fun | 0 => 3 | 1 => 3 | 2 => 1 | _ => 0) (by decide) (by decide) (by decide)

/-- `K₃(10, 1) ≥ 2812`. -/
theorem lower_10_1 : LowerBound 3 10 1 2812 := lowerBound_of_volume (by decide)

/-- `K₃(11, 1) ≥ 7741`. -/
theorem lower_11_1 : LowerBound 3 11 1 7741 :=
  lowerBound_of_twoRoundCG3 (s₁ := 2) (s₂ := 1) (D₁ := 6) (D₂ := 4)
    (fun | 1 => 3 | 2 => 2 | _ => 0) (fun | 0 => 3 | 1 => 1 | _ => 0) (by decide) (by decide) (by decide)

/-- `K₃(12, 1) ≥ 21344`. -/
theorem lower_12_1 : LowerBound 3 12 1 21344 :=
  lowerBound_of_twoRoundCG3 (s₁ := 2) (s₂ := 1) (D₁ := 3) (D₂ := 4)
    (fun | 0 => 1 | 2 => 1 | _ => 0) (fun | 0 => 2 | 1 => 1 | _ => 0) (by decide) (by decide) (by decide)

/-- `K₃(14, 1) ≥ 165409`. -/
theorem lower_14_1 : LowerBound 3 14 1 165409 :=
  lowerBound_of_twoRoundCG3 (s₁ := 2) (s₂ := 1) (D₁ := 3) (D₂ := 4)
    (fun | 0 => 3 | 2 => 1 | _ => 0) (fun | 0 => 2 | 1 => 3 | _ => 0) (by decide) (by decide) (by decide)

/-- `K₃(5, 2) ≥ 5`. -/
theorem lower_5_2 : LowerBound 3 5 2 5 := lowerBound_of_volume (by decide)

/-- `K₃(6, 2) ≥ 11`. -/
theorem lower_6_2 : LowerBound 3 6 2 11 :=
  lowerBound_of_twoRoundCG3 (s₁ := 1) (s₂ := 1) (D₁ := 3) (D₂ := 8)
    (fun | 0 => 1 | 1 => 2 | _ => 0) (fun | 1 => 1 | _ => 0) (by decide) (by decide) (by decide)

/-- `K₃(7, 2) ≥ 25`. -/
theorem lower_7_2 : LowerBound 3 7 2 25 :=
  lowerBound_of_twoRoundCG3 (s₁ := 1) (s₂ := 1) (D₁ := 3) (D₂ := 4)
    (fun | 0 => 2 | 1 => 1 | _ => 0) (fun | 0 => 3 | 1 => 1 | _ => 0) (by decide) (by decide) (by decide)

/-- `K₃(8, 2) ≥ 52`. -/
theorem lower_8_2 : LowerBound 3 8 2 52 :=
  lowerBound_of_twoRoundCG3 (s₁ := 3) (s₂ := 0) (D₁ := 10) (D₂ := 1)
    (fun | 0 => 1 | 1 => 3 | 2 => 3 | 3 => 2 | _ => 0) (fun | 0 => 1 | _ => 0) (by decide) (by decide) (by decide)

/-- `K₃(9, 2) ≥ 129`. -/
theorem lower_9_2 : LowerBound 3 9 2 129 :=
  lowerBound_of_twoRoundCG3 (s₁ := 1) (s₂ := 1) (D₁ := 3) (D₂ := 16)
    (fun | 0 => 1 | 1 => 2 | _ => 0) (fun | 0 => 1 | 1 => 2 | _ => 0) (by decide) (by decide) (by decide)

/-- `K₃(10, 2) ≥ 318`. -/
theorem lower_10_2 : LowerBound 3 10 2 318 :=
  lowerBound_of_twoRoundCG3 (s₁ := 1) (s₂ := 2) (D₁ := 3) (D₂ := 5)
    (fun | 0 => 2 | 1 => 1 | _ => 0) (fun | 0 => 1 | 1 => 3 | 2 => 2 | _ => 0) (by decide) (by decide) (by decide)

/-- `K₃(12, 2) ≥ 1912`. -/
theorem lower_12_2 : LowerBound 3 12 2 1912 :=
  lowerBound_of_twoRoundCG3 (s₁ := 1) (s₂ := 1) (D₁ := 3) (D₂ := 16)
    (fun | 0 => 1 | 1 => 2 | _ => 0) (fun | 0 => 1 | 1 => 2 | _ => 0) (by decide) (by decide) (by decide)

/-- `K₃(13, 2) ≥ 5043`. -/
theorem lower_13_2 : LowerBound 3 13 2 5043 :=
  lowerBound_of_twoRoundCG3 (s₁ := 1) (s₂ := 1) (D₁ := 3) (D₂ := 4)
    (fun | 0 => 2 | 1 => 1 | _ => 0) (fun | 0 => 3 | 1 => 1 | _ => 0) (by decide) (by decide) (by decide)

/-- `K₃(14, 2) ≥ 12176`. -/
theorem lower_14_2 : LowerBound 3 14 2 12176 :=
  lowerBound_of_twoRoundCG3 (s₁ := 3) (s₂ := 0) (D₁ := 5) (D₂ := 1)
    (fun | 0 => 3 | 1 => 4 | 2 => 3 | 3 => 2 | _ => 0) (fun | 0 => 1 | _ => 0) (by decide) (by decide) (by decide)

/-- `K₃(6, 3) ≥ 4`. -/
theorem lower_6_3 : LowerBound 3 6 3 4 := lowerBound_of_volume (by decide)

/-- `K₃(7, 3) ≥ 7`. -/
theorem lower_7_3 : LowerBound 3 7 3 7 :=
  lowerBound_of_twoRoundCG3 (s₁ := 2) (s₂ := 1) (D₁ := 20) (D₂ := 6)
    (fun | 1 => 1 | 2 => 2 | _ => 0) (fun | 0 => 3 | 1 => 1 | _ => 0) (by decide) (by decide) (by decide)

/-- `K₃(8, 3) ≥ 13`. -/
theorem lower_8_3 : LowerBound 3 8 3 13 :=
  lowerBound_of_twoRoundCG3 (s₁ := 1) (s₂ := 0) (D₁ := 4) (D₂ := 1)
    (fun | 0 => 1 | 1 => 1 | _ => 0) (fun | 0 => 1 | _ => 0) (by decide) (by decide) (by decide)

/-- `K₃(9, 3) ≥ 25`. -/
theorem lower_9_3 : LowerBound 3 9 3 25 :=
  lowerBound_of_twoRoundCG3 (s₁ := 2) (s₂ := 0) (D₁ := 10) (D₂ := 1)
    (fun | 0 => 3 | 1 => 3 | 2 => 1 | _ => 0) (fun | 0 => 1 | _ => 0) (by decide) (by decide) (by decide)

/-- `K₃(10, 3) ≥ 56`. -/
theorem lower_10_3 : LowerBound 3 10 3 56 :=
  lowerBound_of_twoRoundCG3 (s₁ := 1) (s₂ := 1) (D₁ := 4) (D₂ := 5)
    (fun | 0 => 1 | 1 => 1 | _ => 0) (fun | 0 => 1 | 1 => 2 | _ => 0) (by decide) (by decide) (by decide)

/-- `K₃(11, 3) ≥ 115`. -/
theorem lower_11_3 : LowerBound 3 11 3 115 :=
  lowerBound_of_twoRoundCG3 (s₁ := 2) (s₂ := 0) (D₁ := 20) (D₂ := 1)
    (fun | 1 => 1 | 2 => 2 | _ => 0) (fun | 0 => 1 | _ => 0) (by decide) (by decide) (by decide)

/-- `K₃(12, 3) ≥ 277`. -/
theorem lower_12_3 : LowerBound 3 12 3 277 :=
  lowerBound_of_twoRoundCG3 (s₁ := 1) (s₂ := 2) (D₁ := 4) (D₂ := 15)
    (fun | 0 => 1 | 1 => 1 | _ => 0) (fun | 0 => 2 | 1 => 1 | 2 => 1 | _ => 0) (by decide) (by decide) (by decide)

/-- `K₃(13, 3) ≥ 607`. -/
theorem lower_13_3 : LowerBound 3 13 3 607 := lowerBound_of_volume (by decide)

/-- `K₃(14, 3) ≥ 1533`. -/
theorem lower_14_3 : LowerBound 3 14 3 1533 :=
  lowerBound_of_twoRoundCG3 (s₁ := 1) (s₂ := 1) (D₁ := 4) (D₂ := 10)
    (fun | 0 => 1 | 1 => 1 | _ => 0) (fun | 0 => 1 | 1 => 4 | _ => 0) (by decide) (by decide) (by decide)

/-- `K₃(8, 4) ≥ 5`. -/
theorem lower_8_4 : LowerBound 3 8 4 5 :=
  lowerBound_of_twoRoundCG3 (s₁ := 1) (s₂ := 2) (D₁ := 5) (D₂ := 21)
    (fun | 1 => 1 | _ => 0) (fun | 0 => 4 | 2 => 1 | _ => 0) (by decide) (by decide) (by decide)

/-- `K₃(9, 4) ≥ 8`. -/
theorem lower_9_4 : LowerBound 3 9 4 8 :=
  lowerBound_of_twoRoundCG3 (s₁ := 2) (s₂ := 0) (D₁ := 15) (D₂ := 1)
    (fun | 1 => 3 | 2 => 1 | _ => 0) (fun | 0 => 1 | _ => 0) (by decide) (by decide) (by decide)

/-- `K₃(10, 4) ≥ 15`. -/
theorem lower_10_4 : LowerBound 3 10 4 15 :=
  lowerBound_of_twoRoundCG3 (s₁ := 1) (s₂ := 1) (D₁ := 5) (D₂ := 6)
    (fun | 0 => 1 | 1 => 1 | _ => 0) (fun | 0 => 3 | 1 => 1 | _ => 0) (by decide) (by decide) (by decide)

/-- `K₃(11, 4) ≥ 28`. -/
theorem lower_11_4 : LowerBound 3 11 4 28 :=
  lowerBound_of_twoRoundCG3 (s₁ := 1) (s₂ := 2) (D₁ := 5) (D₂ := 168)
    (fun | 0 => 3 | 1 => 4 | _ => 0) (fun | 0 => 3 | 1 => 2 | 2 => 2 | _ => 0) (by decide) (by decide) (by decide)

/-- `K₃(12, 4) ≥ 60`. -/
theorem lower_12_4 : LowerBound 3 12 4 60 :=
  lowerBound_of_twoRoundCG3 (s₁ := 1) (s₂ := 0) (D₁ := 5) (D₂ := 1)
    (fun | 0 => 2 | 1 => 1 | _ => 0) (fun | 0 => 1 | _ => 0) (by decide) (by decide) (by decide)

/-- `K₃(13, 4) ≥ 121`. -/
theorem lower_13_4 : LowerBound 3 13 4 121 :=
  lowerBound_of_twoRoundCG3 (s₁ := 1) (s₂ := 2) (D₁ := 5) (D₂ := 21)
    (fun | 1 => 1 | _ => 0) (fun | 0 => 1 | 1 => 4 | 2 => 1 | _ => 0) (by decide) (by decide) (by decide)

/-- `K₃(14, 4) ≥ 254`. -/
theorem lower_14_4 : LowerBound 3 14 4 254 :=
  lowerBound_of_twoRoundCG3 (s₁ := 2) (s₂ := 0) (D₁ := 15) (D₂ := 1)
    (fun | 2 => 1 | _ => 0) (fun | 0 => 1 | _ => 0) (by decide) (by decide) (by decide)

/-- `K₃(9, 5) ≥ 4`. -/
theorem lower_9_5 : LowerBound 3 9 5 4 :=
  lowerBound_of_twoRoundCG3 (s₁ := 1) (s₂ := 2) (D₁ := 6) (D₂ := 94)
    (fun | 0 => 1 | 1 => 1 | _ => 0) (fun | 2 => 1 | _ => 0) (by decide) (by decide) (by decide)

/-- `K₃(10, 5) ≥ 6`. -/
theorem lower_10_5 : LowerBound 3 10 5 6 :=
  lowerBound_of_twoRoundCG3 (s₁ := 1) (s₂ := 1) (D₁ := 6) (D₂ := 7)
    (fun | 1 => 1 | _ => 0) (fun | 0 => 3 | 1 => 1 | _ => 0) (by decide) (by decide) (by decide)

/-- `K₃(11, 5) ≥ 9`. -/
theorem lower_11_5 : LowerBound 3 11 5 9 := lowerBound_of_volume (by decide)

/-- `K₃(12, 5) ≥ 17`. -/
theorem lower_12_5 : LowerBound 3 12 5 17 :=
  lowerBound_of_twoRoundCG3 (s₁ := 1) (s₂ := 1) (D₁ := 6) (D₂ := 7)
    (fun | 0 => 1 | 1 => 1 | _ => 0) (fun | 0 => 3 | 1 => 1 | _ => 0) (by decide) (by decide) (by decide)

/-- `K₃(13, 5) ≥ 31`. -/
theorem lower_13_5 : LowerBound 3 13 5 31 :=
  lowerBound_of_twoRoundCG3 (s₁ := 1) (s₂ := 1) (D₁ := 6) (D₂ := 7)
    (fun | 1 => 1 | _ => 0) (fun | 0 => 2 | 1 => 3 | _ => 0) (by decide) (by decide) (by decide)

/-- `K₃(14, 5) ≥ 59`. -/
theorem lower_14_5 : LowerBound 3 14 5 59 :=
  lowerBound_of_twoRoundCG3 (s₁ := 2) (s₂ := 1) (D₁ := 7) (D₂ := 12)
    (fun | 0 => 1 | 1 => 3 | 2 => 1 | _ => 0) (fun | 0 => 4 | 1 => 1 | _ => 0) (by decide) (by decide) (by decide)

/-- `K₃(11, 6) ≥ 4`. -/
theorem lower_11_6 : LowerBound 3 11 6 4 := lowerBound_of_volume (by decide)

/-- `K₃(12, 6) ≥ 7`. -/
theorem lower_12_6 : LowerBound 3 12 6 7 :=
  lowerBound_of_twoRoundCG3 (s₁ := 1) (s₂ := 1) (D₁ := 7) (D₂ := 8)
    (fun | 1 => 1 | _ => 0) (fun | 0 => 3 | 1 => 1 | _ => 0) (by decide) (by decide) (by decide)

/-- `K₃(13, 6) ≥ 10`. -/
theorem lower_13_6 : LowerBound 3 13 6 10 := lowerBound_of_volume (by decide)

/-- `K₃(14, 6) ≥ 20`. -/
theorem lower_14_6 : LowerBound 3 14 6 20 :=
  lowerBound_of_twoRoundCG3 (s₁ := 1) (s₂ := 1) (D₁ := 7) (D₂ := 8)
    (fun | 0 => 1 | 1 => 1 | _ => 0) (fun | 0 => 3 | 1 => 1 | _ => 0) (by decide) (by decide) (by decide)

/-- `K₃(12, 7) ≥ 4`. -/
theorem lower_12_7 : LowerBound 3 12 7 4 :=
  lowerBound_of_twoRoundCG3 (s₁ := 1) (s₂ := 1) (D₁ := 8) (D₂ := 9)
    (fun | 0 => 1 | 1 => 1 | _ => 0) (fun | 0 => 1 | 1 => 1 | _ => 0) (by decide) (by decide) (by decide)

/-- `K₃(13, 7) ≥ 5`. -/
theorem lower_13_7 : LowerBound 3 13 7 5 := lowerBound_of_volume (by decide)

/-- `K₃(14, 7) ≥ 8`. -/
theorem lower_14_7 : LowerBound 3 14 7 8 :=
  lowerBound_of_twoRoundCG3 (s₁ := 1) (s₂ := 1) (D₁ := 8) (D₂ := 9)
    (fun | 1 => 1 | _ => 0) (fun | 0 => 2 | 1 => 1 | _ => 0) (by decide) (by decide) (by decide)

/-- `K₃(14, 8) ≥ 4`. -/
theorem lower_14_8 : LowerBound 3 14 8 4 := lowerBound_of_volume (by decide)

end LeapsInBounds.Proofs.TernaryCoveringShellCG
