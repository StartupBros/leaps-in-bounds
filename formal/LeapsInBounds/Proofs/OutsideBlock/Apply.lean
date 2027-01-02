module
public import LeapsInBounds.Proofs.OutsideBlock.Audit
public import LeapsInBounds.Proofs.OutsideBlock.Divides

/-!
Application to sign matrices. Normalization, separation of integer squares
and rounding use ThirdApply and ThirdUpper by Manas Agarwal in Leaps in Bounds
(MIT, copyright 2025 Daniel Munro).
-/
@[expose] public section
noncomputable section
namespace LeapsInBounds.Proofs.OutsideBlock
open LeapsInBounds.Proofs.Third Matrix Finset

set_option maxHeartbeats 1500000


open LeapsInBounds.Proofs.HadamardGap LeapsInBounds.HadamardMaxdet

variable {n W U A B l h c e z : ℕ}

def gramR (X : Mat n) : Matrix (Fin n) (Fin n) ℝ :=
  let Y := X.map (Int.cast : ℤ → ℝ)
  Y * Yᵀ

theorem prepare (hm : n%4=3) {M : Mat n} (hs : IsSignMatrix M) (hz : M.det ≠ 0) :
    Good n Set.univ (gramR (switched M)) ∧
    (gramR (switched M)).det = ((M.det^2:ℤ):ℝ) := by
  let B := (switched M).map (Int.cast : ℤ → ℝ)
  let A := B * Bᵀ
  have he : A.det = ((M.det^2:ℤ):ℝ) := by
    have em : B.det = ((switched M).det:ℝ) := by
      simpa [B] using ((Int.castRingHom ℝ).map_det (switched M)).symm
    rw [← phase_square M, Int.cast_pow, sq]
    exact (det_mul B Bᵀ).trans (by rw [det_transpose,em])
  have hp : A.PosSemidef := by simpa [A] using posSemidef_self_mul_conjTranspose B
  have ent (i j : Fin n) : A i j = (corr (switched M) i j : ℝ) := by
    simp [A,B,corr,Matrix.mul_apply]
  have hg : Good n Set.univ A := by
    refine ⟨hp.posDef_iff_det_ne_zero.mpr ?_, ?_, ?_⟩
    · rw [he]
      exact_mod_cast (pow_ne_zero 2 hz)
    · intro i
      rw [ent,HadamardGap.diagonal (switch_sign hs)]
      simp
    · intro i j _
      refine ⟨Set.mem_univ _,?_⟩
      rw [ent]
      exact phase_three hm hs i j
  exact ⟨hg, he⟩

theorem highGram (hn : 23 ≤ n) (hw : W ≤ U) (hc : checked n W U = true)
    (hA : ceilingTest n (n-1) A = true) (hU : ceilingTest n n U = true)
    (hB : ceilingTest n (n+1) B = true) (ha : audit (n-3) W U A B l h c e z = true)
    {G : Matrix (Fin n) (Fin n) ℝ} (hg : Good n Set.univ G) (hl : (W:ℝ) < G.det) :
    Pattern (n:ℝ) G ∧ G.det = (U:ℝ) := by
  have ht := structure_of_large hn hA hU hB ha (Fintype.card_fin n) hg hl.le
  exact ⟨ht, (reduced hn hw hc (Fintype.card_fin n) ht).resolve_left (not_le.mpr hl)⟩

private theorem no_square {U k : ℕ} (h0 : k^2 < U) (h1 : U < (k+1)^2) (z : ℤ) :
    z^2 ≠ (U:ℤ) := by
  intro e
  have hl : (k:ℤ)^2 < U := by exact_mod_cast h0
  have hh : (U:ℤ) < ((k:ℤ)+1)^2 := by exact_mod_cast h1
  rcases le_or_gt |z| (k:ℤ) with le|gt
  · have h := pow_le_pow_left₀ (abs_nonneg z) le 2
    rw [sq_abs,e] at h
    exact (not_lt.mpr h) hl
  · have h := pow_le_pow_left₀ (by positivity) (show (k:ℤ)+1 ≤ |z| by omega) 2
    rw [sq_abs,e] at h
    exact (not_lt.mpr h) hh

theorem round_bound {D W : ℕ} (hn : 23 ≤ n)
    (hb : ∀ M : Mat n, IsSignMatrix M → M.det^2 ≤ (W:ℤ))
    (ht : W < (D+2^(n-1))^2) (hd : D % 2^(n-1) = 0) : UpperBound n D := by
  intro M hM
  have e : M.det^2 < ((D:ℤ)+2^(n-1))^2 :=
    lt_of_le_of_lt (hb M hM) (by exact_mod_cast ht)
  have dv : (2:ℤ)^(n-1) ∣ |M.det| := by
    have d := two_pow_dvd_det (by omega : 1 ≤ n) M hM
    rcases le_total M.det 0 with h|h
    · rw [abs_of_nonpos h]
      exact dvd_neg.mpr d
    · rwa [abs_of_nonneg h]
  have dd : (2:ℤ)^(n-1) ∣ D := by exact_mod_cast Nat.dvd_of_mod_eq_zero hd
  by_contra! bad
  have lb := Int.le_of_dvd (sub_pos.mpr bad) (dvd_sub dv dd)
  have h := pow_le_pow_left₀ (by positivity) (show (D:ℤ)+2^(n-1) ≤ |M.det| by omega) 2
  rw [sq_abs] at h
  exact (not_lt.mpr h) e

theorem upper (n D W U A B l h c e z k : ℕ) (hn : 23 ≤ n) (hm : n%4=3)
    (hw : W ≤ U) (hc : checked n W U = true)
    (hA : ceilingTest n (n-1) A = true) (hU : ceilingTest n n U = true)
    (hB : ceilingTest n (n+1) B = true) (ha : audit (n-3) W U A B l h c e z = true)
    (h0 : k^2 < U) (h1 : U < (k+1)^2)
    (ht : W < (D+2^(n-1))^2) (hd : D % 2^(n-1) = 0) : UpperBound n D := by
  refine round_bound hn ?_ ht hd
  intro M hM
  by_contra! high
  have nz : M.det ≠ 0 := by
    intro hz
    rw [hz] at high
    simp at high
    omega
  obtain ⟨hg,he⟩ := prepare hm hM nz
  have hl : (W:ℝ) < (gramR (switched M)).det := by rw [he]; exact_mod_cast high
  have eq := (highGram hn hw hc hA hU hB ha hg hl).2
  rw [he] at eq
  exact no_square h0 h1 M.det (by exact_mod_cast eq)

end LeapsInBounds.Proofs.OutsideBlock
