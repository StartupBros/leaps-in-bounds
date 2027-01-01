module

public import LeapsInBounds.Proofs.EquiangularLines.Defs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.FieldTheory.Separable
public import Mathlib.Data.ZMod.Basic

/-!
# Neumann's Odd-Integer Theorem

If `m > 2 * d` equiangular lines in `ℝ^d` have common cosine `a ∈ (0, 1)`,
then `1 / a` is an odd integer `≥ 3`.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.EquiangularLines

open RealInnerProductSpace BigOperators

/-- Seidel matrix `S ∈ M_m(ℤ)` of an equiangular system `x` with `|⟪x i, x j⟫| = a > 0`:
`S_{ii} = 0`, `S_{ij} = 1` if `⟪x i, x j⟫ = a`, and `S_{ij} = -1` if `⟪x i, x j⟫ = -a`. -/
noncomputable def seidelMatrix {d m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin d)) : Matrix (Fin m) (Fin m) ℤ :=
  fun i j => if i = j then 0 else if 0 ≤ ⟪x i, x j⟫ then 1 else -1

lemma seidelMatrix_symm {d m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin d)) :
    (seidelMatrix x).IsSymm := by
  ext i j
  dsimp [seidelMatrix]
  rw [real_inner_comm]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

lemma seidelMatrix_gram {d m : ℕ} {a : ℝ} (ha : 0 < a)
    (x : Fin m → EuclideanSpace ℝ (Fin d)) (hx : IsEquiangularWith a x) (i j : Fin m) :
    ⟪x i, x j⟫ = (if i = j then (1 : ℝ) else 0) + a * ((seidelMatrix x i j : ℤ) : ℝ) := by
  by_cases hij : i = j
  · subst hij
    have hii : ⟪x i, x i⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hx.1 i]; norm_num
    rw [hii]; simp [seidelMatrix]
  · have habs := hx.2 i j hij
    rcases abs_eq (le_of_lt ha) |>.mp habs with hpos | hneg
    · simp [seidelMatrix, hij, hpos, ha.le]
    · have hlt : ¬ (0 ≤ ⟪x i, x j⟫) := by linarith
      simp [seidelMatrix, hij, hlt]; linarith

/-- Helper: for a separable irreducible polynomial `q` over `ℚ` with root `μ : ℝ`,
`(X - C μ)^2` does not divide `q.map (Rat.castHom ℝ)`. -/
private lemma minpoly_not_sq_dvd_map {μ : ℝ} (hμ : IsIntegral ℚ μ) :
    ¬ ((Polynomial.X - Polynomial.C μ) ^ 2 ∣ (minpoly ℚ μ).map (Rat.castHom ℝ)) := by
  intro hdvd
  let q := minpoly ℚ μ
  have hirr : Irreducible q := minpoly.irreducible hμ
  have hsep : q.Separable := hirr.separable
  have hderiv_dvd : (Polynomial.X - Polynomial.C μ) ∣ (q.map (Rat.castHom ℝ)).derivative := by
    rcases hdvd with ⟨r, hr⟩
    rw [hr, Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero]
    simp only [Nat.cast_ofNat, mul_one]
    exact ⟨Polynomial.C 2 * r + (Polynomial.X - Polynomial.C μ) * r.derivative, by
      simp only [map_ofNat]; ring⟩
  have hroot_deriv : Polynomial.IsRoot (q.map (Rat.castHom ℝ)).derivative μ :=
    Polynomial.dvd_iff_isRoot.mp hderiv_dvd
  rw [Polynomial.derivative_map, Polynomial.IsRoot.def, Polynomial.eval_map] at hroot_deriv
  have hroot_deriv' : Polynomial.aeval μ q.derivative = 0 := hroot_deriv
  have hq_dvd : q ∣ q.derivative := minpoly.dvd ℚ μ hroot_deriv'
  have hdeg : q.derivative = 0 :=
    Polynomial.eq_zero_of_dvd_of_natDegree_lt hq_dvd
      (Polynomial.natDegree_derivative_lt (minpoly.natDegree_pos hμ).ne')
  have hnot_sep : ¬ q.Separable := by
    rw [Polynomial.separable_iff_derivative_ne_zero hirr]
    exact not_not.mpr hdeg
  exact hnot_sep hsep

/-- Helper: if `(X - C μ)^t ∣ P.map (Rat.castHom ℝ)` for `P : ℚ[X]`, `P ≠ 0`,
and `IsIntegral ℚ μ`, then `(minpoly ℚ μ)^t ∣ P`. -/
private lemma minpoly_pow_dvd_of_map_dvd {μ : ℝ} (hμ : IsIntegral ℚ μ) :
    ∀ (t : ℕ) (P : Polynomial ℚ), P ≠ 0 →
      (Polynomial.X - Polynomial.C μ) ^ t ∣ P.map (Rat.castHom ℝ) →
      (minpoly ℚ μ) ^ t ∣ P
  | 0, _, _, _ => by simp
  | t + 1, P, hP0, hdvd => by
      have h1 : (Polynomial.X - Polynomial.C μ) ∣ P.map (Rat.castHom ℝ) :=
        dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero t)) hdvd
      have hroot : Polynomial.aeval μ P = 0 := by
        rw [Polynomial.aeval_def, ← Polynomial.eval_map, ← Polynomial.IsRoot.def]
        exact Polynomial.dvd_iff_isRoot.mp h1
      have hqdvd : minpoly ℚ μ ∣ P := minpoly.dvd ℚ μ hroot
      rcases hqdvd with ⟨P1, rfl⟩
      have hP1_ne : P1 ≠ 0 := right_ne_zero_of_mul hP0
      have hnot2 := minpoly_not_sq_dvd_map hμ
      let L := Polynomial.X - Polynomial.C μ
      have hL_irr : Irreducible L := Polynomial.irreducible_X_sub_C μ
      have hL_prime : Prime L := hL_irr.prime
      have hL_dvd_q : L ∣ (minpoly ℚ μ).map (Rat.castHom ℝ) := by
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_map]
        change Polynomial.aeval μ (minpoly ℚ μ) = 0
        exact minpoly.aeval ℚ μ
      rcases hL_dvd_q with ⟨q', hq'⟩
      have hL_ndvd_q' : ¬ (L ∣ q') := by
        intro h
        apply hnot2
        rw [hq']
        rcases h with ⟨q'', rfl⟩
        exact ⟨q'', by ring⟩
      rw [Polynomial.map_mul, hq'] at hdvd
      have hdvd' : L ^ (t + 1) ∣ L * (q' * P1.map (Rat.castHom ℝ)) := by
        simpa [mul_assoc] using hdvd
      have hL_ne : L ≠ 0 := Polynomial.X_sub_C_ne_zero μ
      have hdvd_t : L ^ t ∣ q' * P1.map (Rat.castHom ℝ) := by
        rw [pow_succ'] at hdvd'
        exact mul_dvd_mul_iff_left hL_ne |>.mp hdvd'
      have hcop : IsCoprime (L ^ t) q' :=
        IsCoprime.pow_left (hL_prime.irreducible.coprime_iff_not_dvd.mpr hL_ndvd_q')
      have hdvd_P1 : L ^ t ∣ P1.map (Rat.castHom ℝ) := hcop.dvd_of_dvd_mul_left hdvd_t
      have ih := minpoly_pow_dvd_of_map_dvd hμ t P1 hP1_ne hdvd_P1
      rw [pow_succ']
      exact mul_dvd_mul_left (minpoly ℚ μ) ih

/-- **Neumann's Odd-Integer Theorem**:
If `m > 2 * d` equiangular lines in `ℝ^d` have common cosine `a ∈ (0, 1)`,
then `1 / a` is an odd integer `≥ 3`. -/
theorem neumann_odd_integer {d m : ℕ} {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hm : 2 * d < m) (x : Fin m → EuclideanSpace ℝ (Fin d)) (hx : IsEquiangularWith a x) :
    ∃ q : ℕ, 3 ≤ q ∧ Odd q ∧ a = 1 / (q : ℝ) := by
  have hm_pos : 0 < m := by omega
  have hd_pos : 0 < d := by
    by_contra hd0
    have hd_eq : d = 0 := by omega
    subst hd_eq
    have hnorm0 : ‖x ⟨0, hm_pos⟩‖ = 0 := by
      have : x ⟨0, hm_pos⟩ = 0 := by ext i; exact Fin.elim0 i
      rw [this, norm_zero]
    have hnorm1 : ‖x ⟨0, hm_pos⟩‖ = 1 := hx.1 ⟨0, hm_pos⟩
    linarith
  let S : Matrix (Fin m) (Fin m) ℤ := seidelMatrix x
  let S_R : Matrix (Fin m) (Fin m) ℝ := S.map (Int.castRingHom ℝ)
  let linMap : (Fin m → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun v => ∑ i : Fin m, v i • x i
      map_add' := fun v w => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v => by simp [smul_smul, Finset.smul_sum] }
  let E := LinearMap.ker linMap
  let k := Module.finrank ℝ E
  have hk_ge : m - d ≤ k := by
    have hsum := LinearMap.finrank_range_add_finrank_ker linMap
    have hdom : Module.finrank ℝ (Fin m → ℝ) = m := Module.finrank_fin_fun ℝ
    have hcod : Module.finrank ℝ (LinearMap.range linMap) ≤ d := by
      calc Module.finrank ℝ (LinearMap.range linMap)
          ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.finrank_le _
        _ = d := finrank_euclideanSpace_fin
    rw [hdom] at hsum
    change Module.finrank ℝ (LinearMap.range linMap) + k = m at hsum
    omega
  have hm_lt_2k : m < 2 * k := by omega
  have hE_eig : ∀ v ∈ E, S_R.mulVec v = (-1 / a) • v := by
    intro v hv
    rw [LinearMap.mem_ker] at hv
    ext i
    have hip : ⟪x i, ∑ j : Fin m, v j • x j⟫ = 0 := by
      change ⟪x i, linMap v⟫ = 0; rw [hv, inner_zero_right]
    rw [inner_sum] at hip
    have hgram : ∑ j : Fin m, v j * ⟪x i, x j⟫ =
        v i + a * ∑ j : Fin m, ((S i j : ℤ) : ℝ) * v j := by
      have hterm : ∀ j : Fin m, v j * ⟪x i, x j⟫ =
          (if i = j then v i else 0) + a * (((S i j : ℤ) : ℝ) * v j) := by
        intro j
        rw [seidelMatrix_gram ha0 x hx i j]
        by_cases hij : i = j
        · subst hij; simp [S]; ring
        · simp [S, hij]; ring
      simp_rw [hterm, Finset.sum_add_distrib]
      have hdiag : ∑ j : Fin m, (if i = j then v i else 0) = v i := by
        have h1 : ∀ j : Fin m, (if i = j then v i else 0) = if j = i then v i else 0 :=
          fun j => by simp [eq_comm]
        simp_rw [h1, Finset.sum_ite_eq']
        simp
      rw [hdiag, ← Finset.mul_sum]
    have hinner_eq : ∑ j : Fin m, ⟪x i, v j • x j⟫ = ∑ j : Fin m, v j * ⟪x i, x j⟫ := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [inner_smul_right]
    rw [hinner_eq, hgram] at hip
    have hmul : S_R.mulVec v i = ∑ j : Fin m, ((S i j : ℤ) : ℝ) * v j := by
      simp [S_R, Matrix.mulVec, dotProduct]
    rw [hmul]
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp [ha0.ne']
    linarith
  -- Part A: `-1 / a` is an integer
  let μ : ℝ := -1 / a
  have hdvd_char : (Polynomial.X - Polynomial.C μ) ^ k ∣ S_R.charpoly := by
    rcases Submodule.exists_isCompl E with ⟨F, hEF⟩
    let bE := Module.finBasis ℝ E
    let bF := Module.finBasis ℝ F
    let eSum := E.prodEquivOfIsCompl F hEF
    let b : Module.Basis (Fin k ⊕ Fin (Module.finrank ℝ F)) ℝ (Fin m → ℝ) := (bE.prod bF).map eSum
    let M := LinearMap.toMatrix b b S_R.toLin'
    have hM_eq : M = Matrix.fromBlocks (Matrix.diagonal fun _ : Fin k => μ)
        (M.toBlocks₁₂) 0 (M.toBlocks₂₂) := by
      ext (r | r) (s | s)
      · have hbs : b (Sum.inl s) ∈ E := by
          dsimp [b, eSum]
          simp
        have heig : S_R.mulVecLin (b (Sum.inl s)) = μ • b (Sum.inl s) := by
          change S_R.mulVec (b (Sum.inl s)) = μ • b (Sum.inl s)
          exact hE_eig _ hbs
        dsimp [M]
        rw [LinearMap.toMatrix_apply, heig, map_smul, Finsupp.smul_apply, Module.Basis.repr_self,
          Finsupp.single_apply]
        by_cases hrs : r = s <;> simp [Matrix.diagonal, hrs, eq_comm]
      · simp [M, Matrix.fromBlocks, Matrix.toBlocks₁₂]
      · have hbs : b (Sum.inl s) ∈ E := by
          dsimp [b, eSum]
          simp
        have heig : S_R.mulVecLin (b (Sum.inl s)) = μ • b (Sum.inl s) := by
          change S_R.mulVec (b (Sum.inl s)) = μ • b (Sum.inl s)
          exact hE_eig _ hbs
        dsimp [M]
        rw [LinearMap.toMatrix_apply, heig, map_smul, Finsupp.smul_apply, Module.Basis.repr_self,
          Finsupp.single_apply]
        simp
      · simp [M, Matrix.fromBlocks, Matrix.toBlocks₂₂]
    have hchar_eq : S_R.charpoly = M.charpoly := by
      rw [← Matrix.charpoly_toLin' S_R, ← LinearMap.charpoly_toMatrix S_R.toLin' b]
    rw [hchar_eq, hM_eq, Matrix.charpoly_fromBlocks_zero₂₁, Matrix.charpoly_diagonal]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact dvd_mul_right _ _
  let P_Z : Polynomial ℤ := S.charpoly
  let P_Q : Polynomial ℚ := P_Z.map (Int.castRingHom ℚ)
  have hP_Q_monic : P_Q.Monic := (Matrix.charpoly_monic S).map _
  have hP_Q_ne : P_Q ≠ 0 := hP_Q_monic.ne_zero
  have hP_Q_deg : P_Q.natDegree = m := by
    rw [(Matrix.charpoly_monic S).natDegree_map, Matrix.charpoly_natDegree_eq_dim S, Fintype.card_fin]
  have hS_R_eq : S_R.charpoly = P_Q.map (Rat.castHom ℝ) := by
    have h1 : S_R = S.map (Int.castRingHom ℝ) := rfl
    rw [h1, Matrix.charpoly_map]
    change P_Z.map (Int.castRingHom ℝ) = (P_Z.map (Int.castRingHom ℚ)).map (Rat.castHom ℝ)
    rw [Polynomial.map_map]
    congr 1
  rw [hS_R_eq] at hdvd_char
  have hμ_int : IsIntegral ℚ μ := by
    refine ⟨P_Q, hP_Q_monic, ?_⟩
    change Polynomial.eval₂ (Rat.castHom ℝ) μ P_Q = 0
    rw [← Polynomial.eval_map, ← Polynomial.IsRoot.def]
    exact Polynomial.dvd_iff_isRoot.mp (dvd_trans (dvd_pow_self _ (by omega : k ≠ 0)) hdvd_char)
  have hmin_dvd : (minpoly ℚ μ) ^ k ∣ P_Q := minpoly_pow_dvd_of_map_dvd hμ_int k P_Q hP_Q_ne hdvd_char
  have hdeg_le : k * (minpoly ℚ μ).natDegree ≤ m := by
    have hle := Polynomial.natDegree_le_of_dvd hmin_dvd hP_Q_ne
    rw [Polynomial.natDegree_pow, hP_Q_deg] at hle
    exact hle
  have hmin_deg_pos : 0 < (minpoly ℚ μ).natDegree := minpoly.natDegree_pos hμ_int
  have hmin_deg_one : (minpoly ℚ μ).natDegree = 1 := by
    by_contra hne
    have hge2 : 2 ≤ (minpoly ℚ μ).natDegree := by omega
    have hmul := Nat.mul_le_mul_left k hge2
    omega
  have hrat : ∃ r : ℚ, (r : ℝ) = μ := by
    let q_poly := minpoly ℚ μ
    have hq_monic : q_poly.Monic := minpoly.monic hμ_int
    have hq_eq : q_poly = Polynomial.X + Polynomial.C (q_poly.coeff 0) := by
      ext i
      rcases i with _ | _ | i
      · simp
      · have h1 : q_poly.coeff 1 = q_poly.leadingCoeff := by
          change q_poly.coeff 1 = q_poly.coeff q_poly.natDegree
          rw [hmin_deg_one]
        rw [h1, hq_monic.leadingCoeff]
        simp
      · have hlt : q_poly.natDegree < i + 2 := by
          change (minpoly ℚ μ).natDegree < i + 2; omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
        simp [Polynomial.coeff_X]
    have hroot : Polynomial.aeval μ q_poly = 0 := minpoly.aeval ℚ μ
    rw [hq_eq, map_add, Polynomial.aeval_X, Polynomial.aeval_C, eq_ratCast] at hroot
    refine ⟨-q_poly.coeff 0, ?_⟩
    push_cast; linarith
  rcases hrat with ⟨r, hr⟩
  have hr_root : Polynomial.aeval r P_Z = 0 := by
    have h1 : Polynomial.eval₂ (Int.castRingHom ℝ) (r : ℝ) P_Z = 0 := by
      rw [hr]
      have hroot1 : Polynomial.eval₂ (Rat.castHom ℝ) μ P_Q = 0 := by
        rw [← Polynomial.eval_map, ← Polynomial.IsRoot.def]
        exact Polynomial.dvd_iff_isRoot.mp (dvd_trans (dvd_pow_self _ (by omega : k ≠ 0)) hdvd_char)
      rw [Polynomial.eval₂_map] at hroot1
      exact hroot1
    have h2 : ((Polynomial.aeval r P_Z : ℚ) : ℝ) = Polynomial.eval₂ (Int.castRingHom ℝ) (r : ℝ) P_Z := by
      change (Rat.castHom ℝ) (Polynomial.eval₂ (Int.castRingHom ℚ) r P_Z) = _
      rw [Polynomial.hom_eval₂]
      rfl
    rw [h1] at h2
    exact Rat.cast_eq_zero.mp h2
  rcases exists_integer_of_is_root_of_monic (Matrix.charpoly_monic S) hr_root with ⟨z, hz, _⟩
  have hz_real : (z : ℝ) = -(1 / a) := by
    have : ((z : ℚ) : ℝ) = (r : ℝ) := by rw [hz]; simp
    have : (z : ℝ) = -1 / a := by simpa [hr, μ] using this
    rw [neg_div] at this
    exact this
  have h1_lt : (1 : ℝ) < ((-z : ℤ) : ℝ) := by
    have h1a : 1 < 1 / a := (one_lt_div ha0).mpr ha1
    rw [Int.cast_neg]
    linarith
  have hz_neg : (2 : ℤ) ≤ -z := by
    have : (1 : ℤ) < -z := by exact_mod_cast h1_lt
    omega
  let q : ℕ := (-z).toNat
  have hq_ge2 : 2 ≤ q := by omega
  have hq_eq : (q : ℤ) = -z := Int.toNat_of_nonneg (by omega)
  have ha_eq : a = 1 / (q : ℝ) := by
    have hq_real : (q : ℝ) = 1 / a := by
      have hcast : ((q : ℤ) : ℝ) = ((-z : ℤ) : ℝ) := by rw [hq_eq]
      simp only [Int.cast_natCast, Int.cast_neg] at hcast
      linarith
    have hqa : (q : ℝ) * a = 1 := by rw [hq_real]; field_simp [ha0.ne']
    have hq_pos : (0 : ℝ) < q := by positivity
    rw [eq_div_iff hq_pos.ne']
    linarith
  -- Part B: `q` is odd
  have hq_odd : Odd q := by
    by_contra hnot_odd
    have hq_even : Even q := Nat.not_odd_iff_even.mp hnot_odd
    let r_dim : ℕ := 2 * (m / 2)
    have hr_le : r_dim ≤ m := by omega
    have hr_gt_d : d < r_dim := by omega
    have hr_even : Even r_dim := ⟨m / 2, by ring⟩
    let B : Matrix (Fin r_dim) (Fin r_dim) ℤ :=
      fun i j => S ⟨i.1, lt_of_lt_of_le i.2 hr_le⟩ ⟨j.1, lt_of_lt_of_le j.2 hr_le⟩ +
        if i = j then (q : ℤ) else 0
    let B2 : Matrix (Fin r_dim) (Fin r_dim) (ZMod 2) := B.map (Int.castRingHom (ZMod 2))
    have hB2_entry : ∀ i j : Fin r_dim, B2 i j = if i = j then 0 else 1 := by
      intro i j
      have hq2 : ((q : ℤ) : ZMod 2) = 0 := by
        rcases hq_even with ⟨t, ht⟩
        rw [ht]
        push_cast
        ring_nf
        have : (2 : ZMod 2) = 0 := by decide
        simp [this]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        change ((B i i : ℤ) : ZMod 2) = 0
        dsimp [B, S, seidelMatrix]
        simpa using hq2
      · have hne : (⟨i.1, lt_of_lt_of_le i.2 hr_le⟩ : Fin m) ≠ ⟨j.1, lt_of_lt_of_le j.2 hr_le⟩ := by
          intro h; apply hij; ext; exact congrArg (Fin.val : Fin m → ℕ) h
        simp only [hij, ↓reduceIte]
        change ((B i j : ℤ) : ZMod 2) = 1
        dsimp [B, S, seidelMatrix]
        simp only [hij, ↓reduceIte, hne, add_zero]
        split_ifs <;> decide
    have hB2_sq : B2 * B2 = 1 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply]
      simp_rw [hB2_entry]
      have hr2 : (r_dim : ZMod 2) = 0 := by
        rcases hr_even with ⟨t, ht⟩
        rw [ht]
        push_cast
        ring_nf
        have : (2 : ZMod 2) = 0 := by decide
        simp [this]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        have hterm : ∀ t : Fin r_dim, (if i = t then (0 : ZMod 2) else 1) * (if t = i then 0 else 1) =
            if t = i then 0 else 1 := by
          intro t
          by_cases ht : t = i
          · subst ht; simp
          · have hni : i ≠ t := Ne.symm ht
            simp [ht, hni]
        simp_rw [hterm]
        have hsum : ∑ t : Fin r_dim, (if t = i then (0 : ZMod 2) else 1) = (r_dim : ZMod 2) - 1 := by
          have h1 : ∀ t : Fin r_dim, (if t = i then (0 : ZMod 2) else 1) = 1 - if t = i then 1 else 0 := by
            intro t; by_cases ht : t = i <;> simp [ht]
          simp only [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, nsmul_eq_mul, mul_one]
        rw [hsum, hr2, zero_sub]
        decide
      · simp only [hij, ↓reduceIte]
        have hterm : ∀ t : Fin r_dim, (if i = t then (0 : ZMod 2) else 1) * (if t = j then 0 else 1) =
            1 - (if t = i then 1 else 0) - (if t = j then 1 else 0) := by
          intro t
          by_cases hti : t = i <;> by_cases htj : t = j
          · exfalso; exact hij (hti.symm.trans htj)
          · simp [hti, hij]
          · have hnj : j ≠ i := Ne.symm hij
            simp [htj, hnj]
          · have hni : i ≠ t := Ne.symm hti
            simp [hti, htj, hni]
        simp only [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, nsmul_eq_mul, mul_one]
        rw [hr2]
        decide
    have hB2_det_ne : B2.det ≠ 0 := by
      intro h0
      have h1 : (B2 * B2).det = (1 : Matrix (Fin r_dim) (Fin r_dim) (ZMod 2)).det := by rw [hB2_sq]
      rw [Matrix.det_mul, Matrix.det_one, h0, mul_zero] at h1
      exact zero_ne_one h1
    have hB_det_ne : B.det ≠ 0 := by
      intro h0
      apply hB2_det_ne
      change ((Int.castRingHom (ZMod 2)).mapMatrix B).det = 0
      rw [← RingHom.map_det, h0, map_zero]
    have hBR_det_ne : (B.map (Int.castRingHom ℝ)).det ≠ 0 := by
      change ((Int.castRingHom ℝ).mapMatrix B).det ≠ 0
      rw [← RingHom.map_det]
      exact Int.cast_ne_zero.mpr hB_det_ne
    let linR : (Fin r_dim → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
      { toFun := fun v => ∑ i : Fin r_dim, v i • x ⟨i.1, lt_of_lt_of_le i.2 hr_le⟩
        map_add' := fun v w => by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun c v => by simp [smul_smul, Finset.smul_sum] }
    have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker linR) := by
      have hsum := LinearMap.finrank_range_add_finrank_ker linR
      have hdom : Module.finrank ℝ (Fin r_dim → ℝ) = r_dim := Module.finrank_fin_fun ℝ
      have hcod : Module.finrank ℝ (LinearMap.range linR) ≤ d := by
        calc Module.finrank ℝ (LinearMap.range linR)
            ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.finrank_le _
          _ = d := finrank_euclideanSpace_fin
      rw [hdom] at hsum
      omega
    have hker_ne : LinearMap.ker linR ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hker_pos
      exact Nat.lt_irrefl 0 hker_pos
    rcases Submodule.exists_mem_ne_zero_of_ne_bot hker_ne with ⟨v, hv_ker, hv_ne⟩
    have hv_mul : (B.map (Int.castRingHom ℝ)).mulVec v = 0 := by
      rw [LinearMap.mem_ker] at hv_ker
      ext i
      have hip : ⟪x ⟨i.1, lt_of_lt_of_le i.2 hr_le⟩,
          ∑ j : Fin r_dim, v j • x ⟨j.1, lt_of_lt_of_le j.2 hr_le⟩⟫ = 0 := by
        change ⟪x ⟨i.1, lt_of_lt_of_le i.2 hr_le⟩, linR v⟫ = 0
        rw [hv_ker, inner_zero_right]
      rw [inner_sum] at hip
      have hgram : ∑ j : Fin r_dim, v j * ⟪x ⟨i.1, lt_of_lt_of_le i.2 hr_le⟩,
            x ⟨j.1, lt_of_lt_of_le j.2 hr_le⟩⟫ =
          a * ∑ j : Fin r_dim, ((B i j : ℤ) : ℝ) * v j := by
        have hterm : ∀ j : Fin r_dim, v j * ⟪x ⟨i.1, lt_of_lt_of_le i.2 hr_le⟩,
              x ⟨j.1, lt_of_lt_of_le j.2 hr_le⟩⟫ =
            a * (((B i j : ℤ) : ℝ) * v j) := by
          intro j
          rw [seidelMatrix_gram ha0 x hx]
          by_cases hij : i = j
          · subst hij
            have ha_inv : a * (q : ℝ) = 1 := by rw [ha_eq]; field_simp
            simp only [B, ↓reduceIte, Int.cast_add, Int.cast_natCast, S, seidelMatrix]
            simp only [Int.cast_zero, zero_add, mul_zero, add_zero, mul_one]
            calc v i = 1 * v i := (one_mul _).symm
              _ = (a * ↑q) * v i := by rw [ha_inv]
              _ = a * (↑q * v i) := mul_assoc _ _ _
          · have hne : (⟨i.1, lt_of_lt_of_le i.2 hr_le⟩ : Fin m) ≠
                ⟨j.1, lt_of_lt_of_le j.2 hr_le⟩ := by
              intro h; apply hij; ext; exact congrArg (Fin.val : Fin m → ℕ) h
            simp [B, S, hij, hne]; ring
        simp_rw [hterm, ← Finset.mul_sum]
      have hinner_eq : ∑ j : Fin r_dim, ⟪x ⟨i.1, lt_of_lt_of_le i.2 hr_le⟩,
            v j • x ⟨j.1, lt_of_lt_of_le j.2 hr_le⟩⟫ =
          ∑ j : Fin r_dim, v j * ⟪x ⟨i.1, lt_of_lt_of_le i.2 hr_le⟩,
            x ⟨j.1, lt_of_lt_of_le j.2 hr_le⟩⟫ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [inner_smul_right]
      rw [hinner_eq, hgram] at hip
      have hsum0 : ∑ j : Fin r_dim, ((B i j : ℤ) : ℝ) * v j = 0 :=
        (mul_eq_zero.mp hip).resolve_left ha0.ne'
      simpa [Matrix.mulVec, dotProduct] using hsum0
    have hmul_zero : ∃ w ≠ 0, (B.map (Int.castRingHom ℝ)).mulVec w = 0 := ⟨v, hv_ne, hv_mul⟩
    apply hBR_det_ne
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    exact hmul_zero
  have hq_ge3 : 3 ≤ q := by
    by_contra hlt
    have hq2 : q = 2 := by omega
    rw [hq2] at hq_odd
    exact absurd hq_odd (by decide)
  exact ⟨q, hq_ge3, hq_odd, ha_eq⟩

end LeapsInBounds.Proofs.EquiangularLines
