module

public import LeapsInBounds.Proofs.ThirdApply
import all LeapsInBounds.Proofs.HadamardMaxdetUpper

/-!
# Order seven

Adapted from the Third series by Manas Agarwal, and the spectral and
divisibility lemmas in HadamardMaxdetUpper by pinetail-a.
A six-row Barba bound implies a strict width threshold for any putative
counterexample. Thus the large-order extension estimate can be bypassed.
The comparison only requires a strict increase, not a uniform factor.
-/
namespace LeapsInBounds.Proofs.SmallSeven

open Matrix Finset LeapsInBounds.HadamardMaxdet
open LeapsInBounds.Proofs.Third LeapsInBounds.Proofs.HadamardMaxdetUpper
open LeapsInBounds.Proofs.HadamardGap
noncomputable section
set_option maxHeartbeats 1500000

variable {I : Type} [Fintype I] [DecidableEq I] {S : Set ℝ}
  {B : Matrix I I ℝ} {v w : I → ℝ}

private theorem six (hd : Fintype.card I = 6) (h : Good 7 S B) :
    B.det ≤ 93312 := by
  let e := (Fintype.equivFinOfCardEq hd).symm
  have he := h.sub e.injective
  have off (i j : Fin 6) (ne : i ≠ j) : 1 ≤ |B.submatrix e e i j| := by
    rcases (he.entry i j ne).2 with u|u|u|u <;>
      linarith [le_abs_self (B.submatrix e e i j),neg_le_abs (B.submatrix e e i j)]
  have a := posSemidef_det_le_of_diag_offdiag (by decide : 1 ≤ 6)
    _ he.pd.posSemidef 7 1 (by norm_num) (by norm_num) he.diag off
  rw [det_submatrix_equiv_self] at a
  norm_num at a
  exact a

private theorem improve (hs : 3 ∈ S) (hd : Fintype.card (Unit ⊕ I) = 6)
    (hv : Good 7 S (border 7 B v)) (_hw : Good 7 S (border 7 B w)) {c : ℝ}
    (hc : width 7 B v + width 7 B w - 8 < 2*|c|)
    (he : width 7 B w ≤ width 7 B v)
    (big : 409600 ≤ B.det * (width 7 B v * width 7 B w - c^2)) :
    ∃ D : Matrix (Fin 2 ⊕ I) (Fin 2 ⊕ I) ℝ, Good 7 S D ∧
      B.det * (width 7 B v * width 7 B w - c^2) < D.det := by
  have hb := (border_tail hv).pd
  have bd := six hd hv
  rw [det_border hb] at bd
  have gt : 4 < width 7 B v := by
    by_contra! le
    have hl := mul_le_mul_of_nonneg_left (he.trans le) (width_pos hv hb).le
    have hu := mul_le_mul_of_nonneg_left ((sub_le_self _ (sq_nonneg c)).trans hl)
      hb.det_pos.le
    linarith
  have base := mul_nonneg (sub_nonneg.mpr he) (by norm_num : (0:ℝ) ≤ 4)
  have hi := mul_lt_mul_of_pos_right hc (sub_pos.mpr gt)
  have sqn := sq_nonneg (|c| - (width 7 B v - 4))
  rw [sub_sq, sq_abs] at sqn
  refine ⟨_,clone_good (by norm_num : (3:ℝ)<7) hs hv (by linarith),?_⟩
  rw [det_clone hb]
  apply mul_lt_mul_of_pos_left _ hb.det_pos
  linarith

private theorem improve_pair {x : ℝ} (hs : 3 ∈ S) (hd : Fintype.card (Unit ⊕ I) = 6)
    (h : Good 7 S (pair 7 x B v w)) (hf : flaw x v w)
    (big : 409600 ≤ (pair 7 x B v w).det) :
    ∃ D : Matrix (Fin 2 ⊕ I) (Fin 2 ⊕ I) ℝ, Good 7 S D ∧ (pair 7 x B v w).det < D.det := by
  obtain ⟨hv,hw⟩ := pair_borders h
  have hb := border_tail hv
  have hc : width 7 B v + width 7 B w - 8 < 2 * |x - innerB B v w| := by
    unfold width
    rcases hf with hx|hx|⟨hx,i,he⟩
    · have e := innerB_nonneg hb.pd (v+w)
      rw [innerB_add hb.pd] at e
      linarith [neg_le_abs (x - innerB B v w)]
    · have e := innerB_nonneg hb.pd (v-w)
      rw [innerB_sub hb.pd] at e
      linarith [le_abs_self (x - innerB B v w)]
    · have e := innerB_cauchy hb (v-w) i
      rw [innerB_sub hb.pd, Pi.sub_apply, he] at e
      linarith [le_abs_self (x - innerB B v w)]
  rw [det_pair hb.pd] at big ⊢
  rcases le_total (width 7 B w) (width 7 B v) with he|he
  · exact improve hs hd hv hw hc he big
  · rw [mul_comm (width 7 B v)] at big ⊢
    rw [add_comm (width 7 B v)] at hc
    exact improve hs hd hw hv hc he big

variable {A : Matrix (Fin 7) (Fin 7) ℝ}

private theorem structured (hs : 3 ∈ S) (h : Good 7 S A) (big : 409600 ≤ A.det)
    (maximal : ∀ D : Matrix (Fin 7) (Fin 7) ℝ, Good 7 S D → D.det ≤ A.det) : Pattern 7 A := by
  have nf (i j : Fin 7) (hij : i ≠ j) :
      ¬(A i j ≤ -5 ∨ 5 ≤ A i j ∨ (A i j = 3 ∧
        ∃ k, k ≠ i ∧ k ≠ j ∧ (A i k - A j k)^2 = 16)) := by
    let J := {t // t ≠ i}
    let j' : J := ⟨j,hij.symm⟩
    let K := {t // t ≠ j'}
    let e : (Fin 2 ⊕ K) ≃ Fin 7 := (duo K).symm.trans
      (((Equiv.refl Unit).sumCongr (pivot j')).trans (pivot i))
    have e0 : e (.inl 0) = i := rfl
    have e1 : e (.inl 1) = j := rfl
    have ep : Fintype.card (Unit ⊕ K) = 6 := by
      have eq := Fintype.card_congr e
      simp only [Fintype.card_sum, Fintype.card_unit,Fintype.card_fin] at eq ⊢
      omega
    have hg := h.sub e.injective
    have hp := peel_pair hg
    intro bad
    have hf : flaw ((A.submatrix e e) (.inl 0) (.inl 1))
        (fun k => (A.submatrix e e) (.inl 0) (.inr k))
        (fun k => (A.submatrix e e) (.inl 1) (.inr k)) := by
      simp only [flaw,submatrix_apply,e0,e1]
      rcases bad with hl|hl|⟨hl,k,ki,kj,ek⟩
      · exact Or.inl hl
      · exact Or.inr (Or.inl hl)
      · let t : K := ⟨⟨k,ki⟩,fun he => kj (congrArg Subtype.val he)⟩
        exact Or.inr (Or.inr ⟨hl,t,ek⟩)
    have hbig : 409600 ≤ (A.submatrix e e).det := by rwa [det_submatrix_equiv_self]
    rw [hp] at hg hbig
    obtain ⟨D,hd,hgt⟩ := improve_pair hs ep hg hf hbig
    have hm := maximal _ (hd.sub e.symm.injective)
    rw [det_submatrix_equiv_self] at hm
    rw [← hp, det_submatrix_equiv_self] at hgt
    exact (not_lt.mpr hm) hgt
  have small (i j : Fin 7) (ne : i ≠ j) : A i j = -1 ∨ A i j = 3 := by
    rcases (h.entry i j ne).2 with e|e|e|e
    · exact Or.inl e
    · exact Or.inr e
    · exact (nf i j ne (Or.inl e)).elim
    · exact (nf i j ne (Or.inr (Or.inl e))).elim
  let R (i j : Fin 7) : Prop := i = j ∨ A i j = 3
  have rs {i j : Fin 7} (hr : R i j) : R j i := by
    rcases hr with eq|eq
    · exact Or.inl eq.symm
    · exact Or.inr ((h.symm i j).trans eq)
  have rt {i j k : Fin 7} (hij : R i j) (hjk : R j k) : R i k := by
    by_cases hi : i = j
    · exact hi.symm ▸ hjk
    by_cases hj : j = k
    · exact hj ▸ hij
    by_cases hk : i = k
    · exact Or.inl hk
    rcases small i k hk with he|he
    · have h1 := Or.resolve_left hij hi
      have h2 := Or.resolve_left hjk hj
      exact (nf i j hi (Or.inr (Or.inr ⟨h1,k,Ne.symm hk,Ne.symm hj,by rw [he,h2]; norm_num⟩))).elim
    · exact Or.inr he
  let C (i : Fin 7) : Set (Fin 7) := {j | R i j}
  have hC (i : Fin 7) : (C i).Nonempty := ⟨i,Or.inl rfl⟩
  let f (i : Fin 7) := (hC i).some
  have hf (i : Fin 7) : R i (f i) := (hC i).some_mem
  have classify (i j : Fin 7) : f i = f j ↔ R i j := by
    constructor
    · intro eq
      have hi := hf i
      rw [eq] at hi
      exact rt hi (rs (hf j))
    · intro hr
      have eq : C i = C j := Set.ext fun _ =>
        ⟨fun h' => rt (rs hr) h',fun h' => rt hr h'⟩
      unfold f Set.Nonempty.some
      congr 1
      rw [eq]
  refine ⟨f,fun i j => ?_⟩
  by_cases eq : i = j
  · subst j
    simp [h.diag]
    ring
  rcases small i j eq with he|he
  · have ne : f i ≠ f j := fun hh => by
      have := Or.resolve_left ((classify i j).mp hh) eq
      linarith
    simp [eq,ne,he]
  · have hf' : f i = f j := (classify i j).mpr (Or.inr he)
    norm_num [he,eq,hf']


private theorem gram_lt (hs : 3 ∈ S) (hsf : S.Finite) (h : Good 7 S A) :
    A.det < 409600 := by
  classical
  by_contra! big
  let T : Set ℝ := insert 7 S
  have ht : T.Finite := hsf.insert 7
  have hfin : {C : Matrix (Fin 7) (Fin 7) ℝ | Good 7 S C}.Finite := by
    have hw : {f : Fin 7 → ℝ | ∀ i, f i ∈ T}.Finite := Set.Finite.pi' fun _ => ht
    have hy : {f : Fin 7 → Fin 7 → ℝ | ∀ i j, f i j ∈ T}.Finite :=
      Set.Finite.pi' (t := fun _ => {f : Fin 7 → ℝ | ∀ i, f i ∈ T}) fun _ => hw
    apply (hy.image (Matrix.of : (Fin 7 → Fin 7 → ℝ) → Matrix (Fin 7) (Fin 7) ℝ)).subset
    intro C hc
    change Good 7 S C at hc
    refine ⟨fun i j => C i j,?_,rfl⟩
    intro i j
    by_cases he : i = j
    · simp [he,T,hc.diag]
    · exact Set.mem_insert_of_mem _ (hc.entry i j he).1
  obtain ⟨C,hC,hmax⟩ := hfin.toFinset.exists_max_image Matrix.det
    ⟨A,hfin.mem_toFinset.mpr h⟩
  have hg : Good 7 S C := hfin.mem_toFinset.mp hC

  have huge := big.trans (hmax _ (hfin.mem_toFinset.mpr h))
  have pat := structured hs hg huge (fun D hD => hmax D (hfin.mem_toFinset.mpr hD))
  have tests : checked 7 344064 344064 = true := by decide +kernel
  have uniform (k : ℕ) (hk : 0 < k) (he : k ≤ 7) :
      controlled ((7:ℝ)-3) 344064 344064 (balanced 7 k) := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [show (7:ℝ)-3 = ((4:ℕ):ℝ) by norm_num]
    rw [show (344064:ℝ) = ((344064:ℕ):ℝ) by norm_num]
    apply test_sound (u:=4) (W:=344064) (U:=344064) (by decide) le_rfl
    exact List.all_eq_true.mp tests i (List.mem_range.mpr (by omega))
  obtain ⟨L,hl,hsum,hdet⟩ := list_formula (n:=7) (by norm_num) (Fintype.card_fin 7) pat
  have ub : C.det ≤ 344064 := by
    rw [hdet]
    rcases list_control (by decide : 0 < 7) (by norm_num : 0 < (7:ℝ)-3)
        uniform hl hsum with a|a
    · exact a
    · exact a.1.le
  linarith

public theorem upper_7 : UpperBound 7 576 := by
  intro M hM
  by_contra! bad
  have dv : (64:ℤ) ∣ |M.det| := by
    have d : (64:ℤ) ∣ M.det := two_pow_dvd_det (n:=7) (by decide) M hM
    rcases le_total M.det 0 with hh|hh
    · rw [abs_of_nonpos hh]
      exact dvd_neg.mpr d
    · rwa [abs_of_nonneg hh]
  have huge : 640 ≤ |M.det| := by
    obtain ⟨z,hz⟩ := dv
    norm_num at bad
    omega
  have hz : M.det ≠ 0 := fun e => by simp [e] at huge
  have hm : 7%4=3 := by decide
  have hs := hM
  let B := (switched M).map (Int.cast : ℤ → ℝ)
  let A := B * Bᵀ
  have he : A.det = ((M.det^2:ℤ):ℝ) := by
    have em : B.det = ((switched M).det:ℝ) := by
      simpa [B] using ((Int.castRingHom ℝ).map_det (switched M)).symm
    rw [← phase_square M, Int.cast_pow, sq]
    exact (det_mul B Bᵀ).trans (by rw [det_transpose,em])
  have hp : A.PosSemidef := by simpa [A] using posSemidef_self_mul_conjTranspose B
  have ent (i j : Fin 7) : A i j = (corr (switched M) i j : ℝ) := by
    simp [A,B,corr,Matrix.mul_apply]
  let S := insert (3:ℝ) (Set.range fun z : Fin 7 × Fin 7 => A z.1 z.2)
  have hf : S.Finite := (Set.finite_range _).insert _
  have hg : Good 7 S A := by
    refine ⟨hp.posDef_iff_det_ne_zero.mpr ?_, ?_, ?_⟩
    · rw [he]
      exact_mod_cast (pow_ne_zero 2 hz)
    · intro i
      rw [ent,HadamardGap.diagonal (switch_sign hs)]
      simp
    · intro i j _
      refine ⟨Set.mem_insert_of_mem _ ⟨(i,j),rfl⟩,?_⟩
      rw [ent]
      exact phase_three hm hs i j

  have small := gram_lt (Set.mem_insert _ _) hf hg
  rw [he] at small
  have big := pow_le_pow_left₀ (by norm_num) huge 2
  rw [sq_abs] at big
  exact (not_lt.mpr (show (409600:ℝ) ≤ ((M.det ^ 2:ℤ):ℝ) by
    exact_mod_cast (by norm_num at big; exact big : (409600:ℤ) ≤ M.det ^ 2))) small

end
end LeapsInBounds.Proofs.SmallSeven
