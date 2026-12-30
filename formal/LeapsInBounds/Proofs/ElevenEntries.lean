module

public import LeapsInBounds.Proofs.ThirdApply
import all LeapsInBounds.Proofs.HadamardMaxdetUpper

/-!
# The Gram alphabet at order eleven

Adapted from the Third series and SmallSeven. Bound successive minors
of orders 7 through 11 by maximizing over real matrices with the same
allowed entries. Replacing a pair with a large mutual entry improves the
determinant enough to contradict the order-11 bound.
-/
namespace LeapsInBounds.Proofs.ElevenEntries

open Matrix Finset LeapsInBounds.HadamardMaxdet
open LeapsInBounds.Proofs.Third LeapsInBounds.Proofs.HadamardMaxdetUpper
open LeapsInBounds.Proofs.HadamardGap
noncomputable section
set_option maxHeartbeats 1500000

variable {I : Type} [Fintype I] [DecidableEq I] {S : Set ℝ}
  {B : Matrix I I ℝ} {v w : I → ℝ}


private def Cap (S : Set ℝ) (m d : ℕ) := ∀ {T : Type} [Fintype T] [DecidableEq T]
    {M : Matrix T T ℝ}, Fintype.card T = m → Good 11 S M → M.det ≤ (d:ℝ)

private def tight (m d : ℕ) : Bool :=
  (List.range m).all fun i =>
    let s := i+1
    test 8 d d (m-s) (s-m%s) (m%s) (m/s)

private theorem seven : Cap S 7 17000000 := by
  intro T _ _ M size h
  let e := (Fintype.equivFinOfCardEq size).symm
  have he := h.sub e.injective
  have off (i j : Fin 7) (ne : i ≠ j) : 1 ≤ |M.submatrix e e i j| := by
    rcases (he.entry i j ne).2 with u|u|u|u <;>
      linarith [le_abs_self (M.submatrix e e i j),neg_le_abs (M.submatrix e e i j)]
  have a := posSemidef_det_le_of_diag_offdiag (by decide : 1 ≤ 7)
    _ he.pd.posSemidef 11 1 (by norm_num) (by norm_num) he.diag off
  rw [det_submatrix_equiv_self] at a
  norm_num at a ⊢
  exact a

variable {m d D : ℕ}

private theorem improve (prev : Cap S m d) (gap : 8*d ≤ D) (hs : 3 ∈ S) (hd : Fintype.card (Unit ⊕ I) = m)
    (hv : Good 11 S (border 11 B v)) (_hw : Good 11 S (border 11 B w)) {c : ℝ}
    (hc : width 11 B v + width 11 B w - 16 < 2*|c|)
    (he : width 11 B w ≤ width 11 B v)
    (big : (D:ℝ) < B.det * (width 11 B v * width 11 B w - c^2)) :
    ∃ D : Matrix (Fin 2 ⊕ I) (Fin 2 ⊕ I) ℝ, Good 11 S D ∧
      B.det * (width 11 B v * width 11 B w - c^2) < D.det := by
  have hb := (border_tail hv).pd
  have bd := prev hd hv
  rw [det_border hb] at bd
  have gt : 8 < width 11 B v := by
    by_contra! le
    have hl := mul_le_mul_of_nonneg_left (he.trans le) (width_pos hv hb).le
    have hu := mul_le_mul_of_nonneg_left ((sub_le_self _ (sq_nonneg c)).trans hl)
      hb.det_pos.le
    have gap' : 8 * (d:ℝ) ≤ D := by exact_mod_cast gap
    linarith
  have base := mul_nonneg (sub_nonneg.mpr he) (by norm_num : (0:ℝ) ≤ 8)
  have hi := mul_lt_mul_of_pos_right hc (sub_pos.mpr gt)
  have sqn := sq_nonneg (|c| - (width 11 B v - 8))
  rw [sub_sq, sq_abs] at sqn
  refine ⟨_,clone_good (by norm_num : (3:ℝ)<11) hs hv (by linarith),?_⟩
  rw [det_clone hb]
  apply mul_lt_mul_of_pos_left _ hb.det_pos
  linarith

private theorem improve_pair {x : ℝ} (prev : Cap S m d) (gap : 8*d ≤ D) (hs : 3 ∈ S) (hd : Fintype.card (Unit ⊕ I) = m)
    (h : Good 11 S (pair 11 x B v w)) (hf : flaw x v w)
    (big : (D:ℝ) < (pair 11 x B v w).det) :
    ∃ D : Matrix (Fin 2 ⊕ I) (Fin 2 ⊕ I) ℝ, Good 11 S D ∧ (pair 11 x B v w).det < D.det := by
  obtain ⟨hv,hw⟩ := pair_borders h
  have hb := border_tail hv
  have hc : width 11 B v + width 11 B w - 16 < 2 * |x - innerB B v w| := by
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
  rcases le_total (width 11 B w) (width 11 B v) with he|he
  · exact improve prev gap hs hd hv hw hc he big
  · rw [mul_comm (width 11 B v)] at big ⊢
    rw [add_comm (width 11 B v)] at hc
    exact improve prev gap hs hd hw hv hc he big

variable {J : Type} [Fintype J] [DecidableEq J] {A : Matrix J J ℝ}

private theorem structured (prev : Cap S m d) (gap : 8*d ≤ D) (size : Fintype.card J = m+1)
    (hs : 3 ∈ S) (h : Good 11 S A) (big : (D:ℝ) < A.det)
    (maximal : ∀ D : Matrix J J ℝ, Good 11 S D → D.det ≤ A.det) : Pattern 11 A := by
  have nf (i j : J) (hij : i ≠ j) :
      ¬(A i j ≤ -5 ∨ 5 ≤ A i j ∨ (A i j = 3 ∧
        ∃ k, k ≠ i ∧ k ≠ j ∧ (A i k - A j k)^2 = 16)) := by
    let J₀ := {t // t ≠ i}
    let j' : J₀ := ⟨j,hij.symm⟩
    let K := {t // t ≠ j'}
    let e : (Fin 2 ⊕ K) ≃ J := (duo K).symm.trans
      (((Equiv.refl Unit).sumCongr (pivot j')).trans (pivot i))
    have e0 : e (.inl 0) = i := rfl
    have e1 : e (.inl 1) = j := rfl
    have ep : Fintype.card (Unit ⊕ K) = m := by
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
    have hbig : (D:ℝ) < (A.submatrix e e).det := by rwa [det_submatrix_equiv_self]
    rw [hp] at hg hbig
    obtain ⟨D,hd,hgt⟩ := improve_pair prev gap hs ep hg hf hbig
    have hm := maximal _ (hd.sub e.symm.injective)
    rw [det_submatrix_equiv_self] at hm
    rw [← hp, det_submatrix_equiv_self] at hgt
    exact (not_lt.mpr hm) hgt
  have small (i j : J) (ne : i ≠ j) : A i j = -1 ∨ A i j = 3 := by
    rcases (h.entry i j ne).2 with e|e|e|e
    · exact Or.inl e
    · exact Or.inr e
    · exact (nf i j ne (Or.inl e)).elim
    · exact (nf i j ne (Or.inr (Or.inl e))).elim
  let R (i j : J) : Prop := i = j ∨ A i j = 3
  have rs {i j : J} (hr : R i j) : R j i := by
    rcases hr with eq|eq
    · exact Or.inl eq.symm
    · exact Or.inr ((h.symm i j).trans eq)
  have rt {i j k : J} (hij : R i j) (hjk : R j k) : R i k := by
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
  let C (i : J) : Set J := {j | R i j}
  have hC (i : J) : (C i).Nonempty := ⟨i,Or.inl rfl⟩
  let f (i : J) := (hC i).some
  have hf (i : J) : R i (f i) := (hC i).some_mem
  have classify (i j : J) : f i = f j ↔ R i j := by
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


private theorem bound (prev : Cap S m d) (gap : 8*d ≤ D)
    (tests : tight (m+1) D = true) (hs : 3 ∈ S) (hsf : S.Finite) : Cap S (m+1) D := by
  intro J _ _ A size h
  classical
  by_contra! big
  let T : Set ℝ := insert 11 S
  have ht : T.Finite := hsf.insert 11
  have hfin : {C : Matrix J J ℝ | Good 11 S C}.Finite := by
    have hw : {f : J → ℝ | ∀ i, f i ∈ T}.Finite := Set.Finite.pi' fun _ => ht
    have hy : {f : J → J → ℝ | ∀ i j, f i j ∈ T}.Finite :=
      Set.Finite.pi' (t := fun _ => {f : J → ℝ | ∀ i, f i ∈ T}) fun _ => hw
    apply (hy.image (Matrix.of : (J → J → ℝ) → Matrix J J ℝ)).subset
    intro C hc
    change Good 11 S C at hc
    refine ⟨fun i j => C i j,?_,rfl⟩
    intro i j
    by_cases he : i = j
    · simp [he,T,hc.diag]
    · exact Set.mem_insert_of_mem _ (hc.entry i j he).1
  obtain ⟨C,hC,hmax⟩ := hfin.toFinset.exists_max_image Matrix.det
    ⟨A,hfin.mem_toFinset.mpr h⟩
  have hg : Good 11 S C := hfin.mem_toFinset.mp hC

  have huge := big.trans_le (hmax _ (hfin.mem_toFinset.mpr h))
  have pat := structured prev gap size hs hg huge (fun D hD => hmax D (hfin.mem_toFinset.mpr hD))

  have uniform (k : ℕ) (hk : 0 < k) (he : k ≤ m+1) :
      controlled ((11:ℝ)-3) D D (balanced (m+1) k) := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [show (11:ℝ)-3 = ((8:ℕ):ℝ) by norm_num]
    apply test_sound (u:=8) (W:=D) (U:=D) (by decide) le_rfl
    exact List.all_eq_true.mp tests i (List.mem_range.mpr (by omega))
  obtain ⟨b,hb,ha⟩ := det_formula (by norm_num : (3:ℝ) < 11) pat
  let L := univ.toList.map b
  have hl : L.length = m+1 := by simp [L,size]
  have hsum : L.sum = m+1 := by simp [L,sum_map_toList,hb,size]
  have hval : C.det = value ((11:ℝ)-3) L := by
    simp only [value,L,mult,part,List.map_map,prod_map_toList,sum_map_toList,Function.comp_apply,ha]
  rw [hval] at huge
  rcases list_control (Nat.succ_pos m) (by norm_num : 0 < (11:ℝ)-3)
      uniform hl hsum with a|a
  · exact huge.not_ge a
  · exact huge.not_ge a.1.le

private theorem caps (hs : 3 ∈ S) (hf : S.Finite) :
    Cap S 9 1358954496 ∧ Cap S 10 12884901888 ∧ Cap S 11 120259084288 := by
  have a : Cap S 8 143327232 := bound (D:=143327232) seven (by decide) (by decide +kernel) hs hf
  have b : Cap S 9 1358954496 := bound (D:=1358954496) a (by decide) (by decide +kernel) hs hf
  have c : Cap S 10 12884901888 := bound (D:=12884901888) b (by decide) (by decide +kernel) hs hf
  have e : Cap S 11 120259084288 := bound (D:=120259084288) c (by decide) (by decide +kernel) hs hf
  exact ⟨b,c,e⟩

private theorem bad_pair (hs : 3 ∈ S) (hf : S.Finite) (sz : Fintype.card I = 9)
    (hv : Good 11 S (border 11 B v)) {c : ℝ}
    (he : width 11 B w ≤ width 11 B v)
    (hc : width 11 B v + width 11 B w - 12 ≤ 2*|c|)
    (big : 108046319616 ≤ B.det * (width 11 B v * width 11 B w - c^2)) : False := by
  obtain ⟨lo,mid,hi⟩ := caps hs hf
  have hb := border_tail hv
  have d := hb.pd.det_pos
  have b0 := lo sz hb
  have b1 := mid (by rw [Fintype.card_sum,Fintype.card_unit,sz]) hv
  norm_num at b0 b1
  rw [det_border hb.pd] at b1
  have a : 8 < width 11 B v := by
    by_contra! le
    have hl := mul_le_mul_of_nonneg_left (he.trans le) (width_pos hv hb.pd).le
    have hu := mul_le_mul_of_nonneg_left ((sub_le_self _ (sq_nonneg c)).trans hl) d.le
    linarith
  have b2 := hi (by rw [Fintype.card_sum,Fintype.card_fin,sz]) (clone_good (by norm_num) hs hv
    (by linarith))
  rw [det_clone hb.pd] at b2
  norm_num at b2
  have ub : width 11 B v * width 11 B w - c^2 ≤ 12*width 11 B v - 36 := by
    have r := mul_le_mul_of_nonneg_right hc (show 0 ≤ width 11 B v - 6 by linarith)
    have e := sq_nonneg (|c| - (width 11 B v - 6))
    rw [sub_sq,sq_abs] at e
    linarith
  linarith [mul_le_mul_of_nonneg_left ub d.le]

public theorem alphabet (hs : 3 ∈ S) (hf : S.Finite) (size : Fintype.card J = 11)
    (h : Good 11 S A) (big : 108046319616 ≤ A.det) (i j : J) (ne : i ≠ j) :
    A i j = -1 ∨ A i j = 3 := by
  let T := {t // t ≠ i}
  let j' : T := ⟨j,ne.symm⟩
  let K := {t // t ≠ j'}
  let e : (Fin 2 ⊕ K) ≃ J := (duo K).symm.trans
    (((Equiv.refl Unit).sumCongr (pivot j')).trans (pivot i))
  have sz : Fintype.card K = 9 := by
    have eq := Fintype.card_congr e
    rw [Fintype.card_sum,Fintype.card_fin,size] at eq
    omega
  have hg := h.sub e.injective
  have hb : 108046319616 ≤ (A.submatrix e e).det := by rwa [det_submatrix_equiv_self]
  rw [peel_pair hg] at hb hg
  obtain ⟨hv,hw⟩ := pair_borders hg
  have ht := border_tail hv
  let C := (A.submatrix e e).submatrix Sum.inr Sum.inr
  let a := fun k : K => A i (e (.inr k))
  let b := fun k : K => A j (e (.inr k))
  change Good 11 S (border 11 C a) at hv
  change Good 11 S (border 11 C b) at hw
  change Good 11 S C at ht
  change 108046319616 ≤ (pair 11 (A i j) C a b).det at hb
  rw [det_pair ht.pd] at hb
  rcases (h.entry i j ne).2 with x|x|x
  · exact .inl x
  · exact .inr x
  have hc : width 11 C a + width 11 C b - 12 ≤ 2*|A i j-innerB C a b| := by
    unfold width
    rcases x with x|x
    · have q := innerB_nonneg ht.pd (a+b)
      rw [innerB_add ht.pd] at q
      linarith [neg_le_abs (A i j-innerB C a b)]
    · have q := innerB_nonneg ht.pd (a-b)
      rw [innerB_sub ht.pd] at q
      linarith [le_abs_self (A i j-innerB C a b)]
  exfalso
  rcases le_total (width 11 C b) (width 11 C a) with z|z
  · exact bad_pair hs hf sz hv z hc hb
  · rw [mul_comm (width 11 C a)] at hb
    rw [add_comm (width 11 C a)] at hc
    exact bad_pair hs hf sz hw z hc hb


public theorem overall (hs : 3 ∈ S) (hf : S.Finite) (size : Fintype.card J = 11)
    (h : Good 11 S A) : A.det ≤ 120259084288 := by
  have b := (caps hs hf).2.2 size h
  norm_num at b
  exact b


end
end LeapsInBounds.Proofs.ElevenEntries
