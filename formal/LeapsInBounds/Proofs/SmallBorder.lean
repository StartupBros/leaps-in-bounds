module
public import LeapsInBounds.Proofs.ThirdPivot
import Mathlib.Tactic.LinearCombination

/-!
# Bounding a Gram determinant from a principal submatrix

Keep a determinant and an upper bound for its one-step excess above
(n - 1) times the determinant. After one step the excess increases by at
most a factor n - 1. For an all-ones fringe the recursion is exact.
-/
@[expose] public section
noncomputable section
namespace LeapsInBounds.Proofs.SmallBorder

open Matrix Finset LeapsInBounds.Proofs.Third
set_option maxHeartbeats 1200000

variable {N : ℕ} {J : Type} [Fintype J] [DecidableEq J]
  {A : Matrix (Fin N) (Fin N) ℝ} {u : ℝ}

structure Admissible (u : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) : Prop where
  pos : 0 < u
  pd : A.PosDef
  diag : ∀ i, A i i = u + 1
  off : ∀ i j, i ≠ j → 1 ≤ |A i j|

abbrev core (A : Matrix (Fin N) (Fin N) ℝ) (f : J → Fin N) := A.submatrix f f
def add (f : J → Fin N) (i : Fin N) : Unit ⊕ J → Fin N := Sum.elim (fun _ => i) f
def vec (A : Matrix (Fin N) (Fin N) ℝ) (f : J → Fin N) (i : Fin N) := fun j => A i (f j)

omit [Fintype J] [DecidableEq J] in
theorem add_inj {f : J → Fin N} (hf : Function.Injective f)
    {i : Fin N} (hi : i ∉ Set.range f) : Function.Injective (add f i) := by
  rintro (_|a) (_|b) e
  · rfl
  · exact (hi ⟨b,e.symm⟩).elim
  · exact (hi ⟨a,e⟩).elim
  · exact congrArg Sum.inr (hf e)

omit [Fintype J] [DecidableEq J] in
theorem border_eq (h : Admissible u A) (f : J → Fin N) (i : Fin N) :
    core A (add f i) = border (u+1) (core A f) (vec A f i) := by
  ext (_|a) (_|b)
  · exact h.diag i
  · rfl
  · change A (f a) i = A i (f a)
    simpa using h.pd.isHermitian.apply i (f a)
  · rfl

theorem pair_eq (h : Admissible u A) {f : J → Fin N} (hf : Function.Injective f)
    (i j : Fin N) :
    (core A (add (add f i) j)).det = (core A f).det *
      (width (u+1) (core A f) (vec A f j) * width (u+1) (core A f) (vec A f i) -
        (A j i - innerB (core A f) (vec A f j) (vec A f i))^2) := by
  rw [border_eq h, border_eq h]
  have eq : vec A (add f i) j = attach (A j i) (vec A f j) := by ext (_|a) <;> rfl
  rw [eq, ← duo_relabel, det_submatrix_equiv_self, det_pair (h.pd.submatrix hf)]

private theorem step {B : Matrix J J ℝ} (hp : B.PosDef) (hu : 0 < u)
    (v w : J → ℝ) (x : ℝ) (hx : 1 ≤ |x|) {t : ℝ} (ht : 0 ≤ t)
    (hw : 0 < width (u+1) B w)
    (h1 : B.det * width (u+1) B v ≤ u*B.det+t) :
    B.det * (width (u+1) B v * width (u+1) B w - (x - innerB B v w)^2)
      ≤ u*(B.det * width (u+1) B w) + u*t := by
  have hd := hp.det_pos
  have hsq := sq_nonneg (x-innerB B v w)
  rcases le_or_gt (width (u+1) B v) u with a|a
  · have g := mul_le_mul_of_nonneg_right a hw.le
    linarith [mul_le_mul_of_nonneg_left ((sub_le_self _ hsq).trans g) hd.le,
      mul_nonneg hu.le ht]
  rcases le_or_gt (width (u+1) B w) u with b|b
  · have g := mul_le_mul_of_nonneg_left b (sub_nonneg.mpr a.le)
    linarith [mul_le_mul_of_nonneg_left g hd.le,mul_nonneg hd.le hsq,
      mul_le_mul_of_nonneg_left h1 hu.le]
  have bound : width (u+1) B v + width (u+1) B w - 2*u ≤ 2*|x-innerB B v w| := by
    unfold width
    rcases le_total x 0 with hx'|hx'
    · rw [abs_of_nonpos hx'] at hx
      have m := innerB_nonneg hp (v+w)
      rw [innerB_add hp] at m
      linarith [neg_le_abs (x-innerB B v w)]
    · rw [abs_of_nonneg hx'] at hx
      have m := innerB_nonneg hp (v-w)
      rw [innerB_sub hp] at m
      linarith [le_abs_self (x-innerB B v w)]
  have q := pow_le_pow_left₀ (show 0 ≤ width (u+1) B v + width (u+1) B w - 2*u by linarith) bound 2
  rw [mul_pow,sq_abs] at q
  have g : width (u+1) B v * width (u+1) B w - (x-innerB B v w)^2 ≤
      u * (width (u+1) B v + width (u+1) B w - u) := by
    linarith [sq_nonneg (width (u+1) B v - width (u+1) B w)]
  linarith [mul_le_mul_of_nonneg_left g hd.le,mul_le_mul_of_nonneg_left h1 hu.le]

/-- The Boolean index also allows a simultaneous exact evaluation when
all remaining off-diagonal entries are one. -/
def cmp (e : Bool) (x y : ℝ) : Prop := x ≤ y ∧ (e = true → x = y)

theorem completion (h : Admissible u A) (m : ℕ)
    {f : J → Fin N} (hf : Function.Injective f) (size : Fintype.card J + m = N)
    {t : ℝ} (ht : 0 ≤ t) (e : Bool)
    (one : ∀ i, i ∉ Set.range f → cmp e (core A (add f i)).det (u*(core A f).det + t))
    (flat : e = true → ∀ i, i ∉ Set.range f → ∀ j, i ≠ j → A i j = 1) :
    cmp e (u*A.det) (u^m * (u*(core A f).det + m*t)) := by
  induction m generalizing J t with
  | zero =>
    have bij := (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hf,by rw [Fintype.card_fin]; omega⟩
    let a := Equiv.ofBijective f bij
    have eq : (core A f).det = A.det := det_submatrix_equiv_self a A
    simp [eq,cmp]
  | succ m ih =>
    have miss : ∃ i, i ∉ Set.range f := by
      by_contra! contra
      have p := Fintype.card_le_of_surjective f (show Function.Surjective f from contra)
      rw [Fintype.card_fin] at p
      omega
    obtain ⟨i,hi⟩ := miss
    have hfi := add_inj hf hi
    have sm : Fintype.card (Unit ⊕ J) + m = N := by
      rw [Fintype.card_sum,Fintype.card_unit]; omega
    have notin (j) (hj : j ∉ Set.range (add f i)) : j ∉ Set.range f ∧ j ≠ i :=
      ⟨fun ⟨a,ha⟩ => hj ⟨.inr a,ha⟩,fun he => hj ⟨.inl (),he.symm⟩⟩
    have rec1 : ∀ j, j ∉ Set.range (add f i) →
        cmp e (core A (add (add f i) j)).det (u*(core A (add f i)).det + u*t) := by
      intro j hj
      obtain ⟨out,ne⟩ := notin j hj
      have hb : (core A f).PosDef := h.pd.submatrix hf
      have expand (k) : (core A (add f k)).det =
          (core A f).det * width (u+1) (core A f) (vec A f k) := by
        rw [border_eq h,det_border hb]
      have pos (k) (hk : k ∉ Set.range f) : 0 < width (u+1) (core A f) (vec A f k) := by
        have d : 0 < (core A (add f k)).det := (h.pd.submatrix (add_inj hf hk)).det_pos
        rw [expand] at d
        exact pos_of_mul_pos_right d hb.det_pos.le
      have h1 := one j out
      have h2 := one i hi
      rw [expand] at h1 h2
      rw [pair_eq h hf,expand]
      refine ⟨step hb h.pos _ _ _ (h.off j i ne) ht (pos i hi) h1.1,?_⟩
      intro yes
      have eq : vec A f j = vec A f i := by
        ext k
        exact (flat yes _ out _ (fun c => out ⟨k,c.symm⟩)).trans
          (flat yes _ hi _ (fun c => hi ⟨k,c.symm⟩)).symm
      rw [eq,flat yes _ out _ ne]
      have val := h2.2 yes
      unfold width at val ⊢
      linear_combination u * val
    obtain ⟨le,eq⟩ := ih hfi sm (mul_nonneg h.pos.le ht) rec1
      (fun he j hj => flat he j (notin j hj).1)
    have trans (a : ℝ) (ha : (core A (add f i)).det = a) :
        u^m * (u*(core A (add f i)).det + ↑m*(u*t)) =
        u^(m+1) * (a + ↑m*t) := by rw [ha]; ring
    rw [trans _ rfl] at le eq
    rw [Nat.cast_succ]
    refine ⟨le.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg h.pos.le _)),?_⟩
    · linarith [(one i hi).1]
    · intro yes
      rw [eq yes,(one i hi).2 yes]
      ring

end LeapsInBounds.Proofs.SmallBorder
