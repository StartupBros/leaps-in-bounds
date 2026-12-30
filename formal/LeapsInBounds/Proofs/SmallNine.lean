module

public import LeapsInBounds.Proofs.SmallBorder
public import LeapsInBounds.Proofs.ThirdApply
import all LeapsInBounds.Proofs.HadamardMaxdetUpper

/-!
# Order nine

After switching, mark the off-diagonal correlations different from 1.
Completion from a submatrix on two, three or four vertices rules out a
large entry and then any two marked edges. The all-ones fringe in the
remaining cases gives two explicit nonsquares.
-/
namespace LeapsInBounds.Proofs.SmallNine

open Matrix Finset LeapsInBounds.HadamardMaxdet
open LeapsInBounds.Proofs.Third LeapsInBounds.Proofs.HadamardMaxdetUpper
open LeapsInBounds.Proofs.HadamardGap LeapsInBounds.Proofs.SmallBorder
noncomputable section
set_option maxHeartbeats 1800000

private abbrev Idx := Fin 9
private abbrev Gram := Matrix Idx Idx ℝ

variable {A : Gram} {k : ℕ}

private def Candidate (A : Gram) : Prop :=
  Admissible 8 A ∧ 205520896 < A.det ∧
    ∀ i j, i ≠ j → A i j = 1 ∨ A i j = -3 ∨ A i j = 5 ∨ 6 ≤ |A i j|

private theorem Candidate.pd (h : Candidate A) : A.PosDef := h.1.pd

private theorem Candidate.sym (h : Candidate A) (i j) : A j i = A i j := by
  simpa using h.pd.isHermitian.apply i j

private theorem Candidate.nine (h : Candidate A) (i) : A i i = 9 := by
  rw [h.1.diag]; norm_num

private theorem ones {B : Matrix (Fin k) (Fin k) ℝ} (hp : B.PosDef)
    (v : Fin k → ℝ) (hv : ∀ a, v a = 1) :
    (k:ℝ)^2 ≤ (∑ i, ∑ j, B i j) * innerB B v v := by
  have p := hp.star_dotProduct_mulVec_mul_le v (B⁻¹ *ᵥ v)
  have e : B *ᵥ (B⁻¹ *ᵥ v) = v := by
    rw [mulVec_mulVec, mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hp.det_pos.ne'), one_mulVec]
  rw [e] at p
  simp only [star_trivial, dotProduct_comm (B⁻¹ *ᵥ v)] at p
  have ea : v ⬝ᵥ v = k := by simp [dotProduct,hv]
  have eb : v ⬝ᵥ (B *ᵥ v) = ∑ i, ∑ j, B i j := by simp [dotProduct,mulVec,hv]
  simpa only [star_trivial, ea, eb, innerB, pow_two] using p

/-- Cauchy with the all-ones vector, or with a single coordinate if
there is a large cross entry, bounds the next Schur complement. -/
private theorem exclude (h : Candidate A) (f : Fin k → Idx) (hf : Function.Injective f)
    (hk : 0 < k) (m : ℕ) (size : k + m = 9) (d r : ℝ)
    (hd : (core A f).det ≤ d) (hr' : r ≤ 1)
    (hs : (∑ i, ∑ j, core A f i j) * r ≤ (k:ℝ)^2)
    (limit : 8^m * (8*d + m*(d*(1-r))) ≤ 8*205520896) : False := by
  have hp : (core A f).PosDef := h.pd.submatrix hf
  have ht := mul_nonneg (hp.det_pos.le.trans hd) (sub_nonneg.mpr hr')
  have one (i) (hi : i ∉ Set.range f) : cmp false (core A (SmallBorder.add f i)).det
      (8*(core A f).det + d*(1-r)) := by
    let B := core A f
    let v := vec A f i
    have he : r ≤ innerB B v v := by
      by_cases all : ∀ a, v a = 1
      · have aux := ones hp v all
        have nonneg := innerB_nonneg hp v
        by_contra! bad
        have pos : 0 < ∑ a, ∑ b, B a b := by
          by_contra! hneg
          have p : 0 < (k:ℝ)^2 := by positivity
          exact p.not_ge (aux.trans (mul_nonpos_of_nonpos_of_nonneg hneg nonneg))
        exact (not_lt.mpr (hs.trans aux)) (mul_lt_mul_of_pos_left bad pos)
      · push Not at all
        obtain ⟨a,ha⟩ := all
        have ge : 3 ≤ |v a| := by
          rcases h.2.2 i (f a) (fun e => hi ⟨a,e.symm⟩) with e|e|e|e
          · exact (ha e).elim
          · norm_num [v,SmallBorder.vec,e]
          · norm_num [v,SmallBorder.vec,e]
          · exact le_trans (by norm_num) e
        have p := hp.star_dotProduct_mulVec_mul_le (Pi.single a 1) (B⁻¹ *ᵥ v)
        have e : B *ᵥ (B⁻¹ *ᵥ v) = v := by
          rw [mulVec_mulVec, mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hp.det_pos.ne'), one_mulVec]
        rw [e] at p
        have aux : v a ^ 2 ≤ 9 * innerB B v v := by
          simpa [innerB, pow_two, mulVec_single, h.nine, dotProduct_comm (B⁻¹ *ᵥ v)] using p
        have g := pow_le_pow_left₀ (by norm_num) ge 2
        rw [sq_abs] at g
        linarith
    rw [border_eq h.1,det_border hp]
    refine ⟨?_,by simp⟩
    change B.det * (8+1-innerB B v v) ≤ 8*B.det + d*(1-r)
    linarith [mul_le_mul_of_nonneg_left he hp.det_pos.le,
      mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr hr')]
  have q := (completion h.1 m hf (by simpa using size) ht false one (by simp)).1
  have b := mul_le_mul_of_nonneg_left hd (show (0:ℝ) ≤ 8^m * 8 by positivity)
  linarith [h.2.1]

private theorem inj2 {i j : Idx} (ne : i ≠ j) : Function.Injective ![i,j] := by
  intro a b
  fin_cases a <;> fin_cases b <;> simp [ne,ne.symm]

private theorem entries (h : Candidate A) (i j) (ne : i ≠ j) :
    A i j = 1 ∨ A i j = -3 := by
  rcases h.2.2 i j ne with e|e|e
  · exact .inl e
  · exact .inr e
  exfalso
  have det : (core A ![i,j]).det = 81 - A i j ^ 2 := by
    rw [det_fin_two]
    simp [core,h.nine,h.sym i j]; ring
  rcases e with e|e
  · refine exclude h ![i,j] (inj2 ne) (by decide) 7 rfl 56 (1/7)
      ?_ (by norm_num) ?_ (by norm_num)
    · have g := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 5) (show 5 ≤ |A i j| by rw [e]; norm_num) 2
      rw [sq_abs] at g
      linarith
    · norm_num [core,Fin.sum_univ_succ,h.nine,h.sym i j]
      linarith
  · refine exclude h ![i,j] (inj2 ne) (by decide) 7 rfl 45 0
      ?_ (by norm_num) (by norm_num) (by norm_num)
    have g := pow_le_pow_left₀ (by norm_num) e 2
    rw [sq_abs] at g
    linarith

private theorem unique (h : Candidate A) (i j l : Idx) (ij : i ≠ j) (il : i ≠ l)
    (e : A i j = -3) (g : A i l = -3) : j = l := by
  by_contra jl
  have inj : Function.Injective ![i,j,l] := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [ij,ij.symm,il,il.symm,jl,Ne.symm jl]
  have z := (h.sym i j).trans e
  have w := (h.sym i l).trans g
  have val (a b) (eq : A j l = a) (eq' : A l j = b) :
      core A ![i,j,l] = !![9,-3,-3; -3,9,a; -3,b,9] := by
    ext x y
    fin_cases x <;> fin_cases y <;> simp [core,h.nine,e,g,z,w,eq,eq']
  refine exclude h _ inj (by decide) 6 rfl 576 (9/17)
    ?_ (by norm_num) ?_ (by norm_num)
  · rcases entries h j l jl with t|t <;> rw [val _ _ t ((h.sym j l).trans t)] <;>
      norm_num [det_fin_three]
  · rcases entries h j l jl with t|t <;> rw [val _ _ t ((h.sym j l).trans t)] <;>
      norm_num [Fin.sum_univ_succ]

private theorem fringe (h : Candidate A) (i j : Idx) (ij : i ≠ j)
    (a : A i j = -3) (k : Idx) (ik : i ≠ k) (jk : j ≠ k)
    (l : Idx) (kl : k ≠ l) : A k l = 1 := by
  have cross (x y z : Idx) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
      (eq : A x y = -3) : A x z = 1 :=
    (entries h _ _ xz).resolve_right (fun g => yz (unique h _ _ _ xy xz eq g))
  have b := (h.sym i j).trans a
  have c := cross i j k ij ik jk a
  have d := cross j i k ij.symm jk ik b
  rcases entries h k l kl with e|e
  · exact e
  exfalso
  have il : i ≠ l := fun eq => by subst l; linarith [h.sym i k]
  have jl : j ≠ l := fun eq => by subst l; linarith [h.sym j k]
  have inj : Function.Injective ![i,j,k,l] := by
    intro x y
    fin_cases x <;> fin_cases y <;>
      simp [ij,ij.symm,ik,ik.symm,il,il.symm,jk,jk.symm,jl,jl.symm,kl,kl.symm]
  have p := cross i j l ij il jl a
  have q := cross j i l ij.symm jl il b
  have val : core A ![i,j,k,l] =
      !![9,-3,1,1; -3,9,1,1; 1,1,9,-3; 1,1,-3,9] := by
    ext x y
    fin_cases x <;> fin_cases y <;>
      simp [core,h.nine,a,b,c,d,e,p,q,h.sym i k,h.sym i l,h.sym j k,h.sym j l,h.sym k l]
  refine exclude h _ inj (by decide) 5 rfl 4608 (1/2)
    ?_ (by norm_num) ?_ (by norm_num)
  · rw [val,det_succ_row_zero]
    norm_num [Fin.sum_univ_succ,det_fin_three,Fin.succAbove_zero,
      show (1 : Fin 4).succAbove 2 = 3 by decide,
      show (2 : Fin 4).succAbove 2 = 3 by decide,
      show (3 : Fin 4).succAbove 2 = 2 by decide]
  · rw [val]
    norm_num [Fin.sum_univ_succ]

private theorem last (h : Candidate A) (i j : Idx) (ij : i ≠ j)
    (flat : ∀ k, i ≠ k → j ≠ k → ∀ l, k ≠ l → A k l = 1) :
    A.det = 285212672 ∨ A.det = 239075328 := by
  let f := ![i,j]
  let B := core A f
  let x := A i j
  have hp : B.PosDef := h.pd.submatrix (inj2 ij)
  have entry := entries h i j ij
  have hd : B.det = 81-x^2 := by
    rw [det_fin_two]
    simp [B,f,x,h.nine,h.sym i j]; ring
  have ext (k : Idx) (hk : k ∉ Set.range f) := flat k
    (fun g => hk ⟨0,g⟩) (fun g => hk ⟨1,g⟩)
  let t := (81 - x^2) * (1 - 2/(9+x))
  have ht : 0 ≤ t := by
    rcases entry with a|a <;> norm_num [t,x,a]
  have one (k) (hk : k ∉ Set.range f) : cmp true (core A (SmallBorder.add f k)).det
      (8*(core A f).det + t) := by
    let v := SmallBorder.vec A f k
    let w : Fin 2 → ℝ := fun _ => 1/(9+x)
    have hv (a) : v a = 1 := ext k hk _ (fun eq => hk ⟨a,eq.symm⟩)
    have bw : B *ᵥ w = v := by
      ext a
      rw [hv]
      fin_cases a <;> rcases entry with e|e <;>
        norm_num [mulVec,dotProduct,Fin.sum_univ_succ,B,w,f,core,x,h.nine,h.sym i j,e]
    have inv : B⁻¹ *ᵥ v = w := by
      rw [← bw,mulVec_mulVec,nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hp.det_pos.ne'),one_mulVec]
    rw [border_eq h.1,det_border hp]
    have val : B.det * (8+1-v ⬝ᵥ (B⁻¹ *ᵥ v)) = 8*B.det + t := by
      rw [inv,hd]
      simp [dotProduct,hv,w,t]; ring
    exact ⟨val.le,fun _ => val⟩
  have r := (completion h.1 7 (f:=f) (inj2 ij) (by decide) ht true one
    (fun _ => ext)).2 rfl
  change 8 * A.det = 8^7 * (8 * B.det + (↑(7:ℕ):ℝ) * t) at r
  rw [hd] at r
  rcases entry with e|e
  · left; norm_num [t,x,e] at r; linarith
  · right; norm_num [t,x,e] at r; linarith

private theorem alternatives (h : Candidate A) :
    A.det = 285212672 ∨ A.det = 239075328 := by
  by_cases edge : ∃ i j, i ≠ j ∧ A i j = -3
  · obtain ⟨i,j,ij,a⟩ := edge
    exact last h i j ij (fringe h i j ij a)
  · exact last h 0 1 (by decide) (fun k _ _ l kl =>
      (entries h k l kl).resolve_right (fun e => edge ⟨k,l,kl,e⟩))

private theorem gap (x a b : ℤ) (h1 : a^2 < b) (h2 : b < (a+1)^2) (ha : 0 ≤ a)
    (e : x^2 = b) : False := by
  rw [← sq_abs x] at e
  rcases le_or_gt |x| a with h|h
  · exact h1.not_ge (e ▸ pow_le_pow_left₀ (abs_nonneg x) h 2)
  · have g := pow_le_pow_left₀ (show 0 ≤ a+1 by omega) (show a+1 ≤ |x| by omega) 2
    linarith

public theorem upper_9 : UpperBound 9 14336 := by
  intro M hM
  by_contra! bad
  norm_num at bad
  have hz : M.det ≠ 0 := fun e => by simp [e] at bad
  let B := (switched M).map (Int.cast : ℤ → ℝ)
  let A := B * Bᵀ
  have he : A.det = ((M.det^2:ℤ):ℝ) := by
    have em : B.det = ((switched M).det:ℝ) := by
      simpa [B] using ((Int.castRingHom ℝ).map_det (switched M)).symm
    rw [← phase_square M, Int.cast_pow, sq]
    exact (det_mul B Bᵀ).trans (by rw [det_transpose,em])
  have hp : A.PosSemidef := by simpa [A] using posSemidef_self_mul_conjTranspose B
  have ent (i j : Fin 9) : A i j = (corr (switched M) i j : ℝ) := by
    simp [A,B,corr,Matrix.mul_apply]
  have cls (i j : Idx) (ij : i ≠ j) :
      A i j = 1 ∨ A i j = -3 ∨ A i j = 5 ∨ 6 ≤ |A i j| := by
    have hm := (switch_normal (by decide : 9%4=1) hM).row i j
    unfold err at hm
    rw [ite_eq_right ij] at hm
    rw [ent]
    have c : corr (switched M) i j = 1 ∨ corr (switched M) i j = -3 ∨
        corr (switched M) i j = 5 ∨ 6 ≤ |corr (switched M) i j| := by
      have a := le_abs_self (corr (switched M) i j)
      have b := neg_le_abs (corr (switched M) i j)
      omega
    exact_mod_cast c
  have h : Candidate A := by
    refine ⟨⟨by norm_num,hp.posDef_iff_det_ne_zero.mpr ?_,?_,?_⟩,?_,cls⟩
    · rw [he]
      exact_mod_cast pow_ne_zero 2 hz
    · intro i
      rw [ent,HadamardGap.diagonal (switch_sign hM)]
      norm_num
    · intro i j ij
      rcases cls _ _ ij with a|a|a|a <;> first | linarith | norm_num [a]
    · rw [he]
      have p := pow_lt_pow_left₀ bad (by norm_num) (by decide : 2 ≠ 0)
      rw [sq_abs] at p
      norm_num at p
      exact_mod_cast p
  rcases alternatives h with a|a <;> rw [he] at a
  · exact gap M.det 16888 285212672 (by decide) (by decide) (by decide) (by exact_mod_cast a)
  · exact gap M.det 15462 239075328 (by decide) (by decide) (by decide) (by exact_mod_cast a)

end
end LeapsInBounds.Proofs.SmallNine
