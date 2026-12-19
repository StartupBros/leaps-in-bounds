module

public import LeapsInBounds.Proofs.BookRamseyMore.GapNorm

@[expose] public section

/-! Consequences of the identity. Equality forces a one-sided, two-point
degree distribution. The positive side is necessarily regular. -/
namespace LeapsInBounds.Proofs.BookRamseyMore.Gap.System
open Finset
variable {N : ℕ} (G : System N)
set_option maxHeartbeats 1200000

theorem lower : 0 ≤ G.Y-G.X := by
  rw [Y,X,←sum_sub_distrib]
  exact sum_nonneg fun i _ => by linarith only [consecutive (G.x i)]

theorem upper : 0 ≤ G.Y+G.X := by
  rw [Y,X,←sum_add_distrib]
  exact sum_nonneg fun i _ => by linarith only [consecutive' (G.x i)]

theorem price_terms i :
    0 ≤ 7*G.x i^2*(G.x i^2-1) ∧
    0 ≤ 2*G.b i*G.x i*(G.x i+1) ∧
    0 ≤ (G.b i+2*G.x i*(G.x i-1))*G.c i := by
  refine ⟨?_,?_,?_⟩
  · rw [mul_assoc]
    exact mul_nonneg (by decide) (consecutive _)
  · rw [mul_assoc]
    exact mul_nonneg (mul_nonneg (by decide) (G.b_nn _)) (consecutive' _)
  rw [mul_assoc 2]
  exact mul_nonneg (add_nonneg (G.b_nn _) (mul_nonneg (by decide) (consecutive _))) (G.c_nn _)

theorem price_nn i : 0 ≤ G.price i := by
  obtain ⟨a,b,c⟩ := G.price_terms i
  exact add_nonneg (add_nonneg a b) c

theorem delta_nn i j : 0 ≤ G.D i j*(G.x i-G.x j)^2 :=
  mul_nonneg (G.nn _ _) (sq_nonneg _)

theorem tight :
    (G.Y-G.X)*(G.Y+G.X) = 0 ∧ (∀ i, G.price i = 0) ∧
    ∀ i j, G.D i j*(G.x i-G.x j)^2 = 0 := by
  have a := mul_nonneg G.lower G.upper
  have b : 0 ≤ ∑ i, G.price i := sum_nonneg fun _ _ => G.price_nn _
  have p i : 0 ≤ ∑ j, G.D i j*(G.x i-G.x j)^2 := sum_nonneg fun _ _ => G.delta_nn _ _
  have u := sum_nonneg (s:=univ) (fun i _ => p i)
  have e := G.identity
  refine ⟨by omega,fun i => ?_,fun i j => ?_⟩
  · exact (sum_eq_zero_iff_of_nonneg (fun i _ => G.price_nn i)).mp (by omega) i (mem_univ i)
  have hi := (sum_eq_zero_iff_of_nonneg (fun i _ => p i)).mp (by omega) i (mem_univ i)
  exact (sum_eq_zero_iff_of_nonneg (fun j _ => G.delta_nn i j)).mp hi j (mem_univ j)

theorem distinct {i j} (ne : G.x i ≠ G.x j) : G.D i j = 0 := by
  exact (mul_eq_zero.mp (G.tight.2.2 i j)).resolve_right (pow_ne_zero _ (sub_ne_zero.mpr ne))

theorem clean {i} (hi : G.b i = 0) (j) : G.D i j = 0 :=
  (sum_eq_zero_iff_of_nonneg (fun j _ => G.nn i j)).mp hi j (mem_univ j)

theorem active {i} (h : 0 < G.b i ∨ G.x i = -1) : G.c i = 0 := by
  obtain ⟨a,b,c⟩ := G.price_terms i
  have z := G.tight.2.1 i
  unfold price at z
  have e : 0 < G.b i+2*G.x i*(G.x i-1) := by
    rcases h with h|h
    · linarith [consecutive (G.x i)]
    rw [h]
    linarith [G.b_nn i]
  exact (mul_eq_zero.mp (show (G.b i+2*G.x i*(G.x i-1))*G.c i = 0 by omega)).resolve_left e.ne'

theorem high {i} (p : G.x i = 1) : G.b i = 0 := by
  obtain ⟨a,b,c⟩ := G.price_terms i
  have z := G.tight.2.1 i
  unfold price at z
  have zz : 2*G.b i*G.x i*(G.x i+1)=0 := by omega
  rw [p] at zz
  linarith

theorem sides : (∀ i, G.x i = 0 ∨ G.x i = 1) ∨ (∀ i, G.x i = 0 ∨ G.x i = -1) := by
  rcases mul_eq_zero.mp G.tight.1 with h|h
  · left
    have eq : ∑ i, G.x i*(G.x i-1) = 0 := by
      simpa only [mul_sub,mul_one,←pow_two,sum_sub_distrib,Y,X] using (show G.Y-G.X = 0 from h)
    intro i
    have p := (sum_eq_zero_iff_of_nonneg (fun i _ => consecutive (G.x i))).mp eq i (mem_univ i)
    rcases mul_eq_zero.mp p with a|a <;> omega
  right
  have eq : ∑ i, G.x i*(G.x i+1) = 0 := by
    simpa only [mul_add,mul_one,←pow_two,sum_add_distrib,Y,X] using (show G.Y+G.X = 0 from h)
  intro i
  have p := (sum_eq_zero_iff_of_nonneg (fun i _ => consecutive' (G.x i))).mp eq i (mem_univ i)
  rcases mul_eq_zero.mp p with a|a <;> omega

theorem commute (i j) :
    (∑ k, G.M i k * G.D k j) - (∑ k, G.D i k * G.M k j) =
      G.x i-G.x j+G.M i j*((G.x j^2+2*G.x j)-(G.x i^2+2*G.x i)) := by
  have cube : (∑ k, G.M i k*(∑ l, G.M k l * G.M l j)) =
      ∑ k, (∑ l, G.M i l*G.M l k)*G.M k j := by
    simp only [mul_sum,sum_mul,mul_assoc]
    rw [sum_comm]
  simp only [G.square] at cube
  have left k : G.M i k * ((if k=j then (N:ℤ)+4+4*(G.x k^2+2*G.x k) else 0)-1-4*G.D k j) =
      (if k=j then G.M i j*((N:ℤ)+4+4*(G.x j^2+2*G.x j)) else 0) - G.M i k -
        4*(G.M i k*G.D k j) := by
    by_cases a : k=j <;> simp [a] <;> ring
  have right k : ((if i=k then (N:ℤ)+4+4*(G.x i^2+2*G.x i) else 0)-1-4*G.D i k)*G.M k j =
      (if i=k then G.M i j*((N:ℤ)+4+4*(G.x i^2+2*G.x i)) else 0) - G.M k j -
        4*(G.D i k*G.M k j) := by
    by_cases a : i=k
    · subst k; simp; ring
    simp [a]; ring
  simp only [left,right,sum_sub_distrib,sum_ite_eq,sum_ite_eq',mem_univ,ite_true,
    G.col,G.row,←mul_sum] at cube
  linarith only [cube]

theorem nonneg_case (side : ∀ i, G.x i = 0 ∨ G.x i = 1) {j} (hj : G.x j = 1) :
    ∀ i, G.x i = 1 := by
  have hbj := G.high hj
  have across i (hi : G.x i = 0) : G.M j i = 1 := by
    have diff : j ≠ i := by intro eq; subst i; omega
    have nz : 0 < G.b i := by
      by_contra! bad
      have hi' : G.b i = 0 := le_antisymm bad (G.b_nn _)
      have left k : G.D k j = 0 := (G.ds _ _).trans (G.clean hbj _)
      have a := G.commute i j
      simp only [G.clean hi',left,mul_zero,zero_mul,sum_const_zero,hi,hj] at a
      norm_num at a
      omega
    rw [G.ms]
    exact (G.sign_eq (G.active (Or.inl nz)) diff.symm (by omega : G.x j ≠ 0)).trans hj
  have nn i : 0 ≤ G.M j i-G.M j i*G.x i := by
    rcases side i with h|h
    · rw [across i h,h];decide
    simp [h]
  have eq : ∑ i, (G.M j i-G.M j i*G.x i) = 0 := by
    rw [sum_sub_distrib,G.row]
    change -4*G.x j - G.mx j = 0
    rw [G.row_square,hbj,hj];decide
  intro i
  rcases side i with h|h
  · have a := (sum_eq_zero_iff_of_nonneg (fun i _ => nn i)).mp eq i (mem_univ i)
    rw [across i h,h] at a
    contradiction
  exact h

theorem classify : (∀ i, G.x i = 1) ∨ (∀ i, G.x i = 0 ∨ G.x i = -1) := by
  rcases G.sides with hi|hi
  · by_cases p : ∃ i, G.x i = 1
    · obtain ⟨j,hj⟩ := p
      exact Or.inl (G.nonneg_case hi hj)
    push Not at p
    exact Or.inr fun i => Or.inl ((hi i).resolve_right (p i))
  exact Or.inr hi

end LeapsInBounds.Proofs.BookRamseyMore.Gap.System
