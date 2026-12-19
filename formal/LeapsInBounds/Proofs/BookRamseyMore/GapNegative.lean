module

public import LeapsInBounds.Proofs.BookRamseyMore.GapClean

@[expose] public section

/-! Decompose the one-sided case by the deficient rows at zero deviation. -/
open Finset
namespace LeapsInBounds.Proofs.BookRamseyMore.Gap.System
set_option maxHeartbeats 1400000
variable {N : ℕ} (G : System N)

def lows := ∀ i, G.x i = 0 ∨ G.x i = -1
abbrev thin (i : Fin N) : Prop := G.x i = 0 ∧ 0 < G.b i
abbrev T := {i // G.thin i}
def t := (Fintype.card G.T : ℤ)
def y (i : Fin N) : ℤ := if G.thin i then 1 else 0

theorem y_yes {i} (hi : G.thin i) : G.y i = 1 := ite_eq_left hi
theorem y_no {i} (hi : ¬G.thin i) : G.y i = 0 := ite_eq_right hi
theorem y_zero {i} (hi : G.x i = -1) : G.y i = 0 := G.y_no (by unfold thin;omega)
theorem takeT (f : Fin N → ℤ) : ∑ j : G.T, f j = ∑ j, f j * G.y j := by
  rw [←sum_subtype (s:=univ.filter G.thin) (p:=G.thin) (by simp),sum_filter]
  exact sum_congr rfl fun j _ => by simp [y,mul_ite]

theorem sum_y : ∑ i, G.y i = G.t := by
  simpa [t] using (G.takeT fun _ => 1).symm

theorem Y_nn : 0 ≤ G.Y := sum_nonneg fun _ _ => sq_nonneg _
theorem d_pos : 0 < G.Y+1 := by have := G.Y_nn;omega
theorem x_rel (lo : G.lows) : G.X = -G.Y := by
  rw [X,Y,←sum_neg_distrib]
  exact sum_congr rfl fun i _ => by rcases lo i with h|h <;> rw [h] <;> decide

theorem b_low {i} (hi : G.x i = -1) : G.b i = G.Y-1 := by
  have hc := G.active (Or.inr hi)
  rw [c,hi] at hc
  linarith

theorem b_mid {i} (hi : G.thin i) : G.b i = G.Y+1 := by
  have hc := G.active (Or.inl hi.2)
  rw [c,hi.1] at hc
  linarith

theorem b_val (lo : G.lows) (i) :
    G.b i = -(G.Y-1)*G.x i+(G.Y+1)*G.y i := by
  rcases lo i with h|h
  · by_cases hy : G.thin i
    · rw [G.b_mid hy,h,G.y_yes hy];ring
    have zero : G.b i = 0 := le_antisymm (le_of_not_gt (fun a => hy ⟨h,a⟩)) (G.b_nn i)
    rw [zero,h,G.y_no hy];ring
  rw [G.b_low h,h,G.y_zero h];ring

theorem total (lo : G.lows) : (N:ℤ) = G.Y*(G.Y+4)+(G.Y+1)*G.t := by
  have s := G.b_sum
  rw [sum_congr rfl (fun i _ => G.b_val lo i),sum_add_distrib,←mul_sum,←mul_sum,G.sum_y,
    show (∑ i,G.x i)=G.X from rfl,G.x_rel lo] at s
  linarith

theorem mx_neg (lo : G.lows) (i) :
    G.mx i = -1-G.Y*G.x i+(G.Y+1)*G.y i := by
  rw [G.row_square,G.b_val lo]
  rcases lo i with e|e <;> rw [e] <;> ring

theorem dx_neg (lo : G.lows) (i) : G.dx i = (G.Y-1)*G.x i := by
  have eq j : G.D i j*G.x j = G.D i j*G.x i := by
    by_cases h : G.x i = G.x j
    · rw [h]
    rw [G.distinct h,zero_mul,zero_mul]
  unfold dx
  rw [sum_congr rfl (fun j _ => eq j),←sum_mul]
  change G.b i * G.x i = _
  rcases lo i with h|h
  · simp [h]
  rw [G.b_low h]

theorem my (lo : G.lows) (i) : ∑ j : G.T, G.M i j = G.t*G.x i + G.Y*G.y i := by
  rw [G.takeT (G.M i)]
  have e := G.square_action i
  have term j : G.M i j*G.mx j =
      -G.M i j-G.Y*(G.M i j*G.x j)+(G.Y+1)*(G.M i j*G.y j) := by
    rw [G.mx_neg lo]; ring
  rw [sum_congr rfl (fun j _ => term j),sum_add_distrib,sum_sub_distrib,sum_neg_distrib,
    ←mul_sum,←mul_sum,G.row,show (∑ j,G.M i j*G.x j)=G.mx i from rfl,G.mx_neg lo,
    G.dx_neg lo,G.x_rel lo,G.total lo] at e
  apply mul_left_cancel₀ G.d_pos.ne'
  rcases lo i with h|h <;> rw [h] at e ⊢ <;> linarith only [e]

theorem on_T (lo : G.lows) {j} (hj : G.thin j) {k} (hk : ¬G.thin k) : G.D k j = 0 := by
  rcases lo k with p|p
  · have hb : G.b k = 0 := le_antisymm (le_of_not_gt (fun a => hk ⟨p,a⟩)) (G.b_nn _)
    exact G.clean hb _
  exact G.distinct (by rw [p,hj.1];decide)

theorem vanish {f : Fin N → ℤ} (z : ∀ i, ¬G.thin i → f i = 0) :
    ∑ i : G.T, f i = ∑ i, f i := by
  rw [G.takeT]
  exact sum_congr rfl fun i _ => by
    by_cases a : G.thin i
    · rw [G.y_yes a,mul_one]
    rw [z _ a,zero_mul]

theorem to_low {i j} (hi : G.thin i) (hj : G.x j = -1) : G.M i j = -1 := by
  have ne : i ≠ j := by intro eq; subst i; have := hi.1;omega
  exact (G.sign_eq (G.active (Or.inl hi.2)) ne (by omega : G.x j ≠ 0)).trans hj

theorem low_clique {i j} (hi : G.x i = -1) (hj : G.x j = -1) (ne : i ≠ j) :
    G.M i j = -1 :=
  (G.sign_eq (G.active (Or.inr hi)) ne (by omega : G.x j ≠ 0)).trans hj

end LeapsInBounds.Proofs.BookRamseyMore.Gap.System
