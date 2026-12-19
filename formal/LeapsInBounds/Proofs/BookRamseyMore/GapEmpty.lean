module

public import LeapsInBounds.Proofs.BookRamseyMore.GapNegative

@[expose] public section

/-! If there is no positive deficit at zero deviation, all deficits
are determined by the support of the deviations. -/
open Finset
namespace LeapsInBounds.Proofs.BookRamseyMore.Gap.System
set_option maxHeartbeats 1400000
variable {N : ℕ} (G : System N)

def W (i j) := G.D i j - (if i=j then G.x i else 0) - G.x i * G.x j

theorem noT (empty : G.t = 0) (i) : ¬G.thin i := by
  intro hi
  have e : 0 < Fintype.card G.T := Fintype.card_pos_iff.mpr ⟨⟨i,hi⟩⟩
  unfold t at empty
  omega

theorem clean_zero (empty : G.t = 0) {i} (hi : G.x i = 0) : G.b i = 0 :=
  le_antisymm (le_of_not_gt fun h => G.noT empty _ ⟨hi,h⟩) (G.b_nn i)

theorem Wdiag (lo : G.lows) (i) : G.W i i = 0 := by
  rcases lo i with p|p <;> simp [W,G.zero,p]

theorem Wclean (empty : G.t = 0) {i} (hi : G.x i = 0) (j) : G.W i j = 0 := by
  simp [W,G.clean (G.clean_zero empty hi),hi]

theorem Wsymm (i j) : G.W i j = G.W j i := by
  by_cases a : i=j
  · subst j;rfl
  rw [W,W,G.ds,ite_eq_right a,ite_eq_right (Ne.symm a),mul_comm]

theorem Wcol (lo : G.lows) (empty : G.t = 0) (j) : ∑ i, G.W i j = 0 := by
  rw [sum_congr rfl fun i _ => G.Wsymm i j]
  unfold W
  simp only [sum_sub_distrib,sum_ite_eq,mem_univ,ite_true,←mul_sum,
    show (∑ i,G.D j i)=G.b j from rfl,show (∑ i,G.x i)=G.X from rfl,G.x_rel lo,
    G.b_val lo,G.y_no (G.noT empty j)]
  ring

theorem MW (lo : G.lows) (empty : G.t = 0) (i j) :
    ∑ k, G.M i k * G.W k j = G.W i j := by
  rcases lo i with e|e
  · have clean := G.clean_zero empty e
    have s := G.commute i j
    have ex : G.x j ^2 + 2*G.x j = G.x j := by
      rcases lo j with p|p <;> rw [p] <;> decide
    simp only [G.clean clean,zero_mul,sum_const_zero,sub_zero,e,ex] at s
    have mat k : G.M i k*G.W k j = G.M i k*G.D k j -
        (if k=j then G.M i j*G.x j else 0) - (G.M i k*G.x k)*G.x j := by
      by_cases a : k=j <;> simp [W,a] <;> ring
    rw [G.Wclean empty e,sum_congr rfl fun k _ => mat k]
    simp only [sum_sub_distrib,sum_ite_eq',mem_univ,ite_true,←sum_mul,s,
      show (∑ k,G.M i k*G.x k)=G.mx i from rfl,G.row_square,clean,e]
    ring
  have jump k : G.M i k*G.W k j = (if i=k then G.W i j else 0) - G.W k j := by
    by_cases a : i=k
    · subst k; norm_num [G.diag,e]
    rw [ite_eq_right a]
    rcases lo k with p|p
    · simp [G.Wclean empty p]
    rw [G.low_clique e p a];ring
  rw [sum_congr rfl fun k _ => jump k,sum_sub_distrib,G.Wcol lo empty]
  simp

theorem Wzero (lo : G.lows) (empty : G.t = 0) (i j) : G.W i j = 0 := by
  have z : ∑ k, (∑ u, G.M i u*G.M u k)*G.W k i = 0 := by
    simp only [sum_mul,mul_assoc]
    rw [sum_comm]
    simp only [←mul_sum,G.MW lo empty,G.Wdiag lo]
  have row k : (∑ u, G.M i u*G.M u k)*G.W k i =
      (-1+4*G.x i)*G.W k i-4*(G.W k i)^2 := by
    rw [G.square]
    by_cases a : i=k
    · subst k; simp [G.Wdiag lo]
    rw [ite_eq_right a]
    rcases lo k with p|p
    · simp [G.Wclean empty p]
    rw [G.Wsymm,W,ite_eq_right a,p]
    ring
  rw [sum_congr rfl (fun k _ => row k),sum_sub_distrib,←mul_sum,←mul_sum,
    G.Wcol lo empty] at z
  have h : ∑ k, G.W k i^2 = 0 := by omega
  have q := (sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (G.W k i))).mp h j (mem_univ j)
  rw [G.Wsymm]
  exact sq_eq_zero_iff.mp q

theorem noT_square (lo : G.lows) (empty : G.t = 0) (i j) :
    ∑ u, G.M i u*G.M u j =
    (if i=j then (N:ℤ)+4 else 0) - 1 - 4*(G.x i*G.x j) := by
  have w := G.Wzero lo empty i j
  unfold W at w
  rw [G.square]
  by_cases a : i=j
  · subst j
    rw [ite_eq_left rfl] at w
    rw [ite_eq_left rfl,ite_eq_left rfl]
    rcases lo i with p|p <;> rw [p] at w ⊢ <;> linarith
  rw [ite_eq_right a] at w
  rw [ite_eq_right a,ite_eq_right a]
  linarith

end LeapsInBounds.Proofs.BookRamseyMore.Gap.System
