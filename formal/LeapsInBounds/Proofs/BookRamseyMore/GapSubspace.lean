module

public import LeapsInBounds.Proofs.BookRamseyMore.GapRegular
public import LeapsInBounds.Proofs.BookRamseyMore.GapEmpty

@[expose] public section

/-! On the two-dimensional invariant subspace the signed matrix has
trace −h. On its complement the trace is a multiple of h+2. -/
open Finset Matrix
open scoped Matrix
namespace LeapsInBounds.Proofs.BookRamseyMore.Gap
set_option maxHeartbeats 1400000
noncomputable section

variable {N : ℕ}

theorem trace_empty {M : Sq (Fin N)} {z : Fin N → ℝ} {h : ℝ}
    (hp : 0 < h) (size : (N:ℝ) = h*(h+4))
    (bit : ∀ i, z i = 0 ∨ z i = 1) (sumz : ∑ i, z i = h)
    (diag : ∀ i, M i i = -2+2*z i)
    (m1 : ∀ i, ∑ j, M i j = 4*z i)
    (mz : ∀ i, ∑ j, M i j*z j = 1-h*z i)
    (sym : Mᵀ=M)
    (sq : M*M=(h+2)^2 • (1 : Sq (Fin N))-
      (ones (Fin N) + (4:ℝ) • vecMulVec z z)) :
    ∃ k : ℤ, -2*h*(h+4)+3*h = (h+2)*k := by
  let l := h*(h+3)
  have lp : 0 < l := by unfold l; positivity
  have sl : (N:ℝ)-h = l := by rw [size];unfold l;ring
  let P : Sq (Fin N) := Matrix.of fun i j => z i*(z j/h)+(1-z i)*((1-z j)/l)
  have work (B : Sq (Fin N)) (i j) : (B*P) i j =
      (∑ k, B i k*z k)*(z j/h) + ((∑ k, B i k)-(∑ k, B i k*z k))*((1-z j)/l) := by
    simp only [P,Matrix.mul_apply,Matrix.of_apply,mul_add,←mul_assoc,sum_add_distrib,
      mul_sub,mul_one,←sum_mul,sum_sub_distrib]
  have zv i : (∑ j, P i j*z j) = z i := by
    have term j : P i j*z j = (z i/h)*z j := by
      rcases bit j with hj|hj <;> simp [P,hj]
      ring
    rw [sum_congr rfl (fun j _ => term j),←mul_sum,sumz,div_mul_cancel₀ _ hp.ne']
  have one i : (∑ j, P i j) = 1 := by
    have term j : P i j = z i/h*z j + (1-z i)/l*(1-z j) := by simp [P];ring
    rw [sum_congr rfl (fun j _ => term j),sum_add_distrib,←mul_sum,←mul_sum,sum_sub_distrib,
      sumz,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,sl,
      div_mul_cancel₀ _ lp.ne',div_mul_cancel₀ _ hp.ne']
    ring
  have pp : P*P=P := by ext i j;rw [work,zv,one];rfl
  have pt : Pᵀ=P := by ext i j;simp [P];ring
  have me i j : (M*P) i j = (1-h*z i)*(z j/h) +
      (4*z i-(1-h*z i))*((1-z j)/l) := by rw [work,m1,mz]
  have symp : (M*P)ᵀ=M*P := by
    ext i j
    rw [transpose_apply,me,me]
    unfold l
    field_simp
    ring
  have mp : M*P=P*M := by rw [←symp,transpose_mul,pt,sym]
  have kp : (ones (Fin N)+(4:ℝ) • vecMulVec z z)*P =
      ones (Fin N)+(4:ℝ) • vecMulVec z z := by
    have eq : ones (Fin N)*P = ones (Fin N) := by
      ext i j
      have a k : P k j = P j k := congrFun₂ pt j k
      simp only [Matrix.mul_apply,ones_at,one_mul,a,one]
    have e : P *ᵥ z = z := funext zv
    have e' : z ᵥ* P = z := by rw [←pt,vecMul_transpose,e]
    rw [Matrix.add_mul,Matrix.smul_mul,eq,vecMulVec_mul,e']
  obtain ⟨k,hk⟩ := tr_complement (show h+2≠0 by linarith) pp mp sq kp
  have trm : M.trace = -2*(N:ℝ)+2*h := by
    simp only [trace,Matrix.diag,diag,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,←mul_sum,sumz]
    ring
  have tmp : (M*P).trace = -h := by
    have term i : (M*P) i i = (1-h)/h*z i - (1:ℝ)/l*(1-z i) := by
      rw [me]
      rcases bit i with a|a <;> rw [a] <;> ring
    change (∑ i, (M*P) i i) = _
    rw [sum_congr rfl (fun i _ => term i),sum_sub_distrib,←mul_sum,←mul_sum,sum_sub_distrib,
      sumz,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,sl,
      div_mul_cancel₀ _ lp.ne',div_mul_cancel₀ _ hp.ne']
    ring
  refine ⟨k,?_⟩
  rw [trm,tmp,size] at hk
  linarith

namespace System
variable (G : System N)

theorem exclude_empty (pos : 0 < N) (lo : G.lows) (empty : G.t = 0) : False := by
  have size : (N:ℤ) = G.Y*(G.Y+4) := by simpa [empty] using G.total lo
  have hp : 0 < G.Y := by
    have nn := G.Y_nn
    by_contra! a
    rw [show G.Y=0 by omega] at size
    omega
  let z (i) := -(G.x i:ℝ)
  have bit i : z i=0 ∨ z i=1 := by rcases lo i with a|a <;> simp [z,a]
  have sm : ∑ i, z i = (G.Y:ℝ) := by
    simp only [z,sum_neg_distrib,←Int.cast_sum,show (∑ i,G.x i)=G.X from rfl,G.x_rel lo,
      Int.cast_neg,neg_neg]
  have diag i : G.realM i i = -2+2*z i := by simp [z,G.diag];ring
  have one i : ∑ j, G.realM i j = 4*z i := by simp [z,←Int.cast_sum,G.row]
  have mz i : ∑ j, G.realM i j*z j = 1-(G.Y:ℝ)*z i := by
    simp only [z,realM_val,mul_neg,sum_neg_distrib,←Int.cast_mul,←Int.cast_sum,
      show (∑ j,G.M i j*G.x j)=G.mx i from rfl,G.mx_neg lo,G.y_no (G.noT empty i)]
    push_cast
    ring
  have sq : G.realM*G.realM=((G.Y:ℝ)+2)^2 • (1 : Sq (Fin N))-
      (ones (Fin N) + (4:ℝ) • vecMulVec z z) := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [realM_val,←Int.cast_mul,←Int.cast_sum,G.noT_square lo empty,size]
    by_cases a : i=j <;> simp [z,a,Matrix.vecMulVec_apply] <;> ring
  obtain ⟨k,hk⟩ := trace_empty (by exact_mod_cast hp : 0 < (G.Y:ℝ)) (by exact_mod_cast size)
    bit sm diag one mz G.realM_symm sq
  have e : -2*G.Y*(G.Y+4)+3*G.Y = (G.Y+2)*k := by exact_mod_cast hk
  have dvd : G.Y+2 ∣ 2 := ⟨k+2*G.Y+1,by linarith⟩
  have small := Int.le_of_dvd (by decide : (0:ℤ)<2) dvd
  omega

end System

end
end LeapsInBounds.Proofs.BookRamseyMore.Gap
