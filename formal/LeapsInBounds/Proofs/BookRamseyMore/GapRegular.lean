module

public import LeapsInBounds.Proofs.BookRamseyMore.GapProjection

@[expose] public section

/-! Trace divisibility for the regular case. -/
open Finset Matrix
open scoped Matrix
namespace LeapsInBounds.Proofs.BookRamseyMore.Gap
set_option maxHeartbeats 1400000
noncomputable section

theorem tr_complement {ι : Type} [Fintype ι] [DecidableEq ι] {P M K : Sq ι} {w : ℝ}
    (hw : w ≠ 0) (id : P*P=P) (comm : M*P=P*M) (sq : M*M=w^2 • (1:Sq ι)-K)
    (cancel : K*P=K) :
    ∃ z : ℤ, M.trace - (M*P).trace = w*z := by
  let R := 1-P
  have idem : R*R=R := by
    simp only [R,Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,id,sub_self,sub_zero]
  have h : R*M=M*R := by rw [show R=1-P from rfl,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.one_mul,Matrix.mul_one,comm]
  have a : R*(M*R)=M*R := by rw [←Matrix.mul_assoc,h,Matrix.mul_assoc,idem]
  have b : (M*R)*R=M*R := by rw [Matrix.mul_assoc,idem]
  have e : M*R*(M*R)=w^2 • R := by
    rw [Matrix.mul_assoc,a,←Matrix.mul_assoc,sq,Matrix.sub_mul,Matrix.smul_mul,
      Matrix.one_mul,show K*R=0 from by simp [R,Matrix.mul_sub,cancel], sub_zero]
  obtain ⟨z,hz⟩ := tr_signed hw idem a b e
  exact ⟨z,by simpa only [R,Matrix.mul_sub,Matrix.mul_one,Matrix.trace_sub] using hz⟩

variable {N : ℕ}

def ones (ι : Type) : Sq ι := Matrix.of fun _ _ => (1:ℝ)
@[simp] theorem ones_at {ι : Type} (i j : ι) : ones ι i j = 1 := rfl

theorem regular_trace (M : Sq (Fin N)) (pos : 0 < N)
    (rs : ∀ i, ∑ j, M i j = -4) (sym : Mᵀ=M)
    (diag : ∀ i, M i i = -4)
    (sq : M*M=((N:ℝ)+16) • (1:Sq (Fin N))-ones (Fin N)) :
    ∃ z : ℤ, ((N:ℤ)+16)*z^2 = 16*((N:ℤ)-1)^2 := by
  let J := ones (Fin N)
  let Q := (N:ℝ)⁻¹ • J
  have nz : (N:ℝ) ≠ 0 := by positivity
  have jj : J*Q=J := by
    ext i j
    simp only [Matrix.mul_apply,J,Q,Matrix.smul_apply,smul_eq_mul,ones_at,mul_one,one_mul,
      sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_inv_cancel₀ nz]
  have qq : Q * Q = Q := by
    change ((N:ℝ)⁻¹ • J) * Q = Q
    rw [Matrix.smul_mul,jj]
  have mJ : M*J=(-4:ℝ) • J := by ext i j; simp [Matrix.mul_apply,J,rs]
  have mq : M*Q=(-4:ℝ) • Q := by
    rw [show Q=_ from rfl,Matrix.mul_smul,mJ,smul_comm]
  have qm : M*Q=Q*M := by
    have qtr : Qᵀ=Q := by ext; simp [Q,J]
    have e := congrArg Matrix.transpose mq
    rw [transpose_mul,qtr,sym,transpose_smul,qtr] at e
    exact mq.trans e.symm
  let w := Real.sqrt ((N:ℝ)+16)
  have wp : 0 < w := Real.sqrt_pos.mpr (by positivity)
  have ww : w^2 = (N:ℝ)+16 := Real.sq_sqrt (by positivity)
  obtain ⟨z,hz⟩ := tr_complement wp.ne' qq qm (K:=J) (by rw [ww];exact sq) jj
  have tm : M.trace = N*(-4:ℝ) := by simp [Matrix.trace,Matrix.diag,diag]
  have tq : Q.trace = 1 := by
    simp [Q,J,Matrix.trace,Matrix.diag,nz]
  rw [tm,mq,Matrix.trace_smul,tq,smul_eq_mul,mul_one] at hz
  have a : ((N:ℝ)+16)*(z:ℝ)^2 = 16*((N:ℝ)-1)^2 := by rw [←ww,←mul_pow,←hz];ring
  exact ⟨z,by exact_mod_cast a⟩

theorem necessary {s : ℕ} (ge : 5 ≤ s) (size : (N:ℤ) = 4*(s:ℤ)-7)
    {z : ℤ} (rel : ((N:ℤ)+16)*z^2 = 16*((N:ℤ)-1)^2) : s = 70 := by
  have eq : ((N:ℤ)+16)*(z^2-16*((N:ℤ)-18)) = 16*17^2 := by linarith
  have div : N+16 ∣ 16*17^2 := by
    have dv : (N:ℤ)+16 ∣ 16*17^2 := ⟨_,eq.symm⟩
    exact_mod_cast dv
  have relp : Nat.Coprime (N+16) 16 := by
    rw [Nat.coprime_comm]
    change Nat.Coprime (2^4) _
    exact Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr (by rw [Nat.odd_iff]; omega))
  obtain ⟨k,hk,he⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 17)).mp
    (relp.dvd_of_dvd_mul_left div)
  interval_cases k <;> norm_num at he <;> omega

namespace System
variable (G : System N)
def realM : Sq (Fin N) := Matrix.of fun i j => (G.M i j:ℝ)
@[simp] theorem realM_val (i j) : G.realM i j = (G.M i j:ℝ) := rfl
theorem realM_symm : G.realMᵀ = G.realM := by ext i j; simp [G.ms j i]
theorem realM_square (i j) : (G.realM*G.realM) i j =
    (if i=j then (N:ℝ)+4+4*((G.x i:ℝ)^2+2*G.x i) else 0) - 1 - 4*G.D i j := by
  have eq := congrArg (fun a : ℤ => (a:ℝ)) (G.square i j)
  simpa [Matrix.mul_apply] using eq

theorem regular {s : ℕ} (ge : 5 ≤ s) (size : (N:ℤ)=4*(s:ℤ)-7)
    (all : ∀ i, G.x i = 1) : s = 70 := by
  have rs i : ∑ j, G.realM i j = -4 := by
    simp [all,←Int.cast_sum,G.row]
  have diag i : G.realM i i = -4 := by norm_num [G.diag,all]
  have sq : G.realM*G.realM = ((N:ℝ)+16) • (1:Sq (Fin N))-ones (Fin N) := by
    ext i j
    rw [G.realM_square,G.clean (G.high (all i))]
    by_cases h : i=j <;> simp [h,all]
    ring
  obtain ⟨z,hz⟩ := regular_trace G.realM (by omega) rs G.realM_symm diag sq
  exact necessary ge size hz
end System

end
end LeapsInBounds.Proofs.BookRamseyMore.Gap
