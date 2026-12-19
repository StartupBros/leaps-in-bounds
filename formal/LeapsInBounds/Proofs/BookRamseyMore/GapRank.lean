module

public import LeapsInBounds.Proofs.BookRamseyMore.GapBlock

@[expose] public section

/-! Factor through the column space of E. -/
open Finset Matrix
open scoped Matrix
namespace LeapsInBounds.Proofs.BookRamseyMore.Gap
set_option maxHeartbeats 1600000
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

structure Cover (B : Block ι) where
  Q : Sq ι
  sym : Qᵀ=Q
  id : Q*Q=Q
  fix : B.E*Q=B.E
  JQ : ones ι*Q=ones ι
  f2q : (B.F*B.F)*Q =
    (((B.d:ℝ)+1)^2+B.d*Fintype.card ι) • Q - (B.d:ℝ) • ones ι - (4:ℝ) • B.E
  r : ℕ
  rank : Q.trace = (r:ℝ)

namespace Block
variable (B : Block ι)
theorem dpos : 0 < (B.d:ℝ) := by exact_mod_cast B.pos
theorem fsym (i j) : B.F i j = B.F j i := congrFun₂ B.fs j i
theorem esym (i j) : B.E i j = B.E j i := congrFun₂ B.es j i
theorem ec (i) : ∑ j, B.E j i = (B.d:ℝ) := by
  rw [sum_congr rfl fun j _ => B.esym j i,B.er]
theorem je : ones ι * B.E = (B.d:ℝ) • ones ι := by ext i j; simp [Matrix.mul_apply,B.ec]
theorem trE : B.E.trace = 0 := by simp [trace,Matrix.diag,B.ed]
theorem trF : B.F.trace = -2*(Fintype.card ι:ℝ) := by
  simp [trace,Matrix.diag,B.fd];ring
theorem trF2 : (B.F*B.F).trace = (Fintype.card ι:ℝ)*(Fintype.card ι+3) := by
  have piece i j : B.F i j * B.F j i = 1 + (if i=j then 3 else 0) := by
    rw [B.fsym j i]
    by_cases a : i=j
    · subst j;norm_num [B.fd]
    rcases B.off i j a with h|h <;> norm_num [h,a]
  simp [trace,Matrix.diag,Matrix.mul_apply,piece,sum_add_distrib]
  ring

theorem covered : Nonempty (Cover B) := by
  obtain ⟨Q,sym,id,qe,ann⟩ := projection B.E
  obtain ⟨r,rk⟩ := tr_int id
  have fix : B.E*Q = B.E := by simpa [B.es,sym] using congrArg Matrix.transpose qe
  have jq : ones ι * Q = ones ι := by
    have h : (ones ι*B.E)*Q = ones ι*B.E := by rw [Matrix.mul_assoc,fix]
    rw [B.je,Matrix.smul_mul] at h
    exact (smul_right_injective _ B.dpos.ne') h
  refine ⟨⟨Q,sym,id,fix,jq,?_,r,rk⟩⟩
  let w := ((B.d:ℝ)+1)^2+B.d*Fintype.card ι
  let C := B.F*B.F - (w • (1:Sq ι) - (B.d:ℝ) • ones ι - (4:ℝ) • B.E)
  have ce : C*B.E=0 := by
    simp only [C,w,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,B.action,B.je,smul_smul,pow_two (B.d:ℝ),
      sub_self]
  have cq := ann C ce
  simp only [C,w,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,fix,jq] at cq
  exact sub_eq_zero.mp cq

end Block

omit [DecidableEq ι] in
theorem norm_trace (X : Sq ι) : (X*Xᵀ).trace = ∑ i, ∑ j, (X i j)^2 := by
  simp [trace,Matrix.diag,Matrix.mul_apply,pow_two]

namespace Cover
variable {B : Block ι} (P : Cover B)
theorem symq (i j) : P.Q i j = P.Q j i := congrFun₂ P.sym j i
theorem qc (i) : ∑ j, P.Q j i = 1 := by
  simpa [Matrix.mul_apply] using congrFun₂ P.JQ i i
theorem qr (i) : ∑ j, P.Q i j = 1 := by rw [sum_congr rfl fun j _ => P.symq i j,P.qc]
theorem qE : P.Q*B.E = B.E := by simpa [P.sym,B.es] using congrArg Matrix.transpose P.fix

theorem residue {A : Sq ι} (asymm : Aᵀ=A) :
    ∑ i, ∑ j, ((A-A*P.Q) i j)^2 = (A*A).trace - (A*A*P.Q).trace := by
  rw [←norm_trace,transpose_sub,transpose_mul,asymm,P.sym]
  have m : (A-A*P.Q)*(A-P.Q*A) = A*A-A*P.Q*A := by
    rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,←Matrix.mul_assoc,
      ←Matrix.mul_assoc,Matrix.mul_assoc A P.Q P.Q,P.id,sub_self,sub_zero]
  rw [m,Matrix.trace_sub,trace_mul_comm (A*P.Q),←Matrix.mul_assoc]

theorem trQ : (B.F*B.F*P.Q).trace =
    (((B.d:ℝ)+1)^2+B.d*Fintype.card ι)*P.r - B.d*Fintype.card ι := by
  have tt : (ones ι).trace = (Fintype.card ι:ℝ) := by simp [trace,Matrix.diag]
  rw [P.f2q]
  simp only [Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul,B.trE,P.rank,tt,mul_zero,sub_zero]

theorem upper : (((B.d:ℝ)+1)^2+B.d*Fintype.card ι)*P.r - B.d*Fintype.card ι ≤
    (Fintype.card ι:ℝ)*(Fintype.card ι+3) := by
  rw [←P.trQ,←B.trF2,←sub_nonneg,←P.residue B.fs]
  exact sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _

end Cover

end
end LeapsInBounds.Proofs.BookRamseyMore.Gap
