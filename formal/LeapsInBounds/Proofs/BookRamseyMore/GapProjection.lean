module

public import LeapsInBounds.Proofs.BookRamseyMore.GapClean
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

open Finset Matrix
open scoped Matrix

/-! Matrix facts used in the proof for the gap of four. The multiplicity
argument uses the trace of an idempotent. The projection is constructed
one column at a time. -/

namespace LeapsInBounds.Proofs.BookRamseyMore.Gap
variable {ι : Type} [Fintype ι] [DecidableEq ι]
abbrev Sq (ι : Type) := Matrix ι ι ℝ
set_option maxHeartbeats 1000000
noncomputable section

theorem tr_int {Q : Sq ι} (id : Q * Q = Q) : ∃ n : ℕ, Q.trace = (n:ℝ) := by
  have ee : IsIdempotentElem Q.toLin' := by
    change Q.toLin' ∘ₗ Q.toLin' = Q.toLin'
    rw [← Matrix.toLin'_mul,id]
  exact ⟨_, (Matrix.trace_toLin'_eq _).symm.trans ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr ee).trace⟩

theorem tr_signed {Q G : Sq ι} {w : ℝ} (hw : w ≠ 0) (id : Q * Q = Q)
    (u : Q*G = G) (v : G*Q = G) (sq : G*G = w^2 • Q) :
    ∃ k : ℤ, G.trace = w*k := by
  let P := (1/2:ℝ) • (Q + w⁻¹ • G)
  have pp : P * P = P := by
    simp only [P,Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,Matrix.mul_add,
      u,v,id,sq,smul_smul]
    ext i j
    simp only [Matrix.smul_apply,Matrix.add_apply,smul_eq_mul]
    field_simp
    ring
  obtain ⟨m,a⟩ := tr_int pp
  obtain ⟨n,b⟩ := tr_int id
  refine ⟨2*(m:ℤ)-n,?_⟩
  simp only [P,Matrix.trace_smul,Matrix.trace_add,b,smul_eq_mul] at a
  push_cast
  field_simp at a
  linarith

omit [DecidableEq ι] in
theorem col_vec {u v : ι → ℝ} : (vecMulVec u u) *ᵥ v = (u ⬝ᵥ v) • u := by
  ext i
  simp only [mulVec,dotProduct,vecMulVec_apply,Pi.smul_apply,smul_eq_mul,sum_mul]
  exact sum_congr rfl (fun _ _ => by ring)

theorem projection_sub (E : Sq ι) (U : Finset ι) :
    ∃ Q : Sq ι, Qᵀ = Q ∧ Q*Q=Q ∧ (∀ B : Sq ι, B*E=0 → B*Q=0) ∧
      (∀ i ∈ U, Q *ᵥ E.col i = E.col i) := by
  induction U using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i U _ ih =>
    obtain ⟨Q, symm, idem, BQ, fixed⟩ := ih
    let u := E.col i - Q *ᵥ E.col i
    by_cases zero : u = 0
    · refine ⟨Q,symm,idem,BQ,fun j hj => ?_⟩
      rcases mem_insert.mp hj with rfl|hj
      · exact (sub_eq_zero.mp zero).symm
      exact fixed j hj
    have perp : Q *ᵥ u = 0 := by
      rw [show u=E.col i - Q *ᵥ E.col i from rfl,mulVec_sub,mulVec_mulVec,idem,sub_self]
    have orth : u ᵥ* Q = 0 := by rw [←symm,vecMul_transpose,perp]
    let c := u ⬝ᵥ u
    have nc : c ≠ 0 := mt dotProduct_self_eq_zero.mp zero
    let R := c⁻¹ • vecMulVec u u
    have qr : Q*R=0 := by
      simp only [R,Matrix.mul_smul,mul_vecMulVec,perp,zero_vecMulVec,smul_zero]
    have rq : R*Q=0 := by
      simp only [R,Matrix.smul_mul,vecMulVec_mul,orth,vecMulVec_zero,smul_zero]
    have rr : R*R=R := by
      simp only [R,Matrix.smul_mul,Matrix.mul_smul,vecMulVec_mul_vecMulVec,vecMulVec_smul]
      rw [←show c = u ⬝ᵥ u from rfl,inv_smul_smul₀ nc]
    refine ⟨Q+R,by simp [R,symm],?_,?_,?_⟩
    · simp only [Matrix.add_mul,Matrix.mul_add,qr,rq,rr,idem,zero_add,add_zero]
    · intro B be
      have v : B *ᵥ E.col i = 0 := congrArg (fun W : Sq ι => W.col i) be
      have bu : B *ᵥ u = 0 := by
        simp only [u,mulVec_sub,mulVec_mulVec,v,BQ _ be,zero_mulVec,sub_zero]
      simp only [Matrix.mul_add,R,Matrix.mul_smul,mul_vecMulVec,bu,zero_vecMulVec,
        smul_zero,BQ _ be,zero_add]
    intro j hj
    rw [add_mulVec]
    rcases mem_insert.mp hj with rfl|hj
    · have uu : u ⬝ᵥ E.col j = c := by
        change _ = u ⬝ᵥ (E.col j - Q *ᵥ E.col j)
        rw [dotProduct_sub,dotProduct_mulVec,orth,zero_dotProduct,sub_zero]
      simp only [R,smul_mulVec,col_vec,uu,inv_smul_smul₀ nc]
      exact add_sub_cancel _ _
    have ru : R *ᵥ E.col j = 0 := by
      rw [←fixed j hj,mulVec_mulVec,rq,zero_mulVec]
    rw [ru,add_zero,fixed j hj]

theorem projection (E : Sq ι) : ∃ Q : Sq ι,
    Qᵀ = Q ∧ Q*Q=Q ∧ Q*E=E ∧ (∀ B : Sq ι, B*E=0 → B*Q=0) := by
  obtain ⟨Q,a,b,c,d⟩ := projection_sub E univ
  exact ⟨Q,a,b,Matrix.ext_col fun j => d j (mem_univ _),c⟩

end
end LeapsInBounds.Proofs.BookRamseyMore.Gap
