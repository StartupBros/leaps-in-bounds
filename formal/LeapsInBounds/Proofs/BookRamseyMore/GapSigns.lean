module

public import LeapsInBounds.Proofs.BookRamseyMore.GapEquality

@[expose] public section

/-! The sign matrix is fixed by projection. A sign row is constant
on every pair joined by a nonzero entry of the projection. -/
open Finset Matrix
open scoped Matrix
namespace LeapsInBounds.Proofs.BookRamseyMore.Gap
set_option maxHeartbeats 1600000
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Block
variable (B : Block ι)
def Z := B.F + 1
theorem zs : B.Zᵀ=B.Z := by simp [Z,B.fs]
theorem sign (i j : ι) : B.Z i j = 1 ∨ B.Z i j = -1 := by
  by_cases e : i=j
  · subst j;norm_num [Z,B.fd]
  simpa [Z,e] using B.off i j e
theorem zr (i) : ∑ j, B.Z i j = (B.d:ℝ) := by
  simp only [Z,Matrix.add_apply,sum_add_distrib,B.fr,Matrix.one_apply,
    sum_ite_eq,mem_univ,ite_true]
  ring
theorem z2 : (B.Z*B.Z).trace = (Fintype.card ι:ℝ)^2 := by
  have ss i j : B.Z i j^2=1 := by rcases B.sign i j with h|h <;> norm_num [h]
  have p := norm_trace B.Z
  rw [B.zs] at p
  simp only [p,ss,sum_const,card_univ,nsmul_eq_mul]
  ring
end Block

namespace Cover
variable {B : Block ι} (P : Cover B)

theorem zbound : -(Fintype.card ι:ℝ) ≤ (B.Z*P.Q).trace := by
  have line i : -1 ≤ (B.Z*P.Q) i i := by
    rw [Matrix.mul_apply]
    have low j (hj : j ∈ univ) : -P.Q j i ≤ B.Z i j*P.Q j i := by
      rcases B.sign i j with a|a
      · rw [a];linarith [P.nn j i]
      rw [a,neg_one_mul]
    have h := sum_le_sum low
    rwa [sum_neg_distrib,P.qc] at h
  have a := sum_le_sum (s:=univ) (fun i _ => line i)
  simpa [trace,Matrix.diag] using a

theorem lowerTrace : (Fintype.card ι:ℝ)^2 ≤ (B.Z*B.Z*P.Q).trace := by
  have a : (B.F*B.F*P.Q).trace =
      (Fintype.card ι:ℝ)^2 + 2*Fintype.card ι + P.r := by
    rw [P.trQ]
    linear_combination ((B.d:ℝ)+2+Fintype.card ι) * P.rt
  have z : B.Z*B.Z*P.Q = B.F*B.F*P.Q + B.Z*P.Q + B.Z*P.Q - P.Q := by
    simp only [Block.Z,Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,Matrix.mul_one]
    abel
  rw [z,Matrix.trace_sub,Matrix.trace_add,Matrix.trace_add,a,P.rank]
  linarith only [P.zbound]

theorem zq : B.Z*P.Q=B.Z := by
  have f := P.residue B.zs
  rw [B.z2] at f
  have nonneg i (hi : i ∈ univ) : 0 ≤ ∑ j, ((B.Z-B.Z*P.Q) i j)^2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  have total : ∑ i, ∑ j, ((B.Z-B.Z*P.Q) i j)^2 = 0 :=
    le_antisymm (by linarith only [f,P.lowerTrace]) (sum_nonneg nonneg)
  ext i j
  have h := (sum_eq_zero_iff_of_nonneg nonneg).mp total i (mem_univ i)
  have z := (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ((B.Z-B.Z*P.Q) i j))).mp h j
    (mem_univ j)
  exact (sub_eq_zero.mp (sq_eq_zero_iff.mp z)).symm

theorem same (i j k : ι) (pos : P.Q j k ≠ 0) : B.Z i j = B.Z i k := by
  have nn l (hl : l ∈ univ) : 0 ≤ (1-B.Z i k*B.Z i l)*P.Q l k := by
    apply mul_nonneg _ (P.nn _ _)
    rcases B.sign i k with a|a <;> rcases B.sign i l with b|b <;> norm_num [a,b]
  have zero : ∑ l, (1-B.Z i k*B.Z i l)*P.Q l k = 0 := by
    have h := congrFun₂ P.zq i k
    rw [Matrix.mul_apply] at h
    simp only [sub_mul,one_mul,mul_assoc,sum_sub_distrib,←mul_sum,P.qc,h]
    rcases B.sign i k with a|a <;> norm_num [a]
  have u := (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg nn).mp zero j (mem_univ _))).resolve_right pos
  rcases B.sign i k with a|a <;> rw [a] at u ⊢ <;> linarith

end Cover

end
end LeapsInBounds.Proofs.BookRamseyMore.Gap
