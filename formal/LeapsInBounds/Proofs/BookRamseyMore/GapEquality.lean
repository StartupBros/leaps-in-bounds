module

public import LeapsInBounds.Proofs.BookRamseyMore.GapRank

@[expose] public section

/-! An integer contraction estimate and its equality cases. -/
open Finset Matrix
open scoped Matrix
namespace LeapsInBounds.Proofs.BookRamseyMore.Gap
set_option maxHeartbeats 1600000
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
namespace Cover
variable {B : Block ι} (P : Cover B)

theorem qnorm (i : ι) : ∑ k, P.Q k i ^ 2 = P.Q i i := by
  have eq := congrFun₂ P.id i i
  rw [Matrix.mul_apply] at eq
  exact (sum_congr rfl (fun k _ => by rw [P.symq k i,pow_two,P.symq i k] :
    ∀ k ∈ univ, P.Q k i ^ 2 = P.Q i k*P.Q k i)).trans eq

def loss (i j : ι) : ℝ :=
  (∑ k, B.E j k*((B.d:ℝ)*P.Q k i-B.E j i)^2) + B.d*(B.E j i^2-B.E j i)

theorem loss_eq (i j) : P.loss i j =
    (B.d:ℝ)^2*(∑ k, B.E j k*P.Q k i^2) - B.d*B.E j i := by
  have e k : B.E j k*((B.d:ℝ)*P.Q k i-B.E j i)^2 =
      (B.d:ℝ)^2*(B.E j k*P.Q k i^2) - (2*B.d*B.E j i)*(B.E j k*P.Q k i) +
        B.E j k*(B.E j i)^2 := by ring
  have fix := congrFun₂ P.fix j i
  rw [Matrix.mul_apply] at fix
  rw [loss,sum_congr rfl (fun k _ => e k),sum_add_distrib,sum_sub_distrib,
    ←mul_sum,←mul_sum,←sum_mul,B.er,fix]
  ring

theorem loss_nn (i j : ι) : 0 ≤ P.loss i j :=
  add_nonneg (sum_nonneg fun k _ => mul_nonneg (B.nn j k) (sq_nonneg _))
    (mul_nonneg B.dpos.le (sub_nonneg.mpr (B.int _ _)))

theorem loss_sum (i : ι) : ∑ j, P.loss i j = (B.d:ℝ)^2*(B.d*P.Q i i-1) := by
  rw [sum_congr rfl (fun j _ => P.loss_eq i j),sum_sub_distrib,←mul_sum,←mul_sum,B.ec,sum_comm]
  simp only [←sum_mul,B.ec,←mul_sum,P.qnorm]
  ring

theorem lower (i : ι) : 0 ≤ (B.d:ℝ)*P.Q i i-1 := by
  have e := sum_nonneg (s:=univ) fun j _ => P.loss_nn i j
  rw [P.loss_sum] at e
  exact nonneg_of_mul_nonneg_right e (pow_pos B.dpos _)

theorem exact_rank : B.d*P.r=Fintype.card ι := by
  have eq : ∑ i, ((B.d:ℝ)*P.Q i i-1) = B.d*P.r - (Fintype.card ι:ℝ) := by
    rw [sum_sub_distrib,←mul_sum,show (∑ i,P.Q i i)=P.Q.trace from rfl,P.rank]
    simp
  have ge : Fintype.card ι ≤ B.d*P.r := by
    have a := sum_nonneg (s:=univ) fun i _ => P.lower i
    rw [eq,sub_nonneg] at a
    exact_mod_cast a
  refine le_antisymm ?_ ge
  by_contra! gt
  have b : (Fintype.card ι:ℝ)+1 ≤ B.d*P.r := by exact_mod_cast gt
  have le := mul_le_mul_of_nonneg_left P.upper B.dpos.le
  have large := mul_le_mul_of_nonneg_left b (by positivity :
    0 ≤ ((B.d:ℝ)+1)^2+B.d*Fintype.card ι)
  linarith only [le,large,sq_nonneg ((B.d:ℝ)+1),B.dpos,Nat.cast_nonneg (α:=ℝ) (Fintype.card ι),
    sq_nonneg (B.d:ℝ)]

theorem rt : (B.d:ℝ)*P.r = Fintype.card ι := by exact_mod_cast P.exact_rank

theorem qdiag (i : ι) : (B.d:ℝ)*P.Q i i=1 := by
  have all : ∑ j, ((B.d:ℝ)*P.Q j j-1) = 0 := by
    rw [sum_sub_distrib,←mul_sum,show (∑ j,P.Q j j)=P.Q.trace from rfl,P.rank,P.rt]
    simp
  exact sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun i _ => P.lower i)).mp all i (mem_univ _))

theorem rigid {j k : ι} (pos : B.E j k ≠ 0) (i : ι) : (B.d:ℝ)*P.Q k i=B.E j i := by
  have z : ∑ j, P.loss i j = 0 := by rw [P.loss_sum,P.qdiag,sub_self,mul_zero]
  have zz := (sum_eq_zero_iff_of_nonneg (fun j _ => P.loss_nn i j)).mp z j (mem_univ _)
  have nn k (hk : k ∈ univ) : 0 ≤ B.E j k*((B.d:ℝ)*P.Q k i-B.E j i)^2 :=
    mul_nonneg (B.nn _ _) (sq_nonneg _)
  have t := mul_nonneg B.dpos.le (sub_nonneg.mpr (B.int j i))
  unfold loss at zz
  have ss : (∑ k, B.E j k*((B.d:ℝ)*P.Q k i-B.E j i)^2) = 0 :=
    le_antisymm (by linarith only [zz,t]) (sum_nonneg nn)
  have u := (sum_eq_zero_iff_of_nonneg nn).mp ss k (mem_univ _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp u).resolve_left pos))

theorem E2 : B.E*B.E = (B.d:ℝ)^2 • P.Q := by
  ext i j
  have e k : B.E i k*B.E k j = B.E i k*((B.d:ℝ)*P.Q i j) := by
    by_cases a : B.E k i=0
    · rw [B.esym i k,a,zero_mul,zero_mul]
    rw [P.rigid a j]
  rw [Matrix.mul_apply,sum_congr rfl (fun k _ => e k),←sum_mul,B.er,
    Matrix.smul_apply,smul_eq_mul];ring

theorem nn (i j) : 0 ≤ P.Q i j := by
  have eq := congrFun₂ P.E2 i j
  rw [Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul] at eq
  apply nonneg_of_mul_nonneg_right _ (pow_pos B.dpos 2)
  rw [←eq]
  exact sum_nonneg fun k _ => mul_nonneg (B.nn _ _) (B.nn _ _)

end Cover

end
end LeapsInBounds.Proofs.BookRamseyMore.Gap
