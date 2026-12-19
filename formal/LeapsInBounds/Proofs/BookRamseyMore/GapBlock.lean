module

public import LeapsInBounds.Proofs.BookRamseyMore.GapSubspace

@[expose] public section

/-! The block indexed by vertices at deviation zero with nonzero deficit.
Only the resulting two real symmetric matrices are needed after this file. -/
open Finset Matrix
open scoped Matrix
namespace LeapsInBounds.Proofs.BookRamseyMore.Gap
set_option maxHeartbeats 1400000
noncomputable section

structure Block (ι : Type) [Fintype ι] [DecidableEq ι] where
  d : ℕ
  pos : 0 < d
  F : Sq ι
  E : Sq ι
  fs : Fᵀ=F
  es : Eᵀ=E
  fr : ∀ i, ∑ j, F i j = (d:ℝ)-1
  er : ∀ i, ∑ j, E i j = (d:ℝ)
  fd : ∀ i, F i i = -2
  ed : ∀ i, E i i = 0
  off : ∀ i j, i≠j → F i j = 1 ∨ F i j = -1
  nn : ∀ i j, 0 ≤ E i j
  int : ∀ i j, E i j ≤ E i j^2
  action : (F*F)*E =
    (((d:ℝ)+1)^2+d*Fintype.card ι) • E - ((d:ℝ)^2) • ones ι - (4:ℝ) • (E*E)

namespace System
variable {N : ℕ} (G : System N)

def md (i j) := ∑ k, G.M i k*G.D k j

theorem col_d {j} (hj : G.thin j) : ∑ k, G.D k j = G.Y+1 := by
  rw [sum_congr rfl fun k _ => G.ds k j]
  exact G.b_mid hj

theorem mdT (lo : G.lows) (i) {j} (hj : G.thin j) :
    ∑ k : G.T, G.M i k*G.D k j = G.md i j :=
  G.vanish (f:=fun k => G.M i k * G.D k j)
    (fun k hk => by rw [G.on_T lo hj hk,mul_zero])

theorem mdoff (lo : G.lows) {i j} (hi : ¬G.thin i) (hj : G.thin j) :
    G.md i j = (G.Y+1)*G.x i := by
  rcases lo i with e|e
  · have hb := le_antisymm (le_of_not_gt fun a => hi ⟨e,a⟩) (G.b_nn i)
    have z := G.commute i j
    simp only [e,hj.1,G.clean hb,zero_mul,sum_const_zero,sub_zero] at z
    rw [md,z,e];ring
  rw [←G.mdT lo _ hj]
  have minus (k : G.T) : G.M i k = -1 := (G.ms _ _).trans (G.to_low k.property e)
  have ds : ∑ k : G.T, G.D k j = G.Y+1 :=
    (G.vanish (f:=fun k => G.D k j) (fun k hk => G.on_T lo hj hk)).trans (G.col_d hj)
  simp only [minus,neg_one_mul,sum_neg_distrib,ds,e];ring

theorem small_action (lo : G.lows) (i j : G.T) :
    (∑ k : G.T, G.M i k * (∑ l : G.T, G.M k l*G.D l j)) =
      ((N:ℤ)+4)*G.D i j - (G.Y+1)^2 - 4*(∑ k : G.T, G.D i k*G.D k j) := by
  have a : (∑ k : G.T, G.M i k*G.md k j) =
      (∑ k, G.M i k*G.md k j) - (G.Y+1)*G.mx i := by
    have e := G.vanish (f:=fun k => G.M i k*G.md k j-(G.Y+1)*(G.M i k*G.x k))
      (by intro k hk; rw [G.mdoff lo hk j.property];ring)
    have v (k : G.T) : G.x k = 0 := k.property.1
    simp only [v,mul_zero,sub_zero,sum_sub_distrib,←mul_sum] at e
    exact e
  have b : (∑ k, G.M i k*G.md k j) =
      ((N:ℤ)+4)*G.D i j - (G.Y+1) - 4*(∑ k : G.T, G.D i k*G.D k j) := by
    unfold md
    simp only [mul_sum,←mul_assoc]
    rw [sum_comm]
    simp only [←sum_mul,G.square,i.property.1]
    have dd := G.vanish (f:=fun k => G.D i k*G.D k j)
      (by intro k hk;rw [G.on_T lo j.property hk,mul_zero])
    simp only [sub_mul,ite_mul,one_mul,zero_mul,mul_assoc,sum_sub_distrib,
      sum_ite_eq,mem_univ,ite_true,←mul_sum,G.col_d j.property,dd]
    ring
  have eq : G.mx i = G.Y := by rw [G.row_square,G.b_mid i.property,i.property.1];ring
  simp only [G.mdT lo _ j.property,a,b,eq]
  ring

def fT : Sq G.T := Matrix.of fun i j => (G.M i j:ℝ)
def eT : Sq G.T := Matrix.of fun i j => (G.D i j:ℝ)

theorem dc : ((G.Y+1).toNat:ℝ) = ((G.Y+1:ℤ):ℝ) := by
  rw [←Int.cast_natCast,Int.toNat_of_nonneg G.d_pos.le]

def block (lo : G.lows) : Block G.T where
  d := (G.Y+1).toNat
  pos := by have := G.d_pos;omega
  F := G.fT
  E := G.eT
  fs := by ext i j; simp [fT,G.ms (j:Fin N) i]
  es := by ext i j; simp [eT,G.ds (j:Fin N) i]
  fr := by
    intro i
    have a := G.my lo i
    rw [i.property.1,G.y_yes i.property] at a
    simp only [fT,Matrix.of_apply,←Int.cast_sum,a,G.dc]
    push_cast;ring
  er := by
    intro i
    have a := G.vanish (f:=fun j => G.D i j)
      (fun j hj => by rw [G.ds,G.on_T lo i.property hj])
    change (∑ j : G.T, G.D i j)=G.b i at a
    simp only [eT,Matrix.of_apply,←Int.cast_sum,a,G.b_mid i.property,
      G.dc]
  fd := by intro i; norm_num [fT,G.diag,i.property.1]
  ed := by intro i; simp [eT,G.zero]
  off := by
    intro i j ne
    rcases G.off i j (fun a => ne (Subtype.ext a)) with p|p <;> simp [fT,p]
  nn := by intro i j; simp only [eT, Matrix.of_apply]; exact_mod_cast G.nn i j
  int := by
    intro i j
    have e : G.D i j ≤ G.D i j^2 := by linarith [consecutive (G.D i j)]
    simp only [eT,Matrix.of_apply]
    exact_mod_cast e
  action := by
    ext i j
    have e := G.small_action lo i j
    have h : ((N:ℤ)+4) = (G.Y+1+1)^2 + (G.Y+1)*(Fintype.card G.T:ℤ) := by
      have s := G.total lo
      unfold t at s
      linarith
    rw [h] at e
    rw [Matrix.mul_assoc]
    simp only [Matrix.mul_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
      fT,eT,Matrix.of_apply,ones_at,mul_one,G.dc]
    exact_mod_cast e

end System

end
end LeapsInBounds.Proofs.BookRamseyMore.Gap
