module

public import LeapsInBounds.Proofs.BookRamseyMore.GapSystem

@[expose] public section

/-! A nonnegative identity for integer degree deviations. -/
namespace LeapsInBounds.Proofs.BookRamseyMore.Gap.System
open Finset
variable {N : ℕ} (G : System N)
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

def X := ∑ i, G.x i
def Y := ∑ i, G.x i ^ 2
def b (i) := ∑ j, G.D i j
def c (i) := 1 + G.Y - 2*(G.x i)^2 - G.b i
def mx (i) := ∑ j, G.M i j * G.x j
def dx (i) := ∑ j, G.D i j * G.x j
def price (i) := 7*G.x i^2*(G.x i^2-1) + 2*G.b i*G.x i*(G.x i+1) +
    (G.b i+2*G.x i*(G.x i-1))*G.c i
def energy (i) := (G.b i-(1+G.x i)^2)^2 -
    ((N:ℤ)+4+4*(G.x i^2+2*G.x i))*G.x i^2 + G.X*G.x i + 4*G.x i*G.dx i

theorem b_nn (i) : 0 ≤ G.b i := sum_nonneg fun j _ => G.nn i j

theorem row_square (i) : G.mx i = G.b i-(1+G.x i)^2 := by
  have s := sum_congr (s₁:=univ) rfl fun j _ => G.square i j
  rw [sum_comm] at s
  simp only [←mul_sum,G.row,sum_sub_distrib,sum_ite_eq,mem_univ,ite_true,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul] at s
  have t : (∑ l, G.M i l * (-4*G.x l)) = -4*G.mx i := by
    rw [mx,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [t] at s
  unfold b
  linarith

theorem col (i) : ∑ j, G.M j i = -4*G.x i := by
  rw [sum_congr rfl fun j _ => G.ms j i,G.row]

theorem b_sum : ∑ i, G.b i = (N:ℤ)+2*G.X-3*G.Y := by
  have m : ∑ i, G.mx i = -4*G.Y := by
    unfold mx Y
    rw [sum_comm,mul_sum]
    exact sum_congr rfl fun i _ => by rw [←sum_mul,G.col];ring
  have e i : G.b i = G.mx i + (1 + 2*G.x i + G.x i^2) := by rw [G.row_square]; ring
  rw [sum_congr rfl fun i _ => e i]
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,m,←mul_sum]
  unfold X Y; ring

theorem c_sum (i) : G.c i =
    ∑ j, if i=j then 0 else G.x j^2-G.M i j * G.x j := by
  have e j : (if i=j then (0:ℤ) else G.x j^2-G.M i j * G.x j) =
      G.x j^2-G.M i j * G.x j - (if i=j then 3*G.x i^2+2*G.x i else 0) := by
    by_cases h : i=j
    · subst j; rw [G.diag];simp;ring
    simp [h]
  rw [sum_congr rfl fun j _ => e j]
  simp only [sum_sub_distrib,sum_ite_eq,mem_univ,ite_true]
  change G.c i = G.Y - G.mx i - _
  rw [G.row_square,c]
  ring

theorem consecutive (x : ℤ) : 0 ≤ x*(x-1) := by
  by_cases h : 0 < x
  · exact mul_nonneg (by omega) (by omega)
  exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem consecutive' (x : ℤ) : 0 ≤ x*(x+1) := by
  have := consecutive (-x)
  linarith

theorem c_part (i j) :
    0 ≤ if i=j then (0:ℤ) else G.x j^2-G.M i j * G.x j := by
  split
  · exact le_rfl
  next h =>
    rcases G.off i j h with a|a <;> rw [a] <;>
      linarith [consecutive (G.x j),consecutive' (G.x j)]

theorem c_nn (i) : 0 ≤ G.c i := by
  rw [G.c_sum]
  exact sum_nonneg fun _ _ => G.c_part _ _

theorem sign_eq {i} (hc : G.c i = 0) {j} (hne : i ≠ j) (nz : G.x j ≠ 0) :
    G.M i j = G.x j := by
  rw [G.c_sum] at hc
  have w := (sum_eq_zero_iff_of_nonneg (fun l _ => G.c_part i l)).mp hc j (mem_univ j)
  rw [ite_eq_right hne,sub_eq_zero,pow_two] at w
  exact mul_right_cancel₀ nz w.symm

theorem square_action (i) : (∑ j, G.M i j * G.mx j) =
    ((N:ℤ)+4+4*(G.x i^2+2*G.x i))*G.x i - G.X - 4*G.dx i := by
  unfold mx
  simp only [mul_sum,←mul_assoc]
  rw [sum_comm]
  simp only [←sum_mul,G.square]
  simp only [sub_mul,ite_mul,zero_mul,one_mul,mul_assoc,
    sum_sub_distrib,sum_ite_eq,mem_univ,ite_true,←mul_sum]
  rfl

theorem energy_zero : ∑ i, G.energy i = 0 := by
  have t : (∑ i, (G.mx i)^2) = ∑ i, G.x i*(∑ j, G.M i j*G.mx j) := by
    conv_rhs =>
      enter [2,i]
      rw [mul_sum]
    rw [sum_comm (f:=fun i j => G.x i*(G.M i j*G.mx j))]
    apply sum_congr rfl
    intro i _
    rw [pow_two]
    conv_lhs => lhs; rw [mx]
    rw [sum_mul]
    exact sum_congr rfl fun j _ => by rw [G.ms i j];ring
  have pt i : G.energy i = G.mx i^2 - G.x i*(∑ j, G.M i j*G.mx j) := by
    rw [G.square_action,G.row_square,energy]
    ring
  rw [sum_congr rfl (fun i _ => pt i),sum_sub_distrib,t,sub_self]

theorem edges_cost :
    (2:ℤ)*(∑ i, ∑ j, G.D i j * (G.x i-G.x j)^2) =
      ∑ i, (4*G.b i*G.x i^2-4*G.x i*G.dx i) := by
  have swap : (∑ i, ∑ j, G.D i j * G.x j^2) = ∑ i, G.b i*G.x i^2 := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => by rw [b,sum_mul]; exact sum_congr rfl fun j _ => by rw [G.ds i j]
  have pt i : (∑ j, G.D i j*(G.x i-G.x j)^2) =
      G.b i*G.x i^2-2*G.x i*G.dx i + ∑ j, G.D i j*G.x j^2 := by
    rw [b,dx,sum_mul,mul_sum,←sum_sub_distrib,←sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [sum_congr rfl fun i _ => pt i,sum_add_distrib,swap,←sum_add_distrib,mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem identity :
    (G.Y-G.X)*(G.Y+G.X) + (∑ i, G.price i) +
      2*(∑ i, ∑ j, G.D i j * (G.x i-G.x j)^2) = 0 := by
  have pt i : G.price i + (4*G.b i*G.x i^2-4*G.x i*G.dx i) + G.energy i =
      (2*G.Y-3-N)*G.x i^2 + (G.X-2*G.Y+2)*G.x i + (G.Y-1)*G.b i + 1 := by
    unfold price energy c
    ring
  have z := sum_congr (s₁:=univ) rfl fun i _ => pt i
  rw [sum_add_distrib,sum_add_distrib,G.energy_zero] at z
  simp only [sum_add_distrib,←mul_sum,G.b_sum,sum_const,nsmul_eq_mul,card_univ,
    Fintype.card_fin] at z
  rw [G.edges_cost]
  simp only [sum_sub_distrib] at z ⊢
  unfold X Y at z ⊢
  linarith only [z]

end LeapsInBounds.Proofs.BookRamseyMore.Gap.System
