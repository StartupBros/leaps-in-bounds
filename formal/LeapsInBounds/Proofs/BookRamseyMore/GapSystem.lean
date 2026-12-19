module

public import LeapsInBounds.Proofs.BookRamseyMore.Four

@[expose] public section

/-! The signed matrix for the difference of four pages. All entries and
all deficits are integers. In subsequent arguments only the fields of
'System' are used. -/
namespace LeapsInBounds.Proofs.BookRamseyMore.Gap
open Finset
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 1500000

abbrev ArrayZ (N : ℕ) := Fin N → Fin N → ℤ
variable {N : ℕ}

structure System (N : ℕ) where
  x : Fin N → ℤ
  D : ArrayZ N
  M : ArrayZ N
  nn : ∀ i j, 0 ≤ D i j
  ds : ∀ i j, D i j = D j i
  zero : ∀ i, D i i = 0
  ms : ∀ i j, M i j = M j i
  diag : ∀ i, M i i = -2-2*x i
  off : ∀ i j, i ≠ j → M i j = 1 ∨ M i j = -1
  row : ∀ i, ∑ j, M i j = -4*x i
  square : ∀ i j, ∑ l, M i l * M l j =
    (if i=j then (N:ℤ)+4+4*(x i^2+2*x i) else 0) - 1 - 4*D i j

variable {s : ℤ} {A : ArrayZ N}

def deviation (s : ℤ) (A : ArrayZ N) (i : Fin N) := deg A i - (2*s-5)

def signed (s : ℤ) (A : ArrayZ N) (i j : Fin N) :=
  1 - 2*A i j - (if i=j then 3+2*deviation s A i else 0)

theorem signed_sq (h : Avoiding (s-5) (s-1) A) (size : (N:ℤ) = 4*s-7) (i j : Fin N) :
    ∑ l, signed s A i l * signed s A l j =
      (if i=j then (N:ℤ)+4+4*(deviation s A i^2+2*deviation s A i) else 0) - 1 -
        4*deficit (s-5) (s-1) A i j := by
  let e (i : Fin N) := 3+2*deviation s A i
  have piece (l : Fin N) : signed s A i l * signed s A l j =
      1 - 2*A i l - 2*A j l + 4*(A i l * A j l)
      - (if i=l then e i * (1-2*A j l) else 0)
      - (if l=j then (1-2*A i l)*e j else 0)
      + (if i=l then (if i=j then e i*e i else 0) else 0) := by
    by_cases a : i=l
    · subst l
      by_cases b : i=j
      · subst j; simp [signed,e]; ring
      simp [signed,e,b,h.symm j i]; ring
    by_cases b : l=j
    · subst l; simp [signed,e,a]; ring
    simp [signed,a,b,h.symm l j]; ring
  rw [sum_congr rfl (fun l _ => piece l)]
  simp only [sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul,
    card_univ,Fintype.card_fin,sum_ite_eq,sum_ite_eq',mem_univ,ite_true,
    ←cross h,h.symm j i]
  by_cases a : i=j
  · subst j
    have c : common A i i = deg A i := by
      rw [cross h,deg]
      exact sum_congr rfl fun l _ => by rcases h.binary i l with p|p <;> simp [p]
    rw [c,h.loopless,deficit_diag h]
    simp only [e,deviation,deg,size,ite_true]
    ring
  simp only [deficit,e,deviation,deg,ite_eq_right a,size]
  ring

def system (h : Avoiding (s-5) (s-1) A) (size : (N:ℤ) = 4*s-7) : System N where
  x := deviation s A
  D := deficit (s-5) (s-1) A
  M := signed s A
  nn := deficit_nonnegative h
  zero := deficit_diag h
  ds := by
    intro i j
    by_cases e : i=j
    · rw [e]
    simp only [deficit,ite_eq_right e,ite_eq_right (Ne.symm e),h.symm i j,comm h i j]
    ring
  ms := by
    intro i j
    by_cases e : i=j
    · rw [e]
    simp [signed,e,Ne.symm e,h.symm i j]
  diag := by intro i; simp [signed,h.loopless]; ring
  off := by
    intro i j ne
    rcases h.binary i j with a|a <;> simp [signed,ne,a]
  row := by
    intro i
    simp only [signed,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      ←mul_sum,deg,sum_ite_eq,mem_univ,ite_true,size,deviation]
    ring
  square := signed_sq h size

end LeapsInBounds.Proofs.BookRamseyMore.Gap
