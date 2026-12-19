module

public import LeapsInBounds.Proofs.BookRamseyMore.Rays

@[expose] public section

/-! A nonnegative square can be weighted by the remaining capacity
on a spine. This gives a constraint on three-vertex extensions. -/

open Finset
open LeapsInBounds.Proofs.BookRamseyWeighted
namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
variable {N t : ℕ} {A : Mat N} {r b : ℤ}

/-- The rooted sum with three additional vertices, ignoring their mutual edges. -/
theorem triple (h : Avoiding r b A) (H : Mat t) (f : ℕ → ℕ → ℕ → ℤ) :
    (∑ i ∈ range (2^t), ∑ j ∈ range (2^(t+1)), ∑ k ∈ range (2^(t+2)),
      f i (j/2) (k/2/2) * count A (ins (ins (ins H i) j) k)) =
      select A H fun u => ∑ x ∈ spare u, ∑ y ∈ (spare u).erase x,
        ∑ z ∈ ((spare u).erase x).erase y, f (mask A u x) (mask A u y) (mask A u z) := by
  have inner (i : ℕ) := double h (ins H i) (fun j k => f i (j/2) (k/2))
  simp only [inner]
  rw [expand h H (fun i v => ∑ y ∈ spare v, ∑ z ∈ (spare v).erase y,
    f i (mask A v y/2) (mask A v z/2))]
  simp only [spare_cons,mask_cons h]

def loc (D C : ℤ) (I w : ℕ → ℤ) (x y z : ℕ) :=
  (C-I x-I y-(D-2)*I z) * (w x * w x + (D-1)*w x*w y)

theorem sum_loc {α : Type} [DecidableEq α] (U : Finset α) (m : α → ℕ)
    (C : ℤ) (I w : ℕ → ℤ) :
    (∑ x ∈ U, ∑ y ∈ U.erase x, ∑ z ∈ (U.erase x).erase y,
      loc U.card C I w (m x) (m y) (m z)) =
      ((U.card:ℤ)-2)*(C-∑ z ∈ U, I (m z))*
      (((U.card:ℤ)-1)*(∑ x ∈ U, w (m x))^2) := by
  have pt x (hx : x ∈ U) y (hy : y ∈ U.erase x) :
      (∑ z ∈ (U.erase x).erase y, loc U.card C I w (m x) (m y) (m z)) =
        ((U.card:ℤ)-2)*(C-∑ z ∈ U, I (m z))*
          (w (m x)*w (m x)+((U.card:ℤ)-1)*w (m x)*w (m y)) := by
    have size : (((U.erase x).erase y).card:ℤ) = (U.card:ℤ)-2 := by
      have a := card_erase_add_one hx
      have b := card_erase_add_one hy
      omega
    rw [show (∑ z ∈ (U.erase x).erase y, loc U.card C I w (m x) (m y) (m z)) =
        ∑ z ∈ (U.erase x).erase y,
          (C-I (m x)-I (m y)-((U.card:ℤ)-2)*I (m z)) *
          (w (m x)*w (m x)+((U.card:ℤ)-1)*w (m x)*w (m y)) from rfl]
    rw [←sum_mul,sum_sub_distrib,sum_const,nsmul_eq_mul,size,←mul_sum,
      sum_erase_eq_sub hy,sum_erase_eq_sub hx]
    ring
  rw [←sum_square U (fun x => w (m x)),mul_sum]
  exact sum_congr rfl fun x hx => by rw [mul_sum]; exact sum_congr rfl (pt x hx)

theorem loc_nn (h : Avoiding r b A) (H : Mat t) (w : ℕ → ℤ)
    {i j : Fin t} (ne : i ≠ j) (lt : t+2 ≤ N) :
    0 ≤ ∑ x ∈ range (2^t), ∑ y ∈ range (2^(t+1)), ∑ z ∈ range (2^(t+2)),
      loc ((N:ℤ)-t) (slack r b H i j)
        (fun u => hit (H i j) (cell u i) (cell u j)) w x (y/2) (z/2/2) *
        count A (ins (ins (ins H x) y) z) := by
  rw [triple h]
  apply select_nn
  intro u hu
  rw [←spare_card hu.1, sum_loc]
  have card := spare_card hu.1
  exact mul_nonneg
    (mul_nonneg (by omega) (sub_nonneg.mpr (remaining h hu ne)))
    (mul_nonneg (by omega) (sq_nonneg _))

/-- Product of the two remaining page counts on a common root. -/
def productRow (D u v : ℤ) (I J : ℕ → ℤ) (x y : ℕ) :=
  u*v-D*v*I x-D*u*J x+D*I x*(J x+(D-1)*J y)

theorem sum_product {α : Type} [DecidableEq α] (U : Finset α) (m : α → ℕ)
    (u v : ℤ) (I J : ℕ → ℤ) :
    (∑ x ∈ U, ∑ y ∈ U.erase x, productRow U.card u v I J (m x) (m y)) =
      (U.card:ℤ)*((U.card:ℤ)-1)*(u-∑ z ∈ U, I (m z))*(v-∑ z ∈ U, J (m z)) := by
  have pt x (hx : x ∈ U) :
      (∑ y ∈ U.erase x, productRow U.card u v I J (m x) (m y)) =
      ((U.card:ℤ)-1)*(u*v - U.card*v*I (m x) - U.card*u*J (m x)
        + U.card*I (m x)*(∑ z ∈ U, J (m z))) := by
    simp only [productRow,sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum,sum_erase_eq_sub hx]
    ring
  rw [sum_congr rfl pt]
  simp only [←mul_sum,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,←sum_mul]
  ring

theorem product_nn (h : Avoiding r b A) (H : Mat t) {i j a c : Fin t}
    (ne : i ≠ j) (ne' : a ≠ c) (lt : t < N) :
    0 ≤ ∑ x ∈ range (2^t), ∑ y ∈ range (2^(t+1)),
      productRow ((N:ℤ)-t) (slack r b H i j) (slack r b H a c)
        (fun u => hit (H i j) (cell u i) (cell u j))
        (fun u => hit (H a c) (cell u a) (cell u c)) x (y/2) *
        count A (ins (ins H x) y) := by
  rw [double h]
  apply select_nn
  intro u hu
  rw [←spare_card hu.1, sum_product]
  have card := spare_card hu.1
  exact mul_nonneg (mul_nonneg (mul_nonneg (by omega) (by omega))
    (sub_nonneg.mpr (remaining h hu ne))) (sub_nonneg.mpr (remaining h hu ne'))

end LeapsInBounds.Proofs.BookRamseyMore.Flags
