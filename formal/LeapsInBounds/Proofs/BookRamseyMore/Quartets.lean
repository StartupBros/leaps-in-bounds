module

public import LeapsInBounds.Proofs.BookRamseyMore.PairMass

@[expose] public section

open Finset
open LeapsInBounds.Proofs.BookRamseyWeighted
namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
variable {N t : ℕ} {A : Mat N} {r b : ℤ}

theorem mask_link (h : Avoiding r b A) (u : Fin t → Fin N) (x y : Fin N) :
    (mask A (extend x u) y) % 2 = (A x y).toNat := by
  have a := (mask_spec h (extend x u) y).2 0
  simp only [cell,Fin.val_zero,pow_zero,Nat.div_one,extend,Fin.cons_zero,h.symm y x] at a
  unfold extend
  omega

/-- A symmetric weight on a pair of vertices outside the root. -/
def linkIndex (t x y bit : ℕ) := min x y + 2^t * (max x y + 2^t * bit)

def links (A : Mat N) (u : Fin t → Fin N) (w : ℕ → ℤ) (x y : Fin N) :=
  w (linkIndex t (mask A u x) (mask A u y) (A x y).toNat)

theorem links_symm (h : Avoiding r b A) (u : Fin t → Fin N) (w : ℕ → ℤ) (x y : Fin N) :
    links A u w x y = links A u w y x := by
  unfold links linkIndex
  rw [min_comm,max_comm,h.symm x y]

def quartet (N t : ℕ) (w : ℕ → ℤ) (x y z a : ℕ) : ℤ :=
  pairCost ((N:ℤ)-t)
    (w (linkIndex t x (y/2) (y%2)))
    (w (linkIndex t x (z/2/2) (z/2%2)))
    (w (linkIndex t (y/2) (z/2/2) (z%2)))
    (w (linkIndex t (z/2/2) (a/2/2/2) (a%2)))

noncomputable def fourCount (A : Mat N) (H : Mat t) (f : ℕ → ℕ → ℕ → ℕ → ℤ) :=
  ∑ i ∈ range (2^t), ∑ j ∈ range (2^(t+1)), ∑ k ∈ range (2^(t+2)), ∑ l ∈ range (2^(t+3)),
    f i j k l * count A (ins (ins (ins (ins H i) j) k) l)

theorem four_eq (h : Avoiding r b A) (H : Mat t) (f : ℕ → ℕ → ℕ → ℕ → ℤ) :
    fourCount A H f =
      select A H fun u => ∑ x ∈ spare u, ∑ y ∈ (spare u).erase x,
        ∑ z ∈ ((spare u).erase x).erase y, ∑ a ∈ (((spare u).erase x).erase y).erase z,
          f (mask A u x) (mask A (extend x u) y)
            (mask A (extend y (extend x u)) z)
            (mask A (extend z (extend y (extend x u))) a) := by
  let g i j k (v : Fin (t+3) → Fin N) := ∑ a ∈ spare v, f i j k (mask A v a)
  let g' i j (v : Fin (t+2) → Fin N) := ∑ z ∈ spare v, g i j (mask A v z) (extend z v)
  let g'' i (v : Fin (t+1) → Fin N) := ∑ y ∈ spare v, g' i (mask A v y) (extend y v)
  have h1 i j k : (∑ l ∈ range (2^(t+3)), f i j k l * count A (ins (ins (ins (ins H i) j) k) l)) =
      select A (ins (ins (ins H i) j) k) (g i j k) := single h _ (f i j k)
  have h2 i j : (∑ k ∈ range (2^(t+2)), select A (ins (ins (ins H i) j) k) (g i j k)) =
      select A (ins (ins H i) j) (g' i j) := expand h _ (g i j)
  have h3 i : (∑ j ∈ range (2^(t+1)), select A (ins (ins H i) j) (g' i j)) =
      select A (ins H i) (g'' i) := expand h _ (g' i)
  simp only [fourCount,h1,h2,h3]
  rw [expand h H g'']
  simp only [g'',g',g,spare_cons]

theorem quartet_nn (h : Avoiding r b A) (H : Mat t) (w : ℕ → ℤ)
    (le : t+3 ≤ N) : 0 ≤ fourCount A H (quartet N t w) := by
  rw [four_eq h]
  apply select_nn
  intro u hu
  have sz := spare_card hu.1
  have a := pair_square (spare u) (links A u w) (links_symm h u w)
  simp only [sz,links] at a
  simp only [quartet,mask_cons h,mask_link h]
  rw [a]
  exact mul_nonneg (mul_nonneg (by omega) (by omega)) (sq_nonneg _)

end LeapsInBounds.Proofs.BookRamseyMore.Flags
