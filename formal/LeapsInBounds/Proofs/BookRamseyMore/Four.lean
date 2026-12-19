module

public import LeapsInBounds.Proofs.BookRamseyWeighted

@[expose] public section

/-! A degree budget for ordered pairs of pages. For a red edge with large
degree sum every pair of pages completes a four-clique. On all other red
edges the coefficient is nonpositive, so we may discard nonadjacent pages. -/

open Finset
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.BookRamsey
namespace LeapsInBounds.Proofs.BookRamseyMore

variable {N : ℕ} {r b : ℤ} {A : Fin N → Fin N → ℤ}

theorem comm (h : Avoiding r b A) (i j : Fin N) : common A i j = common A j i := by
  rw [← card_redCommon h, ← card_redCommon h, redCommon, redCommon, Finset.inter_comm]

theorem cross (h : Avoiding r b A) (i j : Fin N) :
    common A i j = ∑ z, A i z * A j z := by
  unfold common
  exact sum_congr rfl fun z _ => by rw [h.symm z j]

theorem common_nn (h : Avoiding r b A) (i j : Fin N) : 0 ≤ common A i j :=
  (card_redCommon h i j) ▸ Int.natCast_nonneg _

theorem deg_card (h : Avoiding r b A) (i : Fin N) : deg A i ≤ N := by
  rw [← card_redNeighbors h]
  exact_mod_cast (card_le_univ (redNeighbors A i)).trans_eq (Fintype.card_fin N)

def pages (A : Fin N → Fin N → ℤ) (i j k l : Fin N) : ℤ :=
  A i j * (A i k * A j k) * (A i l * A j l) * (if k = l then 0 else 1)

def clique (A : Fin N → Fin N → ℤ) (i j k l : Fin N) : ℤ :=
  A i j * (A i k * A j k) * (A i l * A j l) * A k l

theorem count_pages (h : Avoiding r b A) (i j : Fin N) :
    ∑ k, ∑ l, pages A i j k l = A i j * (common A i j * (common A i j - 1)) := by
  let f := fun k => A i k * A j k
  have pt (k l : Fin N) : pages A i j k l =
      A i j * (f k * f l - (if l = k then f k else 0)) := by
    by_cases e : k = l
    · subst l
      rcases h.binary i k with p|p <;> rcases h.binary j k with q|q <;>
        simp [pages,f,p,q]
    simp [pages,f,e,Ne.symm e]
    ring
  have hf : (∑ k, f k) = common A i j := (cross h i j).symm
  simp only [pt, ← mul_sum, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true, ← sum_mul, hf]
  ring

theorem clique_degrees (h : Avoiding r b A) {i j k l : Fin N}
    (ij : A i j = 1) (ik : A i k = 1) (jk : A j k = 1)
    (il : A i l = 1) (jl : A j l = 1) (kl : A k l = 1) :
    deg A i + deg A j + deg A k + deg A l ≤ N + 6*r := by
  have pt (z : Fin N) : A i z + A j z + A k z + A l z ≤
      1 + A i z*A j z + A i z*A k z + A j z*A k z +
        A i z*A l z + A j z*A l z + A k z*A l z := by
    rcases h.binary i z with e|e <;> rcases h.binary j z with f|f <;>
      rcases h.binary k z with g|g <;> rcases h.binary l z with t|t <;>
      norm_num [e,f,g,t]
  have s := sum_le_sum (s:=univ) fun z _ => pt z
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, ← cross h] at s
  unfold deg
  linarith only [s,h.red_cap i j ij,h.red_cap i k ik,h.red_cap j k jk,
    h.red_cap i l il,h.red_cap j l jl,h.red_cap k l kl]

theorem keep_clique (h : Avoiding r b A) {C : ℤ} (hC : b+5*r ≤ C) (i j k l : Fin N) :
    pages A i j k l * (deg A i + deg A j - C) ≤
      clique A i j k l * (deg A i + deg A j - C) := by
  by_cases kl : k=l
  · subst l; simp [pages,clique,h.loopless]
  rcases h.binary k l with e|e
  · rcases h.binary i j with a|a
    · simp [pages,clique,a]
    rcases h.binary i k with p|p
    · simp [pages,clique,p]
    rcases h.binary j k with q|q
    · simp [pages,clique,q]
    rcases h.binary i l with u|u
    · simp [pages,clique,u]
    rcases h.binary j l with v|v
    · simp [pages,clique,v]
    have t : deg A i + deg A j ≤ C := by
      by_contra! bad
      have z := (common_red_clique h a (lt_of_le_of_lt hC bad)).1 k l p q u v kl
      omega
    simp [pages,clique,e,a,p,q,u,v,kl,t]
  simp [pages,clique,kl,e]

theorem swap_blocks (f : Fin N → Fin N → Fin N → Fin N → ℤ) :
    (∑ i, ∑ j, ∑ k, ∑ l, f i j k l) = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
  have hf := sum_comm (s := (univ : Finset (Fin N × Fin N))) (t := univ)
    (f := fun (x y : Fin N × Fin N) => f x.1 x.2 y.1 y.2)
  simpa only [Fintype.sum_prod_type] using hf

theorem four_sum (h : Avoiding r b A) {C : ℤ} (hC : b+5*r ≤ C) (hc : (N:ℤ)+6*r ≤ 2*C) :
    (∑ i, ∑ j, A i j * (common A i j * (common A i j - 1)) * (2*deg A i - C)) ≤ 0 := by
  let f := fun i j => A i j * (common A i j * (common A i j - 1))
  have sy (i j) : f i j = f j i := by unfold f; rw [h.symm i j,comm h i j]
  have s1 : (∑ i, ∑ j, f i j * (2*deg A i-C)) = ∑ i, ∑ j, f i j * (deg A i+deg A j-C) := by
    have eq : (∑ i, ∑ j, f i j * deg A i) = ∑ i, ∑ j, f i j * deg A j := by
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [sy j i]
    simp only [mul_sub,mul_add,mul_left_comm _ (2:ℤ),sum_add_distrib,sum_sub_distrib,
      ← mul_sum]
    linarith
  let g := fun i j k l => clique A i j k l * (deg A i + deg A j - C)
  have s2 : (∑ i, ∑ j, f i j * (deg A i+deg A j-C)) ≤ ∑ i, ∑ j, ∑ k, ∑ l, g i j k l := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    unfold f
    rw [← count_pages h]
    simp only [sum_mul]
    exact sum_le_sum fun k _ => sum_le_sum fun l _ => keep_clique h hC i j k l
  have pt (i j k l) : g i j k l + g k l i j ≤ 0 := by
    have syc : clique A k l i j = clique A i j k l := by
      unfold clique
      rw [h.symm k i,h.symm l i,h.symm k j,h.symm l j]
      ring
    dsimp only [g]
    rw [syc,← mul_add]
    rcases h.binary i j with a|a
    · simp [clique,a]
    rcases h.binary i k with p|p
    · simp [clique,p]
    rcases h.binary j k with q|q
    · simp [clique,q]
    rcases h.binary i l with u|u
    · simp [clique,u]
    rcases h.binary j l with v|v
    · simp [clique,v]
    rcases h.binary k l with e|e
    · simp [clique,e]
    have z := clique_degrees h a p q u v e
    simp [clique,a,p,q,u,v,e]
    omega
  have t : (∑ i, ∑ j, ∑ k, ∑ l, (g i j k l + g k l i j)) ≤ 0 :=
    sum_nonpos fun i _ => sum_nonpos fun j _ => sum_nonpos fun k _ =>
      sum_nonpos fun l _ => pt i j k l
  simp only [sum_add_distrib,← swap_blocks g] at t
  change (∑ i, ∑ j, f i j * (2*deg A i-C)) ≤ 0
  linarith only [s1,s2,t]
end LeapsInBounds.Proofs.BookRamseyMore
