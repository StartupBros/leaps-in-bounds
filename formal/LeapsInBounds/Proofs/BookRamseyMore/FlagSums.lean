module

public import LeapsInBounds.Proofs.BookRamseyMore.Embeddings

@[expose] public section

/-! Two elementary constraints on labelled subgraph counts. The first
uses the unused pages of each edge. The second sums a square over each
injection of a root. Both sums involve subgraphs of exactly the same order. -/

open Finset
open LeapsInBounds.Proofs.BookRamseyWeighted
namespace LeapsInBounds.Proofs.BookRamseyMore.Flags

variable {N t : ℕ} {A : Mat N} {r b : ℤ}

theorem sel_count (A : Mat N) (H : Mat t) (w : ℤ) :
    w * count A H = select A H (fun _ => w) := by
  simp only [count,select,mul_sum,mul_ite,mul_one,mul_zero]

theorem single (h : Avoiding r b A) (H : Mat t) (w : ℕ → ℤ) :
    (∑ m ∈ range (2^t), w m * count A (ins H m)) =
      select A H fun u => ∑ x ∈ spare u, w (mask A u x) := by
  simp only [sel_count]
  exact expand h H (fun m _ => w m)

theorem double (h : Avoiding r b A) (H : Mat t) (f : ℕ → ℕ → ℤ) :
    (∑ i ∈ range (2^t), ∑ j ∈ range (2^(t+1)), f i (j/2) * count A (ins (ins H i) j)) =
      select A H fun u => ∑ x ∈ spare u, ∑ y ∈ (spare u).erase x, f (mask A u x) (mask A u y) := by
  have inner (i : ℕ) : (∑ j ∈ range (2^(t+1)), f i (j/2) * count A (ins (ins H i) j)) =
      select A (ins H i) (fun v => ∑ y ∈ spare v, f i (mask A v y/2)) :=
    single h (ins H i) (fun j => f i (j/2))
  simp only [inner]
  rw [expand h H (fun i v => ∑ y ∈ spare v, f i (mask A v y/2))]
  simp only [spare_cons,mask_cons h]

theorem grows (h : Avoiding r b A) (H : Mat t) (lt : t < N) (p : 0 < count A H) :
    ∃ i : ℕ, i < 2^t ∧ 0 < count A (ins H i) := by
  have a := single h H (fun _ => 1)
  simp only [one_mul,sum_const, nsmul_eq_mul,mul_one] at a
  have eq : select A H (fun u => ((spare u).card:ℤ)) = ((N:ℤ)-t)*count A H := by
    rw [sel_count]
    unfold select
    apply sum_congr rfl
    intro u _
    split
    · next hu => exact spare_card hu.1
    rfl
  rw [eq] at a
  by_contra! bad
  have s := sum_nonpos (s:=range (2^t)) fun i hi => bad i (mem_range.mp hi)
  have z := mul_pos (show 0 < (N:ℤ)-t by omega) p
  omega

def hit (c x y : ℤ) := if c = 1 then x*y else (1-x)*(1-y)

def inside (H : Mat t) (i j : Fin t) :=
  ∑ k, if k=i ∨ k=j then 0 else hit (H i j) (H i k) (H j k)

def slack (r b : ℤ) (H : Mat t) (i j : Fin t) :=
  (if H i j = 1 then r else b) - inside H i j

theorem remaining (h : Avoiding r b A) {H : Mat t} {u : Fin t → Fin N}
    (hu : Fits A H u) {i j : Fin t} (ne : i ≠ j) :
    (∑ x ∈ spare u, hit (H i j) (cell (mask A u x) i) (cell (mask A u x) j)) ≤
      slack r b H i j := by
  let f (x : Fin N) := if x = u i ∨ x = u j then (0:ℤ) else hit (H i j) (A (u i) x) (A (u j) x)
  have pt : (∑ x, f x) ≤ if H i j = 1 then r else b := by
    have e := hu.2 i j
    rcases h.binary (u i) (u j) with c|c
    · rw [← e,c,ite_eq_right (by decide : (0:ℤ) ≠ 1)]
      refine le_trans (le_of_eq ?_) (h.blue_cap _ _ (hu.1.ne ne) c)
      refine sum_congr rfl fun x _ => ?_
      by_cases p : x=u i
      · subst x; simp [f,blueAdj]
      by_cases q : x=u j
      · subst x; simp [f,blueAdj]
      simp [f,hit,blueAdj,p,q,Ne.symm p,h.symm x (u j),←e,c]
    rw [←e,c,ite_eq_left rfl]
    refine le_trans (le_of_eq ?_) (h.red_cap _ _ c)
    refine sum_congr rfl fun x _ => ?_
    by_cases p : x=u i
    · subst x; simp [f,h.loopless]
    by_cases q : x=u j
    · subst x; simp [f,h.loopless]
    simp [f,hit,p,q,h.symm x (u j),←e,c]
  have old : ∑ x ∈ univ.image u, f x = inside H i j := by
    rw [sum_image hu.1.injOn]
    refine sum_congr rfl fun k _ => ?_
    simp only [f,hu.1.eq_iff,hu.2]
  have fresh (x) (hx : x ∈ spare u) : f x =
      hit (H i j) (cell (mask A u x) i) (cell (mask A u x) j) := by
    have t := spare_mem.mp hx
    have ni : x ≠ u i := fun e => t ⟨i,e.symm⟩
    have nj : x ≠ u j := fun e => t ⟨j,e.symm⟩
    simp [f,ni,nj,(mask_spec h u x).2,h.symm x (u i),h.symm x (u j)]
  have part : (∑ x ∈ spare u, f x) + ∑ x ∈ univ.image u, f x = ∑ x, f x :=
    sum_sdiff (subset_univ _)
  rw [old,sum_congr rfl fresh] at part
  unfold slack
  omega

theorem slack_nn (h : Avoiding r b A) {H : Mat t} {u : Fin t → Fin N}
    (hu : Fits A H u) {i j : Fin t} (ne : i ≠ j) : 0 ≤ slack r b H i j := by
  refine le_trans ?_ (remaining h hu ne)
  refine sum_nonneg fun x _ => ?_
  rw [(mask_spec h u x).2, (mask_spec h u x).2]
  rcases h.binary x (u i) with e|e <;> rcases h.binary x (u j) with p|p <;>
    unfold hit <;> split <;> norm_num [e,p]

theorem forbidden (h : Avoiding r b A) {H : Mat t} {i j : Fin t} (ne : i ≠ j)
    (bad : slack r b H i j < 0) : count A H = 0 := by
  apply sum_eq_zero
  intro u _
  split
  · next hu => exact (not_lt.mpr (slack_nn h hu ne) bad).elim
  rfl

def pageRow (N : ℕ) (r b : ℤ) (H : Mat t) (i j : Fin t) (x : ℕ) :=
  slack r b H i j - ((N:ℤ)-t)*hit (H i j) (cell x i) (cell x j)

theorem pageRow_nn (h : Avoiding r b A) (H : Mat t) {i j : Fin t} (ne : i ≠ j) :
    0 ≤ ∑ x ∈ range (2^t), pageRow N r b H i j x * count A (ins H x) := by
  rw [single h]
  refine select_nn fun u hu => ?_
  have rem := remaining h hu ne
  have sz := spare_card hu.1
  have z := mul_le_mul_of_nonneg_left rem (show 0 ≤ (N:ℤ) - t by omega)
  simp only [pageRow,sum_sub_distrib,sum_const,nsmul_eq_mul,←mul_sum,sz]
  exact sub_nonneg.mpr z

theorem sum_square {α : Type} [DecidableEq α] (s : Finset α) (f : α → ℤ) :
    (∑ i ∈ s, ∑ j ∈ s.erase i, (f i * f i + ((s.card:ℤ)-1)*f i * f j)) =
      ((s.card:ℤ)-1)*(∑ i ∈ s, f i)^2 := by
  have pt (i) (hi : i ∈ s) :
      (∑ j ∈ s.erase i, (f i*f i + ((s.card:ℤ)-1)*f i*f j)) =
      ((s.card:ℤ)-1)*f i*(∑ j ∈ s, f j) := by
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum,sum_erase_eq_sub hi]
    ring
  rw [sum_congr rfl pt,←sum_mul,←mul_sum]
  ring

def squareRow (N t : ℕ) (w : ℕ → ℤ) (i j : ℕ) :=
  w i * w i + ((N:ℤ)-t-1)*w i*w j

theorem squareRow_nn (h : Avoiding r b A) (H : Mat t) (w : ℕ → ℤ) (lt : t < N) :
    0 ≤ (∑ i ∈ range (2^t), ∑ j ∈ range (2^(t+1)),
      squareRow N t w i (j/2) * count A (ins (ins H i) j)) := by
  rw [double h]
  refine select_nn fun u hu => ?_
  have sz := spare_card hu.1
  have eq := sum_square (spare u) (fun x => w (mask A u x))
  rw [sz] at eq
  unfold squareRow
  rw [eq]
  exact mul_nonneg (by omega) (sq_nonneg _)

end LeapsInBounds.Proofs.BookRamseyMore.Flags
