module

public import LeapsInBounds.Proofs.TernaryCoveringSphere
import Mathlib.Tactic

/-! Habsieger's three-coordinate proof for the seven-match football pool
problem (1996). We use the integer multiplicities of the 27 projected
prefixes and nonnegative linear combinations of their covering inequalities. -/
namespace LeapsInBounds.Proofs.TernaryCoveringHabsieger
open Finset CoveringCode TernaryCoveringSphere
private abbrev F := Fin 3
private abbrev P := F × F × F
private abbrev W (n : ℕ) := Fin n → F
/-- Distance between ternary prefixes of length three. -/
@[expose] public def prefixDistance (x y : Fin 3 × Fin 3 × Fin 3) : ℕ :=
  let diff (a b : Fin 3) : ℕ := if a = b then 0 else 1
  diff x.1 y.1 + diff x.2.1 y.2.1 + diff x.2.2 y.2.2
private abbrev dist := prefixDistance
private def kernel (k : ℕ) (x y : P) : ℕ :=
  if prefixDistance x y = 0 then k else if prefixDistance x y = 1 then 1 else 0
private def dot (a b : P → ℕ) := ∑ x, a x * b x
private def score (k : ℕ) (v : P → ℕ) (x : P) := dot (kernel k x) v
private def head {k : ℕ} (c : W (k+3)) : P := (c 0, Fin.tail c 0, Fin.tail (Fin.tail c) 0)
private def tail {k : ℕ} (c : W (k+3)) : W k := Fin.tail (Fin.tail (Fin.tail c))
private def glue {k : ℕ} (x : P) (y : W k) : W (k+3) :=
  Fin.cons x.1 (Fin.cons x.2.1 (Fin.cons x.2.2 y))

private theorem glue_dist {k : ℕ} (x : P) (y : W k) (c : W (k+3)) :
    hammingDist (glue x y) c = dist x (head c) + hammingDist y (tail c) := by
  simp only [glue,dist,prefixDistance,head,tail,hammingDist_eq_tail (Fin.cons _ _),Fin.cons_zero,Fin.tail_cons,Nat.add_assoc]
  rfl

private def counts {k : ℕ} (C : Finset (W (k+3))) (x : P) : ℕ :=
  ∑ c ∈ C, if head c = x then 1 else 0

private theorem sum_counts {k : ℕ} (C : Finset (W (k+3))) : ∑ x, counts C x = C.card := by
  unfold counts
  rw [sum_comm]
  simp

private theorem dot_counts {k : ℕ} (C : Finset (W (k+3))) (w : P → ℕ) :
    dot w (counts C) = ∑ c ∈ C, w (head c) := by
  unfold dot counts
  simp_rw [mul_sum]
  rw [sum_comm]
  simp [mul_ite]

private theorem prefix_cover {k : ℕ} (C : Finset (W (k+3))) (hC : IsCovering 1 C) (x : P) :
    3^k ≤ score (volume k 1) (counts C) x := by
  classical
  let region (c : W (k+3)) : Finset (W k) :=
    if dist x (head c) = 0 then ball (tail c) 1
    else if dist x (head c) = 1 then {tail c} else ∅
  have cap (c : W (k+3)) : (region c).card = kernel (volume k 1) x (head c) := by
    unfold region kernel; split_ifs <;> simp [card_ball]
  have sub : (univ : Finset (W k)) ⊆ C.biUnion region := by
    intro y _
    obtain ⟨c,hc,hd⟩ := hC (glue x y)
    rw [glue_dist] at hd
    refine mem_biUnion.mpr ⟨c,hc,?_⟩
    by_cases h : dist x (head c) = 0
    · simp [region,h,mem_ball]; omega
    · have h₁ : dist x (head c) = 1 := by omega
      have hy : hammingDist y (tail c) = 0 := by omega
      simp [region,h₁,eq_of_hammingDist_eq_zero hy]
  calc
    3^k = (univ : Finset (W k)).card := by simp [W]
    _ ≤ (C.biUnion region).card := card_le_card sub
    _ ≤ ∑ c ∈ C, (region c).card := card_biUnion_le
    _ = score (volume k 1) (counts C) x := by simp only [cap,score,dot_counts]

/-- Necessary inequalities for the multiplicities of all three-coordinate
prefixes in a radius-one ternary covering. A center with the same prefix can
cover a radius-one ball of suffixes; one differing prefix symbol leaves a
single possible suffix. -/
public theorem three_coordinate_counts {k : ℕ} (C : Finset (Fin (k+3) → Fin 3))
    (hC : IsCovering 1 C) :
    ∃ N : (Fin 3 × Fin 3 × Fin 3) → ℕ, (∑ x, N x) = C.card ∧ ∀ x,
      3^k ≤ ∑ y, (if prefixDistance x y = 0 then volume k 1 else
        if prefixDistance x y = 1 then 1 else 0) * N y :=
  ⟨counts C,sum_counts C,prefix_cover C hC⟩

/-- The three-coordinate capacity inequality for arbitrary ternary covering
radius. A prefix at distance d leaves a suffix ball of radius R-d. -/
public theorem three_coordinate_ball_counts {k R : ℕ} (C : Finset (Fin (k+3) → Fin 3))
    (hC : IsCovering R C) :
    ∃ N : (Fin 3 × Fin 3 × Fin 3) → ℕ, (∑ x, N x) = C.card ∧ ∀ x,
      3^k ≤ ∑ y, (if prefixDistance x y ≤ R then volume k (R-prefixDistance x y) else 0)*N y := by
  classical
  refine ⟨counts C,sum_counts C,fun x => ?_⟩
  let weight (y : P) := if dist x y ≤ R then volume k (R-dist x y) else 0
  let region (c : W (k+3)) := if dist x (head c) ≤ R then ball (tail c) (R-dist x (head c)) else ∅
  have cap (c : W (k+3)) : (region c).card = weight (head c) := by
    unfold region weight; split_ifs <;> simp [card_ball]
  have sub : (univ : Finset (W k)) ⊆ C.biUnion region := by
    intro y _
    obtain ⟨c,hc,hd⟩ := hC (glue x y)
    rw [glue_dist] at hd
    refine mem_biUnion.mpr ⟨c,hc,?_⟩
    have le : dist x (head c) ≤ R := by omega
    simp only [region,ite_eq_left le,mem_ball]; omega
  calc
    3^k = (univ : Finset (W k)).card := by simp [W]
    _ ≤ (C.biUnion region).card := card_le_card sub
    _ ≤ ∑ c ∈ C, (region c).card := card_biUnion_le
    _ = dot weight (counts C) := by simp only [cap,dot_counts]

/-- The same projection inequality for an indexed family of distinct centers.
This form keeps the connection to the original coordinates and their marginals. -/
public theorem indexed_prefix_capacity {k : ℕ} {I : Type*} [Fintype I]
    (f : I → Fin (k+3) → Fin 3) (inj : Function.Injective f)
    (cover : ∀ w, ∃ i, hammingDist w (f i) ≤ 1) (x : Fin 3 × Fin 3 × Fin 3) :
    3^k ≤ ∑ i, let d := prefixDistance x (f i 0, Fin.tail (f i) 0, Fin.tail (Fin.tail (f i)) 0)
               if d = 0 then volume k 1 else if d = 1 then 1 else 0 := by
  classical
  have hc : IsCovering 1 (univ.image f) := by
    intro w
    obtain ⟨i,hi⟩ := cover w
    exact ⟨f i,mem_image_of_mem _ (mem_univ _),hi⟩
  have h := prefix_cover (univ.image f) hc x
  rw [score,dot_counts,sum_image (fun _ _ _ _ eq => inj eq)] at h
  exact h

/-- For an arbitrary split into prefix and suffix coordinates, an indexed
radius-one covering has enough total capacity over each fixed prefix. -/
public theorem indexed_slice_capacity {m k : ℕ} {I : Type*} [Fintype I]
    (f : I → Fin (m+k) → Fin 3) (cover : ∀ w, ∃ i, hammingDist w (f i) ≤ 1) (x : Fin m → Fin 3) :
    3^k ≤ ∑ i, let d := hammingDist x (fun j => f i (Fin.castAdd k j))
               if d = 0 then volume k 1 else if d = 1 then 1 else 0 := by
  classical
  let d (i : I) := hammingDist x (fun j => f i (Fin.castAdd k j))
  let t (i : I) (j : Fin k) := f i (Fin.natAdd m j)
  let region (i : I) : Finset (Fin k → Fin 3) :=
    if d i = 0 then ball (t i) 1 else if d i = 1 then {t i} else ∅
  have split (i : I) (y : Fin k → Fin 3) :
      hammingDist (Fin.append x y) (f i) = d i + hammingDist y (t i) := by
    unfold hammingDist d t hammingDist
    simp only [card_filter]
    rw [Fin.sum_univ_add]
    simp [Fin.append_left,Fin.append_right]
  have sub : (univ : Finset (Fin k → Fin 3)) ⊆ univ.biUnion region := by
    intro y _
    obtain ⟨i,hi⟩ := cover (Fin.append x y)
    rw [split] at hi
    refine mem_biUnion.mpr ⟨i,mem_univ _,?_⟩
    by_cases h : d i = 0
    · simp [region,h,mem_ball]; omega
    · have h₁ : d i = 1 := by omega
      have hy : hammingDist y (t i) = 0 := by omega
      simp [region,h₁,eq_of_hammingDist_eq_zero hy]
  have cap (i : I) : (region i).card = (if d i = 0 then volume k 1 else if d i = 1 then 1 else 0) := by
    unfold region; split_ifs <;> simp [card_ball]
  calc
    3^k = (univ : Finset (Fin k → Fin 3)).card := by simp
    _ ≤ (univ.biUnion region).card := card_le_card sub
    _ ≤ ∑ i, (region i).card := card_biUnion_le
    _ = _ := sum_congr rfl (fun i _ => cap i)

private theorem dual (w v : P → ℕ) (k : ℕ) :
    dot w (score k v) = dot (fun y => ∑ x, w x * kernel k x y) v := by
  unfold dot score dot
  simp_rw [mul_sum, ← Nat.mul_assoc]
  rw [sum_comm]
  simp_rw [sum_mul]

-- Convolving weights 43, 0, 5, 4 on the four distance shells gives a
-- coefficient of 387 at the center and 63 at every other point.
private def firstWeight (x y : P) := (![43,0,5,4] : Fin 4 → ℕ) (Fin.ofNat 4 (dist x y))
private theorem five_le (N : P → ℕ) (small : ∑ x, N x ≤ 152) (h : ∀ x, 81 ≤ score 9 N x) (x : P) :
    5 ≤ N x := by
  have total : ∀ y, ∑ z, firstWeight y z = 135 := by decide +kernel
  have coef : ∀ y t, (∑ z, firstWeight y z * kernel 9 z t) = 63 + (if y = t then 324 else 0) := by decide +kernel
  have low : 135 * 81 ≤ dot (firstWeight x) (score 9 N) := by
    rw [← total x,sum_mul]
    exact sum_le_sum (fun y _ => Nat.mul_le_mul_left _ (h y))
  rw [dual] at low
  simp only [dot,coef,add_mul,sum_add_distrib,← mul_sum,ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true] at low
  omega

private def Valid (d : P → ℕ) := (∑ x, d x) ≤ 17 ∧ ∀ x, 6 ≤ score 6 d x

private theorem subtract_five (N : P → ℕ) (small : ∑ x, N x ≤ 152) (h : ∀ x, 81 ≤ score 9 N x) :
    Valid (fun x => N x - 5) := by
  let d (x : P) := N x - 5
  have eqn (x : P) : N x = d x + 5 := by have := five_le N small h x; dsimp [d]; omega
  have shift : (∑ x, N x) = (∑ x, d x) + 135 := by simp [eqn,sum_add_distrib]
  refine ⟨by change (∑ x, d x) ≤ 17; omega,?_⟩
  intro x
  have constant : ∀ y : P, (∑ t, kernel 9 y t) = 15 := by decide +kernel
  have decomp : score 9 N x = score 9 d x + 75 := by
    unfold score dot
    simp only [eqn,mul_add,sum_add_distrib,← sum_mul,constant]
    rfl
  have changeK : ∀ x y, kernel 9 x y = kernel 6 x y + (if x = y then 3 else 0) := by decide +kernel
  have sc : score 9 d x = score 6 d x + 3*d x := by
    unfold score dot
    simp only [changeK,add_mul,sum_add_distrib,ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
  have diag : kernel 6 x x * d x ≤ score 6 d x := by
    unfold score dot
    exact single_le_sum (f := fun y : P => kernel 6 x y * d y) (fun _ _ => Nat.zero_le _) (mem_univ x)
  have kxx : ∀ x : P, kernel 6 x x = 6 := by decide
  rw [kxx] at diag
  have hx := h x
  change 6 ≤ score 6 d x
  omega

private def relabel (a b c : Equiv.Perm F) : Equiv.Perm P := a.prodCongr (b.prodCongr c)

private theorem valid_relabel (d : P → ℕ) (valid : Valid d) (a b c : Equiv.Perm F) :
    Valid (fun x => d (relabel a b c x)) := by
  let e := relabel a b c
  have inv (x y : P) : kernel 6 (e x) (e y) = kernel 6 x y := by
    simp [e,relabel,kernel,prefixDistance]
    rfl
  refine ⟨(Equiv.sum_comp e d).le.trans valid.1,fun x => ?_⟩
  have hx := valid.2 (e x)
  have he := Equiv.sum_comp e (fun y => kernel 6 (e x) y * d y)
  simp only [inv] at he
  exact hx.trans he.symm.le

private theorem normalize (d : P → ℕ) (valid : Valid d) :
    ∃ D : P → ℕ, Valid D ∧ D (0,0,0) = 0 ∧ D (0,0,1) = 0 ∧ D (0,0,2) ≤ 1 := by
  have thin : ∃ a b : F, ∑ z, d (a,b,z) ≤ 1 := by
    by_contra! h
    have hh := sum_le_sum (s := (univ : Finset F)) (fun a _ =>
      sum_le_sum (s := (univ : Finset F)) (fun b _ => (show 2 ≤ ∑ z, d (a,b,z) from h a b)))
    have total := valid.1
    simp only [Fintype.sum_prod_type] at total
    simp at hh
    omega
  obtain ⟨a,b,small⟩ := thin
  have hs : d (a,b,0) + (d (a,b,1) + d (a,b,2)) ≤ 1 := by simpa [Fin.sum_univ_succ] using small
  have choose : ∃ g : Equiv.Perm F, d (a,b,g 0) = 0 ∧ d (a,b,g 1) = 0 ∧ d (a,b,g 2) ≤ 1 := by
    by_cases h₀ : d (a,b,0) = 0
    · by_cases h₁ : d (a,b,1) = 0
      · exact ⟨Equiv.refl _,h₀,h₁,by change d (a,b,2) ≤ 1; omega⟩
      · refine ⟨Equiv.swap 1 2,?_⟩
        simp [Equiv.swap_apply_def]; omega
    · refine ⟨Equiv.swap 0 2,?_⟩
      simp [Equiv.swap_apply_def]; omega
  obtain ⟨g,hg⟩ := choose
  let e := relabel (Equiv.swap 0 a) (Equiv.swap 0 b) g
  exact ⟨fun x => d (e x),valid_relabel d valid _ _ _,by simpa [e,relabel] using hg⟩

private abbrev special : P := (0,0,2)
private theorem weighted_bound (d w u : P → ℕ) (valid : Valid d)
    (units : ∀ x, u x ≤ u x * d x) (k extra : ℕ) (one : d special ≤ 1)
    (cap : ∀ y, d y = 0 ∨ (∑ x, w x * kernel 6 x y) + u y ≤ k + (if y = special then extra else 0)) :
    6 * (∑ x, w x) + (∑ x, u x) ≤ k*17+extra := by
  have low : 6 * (∑ x, w x) ≤ dot w (score 6 d) := by
    rw [mul_comm,sum_mul]
    exact sum_le_sum (fun x _ => Nat.mul_le_mul_left _ (valid.2 x))
  have more := sum_le_sum (s := univ) (fun x _ => units x)
  change (∑ x, u x) ≤ dot u d at more
  have high := sum_le_sum (s := univ) (fun y _ => show
    ((∑ x, w x * kernel 6 x y) + u y) * d y ≤
    (k + (if y = special then extra else 0))*d y from (by
      rcases cap y with zero | small
      · simp [zero]
      · exact Nat.mul_le_mul_right _ small))
  rw [dual] at low
  simp only [dot] at low more
  simp only [add_mul,sum_add_distrib,ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true,← mul_sum] at high
  have total := Nat.mul_le_mul_left k valid.1
  have tiny : extra * d special ≤ extra := by simpa using Nat.mul_le_mul_left extra one
  omega

-- Entries are indexed by the three ternary coordinates in lexicographic
-- order. Every coefficient comparison for both tables is checked in Lean.
private def weightsA (x : P) : ℕ :=
  (![
    ![![19,19,0], ![0,0,1], ![0,0,2]],
    ![![0,0,1], ![2,2,3], ![3,3,0]],
    ![![0,0,2], ![3,3,0], ![1,1,13]]
  ] : F → F → F → ℕ) x.1 x.2.1 x.2.2

-- The first set of nonnegative weights forces a positive entry at (2,2,2).
private theorem corner (d : P → ℕ) (valid : Valid d)
    (z₀ : d (0,0,0) = 0) (z₁ : d (0,0,1) = 0) (small : d special ≤ 1) : 1 ≤ d (2,2,2) := by
  by_contra! zero
  have coef : ∀ y : P, y = (0,0,0) ∨ y = (0,0,1) ∨ y = (2,2,2) ∨
      (∑ x, weightsA x * kernel 6 x y) ≤ 26 + (if y = special then 18 else 0) := by decide +kernel
  have h := weighted_bound d weightsA (fun _ => 0) valid (fun _ => by simp) 26 18 small (fun y => by
    rcases coef y with rfl | rfl | rfl | bound
    · exact Or.inl z₀
    · exact Or.inl z₁
    · exact Or.inl (by omega)
    · exact Or.inr (by simpa using bound))
  have val : 6*(∑ x, weightsA x) = 468 := by decide +kernel
  simp [val] at h

-- The second combination uses the four positive corners simultaneously.
private def weightsB (x : P) : ℕ :=
  (![
    ![![6,6,0], ![0,0,1], ![0,0,1]],
    ![![0,0,1], ![1,1,0], ![1,1,0]],
    ![![0,0,1], ![1,1,0], ![1,1,0]]
  ] : F → F → F → ℕ) x.1 x.2.1 x.2.2

private def bonus (x : P) : ℕ := if x.1 ≠ 0 ∧ x.2.1 ≠ 0 ∧ x.2.2 = 2 then 5 else 0

private theorem impossible (d : P → ℕ) (valid : Valid d) : False := by
  obtain ⟨D,h,z₀,z₁,small⟩ := normalize d valid
  have positive (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) : 1 ≤ D (a,b,2) := by
    let e := relabel (Equiv.swap 2 a) (Equiv.swap 2 b) (Equiv.refl _)
    have fixed {t : F} : e (0,0,t) = (0,0,t) := by
      simp [e,relabel,Equiv.swap_apply_of_ne_of_ne,Ne.symm ha,Ne.symm hb]
    have hc := corner (fun y => D (e y)) (valid_relabel D h _ _ _)
      (by simpa [fixed] using z₀) (by simpa [fixed] using z₁) (by simpa [special,fixed] using small)
    simpa [e,relabel] using hc
  have units (x : P) : bonus x ≤ bonus x * D x := by
    obtain ⟨a,b,c⟩ := x
    by_cases h : a ≠ 0 ∧ b ≠ 0 ∧ c = 2
    · obtain ⟨ha,hb,rfl⟩ := h
      have := positive a b ha hb
      simp [bonus,ha,hb]; omega
    · simp [bonus,h]
  have coef : ∀ y : P, y = (0,0,0) ∨ y = (0,0,1) ∨
      (∑ x, weightsB x * kernel 6 x y) + bonus y ≤ 9 + (if y = special then 7 else 0) := by decide +kernel
  have final := weighted_bound D weightsB bonus h units 9 7 small (fun y => by
    rcases coef y with rfl | rfl | hh
    · exact Or.inl z₀
    · exact Or.inl z₁
    · exact Or.inr hh)
  have val : 6*(∑ x, weightsB x) + (∑ x, bonus x) = 164 := by decide +kernel
  omega

/-- A nonnegative assignment to the 27 ternary triples cannot have total
at most seventeen when every unoccupied triple has at least six units in
its six neighbors. Giving the center weight six encodes this condition. -/
public theorem no_small_residual_cover (d : (Fin 3 × Fin 3 × Fin 3) → ℕ)
    (small : (∑ x, d x) ≤ 17)
    (covered : ∀ x, 6 ≤ ∑ y, (if prefixDistance x y = 0 then 6 else
      if prefixDistance x y = 1 then 1 else 0)*d y) : False :=
  impossible d ⟨small,covered⟩

/-- Laurent Habsieger's 1996 lower bound for seven ternary matches. -/
public theorem lower_7_1 : LowerBound 3 7 1 153 := by
  intro C hC
  by_contra! h
  have projections (x : P) : 81 ≤ score 9 (counts C) x :=
    prefix_cover (k := 4) C hC x
  have sum : (∑ x, counts C x) ≤ 152 := by rw [sum_counts]; omega
  exact impossible _ (subtract_five _ sum projections)

end LeapsInBounds.Proofs.TernaryCoveringHabsieger
