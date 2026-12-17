module

public import LeapsInBounds.Statements.CoveringCode
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic

/-! Five ternary centers cannot cover length `3m` at radius `2m-1` for `m ≥ 2`.
View each coordinate as a column of five symbols. A column with a unique
singleton partitions the other four rows into two pairs. Its tag records
which of the three pairings occurs. Two columns of the same tag can be
combined with any third column to disagree with every row at least twice. -/

namespace LeapsInBounds.Proofs.TernaryCoveringSmall

open Finset CoveringCode

private abbrev Row := Fin 5
private abbrev Symbol := Fin 3
private abbrev Column := Row → Symbol

-- A symbol occurring only in row i, or absent from the column.
private def Rare (c : Column) (i : Row) : Prop :=
  ∃ a : Symbol, ∀ j, a = c j → j = i

private def Flexible (c : Column) : Prop :=
  ∃ i j : Row, i ≠ j ∧ Rare c i ∧ Rare c j

private def Aligned (c d : Column) : Prop :=
  ∀ i j, c i = c j ↔ d i = d j

-- Row r is the singleton. The first of the other four rows is paired with
-- their (t+1)-st row, counting from zero.
private def pattern (r : Row) (t : Symbol) (i : Row) : Symbol :=
  if i = r then 0 else
    let j := if i.val < r.val then i.val else i.val - 1
    if j = 0 ∨ j = t.val + 1 then 1 else 2

private def Tagged (c : Column) (t : Symbol) : Prop :=
  Flexible c ∨ ∃ i : Row, Rare c i ∧ Aligned c (pattern i t)

-- The only partitions of five rows into three nonempty classes have sizes
-- (3,1,1) and (2,2,1). The finite check also handles an absent symbol.
private theorem tag_exists (c : Column) : ∃ t, Tagged c t := by
  have table : ∀ a b d e f : Symbol, ∃ t, Tagged (![a,b,d,e,f]) t := by
    unfold Tagged Flexible Rare Aligned
    decide +kernel
  have h := table (c 0) (c 1) (c 2) (c 3) (c 4)
  have heq : ![c 0, c 1, c 2, c 3, c 4] = c := by funext i; fin_cases i <;> rfl
  rwa [heq] at h

private theorem has_rare {c : Column} {t : Symbol} (h : Tagged c t) : ∃ i, Rare c i := by
  rcases h with ⟨i, j, _, hi, _⟩ | ⟨i, hi, _⟩ <;> exact ⟨i, hi⟩

private theorem avoid_two : ∀ a b : Symbol, ∃ z : Symbol, z ≠ a ∧ z ≠ b := by decide

private def miss (a b : Symbol) : ℕ := if a = b then 0 else 1

private def Bad (c d f : Column) : Prop :=
  ∃ a b z : Symbol, ∀ i, 2 ≤ miss a (c i) + miss b (d i) + miss z (f i)

private theorem two_misses {a b z u v w : Symbol}
    (ab : a = u → b ≠ v) (az : a = u → z ≠ w) (bz : b = v → z ≠ w) :
    2 ≤ miss a u + miss b v + miss z w := by
  unfold miss
  split_ifs <;> simp_all

private theorem bad_swap {c d f : Column} (h : Bad c d f) : Bad d c f := by
  obtain ⟨a,b,z,h⟩ := h
  exact ⟨b,a,z,fun i => by simpa only [Nat.add_comm (miss b (d i)) (miss a (c i))] using h i⟩

-- Choose symbols occurring in disjoint singleton rows and avoid both rows
-- in the last column.
private theorem bad_distinct {c d : Column} (f : Column) {i j : Row}
    (hi : Rare c i) (hj : Rare d j) (hne : i ≠ j) : Bad c d f := by
  obtain ⟨a,ha⟩ := hi
  obtain ⟨b,hb⟩ := hj
  obtain ⟨z,zi,zj⟩ := avoid_two (f i) (f j)
  refine ⟨a,b,z,fun k => two_misses (fun h₁ h₂ => hne ((ha k h₁).symm.trans (hb k h₂))) ?_ ?_⟩
  · intro h; rwa [ha k h]
  · intro h; rwa [hb k h]

private theorem bad_flexible {c d : Column} (f : Column) (hc : Flexible c)
    {j : Row} (hj : Rare d j) : Bad c d f := by
  obtain ⟨u,v,huv,hu,hv⟩ := hc
  by_cases h : u = j
  · subst j; exact bad_distinct f hv hj huv.symm
  · exact bad_distinct f hu hj h

-- When the first two columns give the same partition, choose two different
-- classes that both avoid the rare row of the third column.
private theorem bad_aligned {c d f : Column} (hal : Aligned c d)
    {i : Row} (hf : Rare f i) : Bad c d f := by
  obtain ⟨z,hz⟩ := hf
  obtain ⟨a,ha,_⟩ := avoid_two (c i) (c i)
  have rep : ∃ j, ∀ k, a = c k → d k = d j := by
    by_cases h : ∃ j, a = c j
    · obtain ⟨j,hj⟩ := h
      exact ⟨j,fun k hk => (hal k j).mp (hk.symm.trans hj)⟩
    · exact ⟨i,fun k hk => False.elim (h ⟨k,hk⟩)⟩
  obtain ⟨j,hj⟩ := rep
  obtain ⟨b,hbi,hbj⟩ := avoid_two (d i) (d j)
  refine ⟨a,b,z,fun k => two_misses (fun h₁ h₂ => hbj (h₂.trans (hj k h₁))) ?_ ?_⟩
  · intro h₁ h₂; exact ha ((hz k h₂) ▸ h₁)
  · intro h₁ h₂; exact hbi ((hz k h₂) ▸ h₁)

private theorem bad_same_tag {c d f : Column} {t : Symbol}
    (hc : Tagged c t) (hd : Tagged d t) : Bad c d f := by
  obtain ⟨i,hi⟩ := has_rare hc
  obtain ⟨j,hj⟩ := has_rare hd
  obtain ⟨u,hu⟩ := tag_exists f
  obtain ⟨k,hk⟩ := has_rare hu
  rcases hc with h | ⟨v,hv,ac⟩
  · exact bad_flexible f h hj
  rcases hd with h | ⟨w,hw,ad⟩
  · exact bad_swap (bad_flexible f h hi)
  by_cases h : v = w
  · subst w
    exact bad_aligned (fun a b => (ac a b).trans (ad a b).symm) hk
  · exact bad_distinct f hv hw h

private def Far {ι : Type*} (cols : ι → Column) (S : Finset ι) (d : ℕ) : Prop :=
  ∃ x : ι → Symbol, ∀ row, d ≤ ∑ j ∈ S, miss (x j) (cols j row)

private theorem far_union {ι : Type*} [DecidableEq ι] {cols : ι → Column}
    {S T : Finset ι} {d e : ℕ} (dis : Disjoint S T)
    (hs : Far cols S d) (ht : Far cols T e) : Far cols (S ∪ T) (d + e) := by
  obtain ⟨x,hx⟩ := hs
  obtain ⟨y,hy⟩ := ht
  let z := fun j => if j ∈ S then x j else y j
  refine ⟨z,fun row => ?_⟩
  rw [sum_union dis]
  have onS : ∀ j ∈ S, miss (z j) (cols j row) = miss (x j) (cols j row) := by
    intro j hj; simp [z,hj]
  have onT : ∀ j ∈ T, miss (z j) (cols j row) = miss (y j) (cols j row) := by
    intro j hj
    have outside : j ∉ S := fun hs => disjoint_left.mp dis hs hj
    simp [z,outside]
  rw [sum_congr rfl onS, sum_congr rfl onT]
  exact Nat.add_le_add (hx row) (hy row)

private theorem far_three {ι : Type*} [DecidableEq ι] {cols : ι → Column} {i j k : ι}
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (h : Bad (cols i) (cols j) (cols k)) :
    Far cols ({i,j} ∪ {k}) 2 := by
  obtain ⟨a,b,z,h⟩ := h
  refine ⟨fun l => if l = i then a else if l = j then b else z, fun row => ?_⟩
  simpa [ij,ik,jk,Ne.symm ij,Ne.symm ik,Ne.symm jk, Nat.add_assoc] using h row

-- Select m disjoint pairs of equally tagged columns. Any m unused columns
-- can later complete these pairs to triples. Keeping the last columns free
-- avoids prescribing their tags.
private theorem select_pairs {ι : Type*} [DecidableEq ι] (cols : ι → Column)
    (tag : ι → Symbol) (htag : ∀ i, Tagged (cols i) (tag i)) (m : ℕ) :
    ∀ S : Finset ι, 2*m+2 ≤ S.card →
    ∃ A ⊆ S, A.card = 2*m ∧ ∀ T : Finset ι, T.card = m → Disjoint A T →
      Far cols (A ∪ T) (2*m) := by
  induction m with
  | zero =>
    intro S _
    exact ⟨∅, empty_subset _, rfl, fun _ _ _ => ⟨fun _ => 0, fun _ => Nat.zero_le _⟩⟩
  | succ m ih =>
    intro S size
    have pigeon : (univ : Finset Symbol).card < S.card := by simp; omega
    obtain ⟨i,hi,j,hj,ij,eqt⟩ := exists_ne_map_eq_of_card_lt_of_maps_to pigeon
      (f := tag) (fun _ _ => mem_univ _)
    let P : Finset ι := {i,j}
    have hP : P ⊆ S := by
      intro a ha
      rcases (by simpa [P] using ha : a = i ∨ a = j) with rfl | rfl
      · exact hi
      · exact hj
    have hPc : P.card = 2 := by simp [P,ij]
    have rest : 2*m+2 ≤ (S \ P).card := by rw [card_sdiff_of_subset hP, hPc]; omega
    obtain ⟨A,hA,hAc,fill⟩ := ih (S \ P) rest
    have PA : Disjoint P A := disjoint_left.mpr fun _ hp ha => (mem_sdiff.mp (hA ha)).2 hp
    refine ⟨P ∪ A, union_subset hP (hA.trans sdiff_subset), ?_, ?_⟩
    · rw [card_union_of_disjoint PA,hPc,hAc]; omega
    · intro T hTc dis
      obtain ⟨k,hk⟩ := card_pos.mp (by omega : 0 < T.card)
      have disP := (disjoint_union_left.mp dis).1
      have disA := (disjoint_union_left.mp dis).2
      have knP : k ∉ P := fun h => disjoint_left.mp disP h hk
      have knA : k ∉ A := fun h => disjoint_left.mp disA h hk
      have ik : i ≠ k := fun h => knP (h ▸ (by simp [P] : i ∈ P))
      have jk : j ≠ k := fun h => knP (h ▸ (by simp [P] : j ∈ P))
      have first : Far cols (P ∪ {k}) 2 :=
        far_three ij ik jk (bad_same_tag (htag i) (eqt.symm ▸ htag j))
      have second := fill (T.erase k) (by rw [card_erase_of_mem hk,hTc]; rfl)
        (disA.mono_right (erase_subset _ _))
      have disjointBlocks : Disjoint (P ∪ {k}) (A ∪ T.erase k) := by
        apply disjoint_union_left.mpr
        exact ⟨disjoint_union_right.mpr ⟨PA,disP.mono_right (erase_subset _ _)⟩,
          by simp [disjoint_singleton_left,knA]⟩
      have sets : (P ∪ {k}) ∪ (A ∪ T.erase k) = (P ∪ A) ∪ T := by
        ext a
        simp only [mem_union,mem_singleton,mem_erase]
        grind
      have hh := far_union disjointBlocks first second
      rwa [sets,show 2 + 2*m = 2*(m+1) by omega] at hh

/-- Five ternary words of length at least `3m` admit a word at distance at least
`2m` from all five. At least six centers are therefore needed at radius
`2m-1` whenever `m ≥ 2`. -/
public theorem lower_three_mul {n : ℕ} (m : ℕ) (hm : 2 ≤ m) (hn : 3*m ≤ n) :
    LowerBound 3 n (2*m-1) 6 := by
  classical
  intro C hC
  by_contra! hsmall
  obtain ⟨c₀,h₀,_⟩ := hC (fun _ => 0)
  let e := Fintype.equivFin ↥C
  let centers (r : Row) : ↥C :=
    if h : r.val < Fintype.card ↥C then e.symm ⟨r.val,h⟩ else ⟨c₀,h₀⟩
  have onto : Function.Surjective centers := by
    intro c
    have hi := (e c).isLt
    have hc : Fintype.card ↥C ≤ 5 := by simpa using (show C.card ≤ 5 by omega)
    refine ⟨⟨(e c).val,by omega⟩,?_⟩
    change (if h : (e c).val < Fintype.card ↥C then e.symm ⟨(e c).val,h⟩ else ⟨c₀,h₀⟩) = c
    rw [dite_eq_left hi]
    exact e.symm_apply_apply c
  let cols (j : Fin n) : Column := fun r => (centers r).val j
  choose tag ht using fun j => tag_exists (cols j)
  obtain ⟨A,hA,hAc,fill⟩ := select_pairs cols tag ht m univ (by simp; omega)
  have room : m ≤ (univ \ A).card := by rw [card_sdiff_of_subset hA,hAc]; simp; omega
  obtain ⟨T,hT,hTc⟩ := exists_subset_card_eq room
  have df : Disjoint A T := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp (hT h')).2 h
  obtain ⟨x,hx⟩ := fill T hTc df
  obtain ⟨c,hc,hd⟩ := hC x
  obtain ⟨row,hr⟩ := onto ⟨c,hc⟩
  have far : 2*m ≤ ∑ j, miss (x j) (cols j row) := (hx row).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _))
  have eval : (∑ j, miss (x j) (cols j row)) = hammingDist x c := by
    calc
      _ = ∑ j, if x j ≠ c j then (1:ℕ) else 0 := by
        apply sum_congr rfl
        intro j _
        by_cases h : x j = c j <;> simp [cols,hr,miss,h]
      _ = _ := by rw [sum_boole]; rfl
  rw [eval] at far
  omega

public theorem lower_6_3 : LowerBound 3 6 3 6 := lower_three_mul 2 (by decide) (by decide)
public theorem lower_9_5 : LowerBound 3 9 5 6 := lower_three_mul 3 (by decide) (by decide)
public theorem lower_12_7 : LowerBound 3 12 7 6 := lower_three_mul 4 (by decide) (by decide)

public theorem lower_13_7 : LowerBound 3 13 7 6 := lower_three_mul 4 (by decide) (by decide)

end LeapsInBounds.Proofs.TernaryCoveringSmall
