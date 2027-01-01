import LeapsInBounds.Proofs.WeightedSchur
import LeapsInBounds.Proofs.FiniteUnionsTwoChains

/-!
# FU₂(4) ≤ 63 via a largest flat set

The two sides have 64 available slots and 63 prefixes. At least one
side has all flag counts fixed. Choose a flat set A of largest size.
Order A first. For x ≤ y and 2*x+y ≤ 62, either x+y ≤ |A| or the
color at size x is globally uniform. Thus a restricted Schur triple on
this one flag always gives the required disjoint sets.
-/

namespace LeapsInBounds.Proofs.FiniteUnionsSlack

open LeapsInBounds Finset FiniteUnionsExchange FiniteUnionsTwoChains

abbrev C := Subsets 63 → Fin 4
variable {c : C} {A B X Y Z : Subsets 63} {p q : ℕ → Subsets 63}

/-- Use the existing flag library, leaving its fifth label unused. -/
def liftColor (c : C) : Coloring 63 := fun A => (c A).castSucc

theorem lift_avoids (h : ¬ FiniteUnions.HasMonoUnions 2 4 63 c) :
    ¬ FiniteUnions.HasMonoUnions 2 5 63 (liftColor c) := by
  rintro ⟨s, hs, hd, i, hcol⟩
  let back : Fin 5 → Fin 4 := fun a => ⟨a.val % 4, by omega⟩
  have inv (a : Fin 4) : back a.castSucc = a := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt a.isLt
  apply h
  refine ⟨s, hs, hd, back i, ?_⟩
  intro I hI
  exact (inv _).symm.trans (congrArg back (hcol I hI))

def num (c : C) (A : Subsets 63) (p : ℕ → Subsets 63) (i : Fin 4) :=
  count (liftColor c) A p i.castSucc

theorem sum_num (c : C) (A : Subsets 63) (p : ℕ → Subsets 63) :
    ∑ i, num c A p i = A.card := by
  simp only [num, count, hits, card_filter, liftColor, Fin.castSucc_inj]
  rw [sum_comm]
  simp

theorem cap_four (hc : ¬ FiniteUnions.HasMonoUnions 2 4 63 c)
    (hd : Disjoint A B) (hp : Flag A p) (hq : Flag B q) (i : Fin 4) :
    num c A p i + num c B q i ≤ 16 := by
  unfold num
  rw [← neighbors_card]
  by_contra! hn
  let col (x y : ℤ) := c (flank A p q y \ flank A p q x)
  have noT {U V W : Subsets 63} (hu : U ⊂ V) (hv : V ⊂ W)
      (h₁ : c (V \ U) = c (W \ U)) (h₂ : c (V \ U) = c (W \ V)) : False :=
    noTriangle (lift_avoids hc) hu hv (congrArg Fin.castSucc h₁) (congrArg Fin.castSucc h₂)
  let S := neighbors (liftColor c) A B p q i.castSucc
  have havoid : ∀ x ∈ S, ∀ y ∈ S, x < y → col x y ≠ i := by
    intro x hx y hy h e
    have hxy := flank_mono hd hp hq hx hy h
    unfold col at e
    rcases incident hd hp hq hx with ⟨hl, hl'⟩ | ⟨hl, hl'⟩ <;>
      rcases incident hd hp hq hy with ⟨hr, hr'⟩ | ⟨hr, hr'⟩ <;>
      simp only [liftColor, Fin.castSucc_inj] at hl' hr'
    · exact noT hxy hr (e.trans hl'.symm) (e.trans hr'.symm)
    · exact noT hl hr (hl'.trans e.symm) (hl'.trans hr'.symm)
    · exact hr.2 ((hl.trans hxy).1)
    · exact noT hl hxy (hl'.trans hr'.symm) (hl'.trans e.symm)
  obtain ⟨x, hx, y, hy, z, hz, hxy, hyz, h₁, h₂⟩ :=
    MulticolorRamseyRecurrence.exists_triangle_of_avoid (by decide)
      MulticolorRamseyRecurrence.upper_3_17 S hn col i havoid
  exact noT (flank_mono hd hp hq hx hy hxy) (flank_mono hd hp hq hy hz hyz) h₁ h₂

def Fixed (c : C) (A : Subsets 63) : Prop :=
  ∀ p q, Flag A p → Flag A q → ∀ i, num c A p i = num c A q i

theorem raised (h : ¬ Fixed c A) :
    ∃ p q, Flag A p ∧ Flag A q ∧
      A.card < ∑ i, max (num c A p i) (num c A q i) := by
  unfold Fixed at h
  push Not at h
  obtain ⟨p, q, hp, hq, i, hi⟩ := h
  have aux (r s : ℕ → Subsets 63) (hrs : num c A r i < num c A s i) :
      A.card < ∑ j, max (num c A r j) (num c A s j) := by
    calc
      _ = ∑ j, num c A r j := (sum_num ..).symm
      _ < _ := sum_lt_sum (fun _ _ => le_max_left ..)
        ⟨i, mem_univ _, hrs.trans_le (le_max_right ..)⟩
  rcases lt_or_gt_of_ne hi with h' | h'
  · exact ⟨p, q, hp, hq, aux p q h'⟩
  · exact ⟨q, p, hq, hp, aux q p h'⟩

theorem fixed_side (hc : ¬ FiniteUnions.HasMonoUnions 2 4 63 c)
    (hd : Disjoint A B) (hs : A.card + B.card = 63) : Fixed c A ∨ Fixed c B := by
  by_contra! h
  obtain ⟨p, p', hp, hp', ha⟩ := raised h.1
  obtain ⟨q, q', hq, hq', hb⟩ := raised h.2
  have bound : (∑ i, max (num c A p i) (num c A p' i)) +
      (∑ i, max (num c B q i) (num c B q' i)) ≤ ∑ _i : Fin 4, 16 := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have h₁ := cap_four hc hd hp hq i
    have h₂ := cap_four hc hd hp hq' i
    have h₃ := cap_four hc hd hp' hq i
    have h₄ := cap_four hc hd hp' hq' i
    omega
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at bound
  omega

theorem fixed_down (hf : Fixed c A) (ha : X ⊆ A) : Fixed c X := by
  generalize hn : A.card = n
  induction n generalizing A with
  | zero =>
    have e : X = A := eq_of_subset_of_card_le ha (by omega)
    exact e.symm ▸ hf
  | succ n ih =>
    by_cases hl : X.card ≤ n
    · obtain ⟨V, hx, hv, he⟩ := exists_subsuperset_card_eq ha hl (by omega)
      have step : V.card + 1 = A.card := by omega
      refine ih (A := V) ?_ hx he
      intro f g h g' i
      have hfg := hf _ _ (flag_extend hv step h) (flag_extend hv step g') i
      unfold num at *
      rw [count_extend _ step, count_extend _ step] at hfg
      omega
    · have e : X = A := eq_of_subset_of_card_le ha (by omega)
      exact e.symm ▸ hf

/-- Swapping two consecutive elements changes a single color count
unless the two intermediate sets agree in color. -/
theorem fixed_near (hf : Fixed c (X ∪ Y)) (he : X.card = Y.card)
    (hn : Near X.card X Y) : c X = c Y := by
  by_cases h : X = Y
  · rw [h]
  have hgt : X.card < (X ∪ Y).card := by
    by_contra! hle
    have hx := eq_of_subset_of_card_le (subset_union_left (s₂ := Y)) hle
    have hy := eq_of_subset_of_card_le (subset_union_right (s₁ := X))
      (show (X ∪ Y).card ≤ Y.card by omega)
    exact h (hx.trans hy.symm)
  unfold Near at hn
  have e := card_union_add_card_inter X Y
  have hx : (X ∩ Y).card+1=X.card := by omega
  have hy : (X ∩ Y).card+1=Y.card := by omega
  have ux : X.card+1=(X ∪ Y).card := by omega
  have uy : Y.card+1=(X ∪ Y).card := by omega
  obtain ⟨p,hp⟩ := flag_exists (X ∩ Y)
  have hq := hf _ _
    (flag_extend subset_union_left ux (flag_extend inter_subset_left hx hp))
    (flag_extend subset_union_right uy (flag_extend inter_subset_right hy hp)) (c X)
  unfold num at hq
  rw [count_extend _ ux, count_extend _ uy, count_extend _ hx, count_extend _ hy] at hq
  by_contra hne
  simp [liftColor, Ne.symm hne] at hq

theorem fixed_rank (hf : Fixed c A) (hx : X ⊆ A) (hy : Y ⊆ A)
    (he : X.card = Y.card) : c X = c Y := by
  apply constant (t := X.card) A c _ ⟨hx,rfl⟩ ⟨hy,he.symm⟩
  intro U V hU hV hn
  apply fixed_near (fixed_down hf (union_subset hU.1 hV.1)) (hU.2.trans hV.2.symm)
  rwa [hU.2]

theorem through (ha : A ⊆ B) :
    ∃ p, Flag B p ∧ ∀ j < A.card, p j ⊆ A := by
  generalize hn : B.card = n
  induction n generalizing B with
  | zero =>
    obtain ⟨p,hp⟩ := flag_exists B
    have e : A = B := eq_of_subset_of_card_le ha (by omega)
    subst A
    exact ⟨p,hp,fun j h => (hp.1 j h).1⟩
  | succ n ih =>
    by_cases hl : A.card ≤ n
    · obtain ⟨V, hx, hv, he⟩ := exists_subsuperset_card_eq ha hl (by omega)
      obtain ⟨p,hp,h⟩ := ih hx he
      refine ⟨_,flag_extend hv (by omega) hp,?_⟩
      intro j hj
      rw [extend, ite_eq_left (show j < V.card by omega)]
      exact h j hj
    · have e : A = B := eq_of_subset_of_card_le ha (by omega)
      subst A
      obtain ⟨p,hp⟩ := flag_exists B
      exact ⟨p,hp,fun j h => (hp.1 j h).1⟩

theorem largest (c : C) : ∃ A, Fixed c A ∧ ∀ B, Fixed c B → B.card ≤ A.card := by
  classical
  let F := univ.filter (Fixed c)
  have h : Fixed c ∅ := by simp [Fixed, num, count, hits]
  have hne : F.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  obtain ⟨A,ha,hmax⟩ := exists_max_image F card hne
  exact ⟨A,(mem_filter.mp ha).2,fun B hB => hmax B (mem_filter.mpr ⟨mem_univ _,hB⟩)⟩

/-- If the complement would be larger than a largest flat set,
the current union must itself be flat. -/
theorem small_rank (hc : ¬ FiniteUnions.HasMonoUnions 2 4 63 c)
    (hm : ∀ B, Fixed c B → B.card ≤ A.card)
    (hx : X.card + A.card < 62) (he : X.card = Y.card) : c X = c Y := by
  apply constant (t := X.card) univ c _ ⟨subset_univ _,rfl⟩ ⟨subset_univ _,he.symm⟩
  intro U V hU hV hn
  have n : (U ∪ V).card + (U ∪ V)ᶜ.card = 63 := by
    simpa using card_add_card_compl (U ∪ V)
  have hf : Fixed c (U ∪ V) := by
    refine (fixed_side hc disjoint_compl_right n).resolve_right ?_
    intro h
    have := hm _ h
    unfold Near at hn
    omega
  apply fixed_near hf (hU.2.trans hV.2.symm)
  rwa [hU.2]

def onFlag (c : C) (p : ℕ → Subsets 63) (x : ℕ) := c (p (x-1))

theorem force (hc : ¬ FiniteUnions.HasMonoUnions 2 4 63 c)
    (hf : Fixed c A) (hm : ∀ B, Fixed c B → B.card ≤ A.card)
    (hp : Flag univ p) (ha : ∀ j < A.card, p j ⊆ A)
    {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hlim : x+y+x ≤ 62)
    (e : onFlag c p x = onFlag c p y)
    (e' : onFlag c p (x+y) = onFlag c p x) : False := by
  have n : (univ : Subsets 63).card = 63 := by simp
  have hj : x+y-1 < (univ : Subsets 63).card := by omega
  have sub := (hp.2 (y-1) (x+y-1) (by omega) hj).1
  have sz (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ x+y) : (p (k-1)).card = k :=
    (hp.1 (k-1) (by omega)).2.trans (by omega)
  have sx := sz x hx (by omega)
  have sy := sz y hy (by omega)
  have st := sz (x+y) (by omega) (le_refl _)
  let D := p (x+y-1) \ p (y-1)
  have sd : D.card = x := by
    unfold D
    rw [card_sdiff_of_subset sub, st, sy]
    omega
  have col : c D = c (p (x-1)) := by
    by_cases fits : x+y ≤ A.card
    · exact fixed_rank hf (sdiff_subset.trans (ha _ (by omega))) (ha _ (by omega))
        (sd.trans sx.symm)
    · exact small_rank hc hm (by omega) (sd.trans sx.symm)
  unfold onFlag at e e'
  apply noPair (lift_avoids hc) (X := D) (Y := p (y-1))
    (card_pos.mp (by omega)) (card_pos.mp (by omega))
  · exact disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 h'
  · exact congrArg Fin.castSucc (col.trans e)
  · have hU : D ∪ p (y-1) = p (x+y-1) := sdiff_union_of_subset sub
    rw [hU]
    exact congrArg Fin.castSucc (col.trans e'.symm)

theorem reduction (hc : ¬ FiniteUnions.HasMonoUnions 2 4 63 c) :
    ∃ g, WeightedSchur.Rule g := by
  obtain ⟨A,hf,hm⟩ := largest c
  obtain ⟨p,hp,ha⟩ := through (subset_univ A)
  refine ⟨onFlag c p, ?_⟩
  intro x y hx hy hxy e e'
  rcases le_total x y with h | h
  · exact force hc hf hm hp ha hx hy (by omega) e e'
  · apply force hc hf hm hp ha hy hx (by omega) e.symm
    rw [add_comm y x, e', e]

theorem upper_4_63 : FiniteUnions.UpperBound 2 4 63 := by
  intro c
  by_contra hc
  obtain ⟨g,hg⟩ := reduction hc
  exact WeightedSchur.contradiction hg

end LeapsInBounds.Proofs.FiniteUnionsSlack
