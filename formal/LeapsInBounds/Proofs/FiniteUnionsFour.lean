import LeapsInBounds.Proofs.FiniteUnionsReflected
import LeapsInBounds.Proofs.FiniteUnionsTwoChains

/-!
# Equality in the two-flag bound

At the critical order 4 × 16, every pair of complementary flags hits
every color exactly 16 times. Move one element across the partition.
The two sets gained and lost have the same color. Adjacent sets of
equal rank therefore have the same color. The rank coloring is reflected
about 65/2 and has no monochromatic solution to x + y = z.
-/

namespace LeapsInBounds.Proofs.FiniteUnionsFour

open LeapsInBounds Finset FiniteUnionsExchange FiniteUnionsTwoChains

abbrev C := Subsets 64 → Fin 4
variable {c : C} {A B X Y Z : Subsets 64} {p q : ℕ → Subsets 64}

/-- Use the existing flag library, leaving its fifth label unused. -/
def liftColor (c : C) : Coloring 64 := fun A => (c A).castSucc

theorem lift_avoids (h : ¬ FiniteUnions.HasMonoUnions 2 4 64 c) :
    ¬ FiniteUnions.HasMonoUnions 2 5 64 (liftColor c) := by
  rintro ⟨s, hs, hd, i, hcol⟩
  let back : Fin 5 → Fin 4 := fun a => ⟨a.val % 4, by omega⟩
  have inv (a : Fin 4) : back a.castSucc = a := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt a.isLt
  apply h
  refine ⟨s, hs, hd, back i, ?_⟩
  intro I hI
  exact (inv _).symm.trans (congrArg back (hcol I hI))

def num (c : C) (A : Subsets 64) (p : ℕ → Subsets 64) (i : Fin 4) :=
  count (liftColor c) A p i.castSucc

theorem sum_num (c : C) (A : Subsets 64) (p : ℕ → Subsets 64) :
    ∑ i, num c A p i = A.card := by
  simp only [num, count, hits, card_filter, liftColor, Fin.castSucc_inj]
  rw [sum_comm]
  simp

theorem cap_four (hc : ¬ FiniteUnions.HasMonoUnions 2 4 64 c)
    (hd : Disjoint A B) (hp : Flag A p) (hq : Flag B q) (i : Fin 4) :
    num c A p i + num c B q i ≤ 16 := by
  unfold num
  rw [← neighbors_card]
  by_contra! hn
  let col (x y : ℤ) := c (flank A p q y \ flank A p q x)
  have noT {U V W : Subsets 64} (hu : U ⊂ V) (hv : V ⊂ W)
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

theorem tight (hc : ¬ FiniteUnions.HasMonoUnions 2 4 64 c)
    (hd : Disjoint A B) (he : A.card + B.card = 64)
    (hp : Flag A p) (hq : Flag B q) (i : Fin 4) :
    num c A p i + num c B q i = 16 := by
  apply le_antisymm (cap_four hc hd hp hq i)
  by_contra! h
  have lt : (∑ j, (num c A p j + num c B q j)) < ∑ _ : Fin 4, 16 :=
    sum_lt_sum (fun j _ => cap_four hc hd hp hq j) ⟨i, mem_univ _, h⟩
  rw [sum_add_distrib, sum_num, sum_num, he] at lt
  norm_num at lt

/-- Transfer a final point from the left flag to the right one. -/
theorem cross (hc : ¬ FiniteUnions.HasMonoUnions 2 4 64 c)
    (hXA : X ⊆ A) (hX : X.card + 1 = A.card)
    (hYB : Y ⊆ B) (hY : Y.card + 1 = B.card)
    (hd : Disjoint A Y) (hd' : Disjoint X B) (hs : A.card + Y.card = 64) :
    c A = c B := by
  obtain ⟨p, hp⟩ := flag_exists X
  obtain ⟨q, hq⟩ := flag_exists Y
  have left := tight hc hd hs (flag_extend hXA hX hp) hq (c A)
  have right := tight hc hd' (by omega) hp (flag_extend hYB hY hq) (c A)
  unfold num at left right
  rw [count_extend _ hX] at left
  rw [count_extend _ hY] at right
  by_contra h
  simp [liftColor] at left
  simp [liftColor, Ne.symm h] at right
  omega

theorem reflected (hc : ¬ FiniteUnions.HasMonoUnions 2 4 64 c)
    (h : X ⊆ A) (he : X.card + 1 = A.card) : c A = c Xᶜ := by
  have le : A.card ≤ 64 := by simpa using card_le_univ A
  apply cross hc h he (compl_le_compl h) _ disjoint_compl_right disjoint_compl_right
  · rw [card_compl, Fintype.card_fin]
    omega
  · rw [card_compl, card_compl, Fintype.card_fin]
    omega

theorem by_size (hc : ¬ FiniteUnions.HasMonoUnions 2 4 64 c)
    (he : A.card = B.card) : c A = c B := by
  apply constant (t := A.card) univ c _ ⟨subset_univ _, rfl⟩ ⟨subset_univ _, he.symm⟩
  intro U V hU hV hn
  by_cases h0 : A.card = 0
  · rw [card_eq_zero.mp (hU.2.trans h0), card_eq_zero.mp (hV.2.trans h0)]
  obtain ⟨_, eu⟩ := hU
  obtain ⟨_, ev⟩ := hV
  unfold Near at hn
  have eq := card_union_add_card_inter U V
  obtain ⟨W, hw, ew⟩ := exists_subset_card_eq (show A.card - 1 ≤ (U ∩ V).card by omega)
  exact (reflected hc (hw.trans inter_subset_left) (by omega)).trans
    (reflected hc (hw.trans inter_subset_right) (by omega)).symm

theorem one_at_each_size (hc : ¬ FiniteUnions.HasMonoUnions 2 4 64 c) :
    ∃ g : ℕ → Fin 4, ∀ A, c A = g A.card := by
  have choose_set (x : ℕ) : ∃ A : Subsets 64, A.card = min x 64 := by
    obtain ⟨U, _, e⟩ := exists_subset_card_eq
      (show min x 64 ≤ (univ : Subsets 64).card by simp)
    exact ⟨U, e⟩
  choose U hu using choose_set
  refine ⟨fun x => c (U x), ?_⟩
  intro A
  apply by_size hc
  have le : A.card ≤ 64 := by simpa using card_le_univ A
  rw [hu, min_eq_left le]

/-- The only possible obstruction would be a reflected Schur coloring. -/
theorem upper_4_64 : FiniteUnions.UpperBound 2 4 64 := by
  intro c
  by_contra hc
  obtain ⟨g, hg⟩ := one_at_each_size hc
  apply FiniteUnionsReflected.contradiction (g := g)
  constructor
  · intro x hx hx'
    obtain ⟨A, _, ha⟩ := exists_subset_card_eq
      (show x ≤ (univ : Subsets 64).card by simp; omega)
    obtain ⟨X, hX, hcx⟩ := exists_subset_card_eq (show x-1 ≤ A.card by omega)
    have e := reflected hc hX (by omega)
    rw [hg A, hg Xᶜ, card_compl, Fintype.card_fin, ha,
      show 64-X.card = 65-x by omega] at e
    exact e.symm
  · intro x y hx hy hxy e e'
    obtain ⟨A, _, ha⟩ := exists_subset_card_eq
      (show x+y ≤ (univ : Subsets 64).card by simpa using hxy)
    obtain ⟨X, hX, hcx⟩ := exists_subset_card_eq (show x ≤ A.card by omega)
    have ey : (A \ X).card = y := by rw [card_sdiff_of_subset hX]; omega
    apply noPair (lift_avoids hc) (show X.Nonempty from card_pos.mp (by omega))
      (show (A \ X).Nonempty from card_pos.mp (by omega))
    · exact disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
    · simp only [liftColor, hg, hcx, ey, e]
    · rw [union_sdiff_of_subset hX]
      simp only [liftColor, hg, hcx, ha, e']

end LeapsInBounds.Proofs.FiniteUnionsFour
