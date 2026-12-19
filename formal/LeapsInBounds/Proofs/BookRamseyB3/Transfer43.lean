module

public import LeapsInBounds.Proofs.BookRamseyB3.Prices43

@[expose] public section

/-! On an ordinary doubled side the two faces exchange the excess of their
labels over a threshold. There is no exchange on a four-clique. -/
namespace LeapsInBounds.Proofs.BookRamseyB3.At43
open Finset
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyB3.Series (Face Page missed outside)

variable (w : Sheet) {A : Mat} {i j k p : V}
set_option maxHeartbeats 1000000

def charge (w : Sheet) (A : Mat) (i j k : V) :=
  hinge w (deg A i) (label A i j k) +
    if 19 ≤ label A i j k then amount w (deg A i) (deg A j) else 0

def transfer (w : Sheet) (A : Mat) (i j k : V) : ℤ :=
  if common A i j = 2 then
    ∑ l ∈ redCommon A i j, (1-A k l) * (charge w A i j k - charge w A i j l)
  else 0

theorem zero_sum (h : Avoiding 2 19 A) (i j : V) :
    (∑ k ∈ redCommon A i j, transfer w A i j k) = 0 := by
  by_cases e : common A i j = 2
  · simp only [transfer,e,ite_true]
    let C := redCommon A i j
    let f := fun k l => (1-A k l)*(charge w A i j k - charge w A i j l)
    have eq : (∑ k ∈ C, ∑ l ∈ C, f k l) = -(∑ k ∈ C, ∑ l ∈ C, f k l) := by
      conv_lhs => rw [sum_comm]
      simp only [← Finset.sum_neg_distrib]
      refine sum_congr rfl fun l _ => sum_congr rfl fun k _ => ?_
      unfold f
      rw [h.symm k l]
      ring
    change (∑ k ∈ C, ∑ l ∈ C, f k l) = 0
    omega
  simp [transfer,e]

theorem pair_set (h : Avoiding 2 19 A) {a b c d : V}
    (ab : A a b = 1) (ac : A a c = 1) (bc : A b c = 1)
    (ad : A a d = 1) (bd : A b d = 1) (ne : c ≠ d) : redCommon A a b = {c,d} := by
  symm
  apply eq_of_subset_of_card_le
  · exact insert_subset (mem_redCommon.mpr ⟨ac,bc⟩)
      (singleton_subset_iff.mpr (mem_redCommon.mpr ⟨ad,bd⟩))
  rw [card_pair ne]
  have := card_redCommon h a b
  have := h.red_cap a b ab
  omega

theorem four_zero (h : Avoiding 2 19 A) (ij : A i j = 1) (ik : A i k = 1)
    (jk : A j k = 1) (ip : A i p = 1) (jp : A j p = 1) (kp : A k p = 1) :
    transfer w A i j k = 0 := by
  have ne := red_ne h kp
  have eq := pair_set h ij ik jk ip jp ne
  simp [transfer,eq,sum_pair ne,kp]

theorem other_ne (h : Avoiding 2 19 A) (f : Face A i j k)
    (u : Page 19 A i j k p) (a : common A i j = 2) (c : common A k i = 2)
    (hi : 13 ≤ deg A i) : k ≠ p := by
  rintro rfl
  have lower : ((outside A i j k).card:ℤ) ≤ missed A i j k k := by
    unfold missed Diamond.miss
    rw [sum_boole]
    apply Int.ofNat_le.mpr
    apply card_le_card
    intro z hz
    obtain ⟨v,t⟩ := mem_inter.mp hz
    obtain ⟨⟨_,p1⟩,⟨_,p2⟩⟩ := mem_blueCommon.mp t
    have p3 := (mem_blueNeighbors.mp v).2
    exact mem_filter.mpr ⟨mem_univ _,p1,p2,p3,p3⟩
  have tot := f.out h
  norm_num [V] at tot
  have := u.bound
  have := f.rot.side h
  have := f.rot.rot.side h
  omega

theorem on_page (h : Avoiding 2 19 A) (f : Face A i j k)
    (u : Page 19 A i j k p) (a : common A i j = 2) (c : common A k i = 2)
    (hi : 13 ≤ deg A i) :
    transfer w A i j k = charge w A i j k - charge w A i j p := by
  have ne := other_ne h f u a c hi
  have eq := pair_set h f.ij ((h.symm i k).trans f.ki) f.jk
    ((h.symm i p).trans u.adj.ki) u.adj.jk ne
  simp [transfer,a,eq,sum_pair ne,u.blue]

theorem price_nn (x : ℤ) : 0 ≤ price w x := by unfold price; split_ifs <;> positivity
theorem second_nn (x : ℤ) : 0 ≤ second w x := by unfold second; split_ifs <;> positivity
theorem amount_nn (x y : ℤ) : 0 ≤ amount w x y := by unfold amount; split_ifs <;> positivity
theorem hinge_nn (x l : ℤ) : 0 ≤ hinge w x l :=
  add_nonneg (mul_nonneg (price_nn w x) (le_max_left _ _))
    (mul_nonneg (second_nn w x) (le_max_left _ _))

theorem same_page {r : V} (h : Avoiding 2 19 A) (f : Face A i j k)
    (u : Page 19 A i j k p) (a : common A i j = 2) (c : common A k i = 2)
    (hi : 13 ≤ deg A i) (ir : A i r = 1) (jr : A j r = 1) (ne : k ≠ r) : p=r := by
  have eq := pair_set h f.ij ((h.symm i k).trans f.ki) f.jk
    ((h.symm i p).trans u.adj.ki) u.adj.jk (other_ne h f u a c hi)
  have hr : r ∈ redCommon A i j := mem_redCommon.mpr ⟨ir,jr⟩
  rw [eq,mem_insert,mem_singleton] at hr
  exact (hr.resolve_left ne.symm).symm

theorem small13 (h : Avoiding 2 19 A) (f : Face A i j k)
    (a : common A i j = 2) (b : common A j k = 1) (c : common A k i = 2)
    (x : deg A i = 13) (_y : deg A j = 13) (z : deg A k = 15)
    (ip : A i p = 1) (jp : A j p = 1) (ne : k ≠ p) : 19 ≤ label A i j p := by
  obtain ⟨r,q,u,v,l⟩ := other_corner f h a c (by omega)
  rw [same_page h f u a c (by omega) ip jp ne] at l
  have := cap13 v h ((Diamond.comm h i k).trans c) ((Diamond.comm h k j).trans b)
    ((Diamond.comm h j i).trans a) x z
  omega

theorem small14 (nt : NoTile A) (h : Avoiding 2 19 A) (f : Face A i j k)
    (a : common A i j = 2) (b : common A j k = 2) (c : common A k i = 2)
    (x : deg A i = 14) (z : deg A k = 14)
    (ip : A i p = 1) (jp : A j p = 1) (ne : k ≠ p) : 19 ≤ label A i j p := by
  obtain ⟨r,q,u,v,l⟩ := other_corner f h a c (by omega)
  rw [same_page h f u a c (by omega) ip jp ne] at l
  have := mt (cap14 v h ((Diamond.comm h i k).trans c) ((Diamond.comm h k j).trans b)
    ((Diamond.comm h j i).trans a) x z).2 (nt i k q)
  omega

theorem needed (nt : NoTile A) (h : Avoiding 2 19 A) (f : Face A i j k)
    (a : common A i j = 2) (ip : A i p = 1) (jp : A j p = 1) (ne : k ≠ p)
    (req : need (deg A i) (deg A j) (deg A k)
      (common A i j + common A j k + common A k i)) : 19 ≤ label A i j p := by
  have := f.rot.side h
  have := f.rot.rot.side h
  rcases req with ⟨x,y,z,t⟩|⟨x,y,z,t⟩
  · by_cases c : common A k i = 2
    · exact small13 h f a (by omega) c x y z ip jp ne
    rw [exchange h i j]
    exact small13 h (f.flip h).rot.rot ((Diamond.comm h j i).trans a)
      ((Diamond.comm h i k).trans (by omega)) ((Diamond.comm h k j).trans (by omega))
      y x z jp ip ne
  · exact small14 nt h f a (by omega) (by omega) x z ip jp ne

theorem per_side (nt : NoTile A) (h : Avoiding 2 19 A) (f : Face A i j k)
    (a : common A i j = 2) (ip : A i p = 1) (jp : A j p = 1) (ne : k ≠ p) :
    charge w A i j k - charge w A i j p ≤
      hinge w (deg A i) (deg A k + (common A i j + common A j k + common A k i) - 2) +
      onSide w (deg A i) (deg A j) (deg A k) (common A i j + common A j k + common A k i) -
      hinge w (deg A i) (label A i j p) := by
  have m := needed nt h f a ip jp ne
  have nn := amount_nn w (deg A i) (deg A j)
  have r : label A i j k = deg A k + (common A i j + common A j k + common A k i) - 2 := by
    unfold label; omega
  unfold charge onSide
  rw [r]
  by_cases o : need (deg A i) (deg A j) (deg A k) (common A i j + common A j k + common A k i)
  · rw [ite_eq_left o,ite_eq_left (m o)]
    omega
  rw [ite_eq_right o]
  split_ifs <;> omega

theorem small (nt : NoTile A) (h : Avoiding 2 19 A) (f : Face A i j k) :
    transfer w A i j k ≤
      if common A i j = 2 then
        hinge w (deg A i) (deg A k + (common A i j + common A j k + common A k i) - 2) +
        onSide w (deg A i) (deg A j) (deg A k) (common A i j + common A j k + common A k i)
      else 0 := by
  by_cases a : common A i j = 2
  · obtain ⟨p,hp,ne⟩ := exists_mem_ne
      (show 1 < (redCommon A i j).card by have := card_redCommon h i j; omega) k
    obtain ⟨ip,jp⟩ := mem_redCommon.mp hp
    have eq := pair_set h f.ij ((h.symm i k).trans f.ki) f.jk ip jp ne.symm
    have kp := (h.binary k p).resolve_right (f.empty p ip jp)
    have q := per_side w nt h f a ip jp ne.symm
    have := hinge_nn w (deg A i) (label A i j p)
    simp only [transfer,ite_eq_left a,eq,sum_pair ne.symm,kp,sub_self,mul_zero,zero_add,
      sub_zero,one_mul]
    omega
  simp [transfer,a]

theorem hinge_cost (x s l r : ℤ) (hi : 13 ≤ x → x+28-s ≤ l+r) :
    baseCut w x s ≤ hinge w x l + hinge w x r := by
  by_cases e : 13 ≤ x
  · specialize hi e
    have a : max 0 (x+28-s-34) ≤ max 0 (l-17) + max 0 (r-17) := by omega
    have b : max 0 (x+28-s-36) ≤ max 0 (l-18) + max 0 (r-18) := by omega
    unfold baseCut hinge
    linarith only [mul_le_mul_of_nonneg_left a (price_nn w x),
      mul_le_mul_of_nonneg_left b (second_nn w x)]
  have a : price w x = 0 := by unfold price; split_ifs <;> omega
  have b : second w x = 0 := by unfold second; split_ifs <;> omega
  simp [baseCut,hinge,a,b]

theorem local_bound (nt : NoTile A) (h : Avoiding 2 19 A) (f : Face A i j k) :
    transfer w A i j k + transfer w A i k j ≤
    localCost w (deg A i) (deg A j) (deg A k) (common A i j) (common A j k) (common A k i) := by
  have a' := Diamond.comm h i k
  have b' := Diamond.comm h k j
  have c' := Diamond.comm h j i
  have s : common A i k + common A k j + common A j i =
      common A i j + common A j k + common A k i := by omega
  unfold localCost
  dsimp only
  by_cases e : common A i j = 2 ∧ common A k i = 2 ∧ 13 ≤ deg A i
  · obtain ⟨a,c,hi⟩ := e
    have := f.rot.side h
    obtain ⟨p,q,u,v,le⟩ := other_corner f h a c (by omega)
    rw [on_page w h f u a c hi,on_page w h (f.flip h) v (a'.trans c) (c'.trans a) hi]
    have ar := per_side w nt h f a ((h.symm i p).trans u.adj.ki) u.adj.jk (other_ne h f u a c hi)
    have br := per_side w nt h (f.flip h) (a'.trans c) ((h.symm i q).trans v.adj.ki) v.adj.jk
      (other_ne h (f.flip h) v (a'.trans c) (c'.trans a) hi)
    rw [s] at br
    have := hinge_cost w (deg A i) (common A i j + common A j k + common A k i)
      (label A i j p) (label A i k q) (by omega)
    rw [ite_eq_left a,ite_eq_left c,ite_eq_left (And.intro a c)]
    omega
  have x := small w nt h f
  have y := small w nt h (f.flip h)
  rw [s,a'] at y
  have nil : (if common A i j = 2 ∧ common A k i = 2 then
      baseCut w (deg A i) (common A i j + common A j k + common A k i) else 0) = 0 := by
    split
    · have q : deg A i < 13 := by omega
      have r : price w (deg A i) = 0 := by unfold price; split_ifs <;> omega
      have t : second w (deg A i) = 0 := by unfold second; split_ifs <;> omega
      simp [baseCut,r,t]
    · rfl
  rw [nil,sub_zero]
  exact add_le_add x y

end LeapsInBounds.Proofs.BookRamseyB3.At43
