module

public import LeapsInBounds.Proofs.TernaryCoveringVanWee
import Mathlib.Tactic

/-!
# A local compensation bound for ternary radius-two coverings

We strengthen the neighbour-excess count of van Wee and Chen–Honkala at
length twelve. A radius-one neighbourhood meeting too few near points can
draw on three additional incidence counts. Their sums cancel by symmetry.
-/

namespace LeapsInBounds.Proofs.TernaryCoveringTwelveTwo
open Finset TernaryCoveringShellCG CoveringCode TernaryCoveringSphere
open TernaryCoveringVanWee

private abbrev W := Word3 12
private abbrev N (x : W) := sphere3 x 1
private def A (f : W → ℤ) (x : W) := ∑ y ∈ N x, f y
private def hit (r : ℕ) (x c : W) : ℤ := if hammingDist x c ≤ r then 1 else 0
private def hits (C : Finset W) (r : ℕ) (x : W) := ∑ c ∈ C, hit r x c
private abbrev H (C : Finset W) := hits C 1
private def outer (C : Finset W) (x : W) := hits C 2 x - H C x
private def excess (C : Finset W) (x : W) := hits C 2 x - 1
private def T (C : Finset W) (x : W) : ℤ := if 0 < H C x then 1 else 0
private abbrev t (C : Finset W) := A (T C)
private def G (x c : W) := (N x).filter fun z => hammingDist z c ≤ 1
private def nearby (C : Finset W) (x : W) := (N x).filter fun z => 0 < H C z

private lemma deg (x : W) : (N x).card = 24 := by
  rw [card_sphere3]
  decide

private lemma symm_sum (f g : W → ℤ) :
    ∑ x, f x * A g x = ∑ x, g x * A f x := by
  simp only [A,N,sphere3,sum_filter,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [hammingDist_comm x y]
  split <;> simp_all [mul_comm]

private lemma cap_hit (r : ℕ) (x c : W) :
    A (fun y => hit r y c) x = (cap 12 (hammingDist x c) r : ℤ) := by
  have per (y : W) : hit r y c = ∑ j ∈ range (r+1),
      if hammingDist y c = j then (1 : ℤ) else 0 := by simp [hit]
  unfold A N cap
  simp_rw [per]
  rw [sum_comm, Nat.cast_sum]
  refine sum_congr rfl fun j _ => ?_
  have h := card_sphere3_inter x c 1 j
  have e : sphere3 x 1 ∩ sphere3 c j = (sphere3 x 1).filter (fun y => hammingDist y c = j) := by
    ext y
    simp [mem_sphere3]
  rw [e,card_filter] at h
  exact_mod_cast h

private lemma hit_sum (r : ℕ) (x c : W) :
    A (fun y => hit r y c) x =
      if hammingDist x c < r then 24 else if hammingDist x c = r then 2*(r:ℤ)
      else if hammingDist x c = r+1 then (hammingDist x c : ℤ) else 0 := by
  have b : hammingDist x c ≤ 12 := by
    simpa using hammingDist_le_card_fintype (x:=x) (y:=c)
  rw [cap_hit, cap_formula _ _ _ b]
  split_ifs <;> push_cast <;> norm_num

private lemma memG (z x c : W) :
    z ∈ G x c ↔ hammingDist z x = 1 ∧ hammingDist z c ≤ 1 := by
  simp [G,N,mem_sphere3]

private lemma cardG {x c : W} (h : hammingDist x c = 1 ∨ hammingDist x c = 2) :
    (G x c).card = 2 := by
  have e : ((G x c).card : ℤ) = A (fun y => hit 1 y c) x := by
    simp [G,A,hit]
  rw [hit_sum] at e
  split_ifs at e <;> omega

private lemma third {x c : W} (h : hammingDist x c = 1) :
    ∃ y : W, hammingDist y x = 1 ∧ hammingDist y c = 1 ∧
      ∀ z : W, hammingDist z x = 1 → hammingDist z c = 1 → z = y := by
  have e : (N x ∩ N c).card = 1 := by
    rw [card_sphere3_inter,h]
    decide
  obtain ⟨y,hy⟩ := card_eq_one.mp e
  have hh : y ∈ N x ∩ N c := by simp [hy]
  simp only [N,mem_inter,mem_sphere3] at hh
  refine ⟨y,hh.1,hh.2,fun z zx zc => ?_⟩
  have Hz : z ∈ N x ∩ N c := by simp [N,mem_sphere3,zx,zc]
  simpa [hy] using Hz

private lemma unique_third {x c y z : W} (h : hammingDist x c = 1)
    (yx : hammingDist y x = 1) (yc : hammingDist y c = 1)
    (zx : hammingDist z x = 1) (zc : hammingDist z c = 1) : y = z := by
  obtain ⟨w,_,_,eq⟩ := third h
  exact (eq y yx yc).trans (eq z zx zc).symm

private lemma adj_ne {x y : W} (h : hammingDist x y = 1) : x ≠ y :=
  hammingDist_pos.mp (by omega)

private lemma flip {x y : W} (h : hammingDist x y = 1) : hammingDist y x = 1 := by
  rwa [hammingDist_comm]

private lemma pair_line {x c z : W} (h : hammingDist x c = 1)
    (zx : hammingDist z x = 1) (zc : hammingDist z c = 1) :
    G x c = {c,z} := by
  have sub : ({c,z} : Finset W) ⊆ G x c := by
    simp [insert_subset_iff,memG,flip h,zx,zc]
  exact (eq_of_subset_of_card_le sub (by simp [cardG (.inl h),(adj_ne zc).symm])).symm

private lemma pair_outer {x c : W} (h : hammingDist x c = 2)
    {y z : W} (hy : y ∈ G x c) (hz : z ∈ G x c) (ne : y ≠ z) :
    hammingDist y z = 2 := by
  obtain ⟨yx,yc⟩ := (memG _ _ _).mp hy
  obtain ⟨zx,zc⟩ := (memG _ _ _).mp hz
  have mx := hammingDist_triangle x y c
  have nx := hammingDist_triangle x z c
  have wy := flip yx
  have wz := flip zx
  have ey : hammingDist c y = 1 := flip (by omega)
  have ez : hammingDist c z = 1 := flip (by omega)
  have low := hammingDist_pos.mpr ne
  have hi := hammingDist_triangle y x z
  by_contra hn
  have eq := unique_third (show hammingDist y z = 1 by omega) wy wz ey ez
  exact (show x ≠ c from hammingDist_pos.mp (by omega)) eq

private lemma outer_distinct {x c d : W} (hc : hammingDist x c = 2)
    (hd : hammingDist x d = 2) (cd : c ≠ d) : G x c ≠ G x d := by
  intro eq
  obtain ⟨y,z,ne,pair⟩ := card_eq_two.mp (cardG (.inr hc))
  have hy : y ∈ G x c := by simp [pair]
  have hz : z ∈ G x c := by simp [pair]
  have yz := pair_outer hc hy hz ne
  have bound : (N y ∩ N z).card = 2 := by
    rw [card_sphere3_inter,yz]
    decide
  have common {b : W} (db : hammingDist x b = 2) (eb : G x c = G x b) :
      b ∈ N y ∩ N z := by
    have yb := (memG y x b).mp (eb ▸ hy)
    have zb := (memG z x b).mp (eb ▸ hz)
    have tr := hammingDist_triangle x y b
    have ts := hammingDist_triangle x z b
    simp only [N,mem_inter,mem_sphere3]
    exact ⟨flip (by rw [hammingDist_comm x y] at tr; omega),
        flip (by rw [hammingDist_comm x z] at ts; omega)⟩
  have xm : x ∈ N y ∩ N z := by
    simp only [N,mem_inter,mem_sphere3]
    exact ⟨flip ((memG _ _ _).mp hy).1,flip ((memG _ _ _).mp hz).1⟩
  have sub : ({x,c,d} : Finset W) ⊆ N y ∩ N z := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨xm, common hc rfl, common hd eq⟩
  have too := card_le_card sub
  have len : ({x,c,d} : Finset W).card = 3 :=
    card_eq_three.mpr ⟨x,c,d,hammingDist_pos.mp (by omega),hammingDist_pos.mp (by omega),cd,rfl⟩
  omega

private lemma hit_pos (r : ℕ) (x c : W) : 0 ≤ hit r x c := by
  unfold hit
  split <;> omega

private lemma hits_pos (C : Finset W) (r : ℕ) (x : W) : 0 ≤ hits C r x :=
  sum_nonneg fun c _ => hit_pos r x c

private lemma hits_le {C : Finset W} {x c : W} {r : ℕ}
    (hc : c ∈ C) (h : hammingDist x c ≤ r) : 1 ≤ hits C r x := by
  have h1 : hit r x c ≤ hits C r x :=
    single_le_sum (f:=hit r x) (fun y _ => hit_pos _ _ _) hc
  simpa [hit,h] using h1

private lemma H_witness {C : Finset W} {x : W} (h : 0 < H C x) :
    ∃ c ∈ C, hammingDist x c ≤ 1 := by
  by_contra! hn
  have hz : H C x = 0 :=
    sum_eq_zero fun c hc => ite_eq_right (by have := hn c hc; omega)
  omega

private lemma outer_pos (C : Finset W) (x : W) : 0 ≤ outer C x := by
  apply sub_nonneg.mpr
  exact sum_le_sum fun c _ => by unfold hit; split_ifs <;> omega

private lemma outer_witness {C : Finset W} {x : W} (h : 0 < outer C x) :
    ∃ c ∈ C, hammingDist x c = 2 := by
  by_contra! hn
  have hz : hits C 2 x = H C x := by
    refine sum_congr rfl fun c hc => ?_
    have := hn c hc
    unfold hit
    split_ifs <;> omega
  unfold outer at h
  omega

private lemma E_pos {C : Finset W} (hc : IsCovering 2 C) (x : W) :
    0 ≤ excess C x := by
  obtain ⟨c,mc,hd⟩ := hc x
  exact sub_nonneg.mpr (hits_le mc hd)

private lemma T_le_H (C : Finset W) (x : W) : T C x ≤ H C x := by
  have h : 0 ≤ H C x := hits_pos _ _ _
  unfold T
  split <;> omega

private lemma t_card (C : Finset W) (x : W) :
    t C x = ((nearby C x).card : ℤ) := by
  simp [t,A,T,nearby]

private lemma G_near {C : Finset W} {x c : W} (hc : c ∈ C) :
    G x c ⊆ nearby C x := by
  intro z hz
  simp only [G,nearby,mem_filter] at hz ⊢
  exact ⟨hz.1,lt_of_lt_of_le (by decide) (hits_le hc hz.2)⟩

private lemma tc {C : Finset W} {x : W} (hx : x ∈ C) : t C x = 24 := by
  have eq : nearby C x = N x := by
    refine filter_true_of_mem (fun y hy => ?_)
    have h := (mem_sphere3 _ _ _).mp hy
    exact lt_of_lt_of_le (by decide) (hits_le hx h.le)
  rw [t_card,eq,deg]
  norm_num

private lemma nonc {C : Finset W} {x c : W} (hx : x ∉ C) (hc : c ∈ C)
    (d : hammingDist x c ≤ 1) : hammingDist x c = 1 := by
  have z : x ≠ c := by rintro rfl; exact hx hc
  have := hammingDist_pos.mpr z
  omega

private lemma dual_pair {C : Finset W} {x c d : W} (hc : c ∈ C) (hd : d ∈ C)
    (h1 : (G x c).card = 2) (h2 : (G x d).card = 2) (ne : G x c ≠ G x d) :
    3 ≤ t C x := by
  have hgt : 2 < (nearby C x).card := by
    by_contra! h
    exact ne ((eq_of_subset_of_card_le (G_near hc) (by omega)).trans
      (eq_of_subset_of_card_le (G_near hd) (by omega)).symm)
  rw [t_card]
  omega

private lemma deep {C : Finset W} {x : W} (h : H C x = 0)
    {c : W} (hc : c ∈ C) : 2 ≤ hammingDist x c := by
  by_contra! low
  have e : 1 ≤ H C x := hits_le hc (by omega)
  omega

private lemma deep_pair {C : Finset W} {x : W} (h : H C x = 0)
    (ha : 2 ≤ hits C 2 x) : 3 ≤ t C x := by
  have e : hits C 2 x = ((C.filter fun c => hammingDist x c ≤ 2).card : ℤ) := by
    simp [hits,hit]
  obtain ⟨c,hc,d,hd,cd⟩ := one_lt_card.mp (show 1 < (C.filter fun c =>
      hammingDist x c ≤ 2).card by omega)
  obtain ⟨mc,dc⟩ := mem_filter.mp hc
  obtain ⟨md,dd⟩ := mem_filter.mp hd
  have xc := le_antisymm dc (deep h mc)
  have xd := le_antisymm dd (deep h md)
  exact dual_pair mc md (cardG (.inr xc)) (cardG (.inr xd)) (outer_distinct xc xd cd)

private lemma mass (C : Finset W) (r : ℕ) :
    ∑ x, hits C r x = (C.card : ℤ) * volume 12 r := by
  unfold hits
  rw [sum_comm]
  have m (c : W) : ∑ x, hit r x c = (volume 12 r : ℤ) := by
    simp [hit,← card_ball c r,ball]
  simp [m]

/- Two-neighbour pairs and ternary lines. -/
private lemma commonG {C : Finset W} {x c d : W} (hc : c ∈ C) (hd : d ∈ C)
    (h1 : (G x c).card = 2) (h2 : (G x d).card = 2) (tt : t C x ≤ 3) :
    1 ≤ (G x c ∩ G x d).card := by
  have sub : G x c ∪ G x d ⊆ nearby C x := union_subset (G_near hc) (G_near hd)
  have eq := card_union_add_card_inter (G x c) (G x d)
  have h := card_le_card sub
  rw [t_card] at tt
  omega

private lemma close_pair {C : Finset W} {x c d : W} (hx : x ∉ C) (hc : c ∈ C)
    (hd : d ∈ C) (xc : hammingDist x c ≤ 2) (xd : hammingDist x d ≤ 2)
    (tt : t C x ≤ 3) : hammingDist c d ≤ 2 := by
  have cpos := hammingDist_pos.mpr (show x ≠ c by rintro rfl; exact hx hc)
  have dpos := hammingDist_pos.mpr (show x ≠ d by rintro rfl; exact hx hd)
  have m := commonG hc hd (cardG (x:=x) (by omega)) (cardG (by omega)) tt
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (G x c ∩ G x d).card by omega)
  simp only [mem_inter,memG] at hz
  have h := hammingDist_triangle c z d
  rw [hammingDist_comm c z] at h
  omega

private def A2 (f : W → ℤ) (x : W) := ∑ y ∈ sphere3 x 2, f y
private def chi (C : Finset W) (x : W) : ℤ := if x ∈ C then 1 else 0
private def low (C : Finset W) (x : W) : ℤ :=
  if H C x = 0 ∧ t C x ≤ 3 then excess C x else 0
private def B (C : Finset W) (x : W) : ℤ :=
  if 0 < H C x ∧ t C x ≤ 4 then 1 else 0
private def R (C : Finset W) (x : W) : ℤ :=
  if x ∈ C then excess C x else 0
private def D (C : Finset W) (x : W) : ℤ := B C x * outer C x
private def Wt (C : Finset W) (x : W) : ℤ :=
  if H C x = 0 ∧ 2 ≤ hits C 2 x ∧ (4 ≤ t C x ∨ 2 * hits C 2 x - 1 ≤ A (excess C) x) then 1 else 0
private def slack (C : Finset W) (x : W) : ℤ :=
  (1 - T C x) * A (excess C) x + (t C x - 3) * excess C x - 1 + H C x

private lemma R_pos {C : Finset W} (hc : IsCovering 2 C) (z : W) : 0 ≤ R C z := by
  have := E_pos hc z
  unfold R
  split <;> omega

private lemma Wt_pos (C : Finset W) (z : W) : 0 ≤ Wt C z := by
  unfold Wt
  split <;> omega

/- At a deep point the outer centres and the next shell are the only
contributors to the neighbour counts. -/
private lemma deep_H {C : Finset W} {x : W} (hx : H C x = 0) :
    A (H C) x = 2 * hits C 2 x := by
  unfold A H hits
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun c mc => ?_
  have d := deep hx mc
  change A (fun y => hit 1 y c) x = _
  rw [hit_sum]
  unfold hit
  split_ifs <;> omega

private lemma deep_q {C : Finset W} {x : W} (hx : H C x = 0) :
    ∃ k : ℤ, A (excess C) x = 4 * hits C 2 x + 3 * k - 24 := by
  refine ⟨∑ c ∈ C, if hammingDist x c = 3 then (1:ℤ) else 0,?_⟩
  have h : A (hits C 2) x = 4 * hits C 2 x + 3 *
      (∑ c ∈ C, if hammingDist x c = 3 then (1:ℤ) else 0) := by
    unfold A hits
    rw [sum_comm,mul_sum,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun c mc => ?_
    have d := deep hx mc
    change A (fun y => hit 2 y c) x = _
    rw [hit_sum]
    unfold hit
    split_ifs <;> omega
  rw [← h]
  simp [A,excess,sum_sub_distrib,deg]

private def residue (C : Finset W) (z : W) : ℤ := excess C z - H C z + T C z

private lemma residue_pos {C : Finset W} (hc : IsCovering 2 C) (z : W) :
    0 ≤ residue C z := by
  have := E_pos hc z
  have out := outer_pos C z
  have inn : 0 ≤ H C z := hits_pos _ _ _
  unfold residue excess T
  unfold excess at this
  unfold outer at out
  split <;> omega

private lemma deep_residue {C : Finset W} {x : W} (hx : H C x = 0) :
    A (residue C) x = A (excess C) x - 2 * hits C 2 x + t C x := by
  rw [← deep_H hx]
  simp only [A,residue,sum_add_distrib,sum_sub_distrib,t]

private lemma D_le (C : Finset W) {z : W} (hc : IsCovering 2 C) :
    D C z ≤ residue C z := by
  unfold D B
  split
  · next near =>
      simp only [one_mul,residue,T,ite_eq_left near.1,outer,excess]
      omega
  · simpa using residue_pos hc z

private lemma A_nonneg {f : W → ℤ} (h : ∀ z, 0 ≤ f z) (x : W) : 0 ≤ A f x :=
  sum_nonneg fun z _ => h z

private lemma A_mono {f g : W → ℤ} (h : ∀ z, f z ≤ g z) (x : W) : A f x ≤ A g x :=
  sum_le_sum fun z _ => h z

private lemma A_pair {f : W → ℤ} (h : ∀ z, 0 ≤ f z) {u x w : W}
    (hx : hammingDist x u = 1) (hw : hammingDist w u = 1) (ne : x ≠ w) :
    f x + f w ≤ A f u := by
  have sub : ({x,w} : Finset W) ⊆ N u := by
    simp [insert_subset_iff,N,mem_sphere3,hx,hw]
  have hsum : ∑ z ∈ ({x,w} : Finset W), f z ≤ A f u :=
    sum_le_sum_of_subset_of_nonneg sub (fun z _ _ => h z)
  simpa [ne] using hsum

private lemma eligible {C : Finset W} (hc : IsCovering 2 C)
    {u x w : W} (hu : H C u = 0) (a : 2 ≤ hits C 2 u)
    (hx : hammingDist x u = 1) (hw : hammingDist w u = 1) (ne : x ≠ w)
    (rx : 1 ≤ residue C x) (rw : 1 ≤ residue C w) : Wt C u = 1 := by
  have v := A_pair (residue_pos hc) hx hw ne
  rw [deep_residue hu] at v
  exact ite_eq_left ⟨hu,a,by omega⟩

private lemma pair_hits {C : Finset W} {c d x : W} (hc : c ∈ C) (hd : d ∈ C)
    (cd : c ≠ d) (xc : hammingDist x c ≤ 2) (xd : hammingDist x d ≤ 2) :
    2 ≤ hits C 2 x := by
  have sub : ({c,d} : Finset W) ⊆ C := by simp [hc,hd,insert_subset_iff]
  have h : ∑ z ∈ ({c,d} : Finset W), hit 2 x z ≤ hits C 2 x :=
    sum_le_sum_of_subset_of_nonneg sub (fun z _ _ => hit_pos _ _ _)
  rw [sum_pair cd] at h
  norm_num [hit,xc,xd] at h
  exact h

private lemma residue_one {C : Finset W} {c d x : W} (hc : c ∈ C) (hd : d ∈ C)
    (xc : hammingDist x c = 1) (xd : hammingDist x d = 2) : 1 ≤ residue C x := by
  have high : 0 < H C x := lt_of_lt_of_le (by decide) (hits_le hc xc.le)
  have diff : 1 ≤ outer C x := by
    unfold outer H hits
    rw [← sum_sub_distrib]
    have low (y : W) (_ : y ∈ C) : 0 ≤ hit 2 x y - hit 1 x y := by
      unfold hit
      split_ifs <;> omega
    have h := single_le_sum low hd
    have hdv : hit 2 x d - hit 1 x d = 1 := by norm_num [hit,xd]
    rw [hdv] at h
    exact h
  unfold residue excess T
  rw [ite_eq_left high]
  unfold outer at diff
  omega

/-- On a weak near neighbourhood, a centre at distance two supplies a
neighbour w off the line of the adjacent centre. The third point on the
line through x and w must be deep. -/
private lemma deep_receipt {C : Finset W} (cover : IsCovering 2 C) {x c d : W}
    (hc : c ∈ C) (hd : d ∈ C) (xc : hammingDist x c = 1) (xd : hammingDist x d = 2)
    (tt : t C x ≤ 4) (far : t C x ≤ 3 ∨ 3 ≤ hammingDist c d) :
    3 ≤ t C x ∧ 1 ≤ A (Wt C) x := by
  have cd : c ≠ d := by rintro rfl; omega
  have cg := cardG (.inl xc)
  have dg := cardG (.inr xd)
  have diff : G x c ≠ G x d := by
    obtain ⟨z,zx,zc,_⟩ := third xc
    intro e
    have mc : c ∈ G x d := e ▸ (show c ∈ G x c from (memG _ _ _).mpr
      ⟨flip xc, by simp⟩)
    have mz : z ∈ G x d := e ▸ (show z ∈ G x c from (memG _ _ _).mpr ⟨zx,zc.le⟩)
    have := pair_outer xd mz mc (adj_ne zc)
    omega
  have three := dual_pair hc hd cg dg diff
  refine ⟨three,?_⟩
  obtain ⟨w,mw,wout⟩ : ∃ w ∈ G x d, w ∉ G x c := by
    by_contra! fail
    exact diff (eq_of_subset_of_card_le (show G x d ⊆ G x c from fail) (by omega)).symm
  obtain ⟨wx,wd0⟩ := (memG _ _ _).mp mw
  have wd : hammingDist w d = 1 := by
    have := hammingDist_triangle x w d
    have := flip wx
    omega
  have wc : hammingDist w c = 2 := by
    have := hammingDist_triangle w x c
    rw [memG] at wout
    omega
  have union : G x c ∪ G x d = nearby C x := by
    apply eq_of_subset_of_card_le (union_subset (G_near hc) (G_near hd))
    rw [t_card] at tt
    rcases far with narrow | sep
    · have sub : insert w (G x c) ⊆ G x c ∪ G x d :=
        insert_subset_iff.mpr ⟨mem_union_right _ mw,subset_union_left⟩
      have b := card_le_card sub
      rw [card_insert_of_notMem wout,cg] at b
      rw [t_card] at narrow
      omega
    · have empty : G x c ∩ G x d = ∅ := by
        apply eq_empty_of_forall_notMem
        intro z hz
        simp only [mem_inter,memG] at hz
        have h := hammingDist_triangle c z d
        rw [hammingDist_comm c z] at h
        omega
      have count := card_union_add_card_inter (G x c) (G x d)
      rw [empty,card_empty,cg,dg] at count
      omega
  obtain ⟨u,ux,uw,_⟩ := third (flip wx)
  have deepu : H C u = 0 := by
    have nonneg : 0 ≤ H C u := hits_pos _ _ _
    by_contra hn
    have elem : u ∈ nearby C x := by
      simp only [nearby,N,mem_filter,mem_sphere3]
      exact ⟨ux,by omega⟩
    rw [← union,mem_union] at elem
    have nod : u ∉ G x d := by
      intro m
      have := pair_outer xd m mw (adj_ne uw)
      omega
    have uc := ((memG u x c).mp (elem.resolve_right nod)).2
    have ucn : u ≠ c := by rintro rfl; have := flip uw; omega
    have up := hammingDist_pos.mpr ucn
    have eq := unique_third ux (flip uw) wx
      (flip (show hammingDist u c = 1 by omega)) (flip xc)
    exact (hammingDist_pos.mp (show 0 < hammingDist w c by omega)) eq
  have a : 2 ≤ hits C 2 u :=
    pair_hits hc hd cd (by have := hammingDist_triangle u x c; omega)
      (by have := hammingDist_triangle u w d; omega)
  have ok := eligible cover deepu a (flip ux) (flip uw) (adj_ne (flip wx))
    (residue_one hc hd xc xd) (residue_one hd hc wd wc)
  have mem : u ∈ N x := by simp [N,mem_sphere3,ux]
  have one : Wt C u ≤ A (Wt C) x :=
    single_le_sum (f:=Wt C) (fun z _ => Wt_pos C z) mem
  rwa [ok] at one

private lemma ab_degree (C : Finset W) (x : W) : A (B C) x ≤ 24 := by
  have le : ∀ z, B C z ≤ 1 := fun z => by unfold B; split <;> omega
  have h := A_mono le x
  simpa [A,deg] using h

private lemma symm_sum2 (f g : W → ℤ) :
    ∑ x, f x * A2 g x = ∑ x, g x * A2 f x := by
  simp only [A2,sphere3,sum_filter,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [hammingDist_comm x y]
  split <;> simp_all [mul_comm]

private lemma shell_hit (x c : W) :
    A2 (fun y => hit 2 y c) x = (∑ j ∈ range 3,
      shellInterVol3 12 (hammingDist x c) 2 j : ℕ) := by
  have per (y : W) : hit 2 y c = ∑ j ∈ range 3,
      if hammingDist y c = j then (1 : ℤ) else 0 := by
    simp [hit,show hammingDist y c < 3 ↔ hammingDist y c ≤ 2 by omega]
  unfold A2
  simp_rw [per]
  rw [sum_comm, Nat.cast_sum]
  refine sum_congr rfl fun j _ => ?_
  have h := card_sphere3_inter x c 2 j
  have e : sphere3 x 2 ∩ sphere3 c j = (sphere3 x 2).filter (fun y => hammingDist y c = j) := by
    ext y
    simp [mem_sphere3]
  rw [e,card_filter] at h
  exact_mod_cast h

private lemma shell_cap {x c : W} (h : hammingDist x c = 1 ∨ hammingDist x c = 2) :
    A2 (fun y => hit 2 y c) x = 44 := by
  rw [shell_hit]
  rcases h with h|h <;> rw [h] <;> decide

/-- A centre only pays second-shell excess created by centres within distance two.
Each of those centres contributes to exactly 44 positions of this shell. -/
private lemma centre_cap {C : Finset W} {x : W} (hx : x ∈ C) :
    A2 (low C) x ≤ 44 * excess C x := by
  have bound (y : W) (my : y ∈ sphere3 x 2) :
      low C y ≤ ∑ c ∈ C.erase x, hit 2 x c * hit 2 y c := by
    unfold low
    split
    · next h =>
        have out : y ∉ C := fun m => by have := tc m; omega
        have yx := (mem_sphere3 _ _ _).mp my
        have agree : ∑ c ∈ C.erase x, hit 2 x c * hit 2 y c =
            ∑ c ∈ C.erase x, hit 2 y c := by
          refine sum_congr rfl fun c mc => ?_
          by_cases near : hammingDist y c ≤ 2
          · have d := close_pair out hx (mem_of_mem_erase mc) yx.le near h.2
            simp [hit,d]
          · simp [hit,near]
        rw [agree]
        have id := sum_erase_add _ (hit 2 y) hx
        have unit : hit 2 y x = 1 := by simp [hit,yx]
        unfold excess hits
        omega
    · exact sum_nonneg fun c _ => mul_nonneg (hit_pos _ _ _) (hit_pos _ _ _)
  have val : ∑ c ∈ C.erase x, hit 2 x c = excess C x := by
    have id := sum_erase_add _ (hit 2 x) hx
    have unit : hit 2 x x = 1 := by simp [hit]
    unfold excess hits
    omega
  apply le_trans (sum_le_sum bound)
  rw [sum_comm,← val,mul_sum]
  refine le_of_eq (sum_congr rfl fun c mc => ?_)
  rw [← mul_sum]
  by_cases near : hammingDist x c ≤ 2
  · have pos := hammingDist_pos.mpr (mem_erase.mp mc).1.symm
    change hit 2 x c * A2 (fun y => hit 2 y c) x = _
    rw [shell_cap (by omega),mul_comm]
  · simp [hit,near]

private lemma deep_shell {C : Finset W} {x : W} (hx : H C x = 0) :
    A2 (chi C) x = hits C 2 x := by
  have h : sphere3 x 2 ∩ C =
      C.filter (fun y => hammingDist x y ≤ 2) := by
    ext y
    simp only [mem_filter,mem_sphere3,mem_inter]
    rw [hammingDist_comm y x]
    exact ⟨fun ⟨d,m⟩ => ⟨m,d.le⟩, fun ⟨m,d⟩ => ⟨le_antisymm d (deep hx m),m⟩⟩
  simp [A2,chi,hits,hit,h]

private def transfer (C : Finset W) (x : W) : ℤ :=
  11 * (B C x * A (R C) x - R C x * A (B C) x)
  + 7 * (D C x * A (Wt C) x - Wt C x * A (D C) x)
  + (low C x * A2 (chi C) x - chi C x * A2 (low C) x)

private lemma centre {C : Finset W} (cover : IsCovering 2 C) {x : W} (hx : x ∈ C) :
    18 * excess C x - 16 * slack C x ≤ transfer C x := by
  have high : 0 < H C x :=
    lt_of_lt_of_le (by decide) (hits_le hx (show hammingDist x x ≤ 1 by simp))
  have e := E_pos cover x
  have b := mul_le_mul_of_nonneg_left (ab_degree C x) e
  have u : Wt C x = 0 := ite_eq_right (by omega)
  have l : low C x = 0 := ite_eq_right (by omega)
  have r : R C x = excess C x := ite_eq_left hx
  have off : B C x = 0 := ite_eq_right (by have := tc hx; omega)
  have ind : chi C x = 1 := ite_eq_left hx
  have t1 : T C x = 1 := ite_eq_left high
  simp only [slack,transfer,D,t1,l,u,r,off,ind,tc hx]
  linarith only [e,b,high,centre_cap hx]

/-- At a deep point the residue of the neighbour excess controls the payment.
The extra receipt in the thinnest case counts the a second-shell centres. -/
private lemma deep_numbers (a k q m z : ℤ) (a1 : 1 ≤ a)
    (eq : q = 4*a + 3*k - 24) (pos : 0 ≤ q)
    (bound : 2*a - m ≤ q) (degree : 2 ≤ a → 3 ≤ m)
    (z1 : z ≤ q) (z2 : z ≤ q - 2*a + m) :
    18 * (a-1) - 16 * (q + (m-3)*(a-1) - 1) ≤
      -7 * ((if 2 ≤ a ∧ (4 ≤ m ∨ 2*a-1 ≤ q) then 1 else 0) * z) +
      (if m ≤ 3 then a-1 else 0) * a := by
  by_cases ha : 2 ≤ a
  · have hm := degree ha
    rcases (show m = 3 ∨ m = 4 ∨ 5 ≤ m by omega) with h|h|h
    · have prod := mul_nonneg (show 0 ≤ a-1 by omega) (show 0 ≤ a-2 by omega)
      have qa : a ≤ q := by omega
      rw [h,ite_eq_left (show (3:ℤ) ≤ 3 by decide)]
      split
      · next v =>
          have ql : 2*a-1 ≤ q := by omega
          have zl : z ≤ q-2*a+3 := by omega
          linarith only [ha,prod,ql,zl]
      · linarith only [qa,prod]
    · have qa : a ≤ q := by
        rcases (show a = 2 ∨ a = 3 ∨ 4 ≤ a by omega) with u|u|u <;> omega
      rw [h]
      split_ifs <;> omega
    · rw [ite_eq_left (by omega),ite_eq_right (by omega)]
      have prod := mul_nonneg (show 0 ≤ m-5 by omega) (show 0 ≤ a-1 by omega)
      have aux : 16 ≤ 14 * (a-1) + 9*q := by
        by_cases two : a = 2 <;> omega
      linarith only [prod,z1,aux]
  · have e : a = 1 := by omega
    rw [ite_eq_right (by omega),e]
    simp only [sub_self,mul_zero,ite_self]
    omega

private lemma pay_deep {C : Finset W} (cover : IsCovering 2 C) {x : W}
    (hx : H C x = 0) : 18 * excess C x - 16 * slack C x ≤ transfer C x := by
  obtain ⟨k,eq⟩ := deep_q hx
  have pos := A_nonneg (E_pos cover) x
  have ex0 := E_pos cover x
  have l := A_nonneg (residue_pos cover) x
  have zz : A (D C) x ≤ A (residue C) x := A_mono (fun _ => D_le C cover) x
  have zz' : A (D C) x ≤ A (excess C) x := zz.trans (A_mono (fun z => by
    unfold residue
    have := T_le_H C z
    omega) x)
  rw [deep_residue hx] at zz l
  have weak := deep_numbers (hits C 2 x) k (A (excess C) x) (t C x) (A (D C) x)
    (by unfold excess at ex0; omega) eq pos (by omega) (deep_pair hx) zz' (by omega)
  have b : B C x = 0 := ite_eq_right (by omega)
  have mc : x ∉ C := fun m => by have := deep hx m; simp at this
  have r : R C x = 0 := ite_eq_right mc
  have no : chi C x = 0 := ite_eq_right mc
  have t0 : T C x = 0 := ite_eq_right (by omega)
  simp only [transfer,slack,D,b,r,t0,hx,Wt,true_and,zero_mul,sub_zero,add_zero,
    sub_self,one_mul,low,no,deep_shell hx]
  unfold excess at *
  linarith only [weak]

private lemma closer {C : Finset W} {x c : W} (mc : c ∈ C)
    (p : ∀ d ∈ C, hammingDist x d ≤ 2 → hammingDist c d ≤ 2) :
    excess C x ≤ R C c := by
  have cmp : hits C 2 x ≤ hits C 2 c := by
    refine sum_le_sum fun d md => ?_
    have := p d md
    unfold hit
    split_ifs <;> omega
  rw [R,ite_eq_left mc]
  unfold excess
  omega

private lemma collect {C : Finset W} (cover : IsCovering 2 C) {x c : W}
    (xc : hammingDist x c = 1) :
    R C c ≤ A (R C) x := by
  have mem : c ∈ N x := by simp [N,mem_sphere3,flip xc]
  exact single_le_sum (f:=R C) (fun z _ => R_pos cover z) mem

private lemma thin_near {C : Finset W} (cover : IsCovering 2 C) {x : W}
    (high : 0 < H C x) (thin : t C x ≤ 3) :
    18 * excess C x - 16 * slack C x ≤
      11 * A (R C) x + 7 * (outer C x * A (Wt C) x) := by
  obtain ⟨c,mc,dc⟩ := H_witness high
  have hx : x ∉ C := fun m => by have := tc m; omega
  have xc := nonc hx mc dc
  have bound := card_le_card (G_near (x:=x) mc)
  rw [cardG (.inl xc)] at bound
  have tt : 2 ≤ t C x := by rw [t_card]; omega
  have tcx : T C x = 1 := ite_eq_left high
  have ex : excess C x = H C x + outer C x - 1 := by unfold excess outer; omega
  have cmp (y : W) (my : y ∈ C) (xy : hammingDist x y = 1) : excess C x ≤ R C y :=
    closer my fun d md xd => close_pair hx my md (by omega) xd thin
  have ar := (cmp c mc xc).trans (collect cover xc)
  simp only [slack,tcx]
  by_cases pos : 0 < outer C x
  · obtain ⟨d,md,xd⟩ := outer_witness pos
    obtain ⟨three,ok⟩ := deep_receipt cover mc md xc xd (by omega) (.inl thin)
    have extra := mul_le_mul_of_nonneg_left ok pos.le
    rw [le_antisymm thin three]
    linarith only [extra,ar,ex,high]
  · have o : outer C x = 0 := by have := outer_pos C x; omega
    have double : 2 * excess C x ≤ A (R C) x := by
      by_cases two : 2 ≤ H C x
      · have e : H C x = ((C.filter fun y => hammingDist x y ≤ 1).card : ℤ) := by
          simp [H,hits,hit]
        obtain ⟨u,hu,v,hv,uv⟩ := one_lt_card.mp (show 1 < (C.filter fun y =>
            hammingDist x y ≤ 1).card by omega)
        obtain ⟨mu,du⟩ := mem_filter.mp hu
        obtain ⟨mv,dv⟩ := mem_filter.mp hv
        have xu := nonc hx mu du
        have xv := nonc hx mv dv
        have total := A_pair (R_pos cover) (flip xu) (flip xv) uv
        have := cmp u mu xu
        have := cmp v mv xv
        omega
      · omega
    rw [o]
    rcases (show t C x = 2 ∨ t C x = 3 by omega) with v|v <;> rw [v] <;>
      linarith only [double,o,ex,high]

/-- At exactly four near neighbours, either one adjacent centre sees all
covering centres of x or a separated pair gives a deep receipt. -/
private lemma four_near {C : Finset W} (cover : IsCovering 2 C) {x : W}
    (high : 0 < H C x) (four : t C x = 4) :
    18 * excess C x - 16 * slack C x ≤
      11 * A (R C) x + 7 * (outer C x * A (Wt C) x) := by
  obtain ⟨c,mc,dc⟩ := H_witness high
  have hx : x ∉ C := fun m => by have := tc m; omega
  have xc := nonc hx mc dc
  have tcx : T C x = 1 := ite_eq_left high
  have ex : excess C x = H C x + outer C x - 1 := by unfold excess outer; omega
  have op := outer_pos C x
  simp only [slack,tcx,four]
  by_cases all : ∀ d ∈ C, hammingDist x d ≤ 2 → hammingDist c d ≤ 2
  · have ar := (closer mc all).trans (collect cover xc)
    have extra := mul_nonneg op (A_nonneg (Wt_pos C) x)
    linarith only [ar,extra,ex,high,op]
  · push Not at all
    obtain ⟨d,md,xd0,far⟩ := all
    have xd : hammingDist x d = 2 := by
      have := hammingDist_triangle c x d
      have := flip xc
      omega
    have ok := (deep_receipt cover mc md xc xd four.le (.inr far)).2
    have extra := mul_le_mul_of_nonneg_left ok op
    linarith only [extra,ex,high,op,A_nonneg (R_pos cover) x]

private lemma compensation {C : Finset W} (cover : IsCovering 2 C) (x : W) :
    18 * excess C x - 16 * slack C x ≤ transfer C x := by
  by_cases hx : x ∈ C
  · exact centre cover hx
  by_cases high : 0 < H C x
  · have no : chi C x = 0 := ite_eq_right hx
    have r : R C x = 0 := ite_eq_right hx
    have l : low C x = 0 := ite_eq_right (by omega)
    have w : Wt C x = 0 := ite_eq_right (by omega)
    by_cases weak : t C x ≤ 4
    · have b : B C x = 1 := ite_eq_left ⟨high,weak⟩
      simp only [transfer,D,b,r,l,w,no,zero_mul,one_mul,sub_zero,add_zero]
      rcases lt_or_eq_of_le weak with thin|four
      · exact thin_near cover high (by omega)
      · exact four_near cover high four
    · have b : B C x = 0 := ite_eq_right (by omega)
      have t1 : T C x = 1 := ite_eq_left high
      have e := E_pos cover x
      have m := mul_nonneg (show 0 ≤ t C x - 5 by omega) e
      simp only [transfer,D,b,r,l,w,no,slack,t1]
      linarith only [m,e,high]
  · exact pay_deep cover (le_antisymm (le_of_not_gt high) (hits_pos _ _ _))

private lemma total_excess (C : Finset W) :
    ∑ x, excess C x = 289 * (C.card : ℤ) - 3^12 := by
  have v : volume 12 2 = 289 := by decide
  have size : (∑ _ : W, (1:ℤ)) = 3^12 := by simp [W,Word3]
  simp only [excess,sum_sub_distrib,mass,v,size]
  ring

private lemma total_slack (C : Finset W) :
    ∑ x, slack C x = 21 * (∑ x, excess C x) - 3^12 + 25 * (C.card : ℤ) := by
  have size : (∑ _ : W, (1:ℤ)) = 3^12 := by simp [W,Word3]
  have v : volume 12 1 = 25 := by decide
  have degA (x : W) : A (fun _ => 1) x = 24 := by simp [A,deg]
  have adj := symm_sum (fun _ => 1) (excess C)
  simp only [one_mul,degA,← sum_mul] at adj
  have p (x : W) : slack C x =
      A (excess C) x - T C x * A (excess C) x + excess C x * A (T C) x -
      3 * excess C x - 1 + hits C 1 x := by
    unfold slack t H
    ring
  simp only [p,sum_add_distrib,sum_sub_distrib,← mul_sum,size,mass,v]
  rw [adj,symm_sum (T C) (excess C)]
  push_cast
  ring

private lemma compare {C : Finset W} (cover : IsCovering 2 C) :
    9 * (∑ x, excess C x) ≤ 8 * (∑ x, slack C x) := by
  have eq : ∑ x, transfer C x = 0 := by
    simp only [transfer,sum_sub_distrib,sum_add_distrib,← mul_sum]
    rw [symm_sum (B C) (R C),symm_sum (D C) (Wt C),symm_sum2 (low C) (chi C)]
    ring
  have comp := sum_le_sum (s:=univ) (fun x _ => compensation cover x)
  rw [eq,sum_sub_distrib,← mul_sum,← mul_sum] at comp
  omega

/-- Every ternary radius-two covering of length twelve has at least 1,924 words. -/
public theorem lower_12_2 : LowerBound 3 12 2 1924 := by
  intro C cover
  have h := compare cover
  rw [total_slack,total_excess] at h
  omega

end LeapsInBounds.Proofs.TernaryCoveringTwelveTwo
