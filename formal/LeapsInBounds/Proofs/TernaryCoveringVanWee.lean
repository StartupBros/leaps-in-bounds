module

public import LeapsInBounds.Proofs.TernaryCoveringShellCG
import Mathlib.Tactic

/-! Local excess bounds for ternary coverings, following the counting method of
G. J. M. van Wee (1991). On a multiply covered word we also count, with
multiplicity, the neighbours closer to each covering centre. This suffices
for several numerical lower bounds of W. Chen and I. S. Honkala (1990). -/
namespace LeapsInBounds.Proofs.TernaryCoveringVanWee
open Finset TernaryCoveringShellCG CoveringCode TernaryCoveringSphere
private abbrev W := Word3
private def hit {n : ℕ} (r : ℕ) (x c : W n) : ℤ := if hammingDist x c ≤ r then 1 else 0
private def hits {n : ℕ} (C : Finset (W n)) (r : ℕ) (x : W n) := ∑ c ∈ C, hit r x c
private def near {n : ℕ} (C : Finset (W n)) (s : ℕ) (x : W n) : ℤ :=
  if ∃ c ∈ C, hammingDist x c ≤ s then 1 else 0
private def sh {n : ℕ} (f : W n → ℤ) (x : W n) := ∑ y ∈ sphere3 x 1, f y
/-- Number of neighbours lying in a radius-r ball at centre distance d. -/
@[expose] public def cap (n d r : ℕ) : ℕ := ∑ j ∈ range (r+1), shellInterVol3 n d 1 j

private theorem same_zero_one (s j : ℕ) :
    sameVol3 s 0 j = (if j=0 then 1 else 0) ∧
    sameVol3 s 1 j = (if j=1 then 2*s else 0) := by
  induction s generalizing j with
  | zero => simp [sameVol3]
  | succ s ih =>
    cases j with
    | zero => simp [sameVol3,(ih 0).1,(ih 0).2]
    | succ j =>
      simp [sameVol3,(ih _).1,(ih _).2]
      split_ifs <;> omega
private theorem diff_zero_one (d j : ℕ) :
    diffVol3 d 0 j = (if j=d then 1 else 0) ∧
    diffVol3 d 1 j = (if j+1=d then d else 0)+(if j=d then d else 0) := by
  induction d generalizing j with
  | zero => simp [diffVol3]
  | succ d ih =>
    cases j with
    | zero =>
      simp [diffVol3,(ih 0).1]
      split_ifs <;> omega
    | succ j =>
      simp [diffVol3,(ih _).1,(ih _).2]
      split_ifs <;> omega

/-- A neighbour closer to the centre is chosen in d ways, one at the same
distance in d ways, and one further away in 2(n-d) ways. -/
private theorem intersection_one (n d j : ℕ) :
    shellInterVol3 n d 1 j =
      (if j+1=d then d else 0)+(if j=d then d else 0)+(if j=d+1 then 2*(n-d) else 0) := by
  unfold shellInterVol3 twoPtVol3
  rw [sum_range_succ,sum_range_one]
  simp only [Nat.sub_zero,Nat.sub_self,(same_zero_one _ _).1,(same_zero_one _ _).2,
    ite_mul,one_mul,zero_mul,sum_ite_eq',mem_range]
  simp only [(diff_zero_one _ _).1,(diff_zero_one _ _).2]
  split_ifs <;> simp_all <;> omega

/-- Closed form of the first-neighbour intersection with a ternary ball. -/
public theorem cap_formula (n d r : ℕ) (dn : d ≤ n) :
    cap n d r = if d < r then 2*n else if d=r then 2*r else if d=r+1 then d else 0 := by
  have move (j) : (if j+1=d then d else 0) = (if j=d-1 then d else 0) := by split_ifs <;> omega
  simp only [cap,intersection_one,move,sum_add_distrib,sum_ite_eq',mem_range]
  split_ifs <;> omega

private theorem hit_pos {n r} (x c : W n) : 0 ≤ hit r x c := by unfold hit; split <;> decide
private theorem hit_le {n r} {C : Finset (W n)} (x : W n) {c : W n} (hc : c ∈ C) :
    hit r x c ≤ hits C r x := single_le_sum (f:=hit r x) (fun i _ => hit_pos x i) hc
private theorem hits_mono {n r s} (C : Finset (W n)) (x : W n) (h : r ≤ s) :
    hits C r x ≤ hits C s x := by
  apply sum_le_sum; intro c _; unfold hit; split_ifs <;> omega
private theorem hits_cover {n r} {C : Finset (W n)} (h : IsCovering r C) (x : W n) :
    1 ≤ hits C r x := by
  obtain ⟨c,hc,hd⟩ := h x
  simpa [hit,hd] using hit_le (r:=r) x hc

private theorem mass {n r} (C : Finset (W n)) :
    ∑ x, hits C r x = (C.card : ℤ)*volume n r := by
  unfold hits
  rw [sum_comm]
  have h (c : W n) : ∑ x, hit r x c = (volume n r : ℤ) := by
    have H := card_ball c r
    rw [ball,card_filter] at H
    unfold hit
    exact_mod_cast H
  simp [h]

private theorem sh_add {n} (f g : W n → ℤ) (x : W n) :
    sh (fun y => f y + g y) x = sh f x + sh g x := sum_add_distrib
private theorem deg {n} (x : W n) : sh (fun _ => 1) x = 2*(n:ℤ) := by
  simp [sh,card_sphere3,sphereVol3,mul_comm]
private theorem symm_sum {n} (f g : W n → ℤ) :
    ∑ x, f x * sh g x = ∑ x, g x * sh f x := by
  simp only [sh,sphere3,sum_filter,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [hammingDist_comm x y]
  split <;> simp_all [mul_comm]
private theorem sh_mono {n} {f g : W n → ℤ} (h : ∀ y, f y ≤ g y) (x : W n) :
    sh f x ≤ sh g x := sum_le_sum fun y _ => h y

private theorem cap_eq {n} (r : ℕ) (x c : W n) :
    sh (fun y => hit r y c) x = (cap n (hammingDist x c) r : ℤ) := by
  have splitHit (y : W n) : hit r y c = ∑ i ∈ range (r+1),
      (if hammingDist y c = i then (1:ℤ) else 0) := by
    simp [hit]
  unfold sh cap
  simp_rw [splitHit]
  rw [sum_comm, Nat.cast_sum]
  refine sum_congr rfl fun j _ => ?_
  have h := card_sphere3_inter x c 1 j
  have hh : sphere3 x 1 ∩ sphere3 c j = (sphere3 x 1).filter (fun y => hammingDist y c = j) := by
    ext y; simp [mem_sphere3]
  rw [hh,card_filter] at h
  exact_mod_cast h
private theorem cap_sum {n} (C : Finset (W n)) (r : ℕ) (x : W n) :
    sh (hits C r) x = ∑ c ∈ C, (cap n (hammingDist x c) r : ℤ) := by
  unfold sh hits
  rw [sum_comm]
  exact sum_congr rfl fun c _ => cap_eq r x c

/-- The arithmetic needed from the intersection table. The last condition is
the residue obstruction for a deepest word covered exactly once. -/
private structure Rows (n r e extra : ℕ) : Prop where
  inward : ∀ i : Fin (n+1), i.val ≤ r → r ≤ cap n i.val (r-1)
  near_budget : ∀ (C : Finset (W n)), IsCovering r C → ∀ x,
    (∃ c ∈ C, hammingDist x c ≤ r-1) →
    (e:ℤ)*(1-hits C (r-1) x) ≤ (sh (near C (r-1)) x-r-extra)*(hits C r x-1)
  outward : ∀ i : Fin (n+1), r ≤ i.val → cap n i.val r =
    (if i.val = r then 2*r else 0) + (if i.val = r+1 then r+1 else 0)
  gap : ∀ k : ℤ, 0 ≤ 2*(r:ℤ)+((r:ℤ)+1)*k-2*n →
    (e:ℤ) ≤ 2*r+((r:ℤ)+1)*k-2*n

private theorem near_le_hits {n r} (C : Finset (W n)) (x : W n) :
    near C r x ≤ hits C r x := by
  unfold near; split
  · next h => obtain ⟨c,hc,hd⟩ := h; simpa [hit,hd] using hit_le (r:=r) x hc
  · exact sum_nonneg fun c _ => hit_pos x c

private theorem local_excess {n r e extra : ℕ} (hr : 0 < r) (he : e+extra ≤ r) (rows : Rows n r e extra)
    (C : Finset (W n)) (cover : IsCovering r C) (x : W n) :
    let t := near C (r-1)
    let δ := fun y => hits C r y - 1
    (e:ℤ)*(1-hits C (r-1) x) ≤ (1-t x)*sh δ x + (sh t x-r-extra)*δ x := by
  let t := near C (r-1)
  let δ := fun y => hits C r y - 1
  change (e:ℤ)*(1-hits C (r-1) x) ≤ (1-t x)*sh δ x + (sh t x-r-extra)*δ x
  have pos (y) : 0 ≤ δ y := by dsimp [δ]; have := hits_cover cover y; omega
  have ineq (c : W n) (hd : hammingDist x c ≤ r) : (r:ℤ) ≤ sh (fun y => hit (r-1) y c) x := by
    have dn : hammingDist x c ≤ n := by simpa using hammingDist_le_card_fintype (x:=x) (y:=c)
    rw [cap_eq]; exact_mod_cast rows.inward ⟨_,Nat.lt_succ_of_le dn⟩ hd
  have inner (y) : hits C (r-1) y ≤ δ y + t y := by
    dsimp [δ,t,near]; split
    · have h := hits_mono C y (show r-1 ≤ r by omega); omega
    · next no =>
        have z : hits C (r-1) y = 0 := by
          apply sum_eq_zero; intro c hc; exact ite_eq_right (fun hd => no ⟨c,hc,hd⟩)
        rw [z]; have := hits_cover cover y; omega
  have center (c : W n) (hc : c ∈ C) : sh (fun z => hit (r-1) z c) x ≤ sh t x := by
    apply sh_mono; intro z
    dsimp [t,near,hit]; split_ifs <;> first | omega | grind
  by_cases ne : ∃ c ∈ C, hammingDist x c ≤ r-1
  · have ht : t x = 1 := ite_eq_left ne
    rw [ht]; simpa [t,δ] using rows.near_budget C cover x ne
  have ht : t x = 0 := ite_eq_right ne
  have no_inner : hits C (r-1) x = 0 := by
    apply sum_eq_zero; intro c hc; exact ite_eq_right (fun hd => ne ⟨c,hc,hd⟩)
  rw [ht,no_inner]; simp only [sub_zero,mul_one,one_mul]
  by_cases z : δ x = 0
  · rw [z,mul_zero,add_zero]
    let k : ℤ := ∑ c ∈ C, if hammingDist x c = r+1 then (1:ℤ) else 0
    have eq : sh (hits C r) x = 2*(r:ℤ)*hits C r x+((r:ℤ)+1)*k := by
      rw [cap_sum]; unfold hits k; rw [mul_sum,mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun c hc => ?_
      have dn : hammingDist x c ≤ n := by simpa using hammingDist_le_card_fintype (x:=x) (y:=c)
      have hd : r ≤ hammingDist x c := by have H : ¬ hammingDist x c ≤ r-1 := fun h => ne ⟨c,hc,h⟩; omega
      rw [rows.outward ⟨hammingDist x c,Nat.lt_succ_of_le dn⟩ hd]; unfold hit
      push_cast; split_ifs <;> simp_all; omega
    have diff : sh δ x = sh (hits C r) x - 2*n := by
      change ∑ y ∈ sphere3 x 1, (hits C r y - 1) = _
      rw [sum_sub_distrib]; change sh (hits C r) x - sh (fun _ => 1) x = _; rw [deg]
    have one : hits C r x = 1 := sub_eq_zero.mp z
    rw [eq,one,mul_one] at diff
    have nonneg : 0 ≤ sh δ x := sum_nonneg fun y _ => pos y
    rw [diff] at nonneg ⊢
    exact rows.gap k nonneg
  have inward : (r:ℤ)*hits C r x ≤ sh (hits C (r-1)) x := by
    rw [cap_sum]; unfold hits; rw [mul_sum]
    refine sum_le_sum fun c hc => ?_
    by_cases h : hammingDist x c ≤ r
    · simp only [hit,ite_eq_left h,mul_one]; simpa only [cap_eq] using ineq c h
    · simp [hit,h]
  have upper := sh_mono inner x
  rw [sh_add] at upper
  have h := inward.trans upper
  have hδ : 1 ≤ δ x := by have := pos x; omega
  obtain ⟨c,hc,hd⟩ := cover x
  have b := (ineq c hd).trans (center c hc)
  have he' : (e:ℤ)+extra ≤ r := by exact_mod_cast he
  have hprod := mul_nonneg (show 0 ≤ sh t x-extra by omega) (sub_nonneg.mpr hδ)
  dsimp [δ] at hδ ⊢ hprod
  nlinarith

/-- The charge from the deepest words is at most `(2n-r-extra)` times the
total covering excess. Neighbour symmetry cancels the near-word charges. -/
private theorem total_excess {n r e extra : ℕ} (hr : 0 < r) (he : e+extra ≤ r) (rows : Rows n r e extra)
    (C : Finset (W n)) (cover : IsCovering r C) :
    (e:ℤ)*((3:ℤ)^n-C.card*volume n (r-1)) ≤
      (2*(n:ℤ)-r-extra)*(C.card*volume n r-(3:ℤ)^n) := by
  let t := near C (r-1)
  let δ := fun y => hits C r y - 1
  have P := sum_le_sum (s:=univ) (fun x _ => local_excess hr he rows C cover x)
  change ∑ x, (e:ℤ)*(1-hits C (r-1) x) ≤ ∑ x, ((1-t x)*sh δ x + (sh t x-r-extra)*δ x) at P
  have size : (∑ _ : W n, (1:ℤ)) = 3^n := by simp
  have sd : ∑ x, δ x = C.card*(volume n r:ℤ)-3^n := by
    dsimp only [δ]; rw [sum_sub_distrib,mass,size]
  have rev := symm_sum (fun x => 1-t x) δ
  have comp (x : W n) : sh (fun y => 1-t y) x = 2*(n:ℤ)-sh t x := by
    unfold sh; rw [sum_sub_distrib]; change sh (fun _ => 1) x - sh t x = 2*(n:ℤ)-sh t x; rw [deg]
  simp_rw [comp] at rev
  rw [← mul_sum,sum_sub_distrib,size,sum_add_distrib,rev,← sum_add_distrib] at P
  have H (x : W n) : δ x*(2*n-sh t x)+(sh t x-r-extra)*δ x = (2*(n:ℤ)-r-extra)*δ x := by ring
  simp_rw [H] at P
  rw [← mul_sum,sd,mass] at P
  exact P

/-- A numerical test of the inward and boundary intersection numbers suffices
for an integer lower bound on every code covering with radius at most r. -/
public theorem lower_of_excess_with_surplus {n r e m extra : ℕ} (hr : 0 < r) (he : e+extra ≤ r)
    (hin : ∀ i : Fin (n+1), i.val ≤ r → r ≤ cap n i.val (r-1))
    (hnear : ∀ i : Fin (n+1), i.val < r → r+extra ≤ cap n i.val (r-1))
    (hout : ∀ i : Fin (n+1), r ≤ i.val → cap n i.val r =
      (if i.val = r then 2*r else 0) + (if i.val = r+1 then r+1 else 0))
    (gap : ∀ k : ℤ, 0 ≤ 2*(r:ℤ)+((r:ℤ)+1)*k-2*n →
      (e:ℤ) ≤ 2*r+((r:ℤ)+1)*k-2*n)
    (rounding : ∀ M : ℤ, 0 ≤ M → (e:ℤ)*(3^n-M*volume n (r-1)) ≤
      (2*(n:ℤ)-r-extra)*(M*volume n r-3^n) → (m:ℤ) ≤ M) :
    LowerBound 3 n r m := by
  intro C hc
  have budget (D : Finset (W n)) (cover : IsCovering r D) (x : W n)
      (inside : ∃ c ∈ D, hammingDist x c ≤ r-1) :
      (e:ℤ)*(1-hits D (r-1) x) ≤ (sh (near D (r-1)) x-r-extra)*(hits D r x-1) := by
    obtain ⟨c,hc,hd⟩ := inside
    have dn : hammingDist x c ≤ n := by simpa using hammingDist_le_card_fintype (x:=x) (y:=c)
    have h := hnear ⟨_,Nat.lt_succ_of_le dn⟩ (show hammingDist x c < r by omega)
    have up : sh (fun z => hit (r-1) z c) x ≤ sh (near D (r-1)) x := by
      apply sh_mono; intro z; dsimp [near,hit]; split_ifs <;> first | omega | grind
    rw [cap_eq] at up
    have low : (r:ℤ)+extra ≤ sh (near D (r-1)) x :=
      (by exact_mod_cast h : (r:ℤ)+extra ≤ cap n (hammingDist x c) (r-1)) |>.trans up
    have inn : 1 ≤ hits D (r-1) x := by simpa [hit,hd] using hit_le (r:=r-1) x hc
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega)).trans
      (mul_nonneg (by omega) (by have := hits_cover cover x; omega))
  exact_mod_cast rounding C.card (by positivity) (total_excess hr he ⟨hin,budget,hout,gap⟩ C hc)

/-- The version using the basic inward count at every covered point. -/
public theorem lower_of_excess {n r e m : ℕ} (hr : 0 < r) (he : e ≤ r)
    (hin : ∀ i : Fin (n+1), i.val ≤ r → r ≤ cap n i.val (r-1))
    (hout : ∀ i : Fin (n+1), r ≤ i.val → cap n i.val r =
      (if i.val = r then 2*r else 0) + (if i.val = r+1 then r+1 else 0))
    (gap : ∀ k : ℤ, 0 ≤ 2*(r:ℤ)+((r:ℤ)+1)*k-2*n →
      (e:ℤ) ≤ 2*r+((r:ℤ)+1)*k-2*n)
    (rounding : ∀ M : ℤ, 0 ≤ M → (e:ℤ)*(3^n-M*volume n (r-1)) ≤
      (2*(n:ℤ)-r)*(M*volume n r-3^n) → (m:ℤ) ≤ M) :
    LowerBound 3 n r m := by
  apply lower_of_excess_with_surplus (extra:=0) hr (by simpa using he) hin
    (fun i hi => by simpa using hin i (Nat.le_of_lt hi)) hout gap
  simpa using rounding

/-- Ternary excess bound at every length and every radius from two to n.
The remaining hypotheses are integer arithmetic. The quantity e is a lower
bound on the nonnegative residues for a deepest point of multiplicity one. -/
public theorem ternary_excess_bound {n r e m extra : ℕ} (hr : 2 ≤ r) (hn : r ≤ n)
    (hi : extra+2 ≤ r) (he : e+extra ≤ r)
    (gap : ∀ k : ℤ, 0 ≤ 2*(r:ℤ)+((r:ℤ)+1)*k-2*n →
      (e:ℤ) ≤ 2*r+((r:ℤ)+1)*k-2*n)
    (rounding : ∀ M : ℤ, 0 ≤ M → (e:ℤ)*(3^n-M*volume n (r-1)) ≤
      (2*(n:ℤ)-r-extra)*(M*volume n r-3^n) → (m:ℤ) ≤ M) :
    LowerBound 3 n r m := by
  apply lower_of_excess_with_surplus (e:=e) (extra:=extra) (by omega) he
  · intro i h; rw [cap_formula n i (r-1) (by have := i.isLt; omega)]
    split_ifs <;> omega
  · intro i h; rw [cap_formula n i (r-1) (by have := i.isLt; omega)]
    split_ifs <;> omega
  · intro i h; rw [cap_formula n i r (by have := i.isLt; omega)]
    split_ifs <;> omega
  · exact gap
  · exact rounding

private theorem update_distance {n} (x c : W n) (i : Fin n) (v : Fin 3) :
    hammingDist (Function.update x i v) c + (if x i = c i then 0 else 1) =
    hammingDist x c + (if v = c i then 0 else 1) := by
  classical
  unfold hammingDist
  simp only [card_filter]
  let a := fun j => if Function.update x i v j ≠ c j then 1 else 0
  let b := fun j => if x j ≠ c j then 1 else 0
  have eq : ∑ j ∈ univ.erase i, a j = ∑ j ∈ univ.erase i, b j := by
    refine sum_congr rfl fun j hj => ?_
    have h := (mem_erase.mp hj).1
    simp [a,b,Function.update_of_ne h]
  have aa := sum_erase_add (s:=univ) a (mem_univ i)
  have bb := sum_erase_add (s:=univ) b (mem_univ i)
  change (∑ j, a j) + _ = (∑ j, b j) + _
  rw [← aa,← bb,eq]
  simp [a,b,ne_eq]; split_ifs <;> omega

/-- A centre on the outer sphere differs from x on more coordinates than
a centre on the preceding sphere. Change one of the additional coordinates
towards the outer centre. -/
private theorem extra_neighbour {n r} (x c d : W n)
    (hc : hammingDist x c + 1 = r) (hd : hammingDist x d = r) :
    ∃ z ∈ sphere3 x 1, hammingDist z d < r ∧ r ≤ hammingDist z c := by
  classical
  have ex : ∃ i, x i ≠ d i ∧ x i = c i := by
    by_contra! h
    have sub : (univ.filter fun i => x i ≠ d i) ⊆ (univ.filter fun i => x i ≠ c i) := by
      intro i hi; exact mem_filter.mpr ⟨mem_univ _,h i (mem_filter.mp hi).2⟩
    have H : hammingDist x d ≤ hammingDist x c := card_le_card sub
    omega
  obtain ⟨i,xd,xc⟩ := ex
  let z := Function.update x i (d i)
  refine ⟨z,?_,?_,?_⟩
  · rw [mem_sphere3]; have h := update_distance x x i (d i)
    simpa [hammingDist_self,Ne.symm xd,z] using h
  · have h := update_distance x d i (d i)
    simp [xd] at h; dsimp [z]; omega
  · have h := update_distance x c i (d i)
    have dc : d i ≠ c i := by grind
    simp only [ite_eq_left xc,ite_eq_right dc,add_zero] at h; dsimp [z]; omega

/-- The lower bound of Chen and Honkala for length 13 and radius 2. -/
public theorem lower_13_2 : LowerBound 3 13 2 5062 := by
  apply ternary_excess_bound (e:=2) (extra:=0) (by decide) (by decide) (by decide) (by decide)
  · omega
  · have h : volume 13 (2-1) = 27 ∧ volume 13 2 = 339 := by decide
    rw [h.1,h.2]; norm_num; omega

/-- The lower bound in Kéri’s tables for length 14 and radius 3. -/
public theorem lower_14_3 : LowerBound 3 14 3 1553 := by
  apply ternary_excess_bound (e:=2) (extra:=1) (by decide) (by decide) (by decide) (by decide)
  · omega
  · have h : volume 14 (3-1) = 393 ∧ volume 14 3 = 3305 := by decide
    rw [h.1,h.2]; norm_num; omega

/-- The lower bound of Chen and Honkala for length 7 and radius 2. -/
public theorem lower_7_2 : LowerBound 3 7 2 26 := by
  apply ternary_excess_bound (e:=2) (extra:=0) (by decide) (by decide) (by decide) (by decide)
  · omega
  · have h : volume 7 (2-1) = 15 ∧ volume 7 2 = 99 := by decide
    rw [h.1,h.2]; norm_num; omega

/-- The lower bound of Chen and Honkala for length 10 and radius 2. -/
public theorem lower_10_2 : LowerBound 3 10 2 323 := by
  apply ternary_excess_bound (e:=2) (extra:=0) (by decide) (by decide) (by decide) (by decide)
  · omega
  · have h : volume 10 (2-1) = 21 ∧ volume 10 2 = 201 := by decide
    rw [h.1,h.2]; norm_num; omega

/-- The lower bound of Chen and Honkala for length 10 and radius 3. -/
public theorem lower_10_3 : LowerBound 3 10 3 57 := by
  apply ternary_excess_bound (e:=2) (extra:=1) (by decide) (by decide) (by decide) (by decide)
  · omega
  · have h : volume 10 (3-1) = 201 ∧ volume 10 3 = 1161 := by decide
    rw [h.1,h.2]; norm_num; omega

/-- The lower bound of Chen and Honkala for length 12 and radius 3. -/
public theorem lower_12_3 : LowerBound 3 12 3 282 := by
  apply ternary_excess_bound (e:=2) (extra:=1) (by decide) (by decide) (by decide) (by decide)
  · omega
  · have h : volume 12 (3-1) = 289 ∧ volume 12 3 = 2049 := by decide
    rw [h.1,h.2]; norm_num; omega

/-- The lower bound in Kéri’s tables for length 12 and radius 4. -/
public theorem lower_12_4 : LowerBound 3 12 4 62 := by
  apply ternary_excess_bound (e:=4) (extra:=0) (by decide) (by decide) (by decide) (by decide)
  · omega
  · have h : volume 12 (4-1) = 2049 ∧ volume 12 4 = 9969 := by decide
    rw [h.1,h.2]; norm_num; omega

/-- The lower bound in Kéri’s tables for length 13 and radius 4. -/
public theorem lower_13_4 : LowerBound 3 13 4 123 := by
  apply ternary_excess_bound (e:=2) (extra:=2) (by decide) (by decide) (by decide) (by decide)
  · omega
  · have h : volume 13 (4-1) = 2627 ∧ volume 13 4 = 14067 := by decide
    rw [h.1,h.2]; norm_num; omega

/-- The lower bound in Kéri’s tables for length 12 and radius 5. -/
public theorem lower_12_5 : LowerBound 3 12 5 18 := by
  apply ternary_excess_bound (e:=4) (extra:=1) (by decide) (by decide) (by decide) (by decide)
  · omega
  · have h : volume 12 (5-1) = 9969 ∧ volume 12 5 = 35313 := by decide
    rw [h.1,h.2]; norm_num; omega

/-- The lower bound in Kéri’s tables for length 13 and radius 5. -/
public theorem lower_13_5 : LowerBound 3 13 5 32 := by
  apply ternary_excess_bound (e:=2) (extra:=3) (by decide) (by decide) (by decide) (by decide)
  · omega
  · have h : volume 13 (5-1) = 14067 ∧ volume 13 5 = 55251 := by decide
    rw [h.1,h.2]; norm_num; omega

/-- The lower bound in Kéri’s tables for length 14 and radius 6. -/
public theorem lower_14_6 : LowerBound 3 14 6 21 := by
  apply ternary_excess_bound (e:=5) (extra:=1) (by decide) (by decide) (by decide) (by decide)
  · omega
  · have h : volume 14 (6-1) = 83385 ∧ volume 14 6 = 275577 := by decide
    rw [h.1,h.2]; norm_num; omega

/-- If the inner sphere gives only 2(r−1) neighbours, a distinct centre on
the outer sphere contributes one more. In the absence of an outer centre,
every covering incidence already contributes to the inner count. -/
private theorem near_corner {n r e extra : ℕ} (hr : 2 ≤ r) (hn : r ≤ n)
    (hi : extra+1 ≤ r) (ep : 1 ≤ e) (C : Finset (W n)) (hc : IsCovering r C)
    (x : W n) (inside : ∃ c ∈ C, hammingDist x c ≤ r-1) :
    (e:ℤ)*(1-hits C (r-1) x) ≤ (sh (near C (r-1)) x-r-extra)*(hits C r x-1) := by
  obtain ⟨c,mc,cd⟩ := inside
  have point (z) : hit (r-1) z c ≤ near C (r-1) z := by
    unfold hit near; split_ifs <;> first | omega | grind
  have weak := sh_mono point x
  have dn : hammingDist x c ≤ n := by omega
  have eq := cap_eq (r-1) x c
  rw [cap_formula n _ _ dn] at eq
  have inner : 1 ≤ hits C (r-1) x := by simpa [hit,cd] using hit_le (r:=r-1) x mc
  have covered := hits_cover hc x
  have enough (h : (r:ℤ)+extra ≤ sh (near C (r-1)) x) :
      (e:ℤ)*(1-hits C (r-1) x) ≤ (sh (near C (r-1)) x-r-extra)*(hits C r x-1) :=
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega)).trans
      (mul_nonneg (by omega) (by omega))
  by_cases closer : hammingDist x c < r-1
  · rw [ite_eq_left closer] at eq; exact enough (by push_cast at eq; omega)
  have bd : hammingDist x c = r-1 := by omega
  rw [ite_eq_right closer,ite_eq_left bd] at eq
  by_cases outer : ∃ d ∈ C, hammingDist x d = r
  · obtain ⟨d,md,hd⟩ := outer
    obtain ⟨z,mz,zd,zc⟩ := extra_neighbour x c d (by omega) hd
    have H : hit (r-1) z c < near C (r-1) z := by
      have noc : ¬ hammingDist z c ≤ r-1 := by omega
      have yes : ∃ a ∈ C, hammingDist z a ≤ r-1 := ⟨d,md,by omega⟩
      simp [hit,near,noc,yes]
    have strict : sh (fun w => hit (r-1) w c) x < sh (near C (r-1)) x :=
      sum_lt_sum (fun w _ => point w) ⟨z,mz,H⟩
    exact enough (by push_cast at eq; omega)
  have same : hits C r x = hits C (r-1) x := by
    apply sum_congr rfl; intro d md; have nd : hammingDist x d ≠ r := fun hd => outer ⟨d,md,hd⟩
    unfold hit; split_ifs <;> omega
  rw [← same]
  have low : 0 ≤ sh (near C (r-1)) x-r-extra+(e:ℤ) := by push_cast at eq; omega
  have P := mul_nonneg low (show 0 ≤ hits C r x-1 by omega)
  linarith only [P]

/-- The strengthened excess bound for positive residue, including residue one. -/
public theorem ternary_excess_positive {n r e m extra : ℕ} (hr : 2 ≤ r) (hn : r ≤ n)
    (ep : 1 ≤ e) (he : e+extra ≤ r)
    (gap : ∀ k : ℤ, 0 ≤ 2*(r:ℤ)+((r:ℤ)+1)*k-2*n →
      (e:ℤ) ≤ 2*r+((r:ℤ)+1)*k-2*n)
    (rounding : ∀ M : ℤ, 0 ≤ M → (e:ℤ)*(3^n-M*volume n (r-1)) ≤
      (2*(n:ℤ)-r-extra)*(M*volume n r-3^n) → (m:ℤ) ≤ M) :
    LowerBound 3 n r m := by
  intro C hc
  have rows : Rows n r e extra := by
    refine ⟨?_,near_corner hr hn (by omega) ep,?_,gap⟩
    · intro i h; rw [cap_formula n i (r-1) (by have := i.isLt; omega)]
      split_ifs <;> omega
    · intro i h; rw [cap_formula n i r (by have := i.isLt; omega)]
      split_ifs <;> omega
  exact_mod_cast rounding C.card (by positivity) (total_excess (by omega) he rows C hc)

/-- The lower bound of 1919 of Chen and Honkala for length twelve. -/
public theorem lower_12_2 : LowerBound 3 12 2 1919 := by
  apply ternary_excess_positive (e:=1) (extra:=1) (by decide) (by decide) (by decide) (by decide)
  · omega
  · have h : volume 12 (2-1) = 25 ∧ volume 12 2 = 289 := by decide
    rw [h.1,h.2]; norm_num; omega

end LeapsInBounds.Proofs.TernaryCoveringVanWee
