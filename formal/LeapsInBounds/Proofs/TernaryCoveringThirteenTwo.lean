module

public import LeapsInBounds.Statements.CoveringCode
import all LeapsInBounds.Proofs.TernaryCoveringExcess
import all LeapsInBounds.Proofs.TernaryCoveringVanWee
import Mathlib.Tactic

/-!
# A second-neighbor bound for ternary radius-two coverings

Start with the local excess count of van Wee and Chen–Honkala. We use
the shell identities from TernaryCoveringExcess and the cap counts from
TernaryCoveringVanWee.

Let hᵢ count centers at distance i. The surplus in a ball of radius two
is h₀ + h₁ + h₂ − 1. A word is near if h₀ + h₁ > 0. Write A for summation
over the first shell. For the mark F = h₃ + 2h₂ + 10(h₀+h₁) − 10,
AF − F is two modulo four away from the near words.

At a center isolated through radius three, the marks on its 26 neighbors
have sum zero modulo four. The neighbors come in 13 pairs. Between two
different pairs we examine four second-shell words. Words with zero
mark and multiple coverage can be cheap, but form a matching in this
square. A counting argument forces a bill of at least 156 at the center.
Nearby pairs of centers are charged directly against the original slack.

In the notation of total_slack, E is the sum of surpluses and S is the
sum of gaps. Summing the pointwise bill and reversing the shell sums
gives 156 M ≤ 96 S + 2 E for a covering of size M.
-/

namespace LeapsInBounds.Proofs.TernaryCoveringThirteenTwo
open Finset TernaryCoveringShellCG CoveringCode TernaryCoveringExcess

/-! ## Two convolutions on the ternary cube -/

private abbrev X := W 13
private abbrev Code := Finset X
private abbrev h (C : Code) (r : ℕ) := sh r (ind C)
private def close (C : Code) (x : X) : ℤ := ind C x + h C 1 x
private def one (C : Code) (x : X) : ℤ := if 0 < close C x then 1 else 0
private def surplus (C : Code) (x : X) : ℤ := close C x + h C 2 x - 1
private def gap (C : Code) (x : X) : ℤ :=
  (1 - one C x) * sh 1 (surplus C) x + (sh 1 (one C) x - 2) * surplus C x -
    2 * (1 - close C x)
private def mark (C : Code) (x : X) : ℤ :=
  h C 3 x + 2 * h C 2 x + 10 * close C x - 10

private theorem center_nonneg (C : Code) (x : X) : 0 ≤ ind C x := by
  unfold ind; split <;> decide

private theorem hpos (C : Code) (r : ℕ) (x : X) : 0 ≤ h C r x :=
  positive r _ (center_nonneg C) _

private theorem sh_le {f g : X → ℤ} (hfg : ∀ z, f z ≤ g z) (r : ℕ) (x : X) :
    sh r f x ≤ sh r g x :=
  sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hfg y) (by unfold K; split <;> decide)

private theorem at_shell {f : X → ℤ} (hf : ∀ z, 0 ≤ f z) {r : ℕ} {x y : X}
    (d : hammingDist x y = r) : f y ≤ sh r f x := by
  have le : K r x y * f y ≤ sh r f x := single_le_sum
    (f := fun z => K r x z * f z)
    (fun z _ => mul_nonneg (by unfold K; split <;> decide) (hf z)) (mem_univ y)
  simpa [K,d] using le

private theorem physical {C : Code} {c : X} (hc : c ∈ C) (x : X) :
    1 ≤ h C (hammingDist x c) x := by
  have t := at_shell (center_nonneg C) (x:=x) (y:=c) rfl
  simpa [ind,hc] using t

private theorem center_of_hit {C : Code} {r : ℕ} {x : X} (u : 0 < h C r x) :
    ∃ c ∈ C, hammingDist x c = r := by
  by_contra! hn
  apply (not_le.mpr u)
  apply sum_nonpos
  intro z _
  unfold K ind
  split_ifs <;> first | omega | solve_by_elim

private theorem covered {C : Code} (cov : IsCovering 2 C) (x : X) :
    0 ≤ surplus C x := by
  obtain ⟨z,hz,d⟩ := cov x
  have t := physical hz x
  have p := center_nonneg C x
  have q := hpos C 1 x
  have u := hpos C 2 x
  unfold surplus close
  rcases (show hammingDist x z = 0 ∨ hammingDist x z = 1 ∨ hammingDist x z = 2 by omega)
    with hd|hd|hd
  · rw [hd] at t
    change 1 ≤ sh 0 (ind C) x at t
    rw [sh0] at t
    omega
  · rw [hd] at t; omega
  · rw [hd] at t; omega

private theorem sh_comm (i : ℕ) (f : X → ℤ) (x : X) :
    sh 1 (sh i f) x = sh i (sh 1 f) x := by
  have gram1 (z : X) : ∑ y, K 1 x y * K i y z =
      (shellInterVol3 13 (hammingDist x z) i 1 : ℤ) := by
    rw [hammingDist_comm,← gram]
    apply sum_congr rfl
    intro y _
    rw [ksym 1 x y, ksym i y z, mul_comm]
  rw [sh_sh]
  unfold sh; simp_rw [mul_sum,← mul_assoc]
  rw [sum_comm]; simp_rw [← sum_mul,gram1]

private theorem incRows : Rows 13 := by unfold Rows; decide +kernel

private theorem thirdRows : ∀ i : Fin 14, shellInterVol3 13 i 3 1 =
    (if i.val = 2 then 22 else if i.val = 3 then 3 else if i.val = 4 then 4 else 0) :=
  by decide +kernel

private theorem cube_expansion (C : Code) (x : X) :
    sh 1 (h C 1) x = 26 * ind C x + h C 1 x + 2 * h C 2 x ∧
    sh 1 (h C 2) x = 24 * h C 1 x + 2 * h C 2 x + 3 * h C 3 x ∧
    sh 1 (h C 3) x = 22 * h C 2 x + 3 * h C 3 x + 4 * h C 4 x := by
  obtain ⟨p,q⟩ := expand (by decide : 1 ≤ 13) incRows (ind C) x
  unfold h
  rw [sh_comm 2, sh_comm 3]
  refine ⟨by norm_num at p; exact p, by norm_num at q; exact q, ?_⟩
  have pt (y : X) : (shellInterVol3 13 (hammingDist x y) 3 1 : ℤ) =
      22 * K 2 x y + 3 * K 3 x y + 4 * K 4 x y := by
    have hd := hammingDist_le_card_fintype (x := x) (y := y)
    simp only [Fintype.card_fin] at hd
    rw [thirdRows ⟨hammingDist x y,by omega⟩]
    simp only [K]; split_ifs <;> norm_num <;> omega
  rw [sh_sh]; simp only [pt,add_mul,sum_add_distrib,mul_assoc,← mul_sum,sh]

private theorem first_counts (C : Code) (x : X) :
    sh 1 (close C) x = 26 * ind C x + 2 * h C 1 x + 2 * h C 2 x ∧
    sh 1 (surplus C) x = 26 * ind C x + 26 * h C 1 x + 4 * h C 2 x + 3 * h C 3 x - 26 ∧
    sh 1 (mark C) x - mark C x = 250 * ind C x + 58 * h C 1 x +
      44 * h C 2 x + 8 * h C 3 x + 4 * h C 4 x - 250 := by
  obtain ⟨p,q,u⟩ := cube_expansion C x
  have v : (sphereVol3 13 1 : ℤ) = 26 := by decide
  unfold h sh at p q u
  unfold mark surplus close h sh
  simp only [mul_add,mul_sub,mul_left_comm (K 1 x _) (2 : ℤ),mul_left_comm (K 1 x _) (10 : ℤ),
    sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,row,v]
  exact ⟨by linarith,by linarith,by linarith⟩

/-! ## The near neighbors of a word -/

private def twins (x y : X) := sphere3 x 1 ∩ sphere3 y 1
private def ring1 (C : Code) (x : X) := (sphere3 x 1).filter fun z => 0 < close C z

private theorem size_twins (x y : X) :
    (twins x y).card =
      if hammingDist x y = 0 then 26 else if hammingDist x y = 1 then 1
        else if hammingDist x y = 2 then 2 else 0 := by
  have hd := hammingDist_le_card_fintype (x := x) (y := y)
  simp only [Fintype.card_fin] at hd
  rw [twins,card_sphere3_inter,(incRows ⟨hammingDist x y,by omega⟩).1]

private theorem mem_twins (x y z : X) :
    z ∈ twins x y ↔ hammingDist x z = 1 ∧ hammingDist y z = 1 := by
  simp only [twins,mem_inter,mem_sphere3,hammingDist_comm z]

private theorem mem_ring1 (C : Code) (x z : X) :
    z ∈ ring1 C x ↔ hammingDist x z = 1 ∧ 0 < close C z := by
  simp only [ring1,mem_filter,mem_sphere3,hammingDist_comm z]

private theorem as_sphere (f : X → ℤ) (r : ℕ) (x : X) :
    sh r f x = ∑ z ∈ sphere3 x r, f z := by
  simp [sphere3,sh,K,ite_mul,sum_filter,hammingDist_comm x]

private theorem size_ring1 (C : Code) (x : X) :
    sh 1 (one C) x = ((ring1 C x).card : ℤ) := by
  rw [as_sphere,ring1,card_filter]
  simp [one]

private theorem nearby {C : Code} {c : X} (hc : c ∈ C) {z : X}
    (d : hammingDist z c ≤ 1) : 0 < close C z := by
  have p := physical hc z
  have q := center_nonneg C z
  have u := hpos C 1 z
  unfold close
  rcases (show hammingDist z c = 0 ∨ hammingDist z c = 1 by omega) with t|t
  · rw [t,h,sh0] at p; omega
  · rw [t] at p; omega

private theorem twins_in {C : Code} {c : X} (hc : c ∈ C) (x : X) :
    twins x c ⊆ ring1 C x := by
  intro y hy
  obtain ⟨p,q⟩ := (mem_twins _ _ _).mp hy
  rw [hammingDist_comm] at q
  exact (mem_ring1 _ _ _).mpr ⟨p,nearby hc q.le⟩

private theorem two_near {C : Code} {c : X} (hc : c ∈ C) {x : X}
    (d : hammingDist x c = 1) :
    2 ≤ (ring1 C x).card ∧
      (∀ z ∈ ring1 C x, 1 < hammingDist z c → 3 ≤ (ring1 C x).card) := by
  have neu : c ∉ twins x c := by simp [mem_twins]
  have ins : insert c (twins x c) ⊆ ring1 C x :=
    insert_subset ((mem_ring1 _ _ _).mpr ⟨d,nearby hc (by simp)⟩) (twins_in hc x)
  have sz : (insert c (twins x c)).card = 2 := by
    rw [card_insert_of_notMem neu,size_twins,d]; decide
  refine ⟨sz ▸ card_le_card ins,?_⟩
  intro z hz far
  have h : z ∉ insert c (twins x c) := by
    simp [mem_twins,hammingDist_comm c z]
    exact ⟨fun e => by subst z; simp at far,fun _ => by omega⟩
  have le := card_le_card (insert_subset hz ins)
  rw [card_insert_of_notMem h,sz] at le
  exact le

private theorem center_ring {C : Code} {x : X} (hc : x ∈ C) :
    sh 1 (one C) x = 26 := by
  have eq : ring1 C x = sphere3 x 1 := by
    ext z
    simp only [mem_ring1,mem_sphere3,hammingDist_comm x z]
    exact ⟨And.left,fun hd => ⟨hd,nearby hc hd.le⟩⟩
  rw [size_ring1,eq,card_sphere3]; decide

private theorem center_two {C : Code} {x : X} (hc : 2 ≤ h C 2 x) :
    3 ≤ sh 1 (one C) x := by
  obtain ⟨c,cc,dc⟩ := center_of_hit (show 0 < h C 2 x by omega)
  obtain ⟨b,cb,db,ne⟩ : ∃ b ∈ C, hammingDist x b = 2 ∧ b ≠ c := by
    by_contra! ex
    have eq : h C 2 x = 1 := by
      unfold h sh
      rw [sum_eq_single_of_mem c (mem_univ _)]
      · simp [K,ind,dc,cc]
      intro y _ yc
      by_cases hy : y ∈ C
      · simp [K,show hammingDist x y ≠ 2 from fun dy => yc (ex y hy dy)]
      · simp [ind,hy]
    omega
  rw [size_ring1]
  by_contra! small
  have eq (a : X) (ha : a ∈ C) (da : hammingDist x a = 2) :
      twins x a = ring1 C x := by
    apply eq_of_subset_of_card_le (twins_in ha x)
    rw [size_twins,da]
    simp; omega
  have sz : (ring1 C x).card = 2 := by
    rw [← eq c cc dc,size_twins,dc]; decide
  obtain ⟨u,v,uv,pair⟩ := card_eq_two.mp sz
  have both (a : X) (ha : a ∈ C) (da : hammingDist x a = 2) :
      a ∈ twins u v ∧ x ∈ twins u v := by
    have hu := (mem_twins x a u).mp (by rw [eq a ha da,pair]; simp)
    have hv := (mem_twins x a v).mp (by rw [eq a ha da,pair]; simp)
    rw [mem_twins,mem_twins]
    simp only [hammingDist_comm u,hammingDist_comm v]
    exact ⟨⟨hu.2,hv.2⟩,hu.1,hv.1⟩
  have le := card_le_card (insert_subset (both c cc dc).2
    (insert_subset (both b cb db).1 (singleton_subset_iff.mpr (both c cc dc).1)))
  have he : hammingDist u v ≠ 0 := by simpa [hammingDist_eq_zero] using uv
  have hx : x ≠ b := by intro e; subst b; simp at db
  have hy : x ≠ c := by intro e; subst c; simp at dc
  rw [size_twins] at le
  simp [hx,hy,ne,he] at le
  split_ifs at le <;> omega

/-! ## The contribution from centers that have a close partner -/

private def paid (C : Code) (z : X) : ℤ :=
  if 0 < close C z ∧ 0 < surplus C z then 1 else 0

set_option maxHeartbeats 500000 in
private theorem gap_near {C : Code} {x : X} (hx : 0 < close C x) :
    0 ≤ gap C x ∧ paid C x * h C 1 x ≤ gap C x := by
  have count : 2 ≤ sh 1 (one C) x ∧ (0 < surplus C x → 3 ≤ sh 1 (one C) x ∨ 2 ≤ close C x) := by
    by_cases hc : x ∈ C
    · rw [center_ring hc]; omega
    have a : ind C x = 0 := by simp [ind,hc]
    have h₁ : close C x = h C 1 x := by unfold close; omega
    obtain ⟨c,cc,xc⟩ := center_of_hit (show 0 < h C 1 x by omega)
    have facts := two_near cc xc
    rw [size_ring1]
    refine ⟨by have := facts.1; omega, ?_⟩
    intro pos
    by_cases more : 2 ≤ close C x
    · exact Or.inr more
    left
    unfold surplus at pos
    obtain ⟨d,cd,xd⟩ := center_of_hit (show 0 < h C 2 x by omega)
    obtain ⟨z,hz,zd,zc⟩ := TernaryCoveringVanWee.extra_neighbour (r:=2) x c d
      (by omega) xd
    have near : z ∈ ring1 C x := by
      refine (mem_ring1 _ _ _).mpr ⟨?_,nearby cd (by omega)⟩
      rw [hammingDist_comm]
      exact (mem_sphere3 z x 1).mp hz
    exact_mod_cast facts.2 z near zc
  have p := center_nonneg C x
  have q := hpos C 2 x
  have a : h C 1 x ≤ close C x := by unfold close; omega
  have u : 0 ≤ surplus C x := by unfold surplus; omega
  have h₀ := mul_nonneg (sub_nonneg.mpr count.1) u
  rw [gap,one,ite_eq_left hx,paid]
  split
  · rename_i hy
    rcases count.2 hy.2 with ge|large
    · have := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ sh 1 (one C) x - 2 by omega) u
      simp only [sub_self,zero_mul,one_mul,zero_add] at *
      omega
    · simp only [sub_self,zero_mul,one_mul,zero_add]; omega
  · simp only [sub_self,zero_mul,zero_add]; omega

private theorem pair_hit {C : Code} {x c d : X} {r : ℕ}
    (cc : c ∈ C) (cd : d ∈ C) (ne : c ≠ d)
    (xc : hammingDist x c = r) (xd : hammingDist x d = r) :
    2 ≤ h C r x := by
  have sub : ({c,d} : Finset X) ⊆ sphere3 x r := by
    refine insert_subset ?_ (singleton_subset_iff.mpr ?_)
    · simp [mem_sphere3,hammingDist_comm c x,xc]
    · simp [mem_sphere3,hammingDist_comm d x,xd]
  have le := sum_le_sum_of_subset_of_nonneg (f:=ind C) sub
    (fun z _ _ => center_nonneg C z)
  rw [h,as_sphere]
  simpa [ne,ind,cc,cd] using le

private theorem double_cover {C : Code} {z c d : X} (cc : c ∈ C) (cd : d ∈ C)
    (ne : c ≠ d) (zc : hammingDist z c = 1) (zd : hammingDist z d ≤ 2) :
    0 < surplus C z := by
  have u := physical cc z
  rw [zc] at u
  have v := physical cd z
  have p := center_nonneg C z
  have q := hpos C 2 z
  unfold surplus close
  rcases (show hammingDist z d = 0 ∨ hammingDist z d = 1 ∨ hammingDist z d = 2 by omega)
      with eq|eq|eq
  · rw [eq,h,sh0] at v; omega
  · have := pair_hit cc cd ne zc eq; omega
  · rw [eq] at v; omega

private theorem paid_nonneg (C : Code) (z : X) : 0 ≤ paid C z := by
  unfold paid; split <;> decide

private theorem close_pair {C : Code} {c d : X} (cc : c ∈ C) (cd : d ∈ C)
    (ne : c ≠ d) (hd : hammingDist c d ≤ 3) :
    2 ≤ sh 1 (paid C) c := by
  have cnt := TernaryCoveringVanWee.cap_eq 2 c d
  rw [TernaryCoveringVanWee.cap_formula 13 _ 2 (by omega)] at cnt
  unfold TernaryCoveringVanWee.sh at cnt
  rw [as_sphere]
  refine le_trans (b:=∑ z ∈ sphere3 c 1, TernaryCoveringVanWee.hit 2 z d) ?_ ?_
  · rw [cnt]; split_ifs <;> omega
  refine sum_le_sum fun z hz => ?_
  have zc := (mem_sphere3 z c 1).mp hz
  by_cases zd : hammingDist z d ≤ 2
  · simp [TernaryCoveringVanWee.hit,zd,paid,nearby cc zc.le,double_cover cc cd ne zc zd]
  · simpa [TernaryCoveringVanWee.hit,zd] using paid_nonneg C z

private def isolated (C : Code) (c : X) : Prop :=
  ∀ d ∈ C, hammingDist c d ≤ 3 → d = c

private theorem bad_price {C : Code} {c : X} (cc : c ∈ C) (hn : ¬ isolated C c) :
    2 ≤ sh 1 (paid C) c := by
  unfold isolated at hn
  push Not at hn
  obtain ⟨d,cd,hd,ne⟩ := hn
  exact close_pair cc cd ne.symm hd

/-! ## A pointwise bill for the second shell -/

private def remote (C : Code) (x : X) : ℤ :=
  if close C x = 0 then mark C x else 0

private def bill (C : Code) (x : X) : ℤ :=
  if close C x = 0 then
    if h C 2 x = 1 then 6 * (sh 1 (remote C) x + 3 * mark C x)
    else if mark C x = 0 then 1 else 18
  else 0

private theorem close_pos (C : Code) (x : X) : 0 ≤ close C x :=
  add_nonneg (center_nonneg C x) (hpos C 1 x)

private theorem deep_counts {C : Code} (cov : IsCovering 2 C) {x : X}
    (hx : close C x = 0) :
    1 ≤ h C 2 x ∧
    3 * mark C x = sh 1 (surplus C) x + 2 * h C 2 x - 4 ∧
    gap C x = 3 * mark C x + (sh 1 (one C) x - 4) * (h C 2 x - 1) ∧
    0 ≤ mark C x ∧ 2 * h C 2 x ≤ sh 1 (one C) x + sh 1 (surplus C) x := by
  have u := covered cov x
  rw [surplus,hx] at u
  have rel : sh 1 (close C) x ≤ sh 1 (one C) x + sh 1 (surplus C) x := by
    have pt (z : X) : close C z ≤ one C z + surplus C z := by
      have h₂ := hpos C 2 z
      have e := covered cov z
      by_cases t : 0 < close C z
      · rw [one,ite_eq_left t,surplus]; omega
      · rw [one,ite_eq_right t]; omega
    have := sh_le pt 1 x
    simpa only [sh,mul_add,sum_add_distrib] using this
  obtain ⟨p,q,_⟩ := first_counts C x
  have c := center_nonneg C x
  have d := hpos C 1 x
  have s := positive 1 _ (covered cov) x
  have eq : 3 * mark C x = sh 1 (surplus C) x + 2 * h C 2 x - 4 := by
    unfold mark
    rw [hx]
    unfold close at hx
    omega
  refine ⟨by omega,eq,?_,by omega,by omega⟩
  rw [gap,one,ite_eq_right (by omega),eq,surplus,hx]; ring

private theorem remote_nonneg {C : Code} (cov : IsCovering 2 C) (x : X) :
    0 ≤ remote C x := by
  unfold remote
  split
  · rename_i hx; exact (deep_counts cov hx).2.2.2.1
  · decide

private theorem bill_nonneg {C : Code} (cov : IsCovering 2 C) (x : X) :
    0 ≤ bill C x := by
  have ge := positive 1 _ (remote_nonneg cov) x
  unfold bill
  split
  · rename_i hx
    have := (deep_counts cov hx).2.2.2.1
    split_ifs <;> omega
  · decide

private theorem balance {C : Code} (cov : IsCovering 2 C) (x : X) :
    78 * (paid C x * h C 1 x) + bill C x * h C 2 x + 156 * remote C x ≤
      96 * gap C x + 2 * surplus C x + 6 * sh 1 (remote C) x := by
  have ge := positive 1 _ (remote_nonneg cov) x
  have eu := covered cov x
  by_cases hx : close C x = 0
  · obtain ⟨a,rel,eq,pos,t⟩ := deep_counts cov hx
    have u := positive 1 _ (covered cov) x
    have hv : surplus C x = h C 2 x - 1 := by rw [surplus,hx,zero_add]
    have np : paid C x = 0 := by simp [paid,hx]
    rw [np,zero_mul,mul_zero,zero_add,remote,bill,ite_eq_left hx,ite_eq_left hx]
    by_cases sing : h C 2 x = 1
    · rw [ite_eq_left sing,sing,mul_one]
      rw [sing,sub_self,mul_zero] at eq
      omega
    rw [ite_eq_right sing]
    have bound := center_two (show 2 ≤ h C 2 x by omega)
    by_cases b : sh 1 (one C) x = 3
    · have v₁ : h C 2 x ≤ mark C x + 1 := by omega
      rw [b] at eq
      norm_num at eq
      have v₂ : 2 * mark C x ≤ gap C x := by omega
      split <;> omega
    · have uv := mul_nonneg (show 0 ≤ sh 1 (one C) x - 4 by omega)
        (show 0 ≤ h C 2 x - 1 by omega)
      split <;> omega
  · have := gap_near (C:=C) (x:=x) (by have := close_pos C x; omega)
    rw [remote,bill,ite_eq_right hx,ite_eq_right hx,zero_mul,mul_zero]
    omega

/-! ## Labels at an isolated center

The cost of an edge is either one or at least six times a specified
residue. The edges of cost one form a matching inside each square.
-/

private def ticket (a b w : ℤ) : Prop :=
  0 ≤ w ∧ (w = 1 ∨ 6 * ((2 - a - b) % 4) ≤ w)

private theorem isolated_sum {C : Code} {c : X} (cc : c ∈ C) (iso : isolated C c) :
    sh 1 (mark C) c % 4 = 0 := by
  have ge (r : ℕ) (p : 1 ≤ r) (q : r ≤ 3) : h C r c = 0 := by
    have := hpos C r c
    by_contra! ne
    obtain ⟨d,cd,dd⟩ := center_of_hit (show 0 < h C r c by omega)
    have := iso d cd (by omega)
    subst d
    simp at dd; omega
  have b := (first_counts C c).2.2
  rw [mark,close,show ind C c = 1 by simp [ind,cc],ge 1 (by decide) (by decide),
    ge 2 (by decide) (by decide),ge 3 (by decide) (by decide)] at b
  omega

private theorem close_center {C : Code} {x : X} (hx : 0 < close C x) :
    ∃ c ∈ C, hammingDist x c ≤ 1 := by
  by_cases t : x ∈ C
  · exact ⟨x,t,by simp⟩
  have p : 0 < h C 1 x := by simpa [close,ind,t] using hx
  obtain ⟨z,hz,xz⟩ := center_of_hit p
  exact ⟨z,hz,xz.le⟩

private theorem isolated_deep {C : Code} {c y : X} (iso : isolated C c)
    (yc : hammingDist y c = 2) : close C y = 0 := by
  by_contra! e
  obtain ⟨z,hz,yz⟩ := close_center (show 0 < close C y by have := close_pos C y; omega)
  have := hammingDist_triangle c y z
  rw [hammingDist_comm c y] at this
  have := iso z hz (by omega)
  subst z; omega

private theorem only_inward {C : Code} {c y : X} (cc : c ∈ C)
    (yc : hammingDist y c = 2) (deep : close C y = 0) (sing : h C 2 y = 1) :
    ring1 C y = twins y c := by
  apply Subset.antisymm _ (twins_in cc y)
  intro z hz
  obtain ⟨yz,l⟩ := (mem_ring1 _ _ _).mp hz
  obtain ⟨d,cd,zd⟩ := close_center l
  have yd : hammingDist y d = 2 := by
    have := hammingDist_triangle y z d
    have hn : ¬ hammingDist y d ≤ 1 := fun h => (nearby cd h).ne' deep
    omega
  have e : c = d := by by_contra he; have := pair_hit cc cd he yc yd; omega
  subst d
  have nd : hammingDist z c ≠ 0 := by
    intro p
    have := eq_of_hammingDist_eq_zero p
    subst z; omega
  rw [mem_twins,hammingDist_comm c z]; omega

private theorem inward_sum {C : Code} {u v c y : X} (cc : c ∈ C)
    (yc : hammingDist y c = 2) (deep : close C y = 0) (sing : h C 2 y = 1)
    (hu : u ∈ twins y c) (hv : v ∈ twins y c) (ne : u ≠ v) :
    sh 1 (mark C) y = sh 1 (remote C) y + (mark C u + mark C v) := by
  have pair : ring1 C y = {u,v} := by
    rw [only_inward cc yc deep sing]
    symm
    apply eq_of_subset_of_card_le (insert_subset hu (singleton_subset_iff.mpr hv))
    rw [size_twins,yc]; simp [ne]
  rw [as_sphere,as_sphere]
  have eq (w : X) :
      mark C w = remote C w + (if 0 < close C w then mark C w else 0) := by
    have := close_pos C w
    unfold remote; split_ifs <;> omega
  have decomp : ∑ w ∈ sphere3 y 1, mark C w =
      ∑ w ∈ sphere3 y 1, (remote C w + if 0 < close C w then mark C w else 0) :=
    sum_congr rfl fun w _ => eq w
  rw [decomp,sum_add_distrib,← sum_filter]
  change _ + ∑ w ∈ ring1 C y, mark C w = _
  rw [pair]; simp [ne]

private theorem edge_price {C : Code} (cov : IsCovering 2 C) {u v c y : X}
    (cc : c ∈ C) (iso : isolated C c) (yc : hammingDist y c = 2)
    (hu : u ∈ twins y c) (hv : v ∈ twins y c) (ne : u ≠ v) :
    ticket (mark C u) (mark C v) (bill C y) := by
  refine ⟨bill_nonneg cov y,?_⟩
  have dp := isolated_deep iso yc
  rw [bill,ite_eq_left dp]
  by_cases sy : h C 2 y = 1
  · right
    rw [ite_eq_left sy]
    have eq := inward_sum cc yc dp sy hu hv ne
    have h := (first_counts C y).2.2
    have sign := (deep_counts cov dp).2.2.2.1
    have pos := positive 1 _ (remote_nonneg cov) y
    have g := center_nonneg C y
    have p := hpos C 1 y
    unfold close at dp
    omega
  rw [ite_eq_right sy]
  split <;> omega

private theorem cheap_edge {C : Code} (cov : IsCovering 2 C) {x : X}
    (price : bill C x = 1) : 1 ≤ surplus C x ∧ sh 1 (surplus C) x = 0 := by
  unfold bill at price
  split at price
  · rename_i hx
    obtain ⟨a,rel,_⟩ := deep_counts cov hx
    have := positive 1 _ (covered cov) x
    rw [surplus,hx]
    split_ifs at price <;> omega
  · omega

private theorem separate {C : Code} (cov : IsCovering 2 C) {x y : X}
    (xy : hammingDist x y = 1) : bill C x ≠ 1 ∨ bill C y ≠ 1 := by
  by_contra! h
  have a := (cheap_edge cov h.1).2
  have b := (cheap_edge cov h.2).1
  have := at_shell (covered cov) xy
  omega

/-! ## An inequality for the 13 pairs of labels -/

private def square (a b c d w : ℤ) : Prop :=
  ∃ u v s t : ℤ, ticket a c u ∧ ticket a d v ∧ ticket b c s ∧ ticket b d t ∧
    (u ≠ 1 ∨ v ≠ 1) ∧ (s ≠ 1 ∨ t ≠ 1) ∧ (u ≠ 1 ∨ s ≠ 1) ∧ (v ≠ 1 ∨ t ≠ 1) ∧
    w = u + v + s + t

private def mixed (a b : ℤ) : ℤ := if a % 4 = b % 4 then 0 else 1

private theorem ticket_comm {a b w : ℤ} (t : ticket a b w) : ticket b a w := by
  rwa [ticket,show 2 - b - a = 2 - a - b by ring]

private theorem square_comm {a b c d w : ℤ} (q : square a b c d w) : square c d a b w := by
  obtain ⟨u,v,s,t,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,e⟩ := q
  exact ⟨u,s,v,t,ticket_comm h₁,ticket_comm h₃,ticket_comm h₂,ticket_comm h₄,
    h₇,h₈,h₅,h₆,by omega⟩

private theorem square_nonneg {a b c d w : ℤ} (q : square a b c d w) : 0 ≤ w := by
  obtain ⟨u,v,s,t,⟨pu,_⟩,⟨pv,_⟩,⟨ps,_⟩,⟨pt,_⟩,_,_,_,_,rfl⟩ := q
  omega

private theorem mixed_column {a b c u s : ℤ} (h : a % 4 ≠ b % 4)
    (hu : ticket a c u) (hs : ticket b c s) : 1 ≤ u + s := by
  unfold ticket at *
  omega

private theorem constant_row {a c d u v : ℤ} (h : c % 4 = d % 4)
    (hu : ticket a c u) (hv : ticket a d v) (ne : u ≠ 1 ∨ v ≠ 1) :
    let r := (2 - a - c) % 4
    0 ≤ u + v ∧ (1 ≤ r → 7 ≤ u + v) ∧ (2 ≤ r → 13 ≤ u + v) := by
  dsimp only
  unfold ticket at hu hv
  omega

private theorem mismatch {a b c : ℤ} (h : a % 4 ≠ b % 4) :
    (1 ≤ (2-a-c)%4 ∨ 1 ≤ (2-b-c)%4) ∧
    ((a+b)%2 = 0 → 2 ≤ (2-a-c)%4 ∨ 2 ≤ (2-b-c)%4) := by
  omega

private theorem mixed_constant {a b c d w : ℤ} (q : square a b c d w)
    (h : a % 4 ≠ b % 4) (e : c % 4 = d % 4) :
    7 ≤ w ∧ ((a + b) % 2 = 0 → 13 ≤ w) := by
  obtain ⟨u,v,s,t,hu,hv,hs,ht,uv,st,_,_,rfl⟩ := q
  have r := constant_row e hu hv uv
  have p := constant_row e hs ht st
  rw [add_assoc (u + v)]
  constructor
  · rcases (mismatch (c:=c) h).1 with l|l
    · exact le_add_of_le_of_nonneg (r.2.1 l) p.1
    · exact le_add_of_nonneg_of_le r.1 (p.2.1 l)
  intro both
  rcases (mismatch (c:=c) h).2 both with l|l
  · exact le_add_of_le_of_nonneg (r.2.2 l) p.1
  · exact le_add_of_nonneg_of_le r.1 (p.2.2 l)

private theorem constants {a b c d w : ℤ} (q : square a b c d w)
    (h : a % 4 = b % 4) (e : c % 4 = d % 4) (ne : (2 - a - c) % 4 ≠ 0) :
    14 ≤ w := by
  obtain ⟨u,v,s,t,hu,hv,hs,ht,uv,st,_,_,rfl⟩ := q
  have r := constant_row e hu hv uv
  have p := constant_row e hs ht st
  have l₁ : 1 ≤ (2-a-c)%4 := by clear p r; omega
  have l₂ : 1 ≤ (2-b-c)%4 := by clear p r; omega
  have h₁ := r.2.1 l₁
  have h₂ := p.2.1 l₂
  rw [add_assoc (u + v)]
  exact add_le_add h₁ h₂

private theorem mixed_square {a b c d w : ℤ} (q : square a b c d w)
    (h : a % 4 ≠ b % 4) : 2 ≤ w := by
  obtain ⟨u,v,s,t,hu,hv,hs,ht,_,_,_,_,rfl⟩ := q
  have := mixed_column h hu hs
  have := mixed_column h hv ht
  omega

private theorem local_mixed {a b c d w : ℤ} (q : square a b c d w) :
    7 * (mixed a b + mixed c d) - 12 * mixed a b * mixed c d ≤ w := by
  unfold mixed
  split <;> rename_i h <;> split <;> rename_i e
  · exact le_trans (by decide) (square_nonneg q)
  · exact le_trans (by decide) (mixed_constant (square_comm q) e h).1
  · exact le_trans (by decide) (mixed_constant q h e).1
  · exact le_trans (by decide) (mixed_square q h)

private abbrev I := Fin 13
private def total (w : I → I → ℤ) : ℤ := ∑ i, ∑ j, if i = j then 0 else w i j

private theorem binary_range {m : I → ℤ} (hm : ∀ i, m i = 0 ∨ m i = 1) :
    0 ≤ ∑ i, m i ∧ ∑ i, m i ≤ 13 := by
  constructor
  · exact sum_nonneg fun i _ => by have := hm i; omega
  · have u : ∑ i, m i ≤ ∑ _i : I, (1 : ℤ) := sum_le_sum fun i _ => by have := hm i; omega
    simpa [I] using u

private theorem binary_zero {m : I → ℤ} (hm : ∀ i, m i = 0 ∨ m i = 1)
    (hz : ∑ i, m i = 0) (j : I) : m j = 0 := by
  have le : m j ≤ ∑ i, m i := single_le_sum (f:=m)
    (fun i _ => by have := hm i; omega) (mem_univ j)
  have := hm j
  omega

private theorem binary_full {m : I → ℤ} (hm : ∀ i, m i = 0 ∨ m i = 1)
    (hz : ∑ i, m i = 13) (j : I) : m j = 1 := by
  have h₀ (i : I) : 1 - m i = 0 ∨ 1 - m i = 1 := by have := hm i; omega
  have h : ∑ i, (1 - m i) = 0 := by simp [sum_sub_distrib,hz,I]
  have := binary_zero (m:=fun i => 1 - m i) h₀ h j
  omega

/-- Sum a quadratic bound over ordered pairs of distinct coordinates. -/
private theorem sum_local {m : I → ℤ} (hm : ∀ i, m i = 0 ∨ m i = 1)
    {w : I → I → ℤ} (p q r : ℤ)
    (low : ∀ i j, i ≠ j → p + q * (m i + m j) + r * m i * m j ≤ w i j) :
    156 * p + 24 * q * (∑ i, m i) + r * ((∑ i, m i)^2 - ∑ i, m i) ≤ total w := by
  let L (i j : I) := p + q * (m i + m j) + r * m i * m j
  have diag (i : I) : L i i = p + (2*q+r) * m i := by
    unfold L; rcases hm i with e|e <;> rw [e] <;> ring
  have pt (i j : I) : L i j - (if i = j then L i i else 0) ≤
      if i = j then 0 else w i j := by
    by_cases t : i = j
    · subst j; simp
    · simpa [t,L] using low i j t
  have le := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ => pt i j
  have row (i : I) : ∑ j, L i j =
      13*p + q*(13*m i + ∑ j, m j) + r*m i*(∑ j, m j) := by
    simp only [L,sum_add_distrib,← mul_sum,sum_const,card_univ,I,Fintype.card_fin,nsmul_eq_mul]
    norm_num
  simp only [sum_sub_distrib,sum_ite_eq,mem_univ,ite_true,row,diag] at le
  refine le_trans (le_of_eq ?_) le
  simp only [sum_add_distrib,← mul_sum,← sum_mul,sum_const,card_univ,I,
    Fintype.card_fin,nsmul_eq_mul]
  ring

private theorem mixed_flag (a b : ℤ) : mixed a b = 0 ∨ mixed a b = 1 := by
  unfold mixed; split <;> simp

private theorem even_sum (z : I → ℤ) :
    ∑ i, z i = 2 * (∑ i, z i / 2) + ∑ i, z i % 2 := by
  rw [mul_sum,← sum_add_distrib]; exact sum_congr rfl fun i _ => by omega

private theorem lone_mixed {a b : I → ℤ} (div : (∑ i, (a i + b i)) % 4 = 0)
    (one : ∑ i, mixed (a i) (b i) = 1) (j : I) : (a j+b j) % 2 = 0 := by
  let f (i : I) := (a i + b i) % 2
  have eq := even_sum fun i => a i + b i
  have le : ∑ i, f i ≤ ∑ i, mixed (a i) (b i) := by
    apply sum_le_sum; intro i _; unfold f mixed; split <;> omega
  have low : f j ≤ ∑ i, f i :=
    single_le_sum (f:=f) (fun i _ => by unfold f; omega) (mem_univ j)
  unfold f at *
  omega

private theorem some_even {a b : I → ℤ} (div : (∑ i, (a i + b i)) % 4 = 0)
    (same : ∀ i, a i % 4 = b i % 4) : ∃ i, a i % 2 = 0 := by
  by_contra! bad
  have eq : ∑ i, (a i + b i) = 4 * (∑ i, (a i + b i) / 4) + 26 := by
    have ct : (26 : ℤ) = ∑ _i : I, (2 : ℤ) := by simp [I]
    rw [ct,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have := bad i
    have := same i
    omega
  omega

private theorem constants_graph {a b : I → ℤ} {w : I → I → ℤ}
    (sq : ∀ i j, i ≠ j → square (a i) (b i) (a j) (b j) (w i j))
    (div : (∑ i, (a i + b i)) % 4 = 0) (same : ∀ i, a i % 4 = b i % 4) :
    312 ≤ total w := by
  let m (i : I) : ℤ := a i % 2
  have hm (i : I) : m i = 0 ∨ m i = 1 := by unfold m; omega
  obtain ⟨pos,small⟩ := binary_range hm
  obtain ⟨i,hi⟩ := some_even div same
  have h₁ := binary_full hm
  have nz : ∑ j, m j ≤ 12 := by
    by_contra! bad
    have := h₁ (by omega) i
    unfold m at this; omega
  by_cases zero : ∑ j, m j = 0
  · let k (j : I) : ℤ := if a j % 4 = 0 then 1 else 0
    have hk (j : I) : k j = 0 ∨ k j = 1 := by unfold k; split <;> simp
    have le : 156 * (14 : ℤ) + 24 * (-14) * (∑ j, k j) +
        28 * ((∑ j, k j)^2 - ∑ j, k j) ≤ total w := by
      apply sum_local hk
      intro j t ne
      have v := sq _ _ ne
      have h : 0 ≤ w j t := square_nonneg v
      have z₁ := binary_zero hm zero j
      have z₂ := binary_zero hm zero t
      unfold m at z₁ z₂
      unfold k; split <;> split
      · have := constants v (same j) (same t) (by omega); omega
      · omega
      · omega
      · have := constants v (same j) (same t) (by omega); omega
    nlinarith only [le,sq_nonneg (2 * (∑ j, k j) - 13)]
  have le : 156 * (0 : ℤ) + 24 * 14 * (∑ j, m j) +
      (-28) * ((∑ j, m j)^2 - ∑ j, m j) ≤ total w := by
    apply sum_local hm
    intro j t ne
    have v := sq _ _ ne
    have h := square_nonneg v
    by_cases diff : m j = m t
    · rw [diff]; rcases hm t with e|e <;> rw [e] <;> omega
    have c : (2-a j-a t)%4 ≠ 0 := by unfold m at diff; omega
    have := constants v (same j) (same t) c
    rcases hm j with e|e <;> rcases hm t with r|r <;> rw [e,r] <;> omega
  have mul := mul_nonneg (show 0 ≤ (∑ j, m j) - 1 by omega) (sub_nonneg.mpr nz)
  nlinarith only [le,mul]

private theorem graph {a b : I → ℤ} {w : I → I → ℤ}
    (sq : ∀ i j, i ≠ j → square (a i) (b i) (a j) (b j) (w i j))
    (div : (∑ i, (a i + b i)) % 4 = 0) : 312 ≤ total w := by
  let m (i : I) := mixed (a i) (b i)
  have hm (i : I) : m i = 0 ∨ m i = 1 := mixed_flag _ _
  obtain ⟨pos,small⟩ := binary_range hm
  by_cases empty : ∑ i, m i = 0
  · refine constants_graph sq div fun i => ?_
    have := binary_zero hm empty i
    simpa [m,mixed] using this
  by_cases single : ∑ i, m i = 1
  · have le : 156 * (0 : ℤ) + 24 * 13 * (∑ i, m i) +
        (-26) * ((∑ i, m i)^2 - ∑ i, m i) ≤ total w := by
      apply sum_local hm
      intro i j ne
      have v := sq _ _ ne
      have p := square_nonneg v
      unfold m mixed
      split <;> rename_i t <;> split <;> rename_i u
      · omega
      · have := (mixed_constant (square_comm v) u t).2 (lone_mixed div single j)
        omega
      · have := (mixed_constant v t u).2 (lone_mixed div single i)
        omega
      · omega
    rw [single] at le; omega
  have le := sum_local hm (w:=w) 0 7 (-12) fun i j ne => by
    have := local_mixed (sq i j ne)
    unfold m
    linarith
  have mul := mul_nonneg (show 0 ≤ (∑ j, m j) - 2 by omega) (sub_nonneg.mpr small)
  nlinarith only [le,mul]

/-! ## Coordinates on the two spheres

Enumerate the first sphere twice. Masking out all words at distance less
than two gives each word on the second sphere exactly twice.
-/

private def other (a : Fin 3) (s : Bool) := if s then a + 1 else a + 2
private def pin (x : X) (i : I) (s : Bool) := Function.update x i (other (x i) s)

private theorem other_diff : ∀ (a : Fin 3) (s : Bool), other a s ≠ a := by decide
private theorem other_inj : ∀ (a : Fin 3) (s t : Bool), other a s = other a t → s = t :=
  by decide

private theorem pin_inj (x : X) {i j : I} {s t : Bool} (e : pin x i s = pin x j t) :
    i = j ∧ s = t := by
  have k := congrFun e i
  by_cases u : i = j
  · subst j
    simp only [pin,Function.update_self] at k
    exact ⟨rfl,other_inj _ _ _ k⟩
  · simp only [pin,Function.update_self,Function.update_of_ne u] at k
    exact (other_diff _ _ k).elim

private theorem pin_dist (x : X) (i : I) (s : Bool) :
    hammingDist (pin x i s) x = 1 := by
  have eq := TernaryCoveringVanWee.update_distance x x i (other (x i) s)
  simpa [other_diff,pin] using eq

private theorem pin_other (x : X) (i : I) :
    hammingDist (pin x i true) (pin x i false) = 1 := by
  have h := TernaryCoveringVanWee.update_distance x (pin x i false) i (other (x i) true)
  have a := pin_dist x i false
  have e : x i ≠ other (x i) false := Ne.symm (other_diff _ _)
  have b : other (x i) true ≠ other (x i) false :=
    fun eq => (by decide : true ≠ false) (other_inj _ _ _ eq)
  rw [hammingDist_comm x, a] at h
  simpa [pin,e,b] using h

private theorem pin_swap (x : X) {i j : I} (d : i ≠ j) (s t : Bool) :
    pin (pin x i s) j t = pin (pin x j t) i s := by
  funext k
  by_cases a : k = i
  · subst k; simp [pin,d,d.symm]
  by_cases b : k = j
  · subst k; simp [pin,d,d.symm]
  simp [pin,a,b]

private theorem pin_two (x : X) {i j : I} (d : i ≠ j) (s t : Bool) :
    hammingDist (pin (pin x i s) j t) x = 2 := by
  have h := TernaryCoveringVanWee.update_distance (pin x i s) x j (other (pin x i s j) t)
  rw [pin_dist] at h
  simpa [pin,Function.update_of_ne d.symm,other_diff] using h

private theorem pin_diag (x : X) (i : I) (s t : Bool) :
    hammingDist (pin (pin x i s) i t) x ≠ 2 := by
  have h := TernaryCoveringVanWee.update_distance (pin x i s) x i (other (pin x i s i) t)
  have d : pin x i s i ≠ x i := by simp [pin,other_diff]
  rw [pin_dist,ite_eq_right d] at h
  change hammingDist (Function.update (pin x i s) i _) x ≠ 2
  split at h <;> omega

set_option maxHeartbeats 500000 in
private theorem pin_sum (f : X → ℤ) (x : X) :
    sh 1 f x = ∑ i, (f (pin x i true) + f (pin x i false)) := by
  let g : I × Bool → X := fun p => pin x p.1 p.2
  have inj : Function.Injective g := fun _ _ eq => Prod.ext (pin_inj x eq).1 (pin_inj x eq).2
  have eq : (univ.image g) = sphere3 x 1 := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨⟨i,s⟩,_,rfl⟩ := mem_image.mp hz
      exact (mem_sphere3 (pin x i s) x 1).mpr (pin_dist x i s)
    rw [card_image_of_injective _ inj,card_sphere3,card_univ]
    simp [I,sphereVol3]
  rw [as_sphere,← eq,sum_image inj.injOn,Fintype.sum_prod_type]
  exact sum_congr rfl fun i _ => by simp [g,add_comm]

private def entries (c : X) (f : X → ℤ) (i j : I) : ℤ :=
  f (pin (pin c i true) j true) + f (pin (pin c i true) j false) +
    f (pin (pin c i false) j true) + f (pin (pin c i false) j false)

private theorem charge_count (c : X) (f : X → ℤ) :
    total (entries c f) = 2 * sh 2 f c := by
  let g (z : X) := if hammingDist z c = 2 then f z else 0
  have ident : sh 1 (sh 1 g) c = total (entries c f) := by
    rw [pin_sum,total]
    refine sum_congr rfl fun i _ => ?_
    rw [pin_sum,pin_sum,← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases d : i = j
    · subst j; simp [g,pin_diag]
    simp only [g,pin_two c d,ite_true,ite_eq_right d,entries]; ring
  have eq₁ : sh 1 g c = 0 := by
    rw [as_sphere]
    exact sum_eq_zero fun z hz => by simp [g,(mem_sphere3 z c 1).mp hz]
  have eq₂ : sh 2 g c = sh 2 f c := by
    rw [as_sphere,as_sphere]
    exact sum_congr rfl fun z hz => by simp [g,(mem_sphere3 z c 2).mp hz]
  have exp := (expand (by decide : 1 ≤ 13) incRows g c).1
  rw [← ident,exp,eq₁,eq₂,show g c = 0 by simp [g]]
  ring

private theorem square_at {C : Code} (cov : IsCovering 2 C) {c : X}
    (cc : c ∈ C) (iso : isolated C c) (i j : I) (d : i ≠ j) :
    square (mark C (pin c i true)) (mark C (pin c i false))
      (mark C (pin c j true)) (mark C (pin c j false)) (entries c (bill C) i j) := by
  have hst (s t : Bool) : ticket (mark C (pin c i s)) (mark C (pin c j t))
      (bill C (pin (pin c i s) j t)) := by
    refine edge_price cov cc iso (pin_two c d s t) ?_ ?_
      (fun e => d (pin_inj c e).1)
    · rw [mem_twins,hammingDist_comm c]
      exact ⟨pin_dist _ _ _,pin_dist _ _ _⟩
    rw [mem_twins,pin_swap c d,hammingDist_comm c]
    exact ⟨pin_dist _ _ _,pin_dist _ _ _⟩
  have across (s : Bool) := separate cov (pin_other (pin c i s) j)
  have down (t : Bool) : bill C (pin (pin c i true) j t) ≠ 1 ∨
      bill C (pin (pin c i false) j t) ≠ 1 := by
    simp only [pin_swap c d]
    exact separate cov (pin_other _ _)
  exact ⟨_,_,_,_,hst true true,hst true false,hst false true,hst false false,
    across true,across false,down true,down false,rfl⟩

private theorem isolated_bound {C : Code} (cov : IsCovering 2 C) {c : X}
    (cc : c ∈ C) (iso : isolated C c) :
    156 ≤ sh 2 (bill C) c := by
  have eq := isolated_sum cc iso
  rw [pin_sum] at eq
  have le := graph (a:=fun i => mark C (pin c i true))
    (b:=fun i => mark C (pin c i false))
    (w:=entries c (bill C)) (square_at cov cc iso) eq
  rw [charge_count] at le
  omega

/-! ## Total excess and the bound -/

private theorem sum_degree (f : X → ℤ) :
    ∑ x, sh 1 f x = 26 * ∑ x, f x := by
  rw [sum_sh,show (sphereVol3 13 1 : ℤ) = 26 by decide]

private theorem mass (C : Code) : ∑ x, ind C x = (C.card : ℤ) := by
  simp [ind]

private theorem total_slack (C : Code) :
    (∑ x, surplus C x) = 339 * C.card - 1594323 ∧
    (∑ x, gap C x) = 24 * (∑ x, surplus C x) - 2 * (1594323 - 27 * C.card) := by
  have size : ∑ _x : X, (1 : ℤ) = 1594323 := by
    simp [X,W,Word3]
  have near : ∑ x, close C x = 27 * (C.card : ℤ) := by
    unfold close h
    rw [sum_add_distrib,sum_degree,mass]
    ring
  have two : ∑ x, h C 2 x = 312 * (C.card : ℤ) := by
    rw [h,sum_sh,mass,show (sphereVol3 13 2 : ℤ) = 312 by decide]
  constructor
  · unfold surplus
    rw [sum_sub_distrib,sum_add_distrib,near,two,size]
    ring
  have eq (x : X) : gap C x =
      sh 1 (surplus C) x - one C x * sh 1 (surplus C) x +
      surplus C x * sh 1 (one C) x - 2 * surplus C x - 2 * (1 - close C x) := by
    unfold gap; ring
  simp only [eq,sum_sub_distrib,sum_add_distrib,← mul_sum]
  rw [sum_degree,adjoint 1 (one C),near,size]
  ring

private theorem per_center {C : Code} (cov : IsCovering 2 C) (c : X) :
    156 * ind C c ≤ 78 * (ind C c * sh 1 (paid C) c) + ind C c * sh 2 (bill C) c := by
  by_cases cc : c ∈ C
  · rw [show ind C c = 1 by simp [ind,cc],mul_one,one_mul,one_mul]
    by_cases iso : isolated C c
    · have := isolated_bound cov cc iso
      have := positive 1 _ (paid_nonneg C) c
      omega
    have := bad_price cc iso
    have := positive 2 _ (bill_nonneg cov) c
    omega
  simp [ind,cc]

private theorem total_price {C : Code} (cov : IsCovering 2 C) :
    156 * C.card ≤ 96 * (∑ x, gap C x) + 2 * ∑ x, surplus C x := by
  have lower := sum_le_sum (s:=univ) fun c _ => per_center cov c
  have upper := sum_le_sum (s:=univ) fun z _ => balance cov z
  simp only [sum_add_distrib,← mul_sum] at lower upper
  rw [mass,adjoint 1 (ind C),adjoint 2 (ind C)] at lower
  rw [sum_degree] at upper
  exact lower.trans (by linarith only [upper])

/-- A radius-two covering of the ternary 13-cube needs at least 5063 words. -/
public theorem lower_13_2 : LowerBound 3 13 2 5063 := by
  intro C cov
  have le := total_price cov
  obtain ⟨u,v⟩ := total_slack C
  rw [v,u] at le
  omega

end LeapsInBounds.Proofs.TernaryCoveringThirteenTwo
