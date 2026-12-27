module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.DefectTwoTrace
public import LeapsInBounds.Proofs.DefectTwoConj
public import LeapsInBounds.Proofs.DefectTwoCert
import LeapsInBounds.Proofs.DegreeDiameterModFive
import LeapsInBounds.Proofs.DegreeDiameterSmallDefect
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic

/-!
# `N(d, 2) ≤ d² - 2` for even and `≤ d² - 3` for odd `d`, `8 ≤ d ≤ 20`

No graph of maximum degree `d` and diameter 2 has `d² - 1` vertices (Conde and Gimbert 2008). The
matrix `mat` of `DefectTwoTrace` has trace `d² - 2d - 2`. Its nonzero eigenvalues belong to cycle
lengths `L` of the defect matrix. For all but at most one `L` a prime certificate shows that `l` and
`-l` are conjugate, so they cancel. The remaining `L` gives a multiple of an integer that does not
divide the trace. For odd `d`, `d² - 2` vertices are impossible because the graph would be regular of
odd degree on an odd number of vertices.
-/

public section

set_option linter.unusedSectionVars false

namespace LeapsInBounds.Proofs.DefectTwoFinal

open SimpleGraph Finset Polynomial IntermediateField LeapsInBounds.Proofs.CubicWalks
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.RegularDefectTwo DefectTwoTrace
  DefectTwoConj DefectTwoCert

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d c keep : ℕ} {data : List (ℕ × ℕ)}

local notation "Q" => AlgebraicClosure ℚ

theorem core (h : Def2 G d 2) (hcd : c + 3 = 4 * d) (hc : chk c keep 1 data = true)
    (hlen : data.length = Fintype.card V) (S : Finset Q) (hS : ∀ x ∈ S, -x ∉ S)
    (hj : ∀ x ∈ S, ∀ y ∈ S, IsConjRoot ℚ x y)
    (hk : 0 < keep → ∀ l z : Q, IsPrimitiveRoot z keep → l ^ 2 * z = c * z + 4 * (z ^ 2 + 1) →
      l ∈ S ∨ -l ∈ S) :
    ∃ m : ℤ, (Fintype.card V : Q) - (2 * d + 1) = m * ∑ x ∈ S, x := by
  classical
  have cd : (4 * d - 3 : Q) = c := by
    have : ((c + 3 : ℕ) : Q) = ((4 * d : ℕ) : Q) := by rw [hcd]
    push_cast at this
    linear_combination -this
  rw [← sum_roots h]
  refine sum_eq _ S hS hj fun l hl l0 => ?_
  obtain ⟨L, z, L1, LN, hz, e⟩ := root_form h l0 hl
  rw [cd] at e
  by_cases q : L = keep
  · subst q
    exact .inr (hk L1 l z hz e)
  · left
    obtain ⟨p, w, hw⟩ := chk_spec data 1 hc (L - 1) (by omega) (by omega)
    rw [show 1 + (L - 1) = L by omega] at hw
    obtain ⟨pr, hw1, hw2⟩ := ok_spec L1 hw
    have : Fact p.Prime := ⟨pr⟩
    have : NeZero L := ⟨by omega⟩
    have nm := notMem_of_cert hw1 hw2 hz (l := l) (by push_cast; exact e)
    have z0 : z ≠ 0 := hz.ne_zero (by omega)
    have zm := mem_adjoin_simple_self ℚ z
    refine conj_neg ℚ⟮z⟯ (Algebra.IsIntegral.isIntegral l) nm ?_
    have : l ^ 2 = (c * z + ((4 : ℕ) : Q) * (z ^ 2 + 1)) / z := by
      rw [eq_div_iff z0, e]; push_cast; ring
    rw [this]
    exact div_mem (add_mem (mul_mem (_root_.natCast_mem _ c) zm)
      (mul_mem (_root_.natCast_mem _ 4) (add_mem (pow_mem zm 2) (one_mem _)))) zm

/-- The remaining eigenvalues are `±s`. -/
theorem core_int (h : Def2 G d 2) (hcd : c + 3 = 4 * d) (hc : chk c keep 1 data = true)
    (hlen : data.length = Fintype.card V) (s : ℕ) (s0 : 0 < s)
    (hk : ∀ l z : Q, IsPrimitiveRoot z keep → l ^ 2 * z = c * z + 4 * (z ^ 2 + 1) →
      l ^ 2 = (s : Q) ^ 2) : ∃ m : ℤ, (Fintype.card V : ℤ) - (2 * d + 1) = m * s := by
  have s1 : (s : Q) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨m, hm⟩ := core h hcd hc hlen {(s : Q)}
    (fun x hx => by
      rw [mem_singleton] at hx ⊢
      rw [hx]
      intro e
      exact s1 (by linear_combination -e / 2))
    (fun x hx y hy => by rw [mem_singleton.mp hx, mem_singleton.mp hy])
    (fun _ l z hz e => by
      simp only [mem_singleton]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hk l z hz e) with q | q
      · exact .inl q
      · exact .inr (by rw [q, neg_neg]))
  rw [sum_singleton] at hm
  exact ⟨m, by exact_mod_cast hm⟩

/-- No remaining eigenvalues. -/
theorem core_none (h : Def2 G d 2) (hcd : c + 3 = 4 * d) (hc : chk c 0 1 data = true)
    (hlen : data.length = Fintype.card V) : (Fintype.card V : ℤ) = 2 * d + 1 := by
  obtain ⟨m, hm⟩ := core h hcd hc hlen ∅ (by simp) (by simp) (fun h => absurd h (lt_irrefl 0))
  rw [sum_empty, mul_zero, sub_eq_zero] at hm
  exact_mod_cast hm

section Rational
variable {l z c : Q}

theorem one (hz : IsPrimitiveRoot z 1) (e : l ^ 2 * z = c * z + 4 * (z ^ 2 + 1)) :
    l ^ 2 = c + 8 := by
  rw [IsPrimitiveRoot.one_right_iff.mp hz] at e
  linear_combination e

theorem two (hz : IsPrimitiveRoot z 2) (e : l ^ 2 * z = c * z + 4 * (z ^ 2 + 1)) :
    l ^ 2 = c - 8 := by
  rw [hz.eq_neg_one_of_two_right] at e
  linear_combination -e

theorem three (hz : IsPrimitiveRoot z 3) (e : l ^ 2 * z = c * z + 4 * (z ^ 2 + 1)) :
    l ^ 2 = c - 4 := by
  have g := hz.geom_sum_eq_zero (by norm_num)
  simp only [sum_range_succ, sum_range_zero, pow_zero, pow_one, zero_add] at g
  refine mul_right_cancel₀ (hz.ne_zero (by norm_num)) ?_
  linear_combination e + 4 * g

theorem four (hz : IsPrimitiveRoot z 4) (e : l ^ 2 * z = c * z + 4 * (z ^ 2 + 1)) :
    l ^ 2 = c := by
  have g := (hz.pow (by norm_num) (show 4 = 2 * 2 by norm_num)).eq_neg_one_of_two_right
  refine mul_right_cancel₀ (hz.ne_zero (by norm_num)) ?_
  linear_combination e + 4 * g

theorem six (hz : IsPrimitiveRoot z 6) (e : l ^ 2 * z = c * z + 4 * (z ^ 2 + 1)) :
    l ^ 2 = c + 4 := by
  have g := (hz.pow (by norm_num) (show 6 = 3 * 2 by norm_num)).eq_neg_one_of_two_right
  have n : z + 1 ≠ 0 := fun q => hz.pow_ne_one_of_pos_of_lt (l := 2) (by norm_num) (by norm_num)
    (by linear_combination (z - 1) * q)
  have g2 : z ^ 2 - z + 1 = 0 := by
    refine (mul_eq_zero.mp (?_ : (z + 1) * (z ^ 2 - z + 1) = 0)).resolve_left n
    linear_combination g
  refine mul_right_cancel₀ (hz.ne_zero (by norm_num)) ?_
  linear_combination e + 4 * g2

end Rational

/-! ### Degree 17: the cubic `x³ - 9x² - 57x + 521` -/

noncomputable def cub : ℚ[X] := X ^ 3 - 9 * X ^ 2 - 57 * X + 521

theorem cub_deg : cub.natDegree = 3 := by unfold cub; compute_degree!

theorem cub_monic : cub.Monic := by unfold cub; monicity!

theorem cub_irr : Irreducible cub := by
  rw [cub_monic.irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [cub_deg]; norm_num)
    (by rw [cub_deg])]
  refine Multiset.eq_zero_of_forall_notMem fun r hr => ?_
  have e : r ^ 3 - 9 * r ^ 2 - 57 * r + 521 = 0 := by
    have := (mem_roots'.mp hr).2
    simpa [cub] using this
  have int : IsIntegral ℤ r := by
    refine ⟨X ^ 3 - 9 * X ^ 2 - 57 * X + 521, by monicity!, ?_⟩
    simpa using e
  obtain ⟨n, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp int
  simp only [eq_intCast] at e
  have e' : n ^ 3 - 9 * n ^ 2 - 57 * n + 521 = 0 := by exact_mod_cast e
  have e5 := congrArg (Int.cast : ℤ → ZMod 5) e'
  push_cast at e5
  exact (by decide : ∀ x : ZMod 5, x ^ 3 - 9 * x ^ 2 - 57 * x + 521 ≠ 0) _ e5

theorem aeval_cub (x : Q) : aeval x cub = x ^ 3 - 9 * x ^ 2 - 57 * x + 521 := by
  have h9 : aeval x (9 : ℚ[X]) = 9 := map_ofNat (aeval x) 9
  have h57 : aeval x (57 : ℚ[X]) = 57 := map_ofNat (aeval x) 57
  have h521 : aeval x (521 : ℚ[X]) = 521 := map_ofNat (aeval x) 521
  rw [cub, map_add, map_sub, map_sub, map_mul, map_mul, map_pow, map_pow, aeval_X, h9, h57, h521]

theorem mem_cub {x : Q} : x ∈ cub.aroots Q ↔ x ^ 3 - 9 * x ^ 2 - 57 * x + 521 = 0 := by
  rw [mem_aroots, aeval_cub]
  exact and_iff_right cub_monic.ne_zero

theorem no_17 (h : Def2 G 17 2) : False := by
  classical
  have cv : Fintype.card V = 288 := by
    have := h.card
    rw [show moore 17 2 = 290 by decide] at this
    omega
  have hm : ∀ x : Q, x ∈ (cub.aroots Q).toFinset ↔ x ^ 3 - 9 * x ^ 2 - 57 * x + 521 = 0 :=
    fun x => by rw [Multiset.mem_toFinset, mem_cub]
  have min : ∀ x : Q, x ^ 3 - 9 * x ^ 2 - 57 * x + 521 = 0 → cub = minpoly ℚ x := fun x hx =>
    minpoly.eq_of_irreducible_of_monic cub_irr (by rw [aeval_cub]; exact hx) cub_monic
  have sum9 : ∑ x ∈ (cub.aroots Q).toFinset, x = 9 := by
    have nd : (cub.aroots Q).Nodup := nodup_aroots_iff_of_splits cub_monic.ne_zero
      (IsAlgClosed.splits _) |>.mpr cub_irr.separable
    have : ∑ x ∈ (cub.aroots Q).toFinset, x = (cub.aroots Q).sum := by
      rw [Finset.sum, Multiset.toFinset_val, nd.dedup, Multiset.map_id']
    have co : cub.coeff 2 = -9 := by
      simp [cub, coeff_X, coeff_X_pow, coeff_ofNat_mul]
    have nc := (IsAlgClosed.splits (cub.map (algebraMap ℚ Q))).nextCoeff_eq_neg_sum_roots_of_monic
      (cub_monic.map _)
    rw [nextCoeff_of_natDegree_pos (by rw [cub_monic.natDegree_map, cub_deg]; norm_num),
      cub_monic.natDegree_map, cub_deg, coeff_map, show 3 - 1 = 2 from rfl, co] at nc
    rw [this, aroots]
    simp only [map_neg, map_ofNat] at nc
    linear_combination nc
  obtain ⟨m, e⟩ := core h rfl chk17 (len17.trans cv.symm) (cub.aroots Q).toFinset
    (fun x hx hn => by
      rw [hm] at hx hn
      have a : 9 * x ^ 2 = 521 := by linear_combination -(hx + hn) / 2
      have b : x * (x ^ 2 - 57) = 0 := by linear_combination (hx - hn) / 2
      rcases mul_eq_zero.mp b with q | q
      · rw [q] at a; norm_num at a
      · have : (9 * 57 : Q) = 521 := by linear_combination a - 9 * q
        norm_num at this)
    (fun x hx y hy => (min x ((hm x).mp hx)).symm.trans (min y ((hm y).mp hy)))
    (fun _ l z hz e => by
      have z0 : z ≠ 0 := hz.ne_zero (by norm_num)
      have g := (hz.pow (by norm_num) (show 9 = 3 * 3 by norm_num)).geom_sum_eq_zero (by norm_num)
      simp only [sum_range_succ, sum_range_zero, pow_zero, pow_one, zero_add] at g
      obtain ⟨x, hx⟩ : ∃ x, x * z = z ^ 2 + 1 := ⟨(z ^ 2 + 1) / z, div_mul_cancel₀ _ z0⟩
      have cx : x ^ 3 - 3 * x + 1 = 0 := by
        refine (mul_eq_zero.mp (?_ : (x ^ 3 - 3 * x + 1) * z ^ 3 = 0)).resolve_right (pow_ne_zero 3 z0)
        linear_combination g + ((x * z) ^ 2 + x * z * (z ^ 2 + 1) + (z ^ 2 + 1) ^ 2 - 3 * z ^ 2) * hx
      have l2 : l ^ 2 = 65 + 4 * x := by
        refine mul_right_cancel₀ z0 ?_
        push_cast at e
        linear_combination e - 4 * hx
      have cu : (7 + 4 * x - 2 * x ^ 2) ^ 3 - 9 * (7 + 4 * x - 2 * x ^ 2) ^ 2
          - 57 * (7 + 4 * x - 2 * x ^ 2) + 521 = 0 := by
        linear_combination (-8 * x ^ 3 + 48 * x ^ 2 - 72 * x + 24) * cx
      have sq : l ^ 2 = (7 + 4 * x - 2 * x ^ 2) ^ 2 := by
        linear_combination l2 - (4 * x - 16) * cx
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with q | q
      · left; rw [hm, q]; exact cu
      · right; rw [hm, q, neg_neg]; exact cu)
  rw [sum9, cv] at e
  have e' : (288 : ℤ) - (2 * 17 + 1) = m * 9 := by exact_mod_cast e
  omega

theorem no_8 (h : Def2 G 8 2) : False := by
  have cv : Fintype.card V = 63 := by
    have := h.card
    rw [show moore 8 2 = 65 by decide] at this
    omega
  obtain ⟨m, hm⟩ := core_int h rfl chk8 (len8.trans cv.symm) 5 (by norm_num)
    fun l z hz e => by rw [three hz e]; norm_num
  omega

theorem no_9 (h : Def2 G 9 2) : False := by
  have cv : Fintype.card V = 80 := by
    have := h.card
    rw [show moore 9 2 = 82 by decide] at this
    omega
  obtain ⟨m, hm⟩ := core_int h rfl chk9 (len9.trans cv.symm) 5 (by norm_num)
    fun l z hz e => by rw [two hz e]; norm_num
  omega

theorem no_10 (h : Def2 G 10 2) : False := by
  have cv : Fintype.card V = 99 := by
    have := h.card
    rw [show moore 10 2 = 101 by decide] at this
    omega
  have := core_none h rfl chk10 (len10.trans cv.symm)
  omega

theorem no_11 (h : Def2 G 11 2) : False := by
  have cv : Fintype.card V = 120 := by
    have := h.card
    rw [show moore 11 2 = 122 by decide] at this
    omega
  obtain ⟨m, hm⟩ := core_int h rfl chk11 (len11.trans cv.symm) 7 (by norm_num)
    fun l z hz e => by rw [one hz e]; norm_num
  omega

theorem no_12 (h : Def2 G 12 2) : False := by
  have cv : Fintype.card V = 143 := by
    have := h.card
    rw [show moore 12 2 = 145 by decide] at this
    omega
  obtain ⟨m, hm⟩ := core_int h rfl chk12 (len12.trans cv.symm) 7 (by norm_num)
    fun l z hz e => by rw [six hz e]; norm_num
  omega

theorem no_13 (h : Def2 G 13 2) : False := by
  have cv : Fintype.card V = 168 := by
    have := h.card
    rw [show moore 13 2 = 170 by decide] at this
    omega
  obtain ⟨m, hm⟩ := core_int h rfl chk13 (len13.trans cv.symm) 7 (by norm_num)
    fun l z hz e => by rw [four hz e]; norm_num
  omega

theorem no_14 (h : Def2 G 14 2) : False := by
  have cv : Fintype.card V = 195 := by
    have := h.card
    rw [show moore 14 2 = 197 by decide] at this
    omega
  obtain ⟨m, hm⟩ := core_int h rfl chk14 (len14.trans cv.symm) 7 (by norm_num)
    fun l z hz e => by rw [three hz e]; norm_num
  omega

theorem no_15 (h : Def2 G 15 2) : False := by
  have cv : Fintype.card V = 224 := by
    have := h.card
    rw [show moore 15 2 = 226 by decide] at this
    omega
  obtain ⟨m, hm⟩ := core_int h rfl chk15 (len15.trans cv.symm) 7 (by norm_num)
    fun l z hz e => by rw [two hz e]; norm_num
  omega

theorem no_16 (h : Def2 G 16 2) : False := by
  have cv : Fintype.card V = 255 := by
    have := h.card
    rw [show moore 16 2 = 257 by decide] at this
    omega
  have := core_none h rfl chk16 (len16.trans cv.symm)
  omega

theorem no_18 (h : Def2 G 18 2) : False := by
  have cv : Fintype.card V = 323 := by
    have := h.card
    rw [show moore 18 2 = 325 by decide] at this
    omega
  have := core_none h rfl chk18 (len18.trans cv.symm)
  omega

theorem no_19 (h : Def2 G 19 2) : False := by
  have cv : Fintype.card V = 360 := by
    have := h.card
    rw [show moore 19 2 = 362 by decide] at this
    omega
  obtain ⟨m, hm⟩ := core_int h rfl chk19 (len19.trans cv.symm) 9 (by norm_num)
    fun l z hz e => by rw [one hz e]; norm_num
  omega

theorem no_20 (h : Def2 G 20 2) : False := by
  have cv : Fintype.card V = 399 := by
    have := h.card
    rw [show moore 20 2 = 401 by decide] at this
    omega
  obtain ⟨m, hm⟩ := core_int h rfl chk20 (len20.trans cv.symm) 9 (by norm_num)
    fun l z hz e => by rw [six hz e]; norm_num
  omega

/-! ### From orders to upper bounds -/

theorem upper_even (d N : ℕ) (hd : 4 ≤ d) (hN : moore d 2 = N + 3)
    (h2 : DegreeDiameter.UpperBound d 2 (N + 1))
    (no : ∀ m (G : SimpleGraph (Fin m)) [DecidableRel G.Adj], Def2 G d 2 → False) :
    DegreeDiameter.UpperBound d 2 N := by
  intro m G hG
  classical
  have := h2 m G hG
  by_contra hc
  exact no m G (Def2.of_hasDegreeDiameter hG (by rw [Fintype.card_fin]; omega) hd le_rfl)

theorem upper_odd (d N : ℕ) (hd : 4 ≤ d) (hodd : Odd d) (hN : moore d 2 = N + 4)
    (h2 : DegreeDiameter.UpperBound d 2 (N + 2))
    (no : ∀ m (G : SimpleGraph (Fin m)) [DecidableRel G.Adj], Def2 G d 2 → False) :
    DegreeDiameter.UpperBound d 2 N := by
  intro m G hG
  classical
  have := upper_even d (N + 1) hd hN h2 no m G hG
  by_contra hc
  have s := le_geom_sum (d := d) (k := 2) le_rfl
  have reg : G.IsRegularOfDegree d :=
    isRegularOfDegree_of_moore_lt hG (by rw [Fintype.card_fin]; omega)
  have e1 := even_card_of_odd_regular reg hodd
  have e2 := even_moore (k := 2) hodd (by omega)
  rw [Fintype.card_fin, Nat.even_iff] at e1
  rw [Nat.even_iff] at e2
  omega

theorem upper_8_2 : DegreeDiameter.UpperBound 8 2 62 :=
  upper_even 8 62 (by norm_num) (by decide) DegreeDiameterSmallDefect.upper_eight fun _ _ _ => no_8

theorem upper_9_2 : DegreeDiameter.UpperBound 9 2 78 :=
  upper_odd 9 78 (by norm_num) (by decide) (by decide) DegreeDiameterModFive.upper_9_2 fun _ _ _ => no_9

theorem upper_10_2 : DegreeDiameter.UpperBound 10 2 98 :=
  upper_even 10 98 (by norm_num) (by decide) DegreeDiameterSmallDefect.upper_10_two fun _ _ _ => no_10

theorem upper_11_2 : DegreeDiameter.UpperBound 11 2 118 :=
  upper_odd 11 118 (by norm_num) (by decide) (by decide) DegreeDiameterSmallDefect.upper_11_two fun _ _ _ => no_11

theorem upper_12_2 : DegreeDiameter.UpperBound 12 2 142 :=
  upper_even 12 142 (by norm_num) (by decide) DegreeDiameterSmallDefect.upper_12_two fun _ _ _ => no_12

theorem upper_13_2 : DegreeDiameter.UpperBound 13 2 166 :=
  upper_odd 13 166 (by norm_num) (by decide) (by decide) DegreeDiameterSmallDefect.upper_13_two fun _ _ _ => no_13

theorem upper_14_2 : DegreeDiameter.UpperBound 14 2 194 :=
  upper_even 14 194 (by norm_num) (by decide) DegreeDiameterModFive.upper_14_2 fun _ _ _ => no_14

theorem upper_15_2 : DegreeDiameter.UpperBound 15 2 222 :=
  upper_odd 15 222 (by norm_num) (by decide) (by decide) DegreeDiameterSmallDefect.upper_15_two fun _ _ _ => no_15

theorem upper_16_2 : DegreeDiameter.UpperBound 16 2 254 :=
  upper_even 16 254 (by norm_num) (by decide) DegreeDiameterSmallDefect.upper_16_two fun _ _ _ => no_16

theorem upper_17_2 : DegreeDiameter.UpperBound 17 2 286 :=
  upper_odd 17 286 (by norm_num) (by decide) (by decide) DegreeDiameterSmallDefect.upper_17_two fun _ _ _ => no_17

theorem upper_18_2 : DegreeDiameter.UpperBound 18 2 322 :=
  upper_even 18 322 (by norm_num) (by decide) DegreeDiameterSmallDefect.upper_18_two fun _ _ _ => no_18

theorem upper_19_2 : DegreeDiameter.UpperBound 19 2 358 :=
  upper_odd 19 358 (by norm_num) (by decide) (by decide) DegreeDiameterModFive.upper_19_2 fun _ _ _ => no_19

theorem upper_20_2 : DegreeDiameter.UpperBound 20 2 398 :=
  upper_even 20 398 (by norm_num) (by decide) DegreeDiameterSmallDefect.upper_20_two fun _ _ _ => no_20

end LeapsInBounds.Proofs.DefectTwoFinal
