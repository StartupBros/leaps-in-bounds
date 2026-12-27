module

public import LeapsInBounds.Statements.Cage
import LeapsInBounds.Proofs.CageFiveCert
import LeapsInBounds.Proofs.CageBrown
import all LeapsInBounds.Proofs.DefectTwoFinal
import all LeapsInBounds.Proofs.CageRobertson
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic

/-!
# `n(k, 5) ≥ k² + 4`, and `≥ k² + 5` for odd `k`

No `k`-regular graph of girth 5 has `k² + 3` vertices, for `k = 10, 11, 12, 13, 15, 17, 19`. This is
the mirror image of `DefectTwoFinal`: with `Q` the matrix of pairs at distance more than 2,
`A² + A + Q = (k-1) + J`, and `Q` is a union of cycles. So the nonzero eigenvalues `l` of
`2A + 1 - ((2k+1)/n) J` satisfy `l² = 4k - 3 - 4(z + 1/z)` for roots of unity `z` of order `L ≤ n`.
For all but at most one `L` a prime certificate shows that `l` and `-l` are conjugate, so they cancel
in the trace `k² - 2k + 2`; the remaining `L` gives a multiple of an integer that does not divide it.
Order `k² + 2` is excluded by `CageBrown`, and `k² + 1` by the bounds for diameter 2.
-/

set_option linter.unusedSectionVars false

namespace LeapsInBounds.Proofs.CageFiveTwo

open SimpleGraph Finset Matrix Polynomial IntermediateField

local notation "K" => AlgebraicClosure ℚ

/-- A prime certificate shows that `l` is not in `ℚ(z)`; `DefectTwoConj.notMem_of_cert` with the other
sign. -/
theorem notMem_of_cert {F : Type*} [Field F] [CharZero F] {L p : ℕ} [NeZero L] [Fact p.Prime]
    {z : ZMod p} (hz : IsPrimitiveRoot z L) {c : ℤ}
    (hns : ∀ y : ZMod p, y ^ 2 * z ≠ c * z - 4 * (z ^ 2 + 1))
    {ζ l : F} (hζ : IsPrimitiveRoot ζ L) (hl : l ^ 2 * ζ = c * ζ - 4 * (ζ ^ 2 + 1)) :
    l ∉ ℚ⟮ζ⟯ := by
  intro mem
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  let ζ' : ℚ⟮ζ⟯ := ⟨ζ, mem_adjoin_simple_self ℚ ζ⟩
  let l' : ℚ⟮ζ⟯ := ⟨l, mem⟩
  have hζ' : IsPrimitiveRoot ζ' L := IsPrimitiveRoot.of_map_of_injective
    (f := algebraMap ℚ⟮ζ⟯ F) hζ (algebraMap ℚ⟮ζ⟯ F).injective
  have e : l' ^ 2 * ζ' = c * ζ' - 4 * (ζ' ^ 2 + 1) := Subtype.ext (by push_cast; exact hl)
  have : IsCyclotomicExtension {L} ℚ ℚ⟮ζ⟯ := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have iz : IsIntegral ℤ ζ' := hζ'.isIntegral hL
  have inv : ζ' * ζ' ^ (L - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel hL, hζ'.pow_eq_one]
  have il : IsIntegral ℤ l' := by
    refine IsIntegral.of_pow (n := 2) two_pos ?_
    have : l' ^ 2 = algebraMap ℤ ℚ⟮ζ⟯ c + algebraMap ℤ ℚ⟮ζ⟯ (-4) * (ζ' + ζ' ^ (L - 1)) := by
      rw [eq_intCast, eq_intCast]
      push_cast
      linear_combination ζ' ^ (L - 1) * e + (-l' ^ 2 + c - 4 * ζ') * inv
    rw [this]
    exact isIntegral_algebraMap.add (isIntegral_algebraMap.mul (iz.add (iz.pow _)))
  have := IsCyclotomicExtension.Rat.isIntegralClosure_adjoin_singleton hζ'
  obtain ⟨y, hy⟩ := (IsIntegralClosure.isIntegral_iff (A := Algebra.adjoin ℤ {ζ'})).1 il
  have root : aeval z (minpoly ℤ ζ') = 0 := by
    rw [← cyclotomic_eq_minpoly hζ' hL, aeval_def, eval₂_eq_eval_map, map_cyclotomic]
    exact hz.isRoot_cyclotomic hL
  let pb := Algebra.adjoin.powerBasis' iz
  have g : algebraMap (Algebra.adjoin ℤ {ζ'}) ℚ⟮ζ⟯ pb.gen = ζ' := by
    simp only [pb, Algebra.adjoin.powerBasis'_gen]; rfl
  have mp : minpoly ℤ pb.gen = minpoly ℤ ζ' := by
    rw [← minpoly.algebraMap_eq (IsIntegralClosure.algebraMap_injective
      (Algebra.adjoin ℤ {ζ'}) ℤ ℚ⟮ζ⟯) pb.gen, g]
  let f := pb.lift z (by rw [mp]; exact root)
  have fg : f pb.gen = z := pb.lift_gen _ _
  have rel : y ^ 2 * pb.gen = c * pb.gen - 4 * (pb.gen ^ 2 + 1) := by
    apply IsIntegralClosure.algebraMap_injective (Algebra.adjoin ℤ {ζ'}) ℤ ℚ⟮ζ⟯
    simp only [map_mul, map_add, map_sub, map_pow, map_intCast, map_ofNat, map_one, g, hy]
    exact e
  refine hns (f y) ?_
  have := congrArg f rel
  simpa only [map_mul, map_add, map_sub, map_pow, map_intCast, map_ofNat, map_one, fg] using this

theorem conj_or (P : Prop) {c L p w : ℕ} (L1 : 0 < L) (hw : CageFiveCert.ok c L p w = true) {l z : K}
    (hz : IsPrimitiveRoot z L) (e : l ^ 2 * z = c * z - 4 * (z ^ 2 + 1)) :
    IsConjRoot ℚ l (-l) ∨ P := by
  left
  obtain ⟨pr, hw1, hw2⟩ := CageFiveCert.ok_spec L1 hw
  have : Fact p.Prime := ⟨pr⟩
  have : NeZero L := ⟨by omega⟩
  have nm := notMem_of_cert hw1 hw2 hz (l := l) (by push_cast; exact e)
  have z0 : z ≠ 0 := hz.ne_zero (by omega)
  have zm := mem_adjoin_simple_self ℚ z
  refine DefectTwoConj.conj_neg ℚ⟮z⟯ (Algebra.IsIntegral.isIntegral l) nm ?_
  have : l ^ 2 = (c * z - ((4 : ℕ) : K) * (z ^ 2 + 1)) / z := by
    rw [eq_div_iff z0, e]; push_cast; ring
  rw [this]
  exact div_mem (sub_mem (mul_mem (_root_.natCast_mem _ c) zm)
    (mul_mem (_root_.natCast_mem _ 4) (add_mem (pow_mem zm 2) (one_mem _)))) zm

section Graph

variable {n a : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

/-- The hypotheses: `(a+1)`-regular, girth 5, `(a+1)² + 3` vertices. -/
structure Ex (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (a : ℕ) : Prop where
  deg : ∀ i, G.degree i = a + 1
  girth : G.egirth = 5
  ord : n = (a + 1) ^ 2 + 3

theorem two (h : Ex G a) : DefectTwoCycle.Two (CageRobertson.Q G a) where
  symm := CageRobertson.symmetric G a
  diag i := by
    have : (G.adjMatrix ℕ ^ 2) i i = a + 1 := by
      rw [pow_two, G.adjMatrix_mul_self_apply_self, h.deg]; rfl
    simp [CageRobertson.Q, CageRobertson.A, this]
  sum i := by
    have := CageRobertson.rows G h.deg h.girth i
    have o := h.ord
    omega

theorem adj_sq (h : Ex G a) (F : Type*) [Field F] (v : Fin n → F) (u : Fin n) :
    (G.adjMatrix F *ᵥ (G.adjMatrix F *ᵥ v)) u + (G.adjMatrix F *ᵥ v) u
      + ∑ x, (CageRobertson.Q G a u x : F) * v x = a * v u + ∑ x, v x := by
  have id := congrArg (Nat.castRingHom F).mapMatrix (CageRobertson.identity G h.deg h.girth)
  have cA : (Nat.castRingHom F).mapMatrix (CageRobertson.A G) = G.adjMatrix F := by
    ext i j; simp [CageRobertson.A, adjMatrix_apply]
  rw [map_add, map_add, map_add, map_pow, cA, map_nsmul, map_one, pow_two] at id
  have := congrFun (congrArg (· *ᵥ v) id) u
  simp only [add_mulVec, ← mulVec_mulVec, Pi.add_apply] at this
  have q : ((Nat.castRingHom F).mapMatrix (CageRobertson.Q G a) *ᵥ v) u
      = ∑ x, (CageRobertson.Q G a u x : F) * v x := rfl
  have j : ((Nat.castRingHom F).mapMatrix (CageRobertson.J : Matrix (Fin n) (Fin n) ℕ) *ᵥ v) u
      = ∑ x, v x := by simp [CageRobertson.J, mulVec, dotProduct]
  have o : ((a • (1 : Matrix (Fin n) (Fin n) F)) *ᵥ v) u = a * v u := by
    rw [← Nat.cast_smul_eq_nsmul F, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul]
  rw [q, j, o] at this
  exact this

theorem n_ne (h : Ex G a) {F : Type*} [Field F] [CharZero F] : (Fintype.card (Fin n) : F) ≠ 0 := by
  rw [Fintype.card_fin]
  exact Nat.cast_ne_zero.mpr (by have := h.ord; omega)

theorem trace_mat (h : Ex G a) {F : Type*} [Field F] [CharZero F] :
    (DefectTwoTrace.mat G F (a + 1)).trace = n - (2 * (a + 1 : ℕ) + 1) := by
  have o : (RegularDefectOne.ones F : Matrix (Fin n) (Fin n) F).trace = Fintype.card (Fin n) := by
    simp [RegularDefectOne.ones, Matrix.trace, Matrix.diag]
  rw [DefectTwoTrace.mat, trace_sub, trace_add, trace_smul, trace_smul, trace_adjMatrix, trace_one, o,
    smul_zero, zero_add, smul_eq_mul, div_mul_cancel₀ _ (n_ne h), Fintype.card_fin]

theorem sum_adj (h : Ex G a) {F : Type*} [Field F] (v : Fin n → F) :
    ∑ u, (G.adjMatrix F *ᵥ v) u = (a + 1 : ℕ) * ∑ u, v u := by
  simp only [mulVec, dotProduct]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_mul]
  congr 1
  simp only [adjMatrix_apply]
  rw [sum_boole]
  have : univ.filter (fun u => G.Adj u x) = G.neighborFinset x := by
    ext u; simp [G.adj_comm]
  rw [this, card_neighborFinset_eq_degree, h.deg]

theorem eigen (h : Ex G a) {F : Type*} [Field F] [CharZero F] {l : F} (hl : l ≠ 0) {v : Fin n → F}
    (e : DefectTwoTrace.mat G F (a + 1) *ᵥ v = l • v) (u : Fin n) :
    ∑ x, (CageRobertson.Q G a u x : F) * v x = ((4 * (a + 1 : ℕ) - 3) - l ^ 2) / 4 * v u := by
  have N0 := n_ne h (F := F)
  have one : ∀ u, ((RegularDefectOne.ones F : Matrix (Fin n) (Fin n) F) *ᵥ v) u = ∑ x, v x :=
    fun u => by simp [RegularDefectOne.ones, mulVec, dotProduct]
  have pt : ∀ u, 2 * (G.adjMatrix F *ᵥ v) u + v u
      - (2 * (a + 1 : ℕ) + 1) / Fintype.card (Fin n) * ∑ x, v x = l * v u := fun u => by
    have := congrFun e u
    simpa only [DefectTwoTrace.mat, sub_mulVec, add_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, one] using this
  have s0 : ∑ x, v x = 0 := by
    have := sum_congr rfl fun u (_ : u ∈ univ) => pt u
    rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_adj h, sum_const, card_univ,
      nsmul_eq_mul] at this
    have z : l * ∑ x, v x = 0 := by
      rw [mul_sum, ← this]
      field_simp
      ring
    exact (mul_eq_zero.mp z).resolve_left hl
  have av : G.adjMatrix F *ᵥ v = ((l - 1) / 2) • v := by
    funext u
    have := pt u
    rw [s0, mul_zero, sub_zero] at this
    rw [Pi.smul_apply, smul_eq_mul]
    linear_combination this / 2
  have key := adj_sq h F v u
  simp only [av, mulVec_smul, Pi.smul_apply, smul_eq_mul, s0] at key
  push_cast
  linear_combination key

theorem root_form (h : Ex G a) {l : K} (hl : l ≠ 0)
    (r : l ∈ (DefectTwoTrace.mat G ℚ (a + 1)).charpoly.aroots K) :
    ∃ (L : ℕ) (z : K), 1 ≤ L ∧ L ≤ n ∧ IsPrimitiveRoot z L ∧
      l ^ 2 * z = (4 * (a + 1 : ℕ) - 3) * z - 4 * (z ^ 2 + 1) := by
  have r' : (DefectTwoTrace.mat G K (a + 1)).charpoly.eval l = 0 := by
    rw [← DefectTwoTrace.map_mat K, charpoly_map]
    exact (mem_roots'.mp r).2
  rw [eval_charpoly] at r'
  obtain ⟨v, v0, hv⟩ := exists_mulVec_eq_zero_iff.mpr r'
  have e : DefectTwoTrace.mat G K (a + 1) *ᵥ v = l • v := by
    rw [sub_mulVec, sub_eq_zero] at hv
    rw [← hv]
    ext u
    simp [Matrix.scalar_apply, mulVec_diagonal]
  obtain ⟨u, hu⟩ := Function.ne_iff.mp v0
  set t : K := ((4 * (a + 1 : ℕ) - 3) - l ^ 2) / 4 with ht
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (discrim 1 (-t) 1) (n := 2) two_pos
  obtain ⟨z, hz⟩ := exists_quadratic_eq_zero (one_ne_zero) ⟨s, by rw [← hs, sq]⟩
  have hz' : t * z = z ^ 2 + 1 := by linear_combination -hz
  obtain ⟨m, m1, m2, m3⟩ := DefectTwoCycle.pow_eq_one_of_eigen (two h) (eigen h hl e) hz' hu
  rw [Fintype.card_fin] at m2
  refine ⟨orderOf z, z, orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨m, m1, m3⟩),
    (orderOf_le_of_pow_eq_one m1 m3).trans m2, IsPrimitiveRoot.orderOf z, ?_⟩
  rw [ht] at hz'
  linear_combination -4 * hz'

theorem core (h : Ex G a) {c keep : ℕ} {data : List (ℕ × ℕ)} (hcd : c + 3 = 4 * (a + 1))
    (hc : CageFiveCert.chk c keep 1 data = true) (hlen : data.length = (a + 1) ^ 2 + 3)
    (S : Finset K) (hS : ∀ x ∈ S, -x ∉ S) (hj : ∀ x ∈ S, ∀ y ∈ S, IsConjRoot ℚ x y)
    (hk : 0 < keep → ∀ l z : K, IsPrimitiveRoot z keep → l ^ 2 * z = c * z - 4 * (z ^ 2 + 1) →
      l ∈ S ∨ -l ∈ S) :
    ∃ m : ℤ, (n : K) - (2 * (a + 1 : ℕ) + 1) = m * ∑ x ∈ S, x := by
  classical
  have cd : (4 * (a + 1 : ℕ) - 3 : K) = c := by
    have : ((c + 3 : ℕ) : K) = ((4 * (a + 1) : ℕ) : K) := by rw [hcd]
    push_cast at this ⊢
    linear_combination -this
  have sr : ((DefectTwoTrace.mat G ℚ (a + 1)).charpoly.aroots K).sum = n - (2 * (a + 1 : ℕ) + 1) := by
    rw [aroots, ← charpoly_map, ← trace_eq_sum_roots_charpoly, DefectTwoTrace.map_mat, trace_mat h]
  rw [← sr]
  refine DefectTwoConj.sum_eq _ S hS hj fun l hl l0 => ?_
  obtain ⟨L, z, L1, LN, hz, e⟩ := root_form h l0 hl
  rw [cd] at e
  by_cases q : L = keep
  · subst q
    exact .inr (hk L1 l z hz e)
  · obtain ⟨p, w, hw⟩ := CageFiveCert.chk_spec data 1 hc (L - 1) (by have := h.ord; omega) (by omega)
    rw [show 1 + (L - 1) = L by omega] at hw
    exact conj_or _ L1 hw hz e

theorem core_int (h : Ex G a) {c keep : ℕ} {data : List (ℕ × ℕ)} (hcd : c + 3 = 4 * (a + 1))
    (hc : CageFiveCert.chk c keep 1 data = true) (hlen : data.length = (a + 1) ^ 2 + 3)
    (s : ℕ) (s0 : 0 < s)
    (hk : ∀ l z : K, IsPrimitiveRoot z keep → l ^ 2 * z = c * z - 4 * (z ^ 2 + 1) →
      l ^ 2 = (s : K) ^ 2) : ∃ m : ℤ, (n : ℤ) - (2 * (a + 1 : ℕ) + 1) = m * s := by
  have s1 : (s : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨m, hm⟩ := core h hcd hc hlen {(s : K)}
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

end Graph

/-! ### The remaining cycle lengths: `DefectTwoFinal` with `-c` and `(il)²` in place of `c` and `l²` -/

theorem flip {l z c : K} (e : l ^ 2 * z = c * z - 4 * (z ^ 2 + 1)) :
    ∃ i : K, i ^ 2 = -1 ∧ (i * l) ^ 2 * z = -c * z + 4 * (z ^ 2 + 1) := by
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) (n := 2) two_pos
  exact ⟨i, hi, by rw [mul_pow, hi]; linear_combination -e⟩

theorem no_10 {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (h : Ex G 9) : False := by
  have o := h.ord
  obtain ⟨m, hm⟩ := core h rfl CageFiveCert.chk10 CageFiveCert.len10 ∅ (by simp) (by simp)
    (fun h => absurd h (lt_irrefl 0))
  rw [sum_empty, mul_zero] at hm
  have hm' : (n : ℤ) - (2 * (9 + 1 : ℕ) + 1) = 0 := by exact_mod_cast hm
  omega

theorem no_11 {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (h : Ex G 10) : False := by
  have o := h.ord
  obtain ⟨m, hm⟩ := core_int h rfl CageFiveCert.chk11 CageFiveCert.len11 7 (by norm_num)
    fun l z hz e => by
      obtain ⟨i, hi, e'⟩ := flip e
      have := DefectTwoFinal.two hz e'
      rw [mul_pow, hi] at this
      push_cast at this ⊢
      linear_combination -this
  omega

theorem no_12 {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (h : Ex G 11) : False := by
  have o := h.ord
  obtain ⟨m, hm⟩ := core_int h rfl CageFiveCert.chk12 CageFiveCert.len12 7 (by norm_num)
    fun l z hz e => by
      obtain ⟨i, hi, e'⟩ := flip e
      have := DefectTwoFinal.three hz e'
      rw [mul_pow, hi] at this
      push_cast at this ⊢
      linear_combination -this
  omega

theorem no_13 {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (h : Ex G 12) : False := by
  have o := h.ord
  obtain ⟨m, hm⟩ := core_int h rfl CageFiveCert.chk13 CageFiveCert.len13 7 (by norm_num)
    fun l z hz e => by
      obtain ⟨i, hi, e'⟩ := flip e
      have := DefectTwoFinal.four hz e'
      rw [mul_pow, hi] at this
      push_cast at this ⊢
      linear_combination -this
  omega

theorem no_15 {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (h : Ex G 14) : False := by
  have o := h.ord
  obtain ⟨m, hm⟩ := core_int h rfl CageFiveCert.chk15 CageFiveCert.len15 7 (by norm_num)
    fun l z hz e => by
      obtain ⟨i, hi, e'⟩ := flip e
      have := DefectTwoFinal.one hz e'
      rw [mul_pow, hi] at this
      push_cast at this ⊢
      linear_combination -this
  omega

theorem no_19 {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (h : Ex G 18) : False := by
  have o := h.ord
  obtain ⟨m, hm⟩ := core_int h rfl CageFiveCert.chk19 CageFiveCert.len19 9 (by norm_num)
    fun l z hz e => by
      obtain ⟨i, hi, e'⟩ := flip e
      have := DefectTwoFinal.two hz e'
      rw [mul_pow, hi] at this
      push_cast at this ⊢
      linear_combination -this
  omega

/-- Degree 17: `z` has order 18, and `±l` is a root of `x³ - 9x² - 57x + 521`. -/
theorem no_17 {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (h : Ex G 16) : False := by
  classical
  have o := h.ord
  have hm : ∀ x : K, x ∈ (DefectTwoFinal.cub.aroots K).toFinset ↔
      x ^ 3 - 9 * x ^ 2 - 57 * x + 521 = 0 := fun x => by
    rw [Multiset.mem_toFinset, DefectTwoFinal.mem_cub]
  have min : ∀ x : K, x ^ 3 - 9 * x ^ 2 - 57 * x + 521 = 0 → DefectTwoFinal.cub = minpoly ℚ x :=
    fun x hx => minpoly.eq_of_irreducible_of_monic DefectTwoFinal.cub_irr
      (by rw [DefectTwoFinal.aeval_cub]; exact hx) DefectTwoFinal.cub_monic
  have sum9 : ∑ x ∈ (DefectTwoFinal.cub.aroots K).toFinset, x = 9 := by
    have nd : (DefectTwoFinal.cub.aroots K).Nodup :=
      nodup_aroots_iff_of_splits DefectTwoFinal.cub_monic.ne_zero (IsAlgClosed.splits _) |>.mpr
        DefectTwoFinal.cub_irr.separable
    have : ∑ x ∈ (DefectTwoFinal.cub.aroots K).toFinset, x = (DefectTwoFinal.cub.aroots K).sum := by
      rw [Finset.sum, Multiset.toFinset_val, nd.dedup, Multiset.map_id']
    have co : DefectTwoFinal.cub.coeff 2 = -9 := by
      simp [DefectTwoFinal.cub, coeff_X, coeff_X_pow, coeff_ofNat_mul]
    have nc := (IsAlgClosed.splits
      (DefectTwoFinal.cub.map (algebraMap ℚ K))).nextCoeff_eq_neg_sum_roots_of_monic
      (DefectTwoFinal.cub_monic.map _)
    rw [nextCoeff_of_natDegree_pos
      (by rw [DefectTwoFinal.cub_monic.natDegree_map, DefectTwoFinal.cub_deg]; norm_num),
      DefectTwoFinal.cub_monic.natDegree_map, DefectTwoFinal.cub_deg, coeff_map,
      show 3 - 1 = 2 from rfl, co] at nc
    rw [this, aroots]
    simp only [map_neg, map_ofNat] at nc
    linear_combination nc
  obtain ⟨m, e⟩ := core h rfl CageFiveCert.chk17 CageFiveCert.len17
    (DefectTwoFinal.cub.aroots K).toFinset
    (fun x hx hn => by
      rw [hm] at hx hn
      have a : 9 * x ^ 2 = 521 := by linear_combination -(hx + hn) / 2
      have b : x * (x ^ 2 - 57) = 0 := by linear_combination (hx - hn) / 2
      rcases mul_eq_zero.mp b with q | q
      · rw [q] at a; norm_num at a
      · have : (9 * 57 : K) = 521 := by linear_combination a - 9 * q
        norm_num at this)
    (fun x hx y hy => (min x ((hm x).mp hx)).symm.trans (min y ((hm y).mp hy)))
    (fun _ l z hz e => by
      have z0 : z ≠ 0 := hz.ne_zero (by norm_num)
      have g := (hz.pow (by norm_num) (show 18 = 9 * 2 by norm_num)).eq_neg_one_of_two_right
      have g3 : z ^ 3 + 1 ≠ 0 := fun q => hz.pow_ne_one_of_pos_of_lt (l := 6) (by norm_num)
        (by norm_num) (by linear_combination (z ^ 3 - 1) * q)
      have g6 : z ^ 6 - z ^ 3 + 1 = 0 := by
        refine (mul_eq_zero.mp (?_ : (z ^ 3 + 1) * (z ^ 6 - z ^ 3 + 1) = 0)).resolve_left g3
        linear_combination g
      obtain ⟨x, hx⟩ : ∃ x, x * z = -(z ^ 2 + 1) := ⟨-(z ^ 2 + 1) / z, div_mul_cancel₀ _ z0⟩
      have cx : x ^ 3 - 3 * x + 1 = 0 := by
        refine (mul_eq_zero.mp (?_ : (x ^ 3 - 3 * x + 1) * z ^ 3 = 0)).resolve_right (pow_ne_zero 3 z0)
        linear_combination -g6 + ((x * z) ^ 2 - x * z * (z ^ 2 + 1) + (z ^ 2 + 1) ^ 2 - 3 * z ^ 2) * hx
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
  rw [sum9] at e
  have e' : (n : ℤ) - (2 * (16 + 1 : ℕ) + 1) = m * 9 := by exact_mod_cast e
  omega

/-! ### From orders to lower bounds -/

theorem lower (a u : ℕ) (ha : 2 ≤ a)
    (upper : DegreeDiameter.UpperBound (a + 1) 2 u) (strict : u < (a + 1) ^ 2 + 1)
    (no : ∀ n (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], Ex G a → False) :
    Cage.LowerBound (a + 1) 5 ((a + 1) ^ 2 + 4) := by
  intro n hn G hG
  classical
  by_cases h1 : n < (a + 1) ^ 2 + 1 + 1
  · exact CageMooreDiameter.lower_of_diameter (k := 2) (m := (a + 1) ^ 2 + 1)
      (by simp only [sum_range_succ, sum_range_zero, Nat.add_sub_cancel]; ring) upper strict n h1 G hG
  by_cases h2 : n = (a + 1) ^ 2 + 2
  · exact CageBrown.no_excess_one (by omega) h2 G hG
  · refine no n G ⟨fun i => ?_, hG.2, by omega⟩
    rw [← hG.1 i, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_neighborSet_eq_degree]

public theorem lower_10_5 : Cage.LowerBound 10 5 104 :=
  lower 9 _ (by norm_num) DegreeDiameterSmallDefect.upper_10_two (by norm_num) fun _ _ _ => no_10

public theorem lower_11_5 : Cage.LowerBound 11 5 126 :=
  CageMooreDiameter.round_odd (by decide) (by decide) <|
    lower 10 _ (by norm_num) DegreeDiameterSmallDefect.upper_11_two (by norm_num) fun _ _ _ => no_11

public theorem lower_12_5 : Cage.LowerBound 12 5 148 :=
  lower 11 _ (by norm_num) DegreeDiameterSmallDefect.upper_12_two (by norm_num) fun _ _ _ => no_12

public theorem lower_13_5 : Cage.LowerBound 13 5 174 :=
  CageMooreDiameter.round_odd (by decide) (by decide) <|
    lower 12 _ (by norm_num) DegreeDiameterSmallDefect.upper_13_two (by norm_num) fun _ _ _ => no_13

public theorem lower_15_5 : Cage.LowerBound 15 5 230 :=
  CageMooreDiameter.round_odd (by decide) (by decide) <|
    lower 14 _ (by norm_num) DegreeDiameterSmallDefect.upper_15_two (by norm_num) fun _ _ _ => no_15

public theorem lower_17_5 : Cage.LowerBound 17 5 294 :=
  CageMooreDiameter.round_odd (by decide) (by decide) <|
    lower 16 _ (by norm_num) DegreeDiameterSmallDefect.upper_17_two (by norm_num) fun _ _ _ => no_17

public theorem lower_19_5 : Cage.LowerBound 19 5 366 :=
  CageMooreDiameter.round_odd (by decide) (by decide) <|
    lower 18 _ (by norm_num) DegreeDiameterModFive.upper_19_2 (by norm_num) fun _ _ _ => no_19

end LeapsInBounds.Proofs.CageFiveTwo
