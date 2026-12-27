module

public import Mathlib.FieldTheory.Minpoly.IsConjRoot
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.RingTheory.Adjoin.PowerBasis
import Mathlib.Tactic

/-!
# Conjugate roots cancel in a trace

If `l² = c + 4(z + 1/z)` with `z` a primitive `L`-th root of unity, and `c + 4(z + 1/z)` is a
non-residue modulo a prime `p` for some `z` of order `L` modulo `p`, then `l` is not in `ℚ(z)`, so
`l` and `-l` are conjugate and have the same multiplicity in every rational polynomial.
-/

@[expose] public section

open Polynomial IntermediateField Finset

namespace LeapsInBounds.Proofs.DefectTwoConj

/-- A prime certificate shows that l is not in Q(zeta). -/
theorem notMem_of_cert {K : Type*} [Field K] [CharZero K] {L p : ℕ} [NeZero L] [Fact p.Prime]
    {z : ZMod p} (hz : IsPrimitiveRoot z L) {c : ℤ}
    (hns : ∀ y : ZMod p, y ^ 2 * z ≠ c * z + 4 * (z ^ 2 + 1))
    {ζ l : K} (hζ : IsPrimitiveRoot ζ L) (hl : l ^ 2 * ζ = c * ζ + 4 * (ζ ^ 2 + 1)) :
    l ∉ ℚ⟮ζ⟯ := by
  intro mem
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  let ζ' : ℚ⟮ζ⟯ := ⟨ζ, mem_adjoin_simple_self ℚ ζ⟩
  let l' : ℚ⟮ζ⟯ := ⟨l, mem⟩
  have hζ' : IsPrimitiveRoot ζ' L := IsPrimitiveRoot.of_map_of_injective
    (f := algebraMap ℚ⟮ζ⟯ K) hζ (algebraMap ℚ⟮ζ⟯ K).injective
  have e : l' ^ 2 * ζ' = c * ζ' + 4 * (ζ' ^ 2 + 1) := Subtype.ext (by push_cast; exact hl)
  have : IsCyclotomicExtension {L} ℚ ℚ⟮ζ⟯ := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have iz : IsIntegral ℤ ζ' := hζ'.isIntegral hL
  have inv : ζ' * ζ' ^ (L - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel hL, hζ'.pow_eq_one]
  have il : IsIntegral ℤ l' := by
    refine IsIntegral.of_pow (n := 2) two_pos ?_
    have : l' ^ 2 = algebraMap ℤ ℚ⟮ζ⟯ c + algebraMap ℤ ℚ⟮ζ⟯ 4 * (ζ' + ζ' ^ (L - 1)) := by
      rw [eq_intCast, eq_intCast]
      push_cast
      linear_combination ζ' ^ (L - 1) * e + (-l' ^ 2 + c + 4 * ζ') * inv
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
  have rel : y ^ 2 * pb.gen = c * pb.gen + 4 * (pb.gen ^ 2 + 1) := by
    apply IsIntegralClosure.algebraMap_injective (Algebra.adjoin ℤ {ζ'}) ℤ ℚ⟮ζ⟯
    simp only [map_mul, map_add, map_pow, map_intCast, map_ofNat, map_one, g, hy]
    exact e
  refine hns (f y) ?_
  have := congrArg f rel
  simpa only [map_mul, map_add, map_pow, map_intCast, map_ofNat, map_one, fg] using this

/-- `l` outside F with l^2 in F gives l and -l conjugate over Q. -/
theorem conj_neg {K : Type*} [Field K] [CharZero K] (F : IntermediateField ℚ K) {l : K}
    (hi : IsIntegral ℚ l) (h : l ∉ F) (h2 : l ^ 2 ∈ F) : IsConjRoot ℚ l (-l) := by
  have iF : IsIntegral F l := hi.tower_top
  have dv : minpoly F l ∣ X ^ 2 - C (⟨l ^ 2, h2⟩ : F) := minpoly.dvd _ _ (by simp)
  have mo : (X ^ 2 - C (⟨l ^ 2, h2⟩ : F)).Monic := monic_X_pow_sub_C _ two_ne_zero
  have two : 2 ≤ (minpoly F l).natDegree := by
    rw [minpoly.two_le_natDegree_iff iF]
    rintro ⟨x, hx⟩
    exact h (hx ▸ x.2)
  have eq : minpoly F l = X ^ 2 - C (⟨l ^ 2, h2⟩ : F) :=
    (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic iF) mo dv
      (by rw [natDegree_X_pow_sub_C]; exact two)).symm
  refine IsConjRoot.of_isScalarTower (K := ℚ) (L := F) hi ?_
  exact isConjRoot_of_aeval_eq_zero iF (by rw [eq]; simp)

/-- Conjugate roots of a rational polynomial have the same multiplicity. -/
theorem count_conj [DecidableEq (AlgebraicClosure ℚ)] (P : ℚ[X]) {x y : AlgebraicClosure ℚ}
    (h : IsConjRoot ℚ x y) :
    (P.aroots (AlgebraicClosure ℚ)).count x = (P.aroots (AlgebraicClosure ℚ)).count y := by
  obtain ⟨σ, hσ⟩ := h.symm.exists_algEquiv
  let τ : AlgebraicClosure ℚ →+* AlgebraicClosure ℚ := σ
  have m : (P.map (algebraMap ℚ (AlgebraicClosure ℚ))).map τ = P.map (algebraMap ℚ _) := by
    rw [Polynomial.map_map]; congr 1; exact Subsingleton.elim _ _
  have hτ : τ x = y := hσ
  rw [aroots, count_roots, count_roots, eq_rootMultiplicity_map (f := τ) τ.injective x, m, hτ]

/-- If every nonzero root is conjugate to its negative, or is up to sign in a set `S` of conjugate
elements, then the sum of the roots is a multiple of the sum of `S`. -/
theorem sum_eq [DecidableEq (AlgebraicClosure ℚ)] (P : ℚ[X]) (S : Finset (AlgebraicClosure ℚ))
    (hS : ∀ x ∈ S, -x ∉ S) (hc : ∀ x ∈ S, ∀ y ∈ S, IsConjRoot ℚ x y)
    (hP : ∀ x ∈ P.aroots (AlgebraicClosure ℚ), x ≠ 0 → IsConjRoot ℚ x (-x) ∨ x ∈ S ∨ -x ∈ S) :
    ∃ m : ℤ, (P.aroots (AlgebraicClosure ℚ)).sum = m * ∑ x ∈ S, x := by
  set s := P.aroots (AlgebraicClosure ℚ) with hs
  have cn : ∀ x y, IsConjRoot ℚ x y → s.count x = s.count y := fun x y h => count_conj P h
  let N : Finset (AlgebraicClosure ℚ) := S.image Neg.neg
  have mN : ∀ x, x ∈ N ↔ -x ∈ S := fun x => by
    simp only [N, mem_image]
    exact ⟨by rintro ⟨y, hy, rfl⟩; rwa [neg_neg], fun h => ⟨-x, h, neg_neg x⟩⟩
  let T := s.toFinset ∪ s.toFinset.image Neg.neg ∪ (S ∪ N)
  have mT : ∀ x, x ∈ T → -x ∈ T := fun x => by
    simp only [T, mem_union, mN, mem_image, Multiset.mem_toFinset, neg_neg]
    rintro ((h | ⟨y, hy, rfl⟩) | (h | h))
    · exact .inl (.inr ⟨x, h, rfl⟩)
    · exact .inl (.inl (by rwa [neg_neg]))
    · exact .inr (.inr h)
    · exact .inr (.inl h)
  let w : AlgebraicClosure ℚ → AlgebraicClosure ℚ := fun x => ((s.count x : ℤ) - s.count (-x) : ℤ) * x
  have a1 : s.sum = ∑ x ∈ T, (s.count x : AlgebraicClosure ℚ) * x := by
    rw [Finset.sum_multiset_count_of_subset s T fun x hx => by
      simp only [T, mem_union]; exact .inl (.inl hx)]
    simp only [nsmul_eq_mul]
  have a2 : ∑ x ∈ T, (s.count x : AlgebraicClosure ℚ) * x = ∑ x ∈ T, (s.count (-x) : AlgebraicClosure ℚ) * -x :=
    (Finset.sum_nbij' (fun x => -x) (fun x => -x) mT mT (by simp) (by simp) (by simp)).symm
  have a3 : 2 * s.sum = ∑ x ∈ T, w x := by
    rw [two_mul]
    nth_rw 2 [a1]
    rw [a2, a1, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    simp only [w]; push_cast; ring
  have a4 : ∑ x ∈ T, w x = ∑ x ∈ S ∪ N, w x := by
    refine (sum_subset subset_union_right fun x _ hx => ?_).symm
    rw [mem_union, mN, not_or] at hx
    simp only [w]
    by_cases x0 : x = 0
    · rw [x0, mul_zero]
    have eq : s.count x = s.count (-x) := by
      by_cases h : x ∈ s
      · rcases hP x h x0 with q | q | q
        · exact cn _ _ q
        · exact absurd q hx.1
        · exact absurd q hx.2
      · by_cases h' : -x ∈ s
        · rcases hP (-x) h' (neg_ne_zero.mpr x0) with q | q | q
          · rw [neg_neg] at q; exact (cn _ _ q).symm
          · exact absurd q hx.2
          · rw [neg_neg] at q; exact absurd q hx.1
        · rw [Multiset.count_eq_zero_of_notMem h, Multiset.count_eq_zero_of_notMem h']
    rw [eq, sub_self, Int.cast_zero, zero_mul]
  have dj : Disjoint S N := disjoint_left.mpr fun x hx hn => hS x hx ((mN x).mp hn)
  have a5 : ∑ x ∈ N, w x = ∑ x ∈ S, w x := by
    rw [sum_image fun x _ y _ h => neg_injective h]
    refine sum_congr rfl fun x _ => ?_
    simp only [w, neg_neg]; push_cast; ring
  rcases S.eq_empty_or_nonempty with e | ⟨y, hy⟩
  · refine ⟨0, ?_⟩
    have : 2 * s.sum = 0 := by rw [a3, a4, sum_union dj, a5, e]; simp
    rw [Int.cast_zero, zero_mul]
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero
  · refine ⟨(s.count y : ℤ) - s.count (-y), ?_⟩
    have c : ∑ x ∈ S, w x = (((s.count y : ℤ) - s.count (-y) : ℤ) : AlgebraicClosure ℚ) * ∑ x ∈ S, x := by
      rw [mul_sum]
      refine sum_congr rfl fun x hx => ?_
      simp only [w]
      rw [cn x y (hc x hx y hy), cn (-x) (-y) (hc x hx y hy).neg]
    have : 2 * s.sum = 2 * ((((s.count y : ℤ) - s.count (-y) : ℤ) : AlgebraicClosure ℚ) * ∑ x ∈ S, x) := by
      rw [a3, a4, sum_union dj, a5, c, two_mul]
    exact mul_left_cancel₀ two_ne_zero this

end LeapsInBounds.Proofs.DefectTwoConj
