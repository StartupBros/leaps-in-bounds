module

public import Mathlib.FieldTheory.Minpoly.IsConjRoot
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.FieldTheory.KummerPolynomial
public import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Tactic

/-!
# The spectral obstruction for the five-regular cage of girth five

The eigenvalues of the two-regular outlier graph come from roots of
unity. For an eigenvalue `z + z⁻¹`, the discriminant of the adjacency
quadratic is `(4-z)(4-z⁻¹)`. Its norm in the maximal real subfield
is the integer `Φₘ(4)` for a primitive root of order `m > 2`.
-/

namespace LeapsInBounds.Proofs.CageWegnerSpectrum

open Polynomial IntermediateField Algebra
open scoped IntermediateField

private lemma norm_four_sub {L : Type*} [Field L] [CharZero L] {z : L}
    {m : ℕ} (hm : 0 < m) (prim : IsPrimitiveRoot z m)
    (gen : ℚ⟮z⟯ = ⊤) : Algebra.norm ℚ (4-z) = (cyclotomic m ℚ).eval 4 := by
  classical
  have int : IsIntegral ℚ z := (prim.isIntegral hm).tower_top
  let b := PowerBasis.ofAdjoinSimpleEqTop int gen
  have bz : b.gen=z := PowerBasis.ofAdjoinSimpleEqTop_gen int gen
  rw [cyclotomic_eq_minpoly_rat prim hm,←bz,←charpoly_leftMulMatrix b,
    Matrix.eval_charpoly,Algebra.norm_eq_matrix_det b.basis,map_sub]
  congr 2
  simp only [map_ofNat]

private lemma generates_inv {L : Type*} [Field L] [CharZero L] {z : L}
    (gen : ℚ⟮z⟯ = ⊤) : ℚ⟮z⁻¹⟯=⊤ := by
  rw [←top_le_iff,←gen,adjoin_simple_le_iff]
  simpa using (ℚ⟮z⁻¹⟯).inv_mem (mem_adjoin_simple_self ℚ z⁻¹)

/-- In an extension of degree two, the absolute norm of an element
from the subfield is a rational square. -/
private lemma norm_square {L : Type*} [Field L] [CharZero L] [FiniteDimensional ℚ L]
    (F : IntermediateField ℚ L) (dim : Module.finrank F L = 2) (x : F) :
    IsSquare (Algebra.norm ℚ (x : L)) := by
  let b := Module.Free.chooseBasis F L
  change IsSquare (Algebra.norm ℚ (algebraMap F L x))
  rw [←Algebra.norm_norm (S := F),Algebra.norm_algebraMap_of_basis b]
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex F L) = 2 := by
    rw [← Module.finrank_eq_card_basis b,dim]
  rw [hcard,map_pow,pow_two]
  exact ⟨_,rfl⟩

private lemma real_degree {L : Type*} [Field L] [CharZero L] [FiniteDimensional ℚ L]
    {z : L} {m : ℕ} (hm : 2<m) (prim : IsPrimitiveRoot z m) (gen : ℚ⟮z⟯=⊤) :
    Module.finrank (ℚ⟮z+z⁻¹⟯) L = 2 := by
  classical
  let F := ℚ⟮z+z⁻¹⟯
  let b := PowerBasis.ofAdjoinSimpleEqTop (IsIntegral.of_finite ℚ z) gen
  have bz : b.gen=z := PowerBasis.ofAdjoinSimpleEqTop_gen _ _
  have roots : minpoly ℚ z = minpoly ℚ z⁻¹ := by
    rw [←cyclotomic_eq_minpoly_rat prim (by omega),←cyclotomic_eq_minpoly_rat prim.inv (by omega)]
  have root : aeval z⁻¹ (minpoly ℚ b.gen)=0 := by rw [bz,roots,minpoly.aeval]
  let σ := b.lift z⁻¹ root
  have swap : σ z=z⁻¹ := by conv_lhs => rw [←bz]; exact b.lift_gen _ root
  have fixed (v : L) (hv : v∈F) : σ v=v := by
    induction hv using IntermediateField.adjoin_induction with
    | mem x hx => obtain rfl : x = z+z⁻¹ := hx; simp [swap,add_comm]
    | algebraMap x => exact σ.commutes x
    | add x y _ _ hx hy => simp [hx,hy]
    | inv x _ hx => simp [hx]
    | mul x y _ _ hx hy => simp [hx,hy]
  have outside : z∉F := by
    intro hz
    have self := swap.symm.trans (fixed z hz)
    have square : z^2=1 := by
      rw [pow_two]; exact (congrArg (fun u => u*z) self.symm).trans (inv_mul_cancel₀ (prim.ne_zero (by omega)))
    have := prim.dvd_of_pow_eq_one 2 square
    have := Nat.le_of_dvd (by decide : 0<2) this
    omega
  have topF : F⟮z⟯=⊤ := adjoin_eq_top_of_adjoin_eq_top ℚ gen
  let mu : F := ⟨z+z⁻¹,mem_adjoin_simple_self _ _⟩
  let poly : F[X] := X^2-C mu*X+1
  have monic : poly.Monic := by dsimp [poly]; monicity!
  have van : aeval z poly=0 := by
    change aeval z (X^2-C mu*X+1) = 0
    simp only [map_add,map_sub,map_mul,map_pow,aeval_X,aeval_C,map_one]
    change z^2-(z+z⁻¹)*z+1=0
    field_simp [prim.ne_zero (by omega)]
    ring
  have dh := Polynomial.natDegree_le_of_dvd (minpoly.dvd F z van) monic.ne_zero
  have db : poly.natDegree ≤ 2 := by dsimp [poly]; compute_degree
  have rk := IntermediateField.adjoin.finrank (IsIntegral.of_finite F z)
  have no_one : (minpoly F z).natDegree ≠ 1 := by
    intro eq
    have bot := finrank_eq_one_iff.mp (rk.trans eq)
    have mem : z ∈ (⊥ : IntermediateField F L) := bot ▸ mem_adjoin_simple_self F z
    obtain ⟨w,hw⟩ := mem
    exact outside (hw ▸ w.property)
  rw [topF,IntermediateField.finrank_top'] at rk
  have pos := Module.finrank_pos (R := F) (M := L)
  change Module.finrank F L = 2
  omega

private lemma no_real_square {L : Type*} [Field L] [CharZero L] [FiniteDimensional ℚ L]
    {z : L} {m : ℕ} (hm : 2<m) (prim : IsPrimitiveRoot z m) (gen : ℚ⟮z⟯=⊤)
    (pos : 0 < (cyclotomic m ℚ).eval 4) (nosq : ¬IsSquare ((cyclotomic m ℚ).eval 4))
    (x : ℚ⟮z+z⁻¹⟯) : (x : L)^2 ≠ 17-4*(z+z⁻¹) := by
  intro eq
  have product : (x : L)^2=(4-z)*(4-z⁻¹) := by
    rw [eq]; field_simp [prim.ne_zero (by omega)]; ring
  have norm := congrArg (Algebra.norm ℚ) product
  rw [map_pow,map_mul,norm_four_sub (by omega) prim gen,
    norm_four_sub (by omega) prim.inv (generates_inv gen),←pow_two] at norm
  obtain ⟨r,rr⟩ := norm_square _ (real_degree hm prim gen) x
  apply nosq
  exact ⟨r,by nlinarith only [norm,rr,pos,sq_nonneg r]⟩

private def values : List ℕ := [
  0, 3, 5, 21, 17, 341,
  13, 5461, 257, 4161, 205, 1398101,
  241, 22369621, 3277, 49981, 65537, 5726623061,
  4033, 91625968981, 61681, 12783421, 838861, 23456248059221,
  65281, 1100586419201, 13421773, 68719738881, 15790321, 96076792050570581,
  80581, 1537228672809129301, 4294967297, 837723344701, 3435973837, 211325490770941,
  16773121, 6296488643826193618261, 54975581389, 214457128308541, 4278255361, 1611901092819505566274901,
  20647621, 25790417485112089060398421, 1034834473201, 277077987426241, 14073748835533, 6602346876188694799461995861,
  4294901761, 19343993777516776559493121, 1098438933505, 14054662152215842621, 264917625139441, 27043212804868893898596335048021,
  68719214593, 907580890347035060859901, 280379743338241]

private def value (i : ℕ) := values[i]?.getD 0

private lemma cyclo_value {m : ℕ} (hm : 0<m) (lim : m≤56) :
    (cyclotomic m ℚ).eval 4 = (value m : ℚ) := by
  have rows : ∀ (i : Fin 57), (0 < i.val) →
      (∏ j ∈ i.val.divisors, value j)+1 = 4^i.val := by decide +kernel
  have nonzero : ∀ (i : Fin 57), (0 < i.val) → 0<value i.val := by decide +kernel
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have four := congrArg (Polynomial.eval (4 : ℚ)) (prod_cyclotomic_eq_X_pow_sub_one hm ℚ)
    simp only [eval_prod,eval_sub,eval_pow,eval_X,eval_one] at four
    have row : (∏ j ∈ m.divisors,(value j : ℚ))+1 = 4^m := by
      exact_mod_cast rows ⟨m,by omega⟩ hm
    rw [←Nat.cons_self_properDivisors hm.ne',Finset.prod_cons] at four row
    have same := Finset.prod_congr (s₁ := m.properDivisors) rfl fun j hj =>
      ih j (Nat.mem_properDivisors.mp hj).2 (Nat.pos_of_mem_properDivisors hj) (by have := (Nat.mem_properDivisors.mp hj).2; omega)
    rw [same] at four
    have nz : 0 < ∏ j ∈ m.properDivisors,(value j : ℚ) := by
      apply Finset.prod_pos
      intro j hj
      exact_mod_cast nonzero ⟨j,by have := (Nat.mem_properDivisors.mp hj).2; omega⟩ (Nat.pos_of_mem_properDivisors hj)
    exact mul_right_cancel₀ nz.ne' (by linarith)

private lemma checked_nonsquare {m : ℕ} (hm : 2<m) (lim : m≤56) :
    0 < (cyclotomic m ℚ).eval 4 ∧ ¬ IsSquare ((cyclotomic m ℚ).eval 4) := by
  have check : ∀ (i : Fin 57), (2 < i.val) → 0<value i.val ∧ ¬ IsSquare (value i.val) := by decide +kernel
  obtain ⟨pos,ne⟩ := check ⟨m,by omega⟩ hm
  rw [cyclo_value (by omega) lim]
  exact ⟨by exact_mod_cast pos,fun sq => ne (Rat.isSquare_natCast_iff.mp sq)⟩

/-- Nonexceptional roots of the adjacency quadratic occur in opposite
rational conjugate pairs when the outlier graph has at most 56 darts. -/
public theorem opposite_conjugate {z x : ℂ} {m : ℕ} (hm : 2<m) (lim : m≤56)
    (prim : IsPrimitiveRoot z m) (int : IsIntegral ℚ x)
    (eq : x^2=17-4*(z+z⁻¹)) : IsConjRoot ℚ x (-x) := by
  classical
  let L := ℚ⟮z⟯
  let Z : L := AdjoinSimple.gen ℚ z
  have intZ : IsIntegral ℚ z := (prim.isIntegral (by omega)).tower_top
  let : FiniteDimensional ℚ L := IntermediateField.adjoin.finiteDimensional intZ
  let b := IntermediateField.adjoin.powerBasis intZ
  have bz : b.gen=Z := rfl
  have gen : ℚ⟮Z⟯=⊤ := by
    apply top_unique; intro a _
    have sub : Algebra.adjoin ℚ {Z} ≤ (ℚ⟮Z⟯).toSubalgebra :=
      Algebra.adjoin_le fun _ h => IntermediateField.subset_adjoin _ _ h
    apply sub
    rw [←bz,b.adjoin_gen_eq_top]; trivial
  have hZ : IsPrimitiveRoot Z m :=
    IsPrimitiveRoot.of_map_of_injective (f := L.val) (by exact prim) L.val.injective
  let F := ℚ⟮Z+Z⁻¹⟯
  let K := ℚ⟮z+z⁻¹⟯
  have inc : K ≤ F.map L.val := by
    apply adjoin_simple_le_iff.mpr
    exact ⟨Z+Z⁻¹,mem_adjoin_simple_self _ _,rfl⟩
  let mu : K := AdjoinSimple.gen ℚ (z+z⁻¹)
  let a : K := 17-4*mu
  have no (u : K) : u^2 ≠ a := by
    intro sq
    obtain ⟨w,hw,ew⟩ := inc u.property
    obtain ⟨pos,ns⟩ := checked_nonsquare hm lim
    apply no_real_square hm hZ gen pos ns ⟨w,hw⟩
    apply L.val.injective
    change ((w : ℂ)^2) = 17-4*(z+z⁻¹)
    change (w : ℂ) = (u : ℂ) at ew
    rw [ew]; exact congrArg (fun y : K => (y : ℂ)) sq
  have irr := irreducible_X_pow_sub_C_of_prime Nat.prime_two no
  have val : aeval x (X^2-C a) = 0 := by
    simp only [map_sub,map_pow,aeval_X,aeval_C]; exact sub_eq_zero.mpr eq
  have mon : (X^2-C a).Monic := monic_X_pow_sub_C _ (by decide)
  have minimal := minpoly.eq_of_irreducible_of_monic irr val mon
  apply IsConjRoot.of_isScalarTower (L := K) int
  rw [isConjRoot_iff_aeval_eq_zero int.tower_top]
  rw [←minimal]
  simp only [map_sub,map_pow,aeval_X,aeval_C,neg_sq]
  exact sub_eq_zero.mpr eq

end LeapsInBounds.Proofs.CageWegnerSpectrum
