module
public import LeapsInBounds.Proofs.OutsideBlock.Five

/-!
Decomposition into seven classes and action of a maximal relaxed
matrix on class-constant vectors over the integers or a field.
-/
@[expose] public section
noncomputable section
namespace LeapsInBounds.Proofs.OutsideBlock
open LeapsInBounds.Proofs.Third Matrix Finset

set_option maxHeartbeats 1500000

local instance prime5 : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {J : Type} [Fintype J] [DecidableEq J]


structure Classes (f : P → J) : Prop where
  onto : Function.Surjective f
  size : ∀ j, #{i | f i = j} = 13

def blocks (R : Type) [CommRing R] (f : P → J) : Matrix P P R :=
  Matrix.of fun i j => (if i = j then 88 else 0) + (if f j = f i then 4 else 0) - 1

def repeatMat (R : Type) [CommRing R] (f : P → J) : Matrix P J R :=
  Matrix.of fun i j => if f i = j then 1 else 0

theorem repeatVec {R : Type} [CommRing R] (f : P → J) (x : J → R) :
    repeatMat R f *ᵥ x = x ∘ f := by
  ext i
  simp [repeatMat,mulVec,dotProduct]

omit [Fintype J] in
theorem blockAction {R : Type} [CommRing R] (f : P → J) (x : P → R) (i : P) :
    (blocks R f *ᵥ x) i = 88 * x i + 4 * (∑ j ∈ univ.filter (fun j => f j = f i), x j) -
      ∑ j, x j := by
  simp [blocks,mulVec,dotProduct,sub_mul,add_mul,ite_mul,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,Finset.mul_sum,mul_ite,Finset.sum_ite_eq,Finset.sum_filter]

namespace Classes
variable {f : P → J} (d : Classes f)
include d

theorem card : Fintype.card J = 7 := by
  have h := Finset.card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := f)
      (fun _ _ => Finset.mem_univ _)
  simp only [d.size,Finset.sum_const,smul_eq_mul,Finset.card_univ,P,Fintype.card_fin] at h
  omega

omit [Fintype J] in
theorem each {R : Type} [CommRing R] (x : J → R) (j : J) :
    ∑ k ∈ univ.filter (fun k => f k = j), x (f k) = 13 * x j := by
  have h : ∀ k ∈ univ.filter (fun k => f k = j), x (f k) = x j :=
    fun _ hk => congrArg x (Finset.mem_filter.mp hk).2
  rw [Finset.sum_congr rfl h,sum_const,d.size,nsmul_eq_mul]
  norm_num

theorem all_sum {R : Type} [CommRing R] (x : J → R) :
    ∑ i, x (f i) = 13 * ∑ j, x j := by
  rw [← Finset.sum_fiberwise univ f (fun i => x (f i))]
  simp only [d.each x,Finset.mul_sum]

theorem compressed {R : Type} [CommRing R] (x : J → R) (i : P) :
    (blocks R f *ᵥ (x ∘ f)) i = 140*x (f i) - 13*(∑ j, x j) := by
  rw [blockAction]
  simp only [Function.comp_apply,d.each,d.all_sum]
  ring

theorem repeat_rank : (repeatMat F f).rank = 7 := by
  have hi : Function.Injective (repeatMat F f).mulVecLin := by
    intro x y hxy
    rw [Matrix.mulVecLin_apply,Matrix.mulVecLin_apply,repeatVec,repeatVec] at hxy
    exact funext fun j => by
      obtain ⟨i,rfl⟩ := d.onto j
      exact congrFun hxy i
  rw [← finrank_range_mulVecLin,LinearMap.finrank_range_of_inj hi,Module.finrank_fintype_fun_eq_card,d.card]

theorem small_rank : (blocks F f).rank ≤ 85 := by
  have hh : blocks F f * repeatMat F f = vecMulVec (fun _ => (-13:F)) (fun _ => 1) := by
    ext i j
    have a := d.compressed (Pi.single j (1:F)) i
    rw [← repeatVec, mulVec_mulVec, mulVec_single_one] at a
    simpa [Matrix.vecMulVec, Matrix.col, show (140:F)=0 by decide] using a
  have h1 := Matrix.rank_mul_ge (blocks F f) (repeatMat F f)
  rw [d.repeat_rank,hh,show Fintype.card P = 91 by simp [P]] at h1
  have h2 := Matrix.rank_vecMulVec_le (fun _ : P => (-13:F)) (fun _ : J => 1)
  omega

end Classes

theorem classify91 {G : Matrix P P ℝ} {f : P → P} (g : Top91 G f) :
    Classes (Set.rangeFactorization f) ∧ G = blocks ℝ (Set.rangeFactorization f) := by
  constructor
  · refine ⟨Set.rangeFactorization_surjective,?_⟩
    rintro ⟨j,i,rfl⟩
    have h : (univ.filter fun r => Set.rangeFactorization f r =
        (⟨f i,⟨i,rfl⟩⟩ : Set.range f)) = univ.filter (fun r => f r = f i) := by
      ext r
      simp [Set.rangeFactorization,Subtype.ext_iff]
    rw [h]
    exact g.thirteen i
  · ext i j
    simp [g.pat,score91,blocks,Set.rangeFactorization]
    ring

end LeapsInBounds.Proofs.OutsideBlock
