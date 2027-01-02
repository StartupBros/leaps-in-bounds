module
public import LeapsInBounds.Proofs.OutsideBlock.Apply

/-!
Equality information at order 91. The neighbouring determinant bounds force a
constant correction on the diagonal. The inverse equations now fix every class size.
-/
@[expose] public section
noncomputable section
namespace LeapsInBounds.Proofs.OutsideBlock
open LeapsInBounds.Proofs.Third Matrix Finset

set_option maxHeartbeats 1500000


abbrev P := Fin 91

def score91 (f : P → P) (i j : P) : ℝ := (if f j = f i then 4 else 0) - 1
def size91 (f : P → P) (i : P) := #{j | f j = f i}
def w91 (G : Matrix P P ℝ) (i : P) := (88:ℝ) • (G⁻¹ *ᵥ profile G 88 i)
def total91 (G : Matrix P P ℝ) (i : P) := ∑ j, w91 G i j
def p91 : ℝ := 2376/1715

structure Top91 (G : Matrix P P ℝ) (f : P → P) : Prop where
  ok : Good 91 Set.univ G
  corr : ∀ i, corrDiag G 88 i = p91
  pat : ∀ i j, G i j = (if i=j then 88 else 0) + score91 f i j

variable {G : Matrix P P ℝ} {f : P → P} (g : Top91 G f)

theorem weighted91 (f : P → P) (i : P) (v : P → ℝ) (h : ∀ j, f j = f i → v j = v i) :
    ∑ j, (if f j = f i then v j else 0) = (size91 f i : ℝ) * v i := by
  rw [← sum_filter]
  have hh : ∀ j ∈ univ.filter (fun j => f j = f i), v j = v i :=
    fun j hj => h j (mem_filter.mp hj).2
  rw [sum_congr rfl hh,sum_const,nsmul_eq_mul]
  rfl

namespace Top91
include g

theorem cols (i j : P) : profile G 88 i j = score91 f i j := by
  rw [profile_apply,g.ok.symm i j,g.pat]
  by_cases he : i=j
  · subst j
    simp
  simp [he,(Ne.symm he)]

theorem twin {i j : P} (he : f j = f i) : profile G 88 j = profile G 88 i := by
  ext k
  simp only [g.cols,score91,he]

theorem w_eq (i j : P) :
    w91 G i j = score91 f i j - innerB G (profile G 88 j) (profile G 88 i) := by
  rw [eval_profile g.ok.pd,g.cols]
  simp [w91,innerB,basis]

theorem same (i j k : P) (h : f k = f j) : w91 G i k = w91 G i j := by
  rw [g.w_eq,g.w_eq i j,g.twin h]
  simp only [score91,h]

theorem symmetric (i j : P) : w91 G i j = w91 G j i := by
  rw [g.w_eq,g.w_eq,innerB_symm g.ok.pd]
  simp only [score91,eq_comm]

theorem diag (i : P) : w91 G i i = p91 := by
  rw [g.w_eq,profile_norm g.ok (by norm_num),g.corr]
  simp [score91]
  ring

theorem linear (i j : P) :
    (88+4*(size91 f j:ℝ)) * w91 G i j = 88 * score91 f i j + total91 G i := by
  have e : (profile G 88 j) ⬝ᵥ w91 G i =
      88 * innerB G (profile G 88 j) (profile G 88 i) := by
    rw [w91,dotProduct_smul,smul_eq_mul,innerB]
  have h : (profile G 88 j) ⬝ᵥ w91 G i =
      4 * ((size91 f j:ℝ)*w91 G i j) - total91 G i := by
    rw [← weighted91 f j (w91 G i) (g.same i j),total91,dotProduct,
      Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [g.cols,score91]
    split_ifs <;> ring
  linarith only [h,e,g.w_eq i j]

theorem total (i : P) :
    total91 G i = (88+4*(size91 f i:ℝ)) * p91 - 264 := by
  have h := g.linear i i
  rw [g.diag,score91,ite_eq_left rfl] at h
  linarith only [h]

theorem balance (i j : P) : size91 f i = size91 f j := by
  by_cases he : f i = f j
  · simp only [size91,he]
  have a := g.linear i j
  have b := g.linear j i
  rw [g.total,score91,ite_eq_right (Ne.symm he)] at a
  rw [g.total,score91,ite_eq_right he,g.symmetric j i] at b
  have eq : ((size91 f i:ℝ)-size91 f j) *
      (27*((size91 f i:ℝ)+size91 f j)-527) = 0 := by
    unfold p91 at a b
    linarith only [congrArg (fun x : ℝ => (88+4*(size91 f i:ℝ))*x) a,
      congrArg (fun x : ℝ => (88+4*(size91 f j:ℝ))*x) b]
  rcases mul_eq_zero.mp eq with hh|hh
  · exact_mod_cast sub_eq_zero.mp hh
  have bad : 27*(size91 f i+size91 f j) = 527 := by exact_mod_cast sub_eq_zero.mp hh
  omega

theorem thirteen (i : P) : size91 f i = 13 := by
  have sum := congrArg (fun v : P → ℝ => ∑ j,v j) (funext (g.linear i))
  change ∑ j,(88+4*(size91 f j:ℝ)) * w91 G i j =
    ∑ j,(88 * score91 f i j + total91 G i) at sum
  have const (j : P) : size91 f j = size91 f i := g.balance j i
  have sc : ∑ j,score91 f i j = 4*(size91 f i:ℝ)-91 := by
    simp [score91,Finset.sum_sub_distrib,← Finset.sum_filter,size91,mul_comm]
  simp only [const,← Finset.mul_sum,Finset.sum_add_distrib,sc,
    Finset.sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at sum
  change (88+4*(size91 f i:ℝ)) * total91 G i =
    88*(4*(size91 f i:ℝ)-91)+(↑(91:ℕ):ℝ)*total91 G i at sum
  rw [g.total, p91] at sum
  have e : ((size91 f i:ℝ) - 13) * (108*(size91 f i:ℝ)-3161) = 0 := by
    push_cast at sum
    linarith only [sum]
  rcases mul_eq_zero.mp e with hh|hh
  · exact_mod_cast sub_eq_zero.mp hh
  have bad : 108*size91 f i = 3161 := by exact_mod_cast sub_eq_zero.mp hh
  omega

end Top91

end LeapsInBounds.Proofs.OutsideBlock
