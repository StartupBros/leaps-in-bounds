module
public import LeapsInBounds.Proofs.SmallBorder

/-!
# Principal minors and separated sets of vertices
-/
@[expose] public section
noncomputable section
namespace LeapsInBounds.Proofs.Eleven
open Matrix Finset
open LeapsInBounds.Proofs.SmallBorder LeapsInBounds.Proofs.Third
set_option maxHeartbeats 2500000

abbrev V := Fin 11
abbrev Mat := Matrix V V ℝ
abbrev Bag := Finset V
abbrev minor (A : Mat) (S : Bag) := A.submatrix ((↑) : S → V) ((↑) : S → V)
def vol (A : Mat) (S : Bag) := (minor A S).det
def shift {I : Type} (B : Matrix I I ℝ) (x : ℝ) := B + Matrix.of (fun _ _ => x)
def liftVol (A : Mat) := vol (shift A 1)

variable {A : Mat} {S T : Bag} {i j : V}

theorem sym (p : A.PosDef) (i j : V) : A j i = A i j := by
  simpa using p.isHermitian.apply i j

theorem pd (p : A.PosDef) (S : Bag) : (minor A S).PosDef :=
  p.submatrix Subtype.val_injective

theorem pos (p : A.PosDef) (S : Bag) : 0 < vol A S := (pd p S).det_pos

theorem reindex {J : Type} [Fintype J] [DecidableEq J] (A : Mat)
    (f : J → V) (hf : Function.Injective f)
    (h : ∀ x, x ∈ S ↔ ∃ a, f a = x) : vol A S = (core A f).det := by
  let g : J → S := fun a => ⟨f a,(h _).mpr ⟨a,rfl⟩⟩
  have hg : Function.Bijective g := by
    refine ⟨fun a b e => hf (congrArg Subtype.val e),fun x => ?_⟩
    obtain ⟨a,ha⟩ := (h _).mp x.property
    exact ⟨a,Subtype.ext ha⟩
  exact (det_submatrix_equiv_self (Equiv.ofBijective g hg) (minor A S)).symm

theorem add_vol {J : Type} [Fintype J] [DecidableEq J] (A : Mat)
    (f : J → V) (hf : Function.Injective f) (h : ∀ x, x ∈ S ↔ ∃ a, f a = x)
    (hi : i ∉ S) :
    vol A (insert i S) = (core A (SmallBorder.add f i)).det := by
  apply reindex _ _ (add_inj hf (fun c => hi ((h _).mpr c)))
  intro x
  simp only [mem_insert,h]
  constructor
  · rintro (rfl|⟨a,ha⟩)
    · exact ⟨.inl (),rfl⟩
    · exact ⟨.inr a,ha⟩
  · rintro ⟨(_|a),ha⟩
    · exact .inl ha.symm
    · exact .inr ⟨a,ha⟩

theorem ratioStep (p : Admissible 10 A) (hi : i ∉ S) (hj : j ∉ S) (ne : i ≠ j) :
    vol A (insert i (insert j S)) / vol A (insert j S) ≤ vol A (insert i S) / vol A S := by
  let f := ((↑) : S → V)
  have hf : Function.Injective f := Subtype.val_injective
  have h (x) : x ∈ S ↔ ∃ a, f a = x :=
    ⟨fun h => ⟨⟨x,h⟩,rfl⟩,fun ⟨a,ha⟩ => ha ▸ a.property⟩
  have hj' : j ∉ Set.range f := fun c => hj ((h j).mpr c)
  have h' (x) : x ∈ insert j S ↔ ∃ a, SmallBorder.add f j a = x := by
    rw [mem_insert,h]
    constructor
    · rintro (rfl|⟨a,ha⟩)
      · exact ⟨.inl (),rfl⟩
      · exact ⟨.inr a,ha⟩
    · rintro ⟨(_|a),ha⟩
      · exact .inl ha.symm
      · exact .inr ⟨a,ha⟩
  have hp : (core A f).PosDef := pd p.pd S
  rw [div_le_div_iff₀ (pos p.pd _) (pos p.pd _),
    add_vol A _ (add_inj hf hj') h' (by simp [ne,hi]),add_vol A _ hf h hi,add_vol A _ hf h hj,
    pair_eq p hf,border_eq p,border_eq p,det_border hp,det_border hp]
  change _ * (core A f).det ≤ _
  nlinarith only [mul_nonneg (sq_nonneg (core A f).det)
    (sq_nonneg (A i j - innerB (core A f) (SmallBorder.vec A f i) (SmallBorder.vec A f j)))]

theorem ratio (p : Admissible 10 A) (sub : S ⊆ T) (hi : i ∉ T) :
    vol A (insert i T) / vol A T ≤ vol A (insert i S) / vol A S := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases q : T ⊆ S
    · rw [Subset.antisymm q sub]
    obtain ⟨j,hj,js⟩ := not_subset.mp q
    have le : S ⊆ T.erase j := by
      intro a ha
      exact mem_erase.mpr ⟨fun e => js (e ▸ ha),sub ha⟩
    have u := ratioStep p (show i ∉ T.erase j from fun g => hi (mem_of_mem_erase g))
      (notMem_erase j T) (show i ≠ j from fun e => hi (e.symm ▸ hj))
    rw [insert_erase hj] at u
    exact u.trans (ih _ (erase_ssubset hj) le (fun g => hi (mem_of_mem_erase g)))

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
def qform (B : Matrix I I ℝ) := ∑ i, ∑ j, B⁻¹ i j

theorem shifted {B : Matrix I I ℝ} (h : B.PosDef) (x : ℝ) :
    (shift B x).det = B.det * (1+x*qform B) := by
  have e : shift B x = B + replicateCol Unit (fun _ : I => x) * replicateRow Unit (fun _ : I => (1:ℝ)) := by
    ext i j
    simp [shift,Matrix.mul_apply]
  rw [e,det_add_replicateCol_mul_replicateRow (isUnit_iff_ne_zero.mpr h.det_pos.ne'),det_unique (n:=Unit)]
  simp [Matrix.mul_apply,qform,Finset.sum_mul,mul_comm x]
  rw [sum_comm]
  simp

theorem blocks {B : Matrix I I ℝ} {C : Matrix J J ℝ} (hb : B.PosDef) (hc : C.PosDef) :
    (fromBlocks B (of fun _ _ => -1) (of fun _ _ => -1) C).det =
      B.det * (shift C 1).det + (shift B 1).det * C.det - (shift B 1).det * (shift C 1).det := by
  let _ := hc.isUnit.invertible
  have e : B - (of fun (_:I) (_:J) => (-1:ℝ)) * C⁻¹ * (of fun (_:J) (_:I) => (-1:ℝ)) =
      shift B (-qform C) := by
    ext i j
    simp [Matrix.mul_apply,shift,qform,Finset.sum_neg_distrib,sub_eq_add_neg]
    rw [sum_comm]
  rw [det_fromBlocks₂₂,invOf_eq_nonsing_inv,e,shifted hb,shifted hb,shifted hc]
  ring


def Apart (A : Mat) (S T : Bag) := ∀ i ∈ S, ∀ j ∈ T, A i j = -1

theorem union (p : A.PosDef) (dis : Disjoint S T) (sep : Apart A S T) :
    vol A (S ∪ T) =
      vol A S * liftVol A T + liftVol A S * vol A T - liftVol A S * liftVol A T ∧
    liftVol A (S ∪ T) = liftVol A S * liftVol A T := by
  let f : S ⊕ T → V := Sum.elim (↑) (↑)
  have inj : Function.Injective f := by
    rintro (a|a) (b|b) e
    · exact congrArg Sum.inl (Subtype.ext e)
    · exact (disjoint_left.mp dis a.property ((show a.val = b.val from e).symm ▸ b.property)).elim
    · exact (disjoint_left.mp dis b.property ((show a.val = b.val from e) ▸ a.property)).elim
    · exact congrArg Sum.inr (Subtype.ext e)
  have cover (x) : x ∈ S ∪ T ↔ ∃ a, f a = x := by
    rw [mem_union]
    constructor
    · rintro (h|h)
      · exact ⟨.inl ⟨x,h⟩,rfl⟩
      · exact ⟨.inr ⟨x,h⟩,rfl⟩
    · rintro ⟨(a|a),rfl⟩
      · exact .inl a.property
      · exact .inr a.property
  have mat : core A f = fromBlocks (minor A S) (of fun _ _ => -1)
      (of fun _ _ => -1) (minor A T) := by
    ext (a|a) (b|b)
    · rfl
    · exact sep _ a.property _ b.property
    · exact (sym p b.val a.val).trans (sep _ b.property _ a.property)
    · rfl
  have nxt : core (shift A 1) f = fromBlocks (minor (shift A 1) S) 0
      0 (minor (shift A 1) T) := by
    ext (a|a) (b|b)
    · rfl
    · change A a.val b.val + 1 = 0
      rw [sep _ a.property _ b.property]; norm_num
    · change A a.val b.val + 1 = 0
      rw [sym p b.val a.val,sep _ b.property _ a.property]; norm_num
    · rfl
  unfold liftVol
  rw [reindex _ f inj cover, reindex (shift A 1) f inj cover,mat,nxt,det_fromBlocks_zero₂₁]
  exact ⟨blocks (pd p S) (pd p T),rfl⟩

end LeapsInBounds.Proofs.Eleven
