module
public import LeapsInBounds.Proofs.OutsideBlock.Lift

/-!
The exceptional order 91. The maximum of the Gram relaxation is an
integer square, so excluding equality uses arithmetic of the factor itself.
-/
@[expose] public section
noncomputable section
namespace LeapsInBounds.Proofs.OutsideBlock
open LeapsInBounds.Proofs.Third Matrix Finset

set_option maxHeartbeats 1500000


open LeapsInBounds.HadamardMaxdet HadamardGap

set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

def W91 : ℕ := 8007050674894923322676993799017341323135965952673783115334346430683220767067689222969172608467808371628117310673223549646525531375988395193180396049993006632540067461280563200000
def U91 : ℕ := 8007717706773871583533598013762344433875980611616858238886107039349555590523792829202342316282575766527453208483176334014206848064706821417371763960360383590773368033378304000000
def A91 : ℕ := 89564189564234662291311379851781323909241023538359771450038090925139476787729673308332585673767478756283733209114773733209522657919593920968218510237797028234994998942105600000
def B91 : ℕ := 715773232406768173917997924849978048009010101363508979934859862801241675688008947839884704208077979420170534721654226996525861796459065245479546313741927325324311502066915737600000

theorem exclude91 {X : Mat 91} {f : P → P} (g : Top91 (gramR X) f) : False := by
  classical
  obtain ⟨hs,he⟩ := classify91 g
  apply hs.impossible X
  ext i j
  have h := congrArg (fun G : Matrix P P ℝ => G i j) he
  simp only [gramR,blocks,Matrix.of_apply,Matrix.mul_apply,Matrix.transpose_apply,
    Matrix.map_apply] at h
  rw [Matrix.mul_apply,blocks,Matrix.of_apply]
  simp only [Matrix.transpose_apply]
  exact_mod_cast h

theorem exactCorrection91 {G : Matrix P P ℝ}
    (hg : Good 91 Set.univ G) (he : G.det = (U91:ℝ)) (i : P) :
    corrDiag G 88 i = p91 := by
  have ha : Roof 91 (Fintype.card P - 1) A91 :=
    roof_of_test (n := 91) (by decide) (by decide) (by decide) (by decide +kernel)
  have hb : Roof 91 (Fintype.card P + 1) B91 :=
    roof_of_test (n := 91) (by decide) (by decide) (by decide) (by decide +kernel)
  apply le_antisymm
  · apply diag_upper hg (by norm_num) (Nat.cast_nonneg _) hb _ i
    rw [he]
    norm_num [p91,U91,B91]
  · apply diag_lower hg ha _ i
    rw [he]
    norm_num [p91,U91,A91]

theorem high91 {G : Matrix P P ℝ} (hg : Good 91 Set.univ G) (hl : (W91:ℝ) < G.det) :
    ∃ f, Top91 G f := by
  obtain ⟨⟨f,hf⟩,he⟩ := highGram (n := 91) (W := W91) (U := U91) (A := A91) (B := B91)
    (l := 13782) (h := 13929) (c := 6452) (e := 4682) (z := 9844)
    (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hg hl
  refine ⟨f,hg,exactCorrection91 hg he,?_⟩
  intro i j
  simp only [hf,score91,eq_comm]
  split_ifs <;> norm_num

public theorem upper_91 : UpperBound 91 89482124890365245073567566210784782506311261216198332502745861302593635804358497244545024 := by
  refine round_bound (W := W91) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro M hM
  by_contra! high
  have nz : M.det ≠ 0 := by
    intro hz
    rw [hz] at high
    simp at high
    omega
  obtain ⟨hg,he⟩ := prepare (by decide) hM nz
  have hl : (W91:ℝ) < (gramR (switched M)).det := by rw [he]; exact_mod_cast high
  have hg' : Good 91 Set.univ (gramR (switched M)) := by
    simpa using hg
  obtain ⟨f,h⟩ := high91 hg' hl
  exact exclude91 h

end LeapsInBounds.Proofs.OutsideBlock
