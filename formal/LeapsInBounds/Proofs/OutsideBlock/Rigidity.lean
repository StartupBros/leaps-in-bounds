module
public import LeapsInBounds.Proofs.OutsideBlock.Mass

/-!
Two successive adjacent pairs cannot have nonadjacent endpoints.
The last step uses the class-label argument of ThirdStructure in Leaps in Bounds
(Manas Agarwal, MIT, copyright 2025 Daniel Munro).
-/
@[expose] public section
noncomputable section
namespace LeapsInBounds.Proofs.OutsideBlock
open LeapsInBounds.Proofs.Third Matrix Finset

set_option maxHeartbeats 1500000

variable {I : Type} [Fintype I] [DecidableEq I] {n u : ℝ} {S : Set ℝ} {G : Matrix I I ℝ}


variable {L H C E Z : ℝ} (r : Ready G u L H C E Z) {i j k : I}

namespace Ready
include r

theorem adjacent_twice (ij : i ≠ j) (jk : j ≠ k) (e : G i j = 3) (f : G j k = 3) :
    energy G u i k ≤ 2 * E + 6 * (29/200)^2 := by
  have hu : 0 < u := by linarith [r.lim.scale]
  let x := profile G u i-profile G u j
  let y := profile G u j-profile G u k
  have hh := mul_le_mul (r.light ij e) (r.light jk f) (mass_nonneg _) (by positivity)
  have hx : innerB G x y ≤ 3*(29/200)^2 := by
    apply le_of_mul_le_mul_right _ (show 0 < u^2 by positivity)
    have he : innerB G x y * u^2 ≤ 3 * mass x * mass y := r.oriented i j k
    change mass x * mass y ≤ _ at hh
    linarith only [he,hh]
  have ha : innerB G x x ≤ E := r.adjacent ij e
  have hb : innerB G y y ≤ E := r.adjacent jk f
  have hs : profile G u i-profile G u k = x+y := by
    dsimp only [x,y]
    exact (sub_add_sub_cancel _ _ _).symm
  rw [energy,hs,innerB_add r.ok.pd]
  linarith only [hx,ha,hb]

theorem transitive (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) (e : G i j = 3)
    (f : G j k = 3) : G i k = 3 := by
  rcases r.binary ik with he | he
  · exact ((not_lt.mpr (r.adjacent_twice ij jk e f)) (r.apart ik he)).elim
  · exact he

theorem rigid : Pattern (u+3) G := by
  have h := r.ok
  let R (i j : I) : Prop := i = j ∨ G i j = 3
  have rs {i j : I} (hr : R i j) : R j i := by
    rcases hr with eq|eq
    · exact Or.inl eq.symm
    · exact Or.inr ((h.symm i j).trans eq)
  have rt {i j k : I} (hij : R i j) (hjk : R j k) : R i k := by
    by_cases hi : i = j
    · exact hi.symm ▸ hjk
    by_cases hj : j = k
    · exact hj ▸ hij
    by_cases hk : i = k
    · exact Or.inl hk
    exact Or.inr (r.transitive hi hj hk (Or.resolve_left hij hi) (Or.resolve_left hjk hj))
  let C (i : I) : Set I := {j | R i j}
  have hC (i : I) : (C i).Nonempty := ⟨i,Or.inl rfl⟩
  let f (i : I) := (hC i).some
  have hf (i : I) : R i (f i) := (hC i).some_mem
  have classify (i j : I) : f i = f j ↔ R i j := by
    constructor
    · intro eq
      have hi := hf i
      rw [eq] at hi
      exact rt hi (rs (hf j))
    · intro hr
      have eq : C i = C j := Set.ext fun _ =>
        ⟨fun h' => rt (rs hr) h',fun h' => rt hr h'⟩
      unfold f Set.Nonempty.some
      congr 1
      rw [eq]
  refine ⟨f,fun i j => ?_⟩
  by_cases eq : i = j
  · subst j
    simp [h.diag]
    ring
  rcases r.binary eq with he|he
  · have ne : f i ≠ f j := fun hh => by
      have := Or.resolve_left ((classify i j).mp hh) eq
      linarith
    simp [eq,ne,he]
  · have hf' : f i = f j := (classify i j).mpr (Or.inr he)
    norm_num [he,eq,hf']

end Ready

end LeapsInBounds.Proofs.OutsideBlock
