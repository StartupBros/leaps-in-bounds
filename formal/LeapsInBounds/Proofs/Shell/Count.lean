import LeapsInBounds.Proofs.Shell.Weights

/-!
The fixed parts of the edge charges cancel in pairs. For the remaining
part, sum the four-edge inequality over all outside faces. Endpoint
credits distributed to adjacent vertices are paid only once.
-/
open Finset
open LeapsInBounds.Proofs.HypercubeShell
local notation "fl" => LeapsInBounds.Proofs.HypercubeShell.flip
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000

namespace LeapsInBounds.Proofs.CubeFace

variable {n : ℕ} (G : CubeSubgraph n) (W : Weights)
local notation "V" => Fin n → Bool

lemma triangleFreeEdge {x : V} {i : Fin n} (hx : x ∈ G.Y) (hi : fl x i ∈ G.Y) :
    G.sDeg x < n ∧ G.sDeg (fl x i) < n := by
  have a := G.phi_add_sDeg_le hi
  have b := G.phi_add_sDeg_flip_le hx i
  omega

lemma rev (h : (V) → Fin n → ℤ) :
    (∑ x ∈ G.Y, ∑ i ∈ dirs G x, h x i) =
     ∑ x ∈ G.Y, ∑ i ∈ dirs G x, h (fl x i) i := by
  simp only [dirs,Finset.sum_filter]
  rw [sum_comm, sum_comm (s := G.Y)]
  refine sum_congr rfl fun i _ => ?_
  have rewriteSum (f : (V) → ℤ) : (∑ x ∈ G.Y, f x) =
      ∑ x : V, if x ∈ G.Y then f x else 0 := by rw [sum_ite_mem, univ_inter]
  rw [rewriteSum,rewriteSum]
  let E : (V) ≃ (V) := ⟨fun x => fl x i, fun x => fl x i,
    fun x => flip_self x i,fun x => flip_self x i⟩
  conv_lhs => rw [← Equiv.sum_comp E]
  apply sum_congr rfl
  intro x _
  change (if fl x i ∈ G.Y then if fl (fl x i) i ∈ G.Y then h (fl x i) i else 0 else 0) = _
  rw [flip_self]
  by_cases a : x ∈ G.Y <;> by_cases b : fl x i ∈ G.Y <;> simp [a,b]

def clean (x : V) (i j : Fin n) : Prop :=
  x ∈ G.Y ∧ fl x i ∈ G.Y ∧ j ≠ i ∧ fl x j ∈ G.Y ∧ fl (fl x i) j ∈ G.Y

noncomputable def fourSum (h : (V) → Fin n → Fin n → ℤ) : ℤ :=
   ∑ x : V, ∑ i : Fin n, ∑ j : Fin n, if clean G x i j then h x i j else 0

lemma expand (h : (V) → Fin n → ℤ) :
    (∑ x ∈ G.Y, ∑ i ∈ dirs G x, (G.phi x i : ℤ) * h x i) =
      fourSum G (fun x i _ => h x i) := by
  have rewriteSum (f : (V) → ℤ) : (∑ x ∈ G.Y, f x) =
      ∑ x : V, if x ∈ G.Y then f x else 0 := by rw [sum_ite_mem,univ_inter]
  rw [rewriteSum]
  unfold fourSum
  apply sum_congr rfl
  intro x _
  by_cases hx : x ∈ G.Y
  · rw [ite_eq_left hx]
    unfold dirs
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases hi : fl x i ∈ G.Y
    · rw [ite_eq_left hi]
      unfold CubeSubgraph.phi
      rw [← nsmul_eq_mul, ← sum_const, sum_filter]
      simp only [clean,hx,hi,true_and]
    · simp [hi,clean]
  · simp [hx,clean]

lemma swap (h : (V) → Fin n → Fin n → ℤ) :
    fourSum G h = fourSum G (fun x i j => h x j i) := by
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have swapOk : clean G x j i ↔ clean G x i j := by
    unfold clean
    rw [flip_comm x j i,ne_comm (a:=i)]
    tauto
  simp only [swapOk]

lemma cross (h : (V) → Fin n → Fin n → ℤ) :
    fourSum G h = fourSum G (fun x i j => h (fl (fl x i) j) i j) := by
  have rearrange (f : (V) → Fin n → Fin n → ℤ) :
      fourSum G f = ∑ i : Fin n, ∑ j : Fin n, ∑ x : V, if clean G x i j then f x i j else 0 := by
    unfold fourSum
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [rearrange,rearrange]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have left (x : V) : fl (fl (fl x i) j) i = fl x j := by rw [flip_comm (fl x i) j i,flip_self]
  have both (x : V) : fl (fl (fl (fl x i) j) i) j = x := by rw [left,flip_self]
  let E : (V) ≃ (V) := ⟨fun x => fl (fl x i) j, fun x => fl (fl x i) j,both,both⟩
  conv_lhs => rw [← Equiv.sum_comp E]
  apply sum_congr rfl
  intro x _
  have ok : clean G (E x) i j ↔ clean G x i j := by
    change clean G (fl (fl x i) j) i j ↔ _
    unfold clean
    rw [both,left,flip_self]
    tauto
  simp only [ok]
  rfl

lemma square_nonpos (big : 4 < G.S.card) (cert : W.squares n = true) :
    (∑ x ∈ G.Y, ∑ i ∈ dirs G x, (G.phi x i : ℤ) *
      W.key (G.sDeg x) (G.sDeg (fl x i))) ≤ 0 := by
  let h : (V) → Fin n → Fin n → ℤ := fun x i _ => W.key (G.sDeg x) (G.sDeg (fl x i))
  let h' : (V) → Fin n → Fin n → ℤ := fun x i j => h x j i
  have e1 := swap G h
  have e2 := cross G h
  have e3 := cross G h'
  change fourSum G h = fourSum G h' at e1
  rw [expand]
  change fourSum G h ≤ 0
  have a : fourSum G h + fourSum G h' +
      fourSum G (fun x i j => h (fl (fl x i) j) i j) +
      fourSum G (fun x i j => h' (fl (fl x i) j) i j) ≤ 0 := by
    unfold fourSum
    simp only [← sum_add_distrib]
    refine sum_nonpos fun x _ => sum_nonpos fun i _ => sum_nonpos fun j _ => ?_
    by_cases hh : clean G x i j
    · simp only [hh,↓reduceIte]
      obtain ⟨hx,hi,hij,hj,hw⟩ := hh
      have left : fl (fl (fl x i) j) i = fl x j := by rw [flip_comm (fl x i) j i,flip_self]
      have right : fl (fl (fl x i) j) j = fl x i := flip_self _ _
      have ps : 1 ≤ G.phi x i := by
        apply Finset.card_pos.mpr
        exact ⟨j,mem_filter.mpr ⟨mem_univ _,hij,hj,hw⟩⟩
      have qs : 1 ≤ G.phi (fl x j) i := by
        apply Finset.card_pos.mpr
        refine ⟨j,mem_filter.mpr ⟨mem_univ _,hij,?_,?_⟩⟩
        · rwa [flip_self]
        · rw [flip_comm (fl x j) i j,flip_self];exact hi
      have a1 := G.phi_add_sDeg_le hi
      have a2 := G.phi_add_sDeg_flip_le hx i
      have a3 := G.phi_add_sDeg_flip_le hj i
      have hh' : fl (fl x j) i ∈ G.Y := by rwa [flip_comm]
      have a4 := G.phi_add_sDeg_le hh'
      rw [flip_comm x j i] at a3
      have v := tested (tested (tested (tested cert
        (j := G.sDeg x) (by omega)) (j := G.sDeg (fl x i)) (by omega))
        (j := G.sDeg (fl x j)) (by omega)) (j := G.sDeg (fl (fl x i) j)) (by omega)
      simp only [h',h,left,right]
      exact of_decide_eq_true v (face G big hx hi hj (Ne.symm hij) hw)
    · simp [hh]
  omega

lemma edges_nonpos (big : 4 < G.S.card) (cert : W.squares n = true) (bs : W.fixedAll n = true) :
    (∑ x ∈ G.Y, ∑ i ∈ dirs G x,
       W.edge (G.sDeg x) (G.sDeg (fl x i)) (G.phi x i)) ≤ 0 := by
  let h : (V) → Fin n → ℤ := fun x i => W.edge (G.sDeg x) (G.sDeg (fl x i)) (G.phi x i)
  have b := rev G h
  have d : (∑ x ∈ G.Y, ∑ i ∈ dirs G x, h x i) +
      (∑ x ∈ G.Y, ∑ i ∈ dirs G x, h (fl x i) i) =
      ∑ x ∈ G.Y, ∑ i ∈ dirs G x, (G.phi x i : ℤ) * W.key (G.sDeg x) (G.sDeg (fl x i)) := by
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun x hx => sum_congr rfl fun i hi => ?_
    have lo := triangleFreeEdge G hx (mem_filter.mp hi).2
    have q := tested (tested bs lo.1) lo.2
    unfold h Weights.edge Weights.key
    have qq := of_decide_eq_true q
    rw [flip_self,G.phi_symm]
    linarith
  change (∑ x ∈ G.Y, ∑ i ∈ dirs G x, h x i) ≤ 0
  have := square_nonpos G W big cert
  omega

end LeapsInBounds.Proofs.CubeFace
