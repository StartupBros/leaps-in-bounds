module
public import LeapsInBounds.Proofs.ThirdApply

/-!
Bounds for neighbouring orders with a fixed diagonal. Adapted from
ThirdStructure and ThirdSizes by Manas Agarwal (lostden) in Leaps in Bounds,
MIT, copyright 2025 Daniel Munro. We allow up to one additional index.
-/
@[expose] public section
noncomputable section
namespace LeapsInBounds.Proofs.OutsideBlock
open LeapsInBounds.Proofs.Third Matrix Finset

set_option maxHeartbeats 1500000

variable {I : Type} [Fintype I] [DecidableEq I] {n : ℝ} {S : Set ℝ} {A : Matrix I I ℝ}

theorem no_flaw_wide (hn : 23 ≤ n) (hs : 3 ∈ S) (hd : (Fintype.card I : ℝ) ≤ n + 1)
    (h : Good n S A) (hno : ¬Boost n S I A.det) (i j : I) (hij : i ≠ j) :
    ¬(A i j ≤ -5 ∨ 5 ≤ A i j ∨ (A i j = 3 ∧
      ∃ k, k ≠ i ∧ k ≠ j ∧ (A i k - A j k)^2 = 16)) := by
  let J := {t // t ≠ i}
  let j' : J := ⟨j,hij.symm⟩
  let K := {t // t ≠ j'}
  let e : (Fin 2 ⊕ K) ≃ I := (duo K).symm.trans
    (((Equiv.refl Unit).sumCongr (pivot j')).trans (pivot i))
  have e0 : e (.inl 0) = i := rfl
  have e1 : e (.inl 1) = j := rfl
  have ep : ((Fintype.card (Unit ⊕ K)) : ℝ) ≤ n := by
    have eq := Fintype.card_congr e
    rw [← eq,Fintype.card_sum,Fintype.card_fin] at hd
    rw [Fintype.card_sum,Fintype.card_unit]
    push_cast at hd ⊢
    linarith
  have hg := h.sub e.injective
  have hp := peel_pair hg
  have hf : flaw ((A.submatrix e e) (.inl 0) (.inl 1))
      (fun k => (A.submatrix e e) (.inl 0) (.inr k))
      (fun k => (A.submatrix e e) (.inl 1) (.inr k)) →
      Boost n S I A.det := by
    intro bad
    have he := hp ▸ hg
    have hv := (boost_pair hn hs ep he bad).sub e.symm
    rw [← hp, det_submatrix_equiv_self] at hv
    exact hv
  intro bad
  apply hno
  apply hf
  simp only [flaw,submatrix_apply,e0,e1]
  rcases bad with hl|hl|⟨hl,k,ki,kj,ek⟩
  · exact Or.inl hl
  · exact Or.inr (Or.inl hl)
  · let t : K := ⟨⟨k,ki⟩,fun he => kj (congrArg Subtype.val he)⟩
    exact Or.inr (Or.inr ⟨hl,t,ek⟩)

theorem pattern_of_no_boost_wide (hn : 23 ≤ n) (hs : 3 ∈ S) (hd : (Fintype.card I : ℝ) ≤ n + 1)
    (h : Good n S A) (hno : ¬Boost n S I A.det) : Pattern n A := by
  have nf := no_flaw_wide hn hs hd h hno
  have small (i j : I) (ne : i ≠ j) : A i j = -1 ∨ A i j = 3 := by
    rcases (h.entry i j ne).2 with e|e|e|e
    · exact Or.inl e
    · exact Or.inr e
    · exact (nf i j ne (Or.inl e)).elim
    · exact (nf i j ne (Or.inr (Or.inl e))).elim
  let R (i j : I) : Prop := i = j ∨ A i j = 3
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
    rcases small i k hk with he|he
    · have h1 := Or.resolve_left hij hi
      have h2 := Or.resolve_left hjk hj
      exact (nf i j hi (Or.inr (Or.inr ⟨h1,k,Ne.symm hk,Ne.symm hj,by rw [he,h2]; norm_num⟩))).elim
    · exact Or.inr he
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
  rcases small i j eq with he|he
  · have ne : f i ≠ f j := fun hh => by
      have := Or.resolve_left ((classify i j).mp hh) eq
      linarith
    simp [eq,ne,he]
  · have hf' : f i = f j := (classify i j).mpr (Or.inr he)
    norm_num [he,eq,hf']

theorem max_pattern_wide (hn : 23 ≤ n) (hs : 3 ∈ S) (hd : (Fintype.card I : ℝ) ≤ n + 1)
    (hsf : S.Finite) (h : Good n S A) :
    ∃ C : Matrix I I ℝ, Pattern n C ∧ A.det ≤ C.det := by
  classical
  let T : Set ℝ := insert n S
  have ht : T.Finite := hsf.insert n
  have hfin : {C : Matrix I I ℝ | Good n S C}.Finite := by
    have hw : {f : I → ℝ | ∀ i, f i ∈ T}.Finite := Set.Finite.pi' fun _ => ht
    have hy : {f : I → I → ℝ | ∀ i j, f i j ∈ T}.Finite :=
      Set.Finite.pi' (t := fun _ => {f : I → ℝ | ∀ i, f i ∈ T}) fun _ => hw
    apply (hy.image (Matrix.of : (I → I → ℝ) → Matrix I I ℝ)).subset
    intro C hc
    change Good n S C at hc
    refine ⟨fun i j => C i j,?_,rfl⟩
    intro i j
    by_cases he : i = j
    · simp [he,T,hc.diag]
    · exact Set.mem_insert_of_mem _ (hc.entry i j he).1
  obtain ⟨C,hC,hmax⟩ := hfin.toFinset.exists_max_image Matrix.det
    ⟨A,hfin.mem_toFinset.mpr h⟩
  have hg : Good n S C := hfin.mem_toFinset.mp hC
  refine ⟨C,pattern_of_no_boost_wide hn hs hd hg ?_,hmax _ (hfin.mem_toFinset.mpr h)⟩
  rintro ⟨D,hD,hb⟩
  have ha := hmax D (hfin.mem_toFinset.mpr hD)
  have hp : 0 < n := by linarith
  have hi := mul_le_mul_of_nonneg_left ha (show 0 ≤ n^3 by positivity)
  linarith [hg.pd.det_pos]

theorem list_formula_wide {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℝ} {n m : ℕ}
    (hn : 3 < (n:ℝ)) (hc : Fintype.card I = m) (h : Pattern n A) :
    ∃ L : List ℕ, L.length = m ∧ L.sum = m ∧ A.det = value ((n:ℝ)-3) L := by
  obtain ⟨b,hb,ha⟩ := det_formula hn h
  refine ⟨univ.toList.map b,by simp [hc],by rw [sum_map_toList, hb,hc],?_⟩
  simp only [value,mult,part,List.map_map,prod_map_toList,sum_map_toList,Function.comp_apply,ha]


def ceilingTest (n m V : ℕ) : Bool :=
  (List.range m).all fun i =>
    let s := i+1
    test (n-3) V V (m-s) (s-m%s) (m%s) (m/s)

theorem testValid {n m V : ℕ} (hn : 23 ≤ n) (h : ceilingTest n m V = true)
    (s : ℕ) (hs : 0 < s) (he : s ≤ m) :
    controlled ((n:ℝ)-3) V V (balanced m s) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  rw [show (n:ℝ)-3 = ((n-3:ℕ):ℝ) by rw [Nat.cast_sub (by omega)]; norm_num]
  apply test_sound (by omega) le_rfl
  exact List.all_eq_true.mp h i (List.mem_range.mpr (by omega))

/-- Relaxed determinant bound with the order and diagonal separated. -/
theorem cap {n m V : ℕ} (hn : 23 ≤ n) (hm : 0 < m) (hs : m ≤ n + 1)
    (hc : ceilingTest n m V = true) (hd : Fintype.card I = m)
    (h : Good n S A) : A.det ≤ (V:ℝ) := by
  let T := insert (3:ℝ) (Set.range fun z : I × I => A z.1 z.2)
  have hf : T.Finite := (Set.finite_range _).insert _
  have hg : Good n T A :=
    ⟨h.pd,h.diag,fun i j ne => ⟨Set.mem_insert_of_mem _ ⟨(i,j),rfl⟩,(h.entry i j ne).2⟩⟩
  have hn' : (23:ℝ) ≤ n := by exact_mod_cast hn
  have hd' : (Fintype.card I : ℝ) ≤ (n:ℝ)+1 := by rw [hd]; exact_mod_cast hs
  obtain ⟨C,hC,hmax⟩ := max_pattern_wide hn' (Set.mem_insert _ _) hd' hf hg
  apply hmax.trans
  obtain ⟨L,hl,hs',he⟩ := list_formula_wide (by linarith : (3:ℝ) < n) hd hC
  rw [he]
  rcases list_control hm (by linarith : 0 < (n:ℝ)-3) (testValid hn hc) hl hs' with h1|h1
  · exact h1
  · exact h1.1.le

end LeapsInBounds.Proofs.OutsideBlock
