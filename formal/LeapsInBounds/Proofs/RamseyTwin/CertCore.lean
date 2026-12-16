import LeapsInBounds.Statements.Ramsey

/-!
# RamseyTwin.CertCore — Core Graph Definitions, Constructive Pigeonhole, and Mathlib Bridge

Provides `IsSymmIrr`, `HasMonoClique`, constructive pigeonhole (`pigeonhole_lt`), and the
bridge `lowerBound_of_ramsey` into `LeapsInBounds.Ramsey.LowerBound`.
-/

namespace LeapsInBounds.Proofs.RamseyTwin

def IsSymmIrr (N : Nat) (adj : Fin N → Fin N → Bool) : Prop :=
  (∀ u : Fin N, adj u u = false) ∧ (∀ u v : Fin N, adj u v = adj v u)

def HasMonoClique (N k : Nat) (adj : Fin N → Fin N → Bool) (val : Bool) : Prop :=
  ∃ f : Fin k → Fin N,
    (∀ i j : Fin k, i ≠ j → f i ≠ f j) ∧
    (∀ i j : Fin k, i ≠ j → adj (f i) (f j) = val)

/-! ### Constructive Pigeonhole Principle -/

private def finInsert (m : Nat) (pivot : Fin (m + 1)) (i : Fin m) : Fin (m + 1) :=
  if h : i.val < pivot.val then ⟨i.val, Nat.lt_trans h pivot.isLt⟩
  else ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

private theorem finInsert_ne_pivot (m : Nat) (pivot : Fin (m + 1)) (i : Fin m) :
    finInsert m pivot i ≠ pivot := by
  unfold finInsert
  split
  · next h => intro heq; have hv : i.val = pivot.val := congrArg Fin.val heq; omega
  · next h => intro heq; have hv : i.val + 1 = pivot.val := congrArg Fin.val heq; omega

private theorem finInsert_inj (m : Nat) (pivot : Fin (m + 1)) {i j : Fin m}
    (h : finInsert m pivot i = finInsert m pivot j) : i = j := by
  unfold finInsert at h
  split at h <;> split at h
  · exact Fin.ext (Fin.mk.inj h)
  · have hv : i.val = j.val + 1 := congrArg Fin.val h; omega
  · have hv : i.val + 1 = j.val := congrArg Fin.val h; omega
  · have hv : i.val + 1 = j.val + 1 := congrArg Fin.val h; exact Fin.ext (by omega)

private def finShrink (m : Nat) (v : Fin (m + 1)) (h : v.val ≠ m) : Fin m :=
  ⟨v.val, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ v.isLt) h⟩

private def findVal {n : Nat} (f : Fin n → Nat) (target : Nat) :
    (k : Nat) → k ≤ n → Option (Fin n)
  | 0, _ => none
  | k + 1, hk =>
    if f ⟨k, hk⟩ == target then some ⟨k, hk⟩
    else findVal f target k (Nat.le_of_lt hk)

private theorem findVal_some {n : Nat} (f : Fin n → Nat) (target : Nat) :
    ∀ (k : Nat) (hk : k ≤ n) (idx : Fin n),
      findVal f target k hk = some idx → f idx = target
  | 0, _, _, h => by cases h
  | k + 1, hk, idx, h => by
    simp only [findVal] at h
    split at h
    · next heq => cases h; exact eq_of_beq heq
    · exact findVal_some f target k (Nat.le_of_lt hk) idx h

private theorem findVal_none {n : Nat} (f : Fin n → Nat) (target : Nat) :
    ∀ (k : Nat) (hk : k ≤ n),
      findVal f target k hk = none → ∀ i : Fin n, i.val < k → f i ≠ target
  | 0, _, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, hk, hnone, i, hi => by
    simp only [findVal] at hnone
    split at hnone
    · cases hnone
    · next hne =>
      if hik : i.val = k then
        have hi_eq : i = ⟨k, hk⟩ := Fin.ext hik
        subst hi_eq
        intro hfeq
        exact absurd (beq_iff_eq.mpr hfeq) hne
      else
        exact findVal_none f target k (Nat.le_of_lt hk) hnone i
          (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) hik)

theorem pigeonhole : ∀ (m : Nat) (f : Fin (m + 1) → Fin m),
    ∃ i j : Fin (m + 1), i ≠ j ∧ f i = f j
  | 0, f => Fin.elim0 (f ⟨0, Nat.zero_lt_succ 0⟩)
  | m + 1, f => by
    let fv : Fin (m + 2) → Nat := fun i => (f i).val
    match h1 : findVal fv m (m + 2) (Nat.le_refl _) with
    | none =>
      let g : Fin (m + 1) → Fin m := fun i =>
        let idx : Fin (m + 2) := ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩
        finShrink m (f idx) (findVal_none fv m (m + 2) (Nat.le_refl _) h1 idx idx.isLt)
      obtain ⟨i, j, hij, hfg⟩ := pigeonhole m g
      refine ⟨⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩,
              ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self _)⟩, ?_, ?_⟩
      · intro heq; exact hij (Fin.ext (Fin.mk.inj heq))
      · have hv : (g i).val = (g j).val := congrArg Fin.val hfg; exact Fin.ext hv
    | some p =>
      have hp : (f p).val = m := findVal_some fv m (m + 2) (Nat.le_refl _) p h1
      let f' : Fin (m + 1) → Fin (m + 1) := fun i => f (finInsert (m + 1) p i)
      let fv' : Fin (m + 1) → Nat := fun i => (f' i).val
      match h2 : findVal fv' m (m + 1) (Nat.le_refl _) with
      | some q =>
        have hq : (f (finInsert (m + 1) p q)).val = m :=
          findVal_some fv' m (m + 1) (Nat.le_refl _) q h2
        refine ⟨finInsert (m + 1) p q, p, finInsert_ne_pivot (m + 1) p q, ?_⟩
        exact Fin.ext (by rw [hq, hp])
      | none =>
        let g : Fin (m + 1) → Fin m := fun i =>
          finShrink m (f' i) (findVal_none fv' m (m + 1) (Nat.le_refl _) h2 i i.isLt)
        obtain ⟨i, j, hij, hfg⟩ := pigeonhole m g
        refine ⟨finInsert (m + 1) p i, finInsert (m + 1) p j, ?_, ?_⟩
        · intro heq; exact hij (finInsert_inj (m + 1) p heq)
        · have hv : (g i).val = (g j).val := congrArg Fin.val hfg; exact Fin.ext hv

theorem pigeonhole_lt {k m : Nat} (hkm : m < k) (f : Fin k → Fin m) :
    ∃ i j : Fin k, i ≠ j ∧ f i = f j := by
  let g : Fin (m + 1) → Fin m := fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt hkm⟩
  obtain ⟨i, j, hij, hfg⟩ := pigeonhole m g
  refine ⟨⟨i.val, Nat.lt_of_lt_of_le i.isLt hkm⟩, ⟨j.val, Nat.lt_of_lt_of_le j.isLt hkm⟩, ?_, hfg⟩
  intro heq; exact hij (Fin.ext (Fin.mk.inj heq))

/-! ### Bridge into `LeapsInBounds.Ramsey.LowerBound` -/

def toSimpleGraph {N : Nat} (adj : Fin N → Fin N → Bool) (h : IsSymmIrr N adj) :
    SimpleGraph (Fin N) where
  Adj u v := adj u v = true
  symm := ⟨fun _ _ huv => by rw [h.2]; exact huv⟩
  loopless := ⟨fun u hu => by rw [h.1 u] at hu; exact Bool.false_ne_true hu⟩

theorem lowerBound_of_ramsey {N r s : Nat} (adj : Fin N → Fin N → Bool)
    (hsym : IsSymmIrr N adj)
    (hR : ¬ HasMonoClique N r adj true)
    (hB : ¬ HasMonoClique N s adj false) :
    LeapsInBounds.Ramsey.LowerBound r s (N + 1) := by
  refine ⟨toSimpleGraph adj hsym, ?_, ?_⟩
  · intro t ht
    let e := t.equivFinOfCardEq ht.2
    refine hR ⟨fun i => (e.symm i).val,
      fun i j hij heq => hij (e.symm.injective (Subtype.ext heq)), ?_⟩
    intro i j hij
    exact ht.1 (e.symm i).2 (e.symm j).2 (fun heq => hij (e.symm.injective (Subtype.ext heq)))
  · intro t ht
    let e := t.equivFinOfCardEq ht.2
    refine hB ⟨fun i => (e.symm i).val,
      fun i j hij heq => hij (e.symm.injective (Subtype.ext heq)), ?_⟩
    intro i j hij
    have hne : (e.symm i).val ≠ (e.symm j).val :=
      fun heq => hij (e.symm.injective (Subtype.ext heq))
    have hna := (ht.1 (e.symm i).2 (e.symm j).2 hne).2
    cases hval : adj (e.symm i).val (e.symm j).val
    · rfl
    · exact absurd hval hna

end LeapsInBounds.Proofs.RamseyTwin
