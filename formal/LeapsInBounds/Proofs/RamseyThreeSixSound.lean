import LeapsInBounds.Proofs.RamseyThreeSixCheck

/-!
# The fast check on six points is sound
-/

namespace LeapsInBounds.Proofs.RamseyPoints

open Finset LeapsInBounds.Proofs.RamseyCounting

set_option maxRecDepth 100000 in
lemma hits_ok : allFrom (fun ρ => hits.get [] ρ == hitList (baseNos.get 0) ρ 0 ordLit) 0 729 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma pats_ok : allFrom (fun s => allFrom (fun p =>
    Nat.beq ((pats.get 0 s >>> (8 * p)) % 256) (pPat (ordLit.getD s []) p)) 0 81) 0 24 = true := by
  decide +kernel

/-! ### Rows of a table -/

lemma dig_row (N q : ℕ) {p : ℕ} (hp : p < 81) :
    dig ((N >>> (10368 * q)) % 2 ^ 10368) p = dig N (p + 81 * q) := by
  unfold dig
  refine Nat.eq_of_testBit_eq fun i => ?_
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h : i < 128
  · have h1 : 128 * p + i < 10368 := by omega
    simp only [h, h1, decide_true, Bool.true_and]
    congr 1
    ring
  · simp [h]

section Values
variable {k : Fin 3 → ℕ} {n : ℕ} {U : (Fin 3 → ℕ) → ℕ}

lemma block_val {ρ : ℕ} {l : List Item} {T : Tree ℕ} (h : blockOk k n U ρ l T = true) {p q : ℕ}
    (hp : p < 81) (hq : q < 81) :
    (dig (T.get 0 q) p : ℤ) = 2 ^ 127 + (l.map fun it => it.fn 3 4 k n U ρ p q).sum := by
  rw [blockOk, withTab_eq, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have h3 := Nat.eq_of_beq_eq_true (allFrom_iff.1 h2 q (Nat.zero_le _) (by omega))
  rw [h3, dig_row _ _ hp, dig_block h1 (by omega)]
  have e1 : (p + 81 * q) % 3 ^ 4 = p := by omega
  have e2 : (p + 81 * q) / 3 ^ 4 = q := by omega
  rw [e1, e2]

/-! ### Sums over hits -/

/-- The digit that `addHits` adds for an order. -/
noncomputable def hitVal (TT : Tree (Tree ℕ)) (pu pw : ℕ) (h : ℕ × ℕ) : ℕ :=
  dig ((TT.get .nil (h.2 - 1)).get 0 ((pats.get 0 h.1 >>> (8 * pw)) % 256))
    ((pats.get 0 h.1 >>> (8 * pu)) % 256)

lemma addHits_cons (TT : Tree (Tree ℕ)) (pu pw : ℕ) (g : ℕ → ℕ → Bool) (h : ℕ × ℕ) (l : List (ℕ × ℕ))
    (s c : ℕ) : addHits TT pu pw g (h :: l) s c = force (pats.get 0 h.1) fun a =>
    force (((TT.get .nil (h.2 - 1)).get 0 ((a >>> pw) % 256) >>> (128 * ((a >>> pu) % 256))) % 2 ^ 128)
      fun x => force (s + x) fun s => force (c + 2 ^ 127) fun c => addHits TT pu pw g l s c := rfl

lemma total6_succ (TT : Tree (Tree ℕ)) (V m s c : ℕ) : total6 TT V (m + 1) s c =
    force ((V >>> (24 * m)) % 2 ^ 24) fun i => force (8 * (i % 81)) fun pu =>
    force (8 * (i / 81 % 81)) fun pw => addHits TT pu pw (total6 TT V m) (hits.get [] (i / 6561)) s c := rfl

lemma addHits_eq (TT : Tree (Tree ℕ)) (pu pw : ℕ) (g : ℕ → ℕ → Bool) : ∀ (l : List (ℕ × ℕ)) (s c : ℕ),
    addHits TT (8 * pu) (8 * pw) g l s c =
      g (s + (l.map (hitVal TT pu pw)).sum) (c + 2 ^ 127 * l.length)
  | [], s, c => by simp [addHits]
  | h :: l, s, c => by
    have ih := addHits_eq TT pu pw g l (s + hitVal TT pu pw h) (c + 2 ^ 127)
    have e : addHits TT (8 * pu) (8 * pw) g (h :: l) s c =
        addHits TT (8 * pu) (8 * pw) g l (s + hitVal TT pu pw h) (c + 2 ^ 127) := by
      rw [addHits_cons, force_eq, force_eq, force_eq, force_eq]
      rfl
    rw [e, ih, List.map_cons, List.sum_cons, List.length_cons, add_assoc, add_assoc, mul_add, mul_one,
      add_comm (2 ^ 127) (2 ^ 127 * l.length)]

/-- The sum at an index, and the number of terms. -/
noncomputable def idxVal (TT : Tree (Tree ℕ)) (i : ℕ) : ℕ :=
  ((hits.get [] (i / 6561)).map (hitVal TT (i % 81) (i / 81 % 81))).sum

noncomputable def idxLen (i : ℕ) : ℕ := (hits.get [] (i / 6561)).length

lemma total6_iff (TT : Tree (Tree ℕ)) (V : ℕ) : ∀ m s c : ℕ, total6 TT V m s c = true ↔
    s + ∑ j ∈ range m, idxVal TT ((V >>> (24 * j)) % 2 ^ 24) <
      c + 2 ^ 127 * ∑ j ∈ range m, idxLen ((V >>> (24 * j)) % 2 ^ 24)
  | 0, s, c => by
    rw [show total6 TT V 0 s c = Nat.blt s c from rfl, Nat.blt_eq]
    simp
  | m + 1, s, c => by
    have e : total6 TT V (m + 1) s c = total6 TT V m (s + idxVal TT ((V >>> (24 * m)) % 2 ^ 24))
        (c + 2 ^ 127 * idxLen ((V >>> (24 * m)) % 2 ^ 24)) := by
      rw [total6_succ, force_eq, force_eq, force_eq]
      exact addHits_eq TT _ _ _ _ _ _
    rw [e, total6_iff TT V m, sum_range_succ, sum_range_succ, mul_add]
    generalize ∑ j ∈ range m, idxVal TT ((V >>> (24 * j)) % 2 ^ 24) = A
    generalize 2 ^ 127 * ∑ j ∈ range m, idxLen ((V >>> (24 * j)) % 2 ^ 24) = B
    generalize idxVal TT ((V >>> (24 * m)) % 2 ^ 24) = C
    generalize 2 ^ 127 * idxLen ((V >>> (24 * m)) % 2 ^ 24) = D
    omega

lemma pPat_lt {s : List ℕ} (hs : s.length = 4) (p : ℕ) : pPat s p < 81 := by
  have h := patt_lt (r := 3) (x := fun i _ => digit 3 p i) (fun _ _ => Nat.mod_lt _ (by norm_num)) 0 s
  rwa [hs] at h

lemma pRoot_lt {s : List ℕ} (hs : s.length = 4) (ρ : ℕ) : pRoot s ρ < 729 := by
  have h := root_lt (r := 3) (colOf_lt (by norm_num) ρ) s
  rwa [hs] at h

lemma ordLit_len : ∀ s ∈ ordLit, s.length = 4 := by decide +kernel

variable {IT : Tree (List Item)} {TT : Tree (Tree ℕ)}

lemma hit_val (hb : ∀ j < 66, blockOk k n U (threeReps4.getD j 0) (IT.get [] j) (TT.get .nil j) = true)
    {i ρ pu pw : ℕ} (hi : i < 24) (hu : pu < 81) (hw : pw < 81) (hlen : (ordLit.getD i []).length = 4)
    (h : baseNo (pRoot (ordLit.getD i []) ρ) ≠ 0) :
    (hitVal TT pu pw (i, baseNo (pRoot (ordLit.getD i []) ρ)) : ℤ) = 2 ^ 127 +
      valAt 3 4 k n U (itsOf IT) (pRoot (ordLit.getD i []) ρ) (pPat (ordLit.getD i []) pu)
        (pPat (ordLit.getD i []) pw) := by
  have h1 := allFrom_iff.1 pats_ok i (Nat.zero_le _) (by omega)
  have h2 := Nat.eq_of_beq_eq_true (allFrom_iff.1 h1 pu (Nat.zero_le _) (by omega))
  have h3 := Nat.eq_of_beq_eq_true (allFrom_iff.1 h1 pw (Nat.zero_le _) (by omega))
  obtain ⟨h4, h5⟩ := baseNo_ok _ h
  have h6 := block_val (hb _ h5) (pPat_lt hlen pu) (pPat_lt hlen pw)
  rw [h4] at h6
  rw [hitVal, h2, h3, valAt, itsOf, ite_eq_right_iff.2 fun e => absurd e h]
  exact h6

lemma hits_sum (hb : ∀ j < 66, blockOk k n U (threeReps4.getD j 0) (IT.get [] j) (TT.get .nil j) = true)
    {ρ pu pw : ℕ} (hu : pu < 81) (hw : pw < 81) : ∀ (l : List (List ℕ)) (i : ℕ),
    ordLit.drop i = l →
    (((hitList (baseNos.get 0) ρ i l).map (hitVal TT pu pw)).sum : ℤ) =
      2 ^ 127 * (hitList (baseNos.get 0) ρ i l).length +
        (l.map fun s => valAt 3 4 k n U (itsOf IT) (pRoot s ρ) (pPat s pu) (pPat s pw)).sum
  | [], i, _ => by simp [hitList]
  | s :: l, i, h => by
    have hi : i < ordLit.length := by
      by_contra hc
      rw [List.drop_eq_nil_of_le (not_lt.1 hc)] at h
      exact absurd h (by simp)
    have hl : ordLit.length = 24 := by decide +kernel
    have hs : ordLit.getD i [] = s := by
      rw [List.drop_eq_getElem_cons hi] at h
      rw [← (List.cons.inj h).1]
      simp [hi]
    have hdrop : ordLit.drop (i + 1) = l := by
      rw [List.drop_eq_getElem_cons hi] at h
      exact (List.cons.inj h).2
    have ih := hits_sum hb (ρ := ρ) hu hw l (i + 1) hdrop
    have hlen : s.length = 4 := ordLit_len s (hs ▸ by simp [hi])
    have hno := Nat.eq_of_beq_eq_true
      (allFrom_iff.1 baseNos_ok _ (Nat.zero_le _) (by simpa using pRoot_lt hlen ρ))
    rw [hitList, force_eq, force_eq, hno, List.map_cons, List.sum_cons]
    split_ifs with h0
    · rw [ih, valAt, itsOf, ite_eq_left_iff.2 fun h => absurd h0 h, List.map_nil, List.sum_nil, zero_add]
    · have h1 := hit_val hb (i := i) (ρ := ρ) (by omega) hu hw (by rw [hs]; exact hlen) (by rwa [hs])
      rw [hs] at h1
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, h1, ih]
      push_cast
      ring

lemma idx_sum (hb : ∀ j < 66, blockOk k n U (threeReps4.getD j 0) (IT.get [] j) (TT.get .nil j) = true)
    {i : ℕ} (hi : i < 4782969) :
    (idxVal TT i : ℤ) = 2 ^ 127 * idxLen i + baseSum k n U (itsOf IT) i := by
  have h := allFrom_iff.1 hits_ok (i / 6561) (Nat.zero_le _) (by omega)
  rw [beq_iff_eq] at h
  have h1 := hits_sum hb (ρ := i / 6561) (pu := i % 81) (pw := i / 81 % 81) (by omega) (by omega)
    ordLit 0 rfl
  rw [idxVal, idxLen, h, baseSum, ← ordLit_eq]
  exact h1

/-! ### Packed indices -/

lemma pack24_add (f g : List ℕ → ℕ) (c : ℕ) : ∀ L : List (List ℕ),
    pack24 (L.map fun l => c * f l + g l) = c * pack24 (L.map f) + pack24 (L.map g)
  | [] => rfl
  | l :: L => by
    simp only [List.map_cons, pack24, pack24_add f g c L]
    ring

lemma pack24_zero : ∀ L : List (List ℕ), pack24 (L.map fun _ => 0) = 0
  | [] => rfl
  | l :: L => by rw [List.map_cons, pack24, pack24_zero L, mul_zero, add_zero]

lemma comb24_eq {m : ℕ} : ∀ (n e : ℕ),
    comb 3 m ((List.range' e n).map unit24) e = pack24 (baseList.map (idx 3 4 (part 3 m e n)))
  | 0, e => by
    have h : part 3 m e 0 = fun _ _ => 0 := by
      funext i j
      exact ite_eq_right_iff.2 fun h => absurd h.2 (by omega)
    rw [h, List.range'_zero, List.map_nil, comb]
    rw [show idx 3 4 (fun _ _ => 0) = fun _ => 0 from funext idx_zero]
    exact (pack24_zero _).symm
  | n + 1, e => by
    rw [List.range'_succ, List.map_cons, comb, comb24_eq n (e + 1), unit24, ← pack24_add]
    refine congrArg pack24 (List.map_congr_left fun l _ => ?_)
    rw [← idx_lin]
    refine congrArg (idx 3 4 · l) ?_
    funext i j
    unfold part
    by_cases h : eno i j = e
    · rw [ite_eq_left_iff.2 fun h' => absurd h h', ite_eq_right_iff.2 fun h' => absurd h'.1 (by omega),
        ite_eq_left_iff.2 fun h' => absurd ⟨by omega, by omega⟩ h', h]
      ring
    · rw [ite_eq_right_iff.2 fun h' => absurd h' h, mul_zero, zero_add]
      by_cases h' : e ≤ eno i j ∧ eno i j < e + (n + 1)
      · rw [ite_eq_left_iff.2 fun h'' => absurd ⟨by omega, by omega⟩ h'',
          ite_eq_left_iff.2 fun h'' => absurd h' h'']
      · rw [ite_eq_right_iff.2 fun h'' => absurd ⟨by omega, by omega⟩ h',
          ite_eq_right_iff.2 fun h'' => absurd h'' h']

lemma pack24_sum (F : ℕ → ℤ) : ∀ l : List ℕ, (∀ a ∈ l, a < 2 ^ 24) →
    ∑ j ∈ range l.length, F ((pack24 l >>> (24 * j)) % 2 ^ 24) = (l.map F).sum
  | [], _ => rfl
  | a :: l, h => by
    have ha := h a List.mem_cons_self
    rw [List.length_cons, sum_range_succ', List.map_cons, List.sum_cons,
      ← pack24_sum F l fun a ha => h a (List.mem_cons_of_mem _ ha), add_comm]
    refine congrArg₂ (· + ·) ?_ (sum_congr rfl fun j _ => ?_)
    · rw [mul_zero, Nat.shiftRight_zero, pack24, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
    · rw [show 24 * (j + 1) = 24 + 24 * j by ring, Nat.shiftRight_add, pack24,
        Nat.shiftRight_eq_div_pow (a + _) 24, Nat.add_mul_div_left _ _ (by positivity),
        Nat.div_eq_of_lt ha, zero_add]

lemma baseList_spec : ∀ l ∈ baseList, l.length = 6 ∧ ∀ i ∈ l, i < 6 := by decide +kernel

lemma comb24 (m : ℕ) : comb 3 m units24 0 = pack24 (baseList.map (idx 3 4 (colOf 3 m))) := by
  rw [units24_eq, comb24_eq]
  refine congrArg pack24 (List.map_congr_left fun L hL => ?_)
  refine idx_congr (P := fun i => i < 6) (fun i j hi hj => ?_) (baseList_spec L hL).2
  rw [part, colOf_eno]
  have h15 : tri 6 + 1 = 16 := rfl
  have := eno_lt hi hj
  exact ite_eq_left_iff.2 fun h => absurd ⟨Nat.zero_le _, by omega⟩ h

/-! ### The theorem -/

theorem six_good (hU : ∀ k', U k' ≠ 0 → Bound k' (U k')) (hn : 6 ≤ n)
    (hc : ∀ a < 792, covOk a = true)
    (hb : ∀ j < 66, blockOk k n U (threeReps4.getD j 0) (IT.get [] j) (TT.get .nil j) = true)
    (hr : ∀ j < 25506, repOk k TT (sixReps.get 0 j) = true) : Bound k n := by
  refine points_wide (its := itsOf IT) hU (cov_six hc) hn (fun ρ it hit => ?_) fun m hm => ?_
  · rw [itsOf] at hit
    split_ifs at hit with h
    · exact absurd hit List.not_mem_nil
    · obtain ⟨h4, h5⟩ := baseNo_ok _ h
      have h6 := hb _ h5
      rw [blockOk, Bool.and_eq_true] at h6
      have h7 := h6.1
      simp only [Block.ok, Bool.and_eq_true] at h7
      have h8 := List.all_eq_true.1 h7.1.1.2 it hit
      rwa [h4] at h8
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hm
    have h := hr j (List.mem_range.1 hj)
    generalize sixReps.get 0 j = m at h ⊢
    rw [repOk, force_eq, force_eq, Bool.or_eq_true] at h
    rcases h with h | h
    · refine .inr ?_
      rw [sum_orders (by omega), show (bases.map fun a =>
        baseSum k n U (itsOf IT) (idx 3 4 (colOf 3 m) (a.1 :: a.2.1 :: a.2.2))) =
        (baseList.map (idx 3 4 (colOf 3 m))).map (baseSum k n U (itsOf IT)) by
          simp only [baseList, List.map_map]; rfl]
      have hlt : ∀ a ∈ baseList.map (idx 3 4 (colOf 3 m)), a < 4782969 := fun a ha => by
        obtain ⟨L, hL, rfl⟩ := List.mem_map.1 ha
        exact idx_lt (colOf_lt (by norm_num) m) (baseList_spec L hL).1
      have hlen : (baseList.map (idx 3 4 (colOf 3 m))).length = 15 := by
        rw [List.length_map]
        decide +kernel
      rw [total6_iff, comb24] at h
      rw [← pack24_sum _ _ fun a ha => (hlt a ha).trans (by norm_num), hlen]
      have key : ∀ j ∈ range 15, baseSum k n U (itsOf IT)
          ((pack24 (baseList.map (idx 3 4 (colOf 3 m))) >>> (24 * j)) % 2 ^ 24) =
          (idxVal TT ((pack24 (baseList.map (idx 3 4 (colOf 3 m))) >>> (24 * j)) % 2 ^ 24) : ℤ) -
            2 ^ 127 * idxLen ((pack24 (baseList.map (idx 3 4 (colOf 3 m))) >>> (24 * j)) % 2 ^ 24) := by
        intro j hj
        rw [idx_sum hb]
        · ring
        · have : ∀ (l : List ℕ) (j : ℕ), (∀ a ∈ l, a < 4782969) →
              (pack24 l >>> (24 * j)) % 2 ^ 24 < 4782969 := by
            intro l
            induction l with
            | nil => intro j _; simp [pack24]
            | cons a l ih =>
              intro j h
              have ha := h a List.mem_cons_self
              cases j with
              | zero =>
                rw [mul_zero, Nat.shiftRight_zero, pack24, Nat.add_mul_mod_self_left,
                  Nat.mod_eq_of_lt (ha.trans (by norm_num))]
                exact ha
              | succ j =>
                rw [show 24 * (j + 1) = 24 + 24 * j by ring, Nat.shiftRight_add, pack24,
                  Nat.shiftRight_eq_div_pow (a + _) 24, Nat.add_mul_div_left _ _ (by positivity),
                  Nat.div_eq_of_lt (ha.trans (by norm_num)), zero_add]
                exact ih j fun a ha => h a (List.mem_cons_of_mem _ ha)
          exact this _ _ hlt
      rw [sum_congr rfl key, sum_sub_distrib, ← mul_sum, ← Nat.cast_sum, ← Nat.cast_sum]
      rw [zero_add, zero_add] at h
      have h' : ((∑ j ∈ range 15, idxVal TT ((pack24 (baseList.map (idx 3 4 (colOf 3 m))) >>>
          (24 * j)) % 2 ^ 24) : ℕ) : ℤ) < 2 ^ 127 * ((∑ j ∈ range 15, idxLen ((pack24 (baseList.map
          (idx 3 4 (colOf 3 m))) >>> (24 * j)) % 2 ^ 24) : ℕ) : ℤ) := by exact_mod_cast h
      linarith
    · exact .inl h

end Values

end LeapsInBounds.Proofs.RamseyPoints
