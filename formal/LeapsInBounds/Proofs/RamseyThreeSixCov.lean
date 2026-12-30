import LeapsInBounds.Proofs.RamseyThreeSixReps

/-!
# Every coloring of six points has an order whose code is a representative
-/

namespace LeapsInBounds.Proofs.RamseyPoints

open Finset LeapsInBounds.Proofs.RamseyCounting

/-- `cov_step` with any proof that each new point has a good order. -/
theorem cov_step' {r n : ℕ} {reps mem : List ℕ} (h : Cov r n reps)
    (hs : ∀ m ∈ reps, ∀ e < r ^ n, ∃ l, isOrder l (n + 1) = true ∧
      root r (colOf r (m + r ^ tri n * e)) l ∈ mem) : Cov r (n + 1) mem := by
  intro α x hx sym l hl hlen
  obtain ⟨v, l0, rfl⟩ : ∃ v l0, l = v :: l0 := by
    cases l with
    | nil => simp at hlen
    | cons v l0 => exact ⟨v, l0, rfl⟩
  obtain ⟨h1, h2⟩ := List.nodup_cons.1 hl
  obtain ⟨l1, hp, hm⟩ := h x hx sym l0 h2 (by simpa using hlen)
  have hlen1 : l1.length = n := by rw [hp.length_eq]; simpa using hlen
  have hpl : patt r x l1 v < r ^ n := by
    have := patt_lt hx v l1
    rwa [hlen1] at this
  obtain ⟨o, h3, h4⟩ := hs _ hm (patt r x l1 v) hpl
  have hcode : root r x l1 + r ^ tri n * patt r x l1 v = root r x (v :: l1) := by rw [root, hlen1]
  rw [hcode] at h4
  have ho : o.Perm (List.range (n + 1)) := isOrder_perm h3
  have hL : (v :: l1).length = n + 1 := by rw [List.length_cons, hlen1]
  have hmap : (o.map (at' v (v :: l1))).Perm (v :: l1) :=
    (ho.map _).trans (by rw [← hL]; exact map_at' v _)
  refine ⟨o.map (at' v (v :: l1)), hmap.trans (hp.cons v), ?_⟩
  rw [root_map]
  have hn : o.Nodup := ho.nodup_iff.2 List.nodup_range
  have hlt : ∀ i ∈ o, i < (v :: l1).length := fun i hi => by
    rw [hL]
    exact List.mem_range.1 (ho.mem_iff.1 hi)
  rw [root_congr hn fun i hi j hj hij => (colOf_eq hx sym v hij (hlt i hi) (hlt j hj)).symm]
  exact h4

lemma rev_eq (m : ℕ) : rev m = ∑ e ∈ range 16, digit 3 m e * (2 ^ 32) ^ (15 - e) := by
  rw [rev, below_eq]

lemma rev_add {c : ℕ} (hc : c < 59049) (e : ℕ) : rev c + rev (59049 * e) = rev (c + 59049 * e) := by
  rw [rev_eq, rev_eq, rev_eq, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← add_mul]
  refine congrArg (· * _) ?_
  have h59 : (59049 : ℕ) = 3 ^ 10 := by norm_num
  rw [h59] at hc ⊢
  have z : ∀ i, digit 3 0 i = 0 := fun i => by simp [digit]
  by_cases h : i < 10
  · have h1 := digit_low (r := 3) (p := c) (a := e) h (by norm_num)
    have h2 := digit_low (r := 3) (p := 0) (a := e) h (by norm_num)
    rw [zero_add, z] at h2
    rw [h1, h2, add_zero]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h)
    have h1 := digit_high (r := 3) (a := e) (i := j) hc
    have h2 := digit_high (r := 3) (p := 0) (b := 10) (a := e) (i := j) (by positivity)
    have h3 : digit 3 c (10 + j) = 0 := by
      rw [digit, Nat.div_eq_of_lt (hc.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    rw [zero_add] at h2
    rw [h1, h2, h3, zero_add]

set_option maxRecDepth 100000 in
lemma revTop_ok : allFrom (fun e => Nat.beq (revTop.get 0 e) (rev (59049 * e))) 0 243 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma orders_ok : allFrom orderOk 0 720 = true := by decide +kernel

/-- The representatives as a list. -/
noncomputable def sixList : List ℕ := (List.range 25506).map (sixReps.get 0)

lemma slot_good {m d : ℕ} (h : slotOk (rev m) d = true) :
    ∃ l, isOrder l 6 = true ∧ root 3 (colOf 3 m) l ∈ sixList := by
  simp only [slotOk, force_eq, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  replace h3 := Nat.eq_of_beq_eq_true h3
  have ho := allFrom_iff.1 orders_ok _ (Nat.zero_le _) (by simpa using h1)
  simp only [orderOk, force_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range, Nat.blt_eq] at ho
  obtain ⟨⟨h4, h5⟩, h6⟩ := ho
  replace h6 := Nat.eq_of_beq_eq_true h6
  refine ⟨_, h4, List.mem_map.2 ⟨d / 1024, List.mem_range.2 h2, ?_⟩⟩
  have hl : ∀ i ∈ orderList.get [] (d % 1024), i < 6 := fun i hi =>
    List.mem_range.1 ((isOrder_perm h4).mem_iff.1 hi)
  have hp : (2 : ℕ) ^ 480 = (2 ^ 32) ^ 15 := by rw [← pow_mul]
  rw [root_sum (N := 6) m hl, ← h3, h6, below_eq, rev_eq, Nat.shiftRight_eq_div_pow, hp]
  exact conv le_rfl (fun e => Nat.le_of_lt_succ (Nat.mod_lt _ (by norm_num))) h5

theorem cov_six (h : ∀ a < 792, covOk a = true) : Cov 3 6 sixList := by
  refine cov_step' threeCov5 fun m hm e he => ?_
  obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.1 hm
  have hlen : threeReps5.length = 792 := by decide +kernel
  have h1 := h a (by omega)
  rw [covOk, show threeReps5.getD a 0 = threeReps5[a] by simp [ha]] at h1
  simp only [force_eq, rowOk, Bool.and_eq_true, Nat.blt_eq] at h1
  have h2 := allFrom_iff.1 h1.2 e (Nat.zero_le _) (by simpa using he)
  have h3 := allFrom_iff.1 revTop_ok e (Nat.zero_le _) (by simpa using he)
  rw [Nat.eq_of_beq_eq_true h3, rev_add h1.1] at h2
  exact slot_good h2

end LeapsInBounds.Proofs.RamseyPoints
