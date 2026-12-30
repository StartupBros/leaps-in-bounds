import LeapsInBounds.Proofs.RamseyPointsMain

/-!
# The counting bound, for any way to evaluate the certificate

`points_wide` is `points_good` with the certificate as a function `its` from the codes of the base to
lists of items, and its condition as a statement on integers: on every representative without a
forbidden clique the values of the items, summed over all orders of the points, are negative.
-/

namespace LeapsInBounds.Proofs.RamseyPoints

open Finset LeapsInBounds.Proofs.RamseyCounting

/-- The value of the items for the base `ρ` at the patterns `p`, `q` of two points. -/
def valAt (r b : ℕ) (k : Fin r → ℕ) (n : ℕ) (U : (Fin r → ℕ) → ℕ) (its : ℕ → List Item)
    (ρ p q : ℕ) : ℤ := ((its ρ).map fun it => it.fn r b k n U ρ p q).sum

/-- The value at an index `p + r ^ b * q + r ^ b * r ^ b * ρ`. -/
def valIdx (r b : ℕ) (k : Fin r → ℕ) (n : ℕ) (U : (Fin r → ℕ) → ℕ) (its : ℕ → List Item) (i : ℕ) : ℤ :=
  valAt r b k n U its (i / (r ^ b * r ^ b)) (i % (r ^ b * r ^ b) % r ^ b) (i % (r ^ b * r ^ b) / r ^ b)

lemma valIdx_mk {r b : ℕ} {k : Fin r → ℕ} {n : ℕ} {U : (Fin r → ℕ) → ℕ} {its : ℕ → List Item}
    {p q ρ : ℕ} (hp : p < r ^ b) (hq : q < r ^ b) :
    valIdx r b k n U its (p + r ^ b * q + r ^ b * r ^ b * ρ) = valAt r b k n U its ρ p q := by
  have hR : 0 < r ^ b := by omega
  have h : p + r ^ b * q < r ^ b * r ^ b := by
    calc _ < r ^ b * (q + 1) := by rw [mul_add, mul_one]; omega
      _ ≤ _ := Nat.mul_le_mul_left _ hq
  rw [valIdx, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt h, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp,
    Nat.add_mul_div_left _ _ hR, Nat.div_eq_of_lt hp, zero_add]

/-- A sum over tuples as a sum over lists. -/
lemma sum_lists {N : ℕ} (n : ℕ) (f : List ℕ → ℤ) :
    ∑ q ∈ tuples (univ : Finset (Fin N)) n, f ((lst q).map Fin.val) = ((lists N n).map f).sum := by
  have h1 := sum_run (N := N) n fun l => (f l).toNat
  have h2 := sum_run (N := N) n fun l => (-f l).toNat
  rw [run_eq] at h1 h2
  have e : ∀ L : List (List ℕ), (L.map f).sum =
      (((L.map fun l => (f l).toNat).sum : ℕ) : ℤ) - ((L.map fun l => (-f l).toNat).sum : ℕ) := by
    intro L
    induction L with
    | nil => rfl
    | cons l L ih =>
      simp only [List.map_cons, List.sum_cons, Nat.cast_add]
      rw [ih]
      have := Int.toNat_sub_toNat_neg (f l)
      omega
  rw [e, ← h1, ← h2, ← sum_sub_distrib]
  exact sum_congr rfl fun q _ => (Int.toNat_sub_toNat_neg _).symm

/-- The value of a certificate on a coloring of the tuple. -/
def patV {r b : ℕ} (k : Fin r → ℕ) (n : ℕ) (U : (Fin r → ℕ) → ℕ) (its : ℕ → List Item)
    (x : Fin (b + 2) → Fin (b + 2) → Fin r) : ℤ :=
  let z : List (Fin (b + 2)) := lst (Fin.init (Fin.init (id : Fin (b + 2) → Fin (b + 2))))
  valAt r b k n U its (root r (num x) z) (patt r (num x) z (Fin.last b).castSucc)
    (patt r (num x) z (Fin.last (b + 1)))

lemma patV_pat {V : Type} {r b : ℕ} {k : Fin r → ℕ} {n : ℕ} {U : (Fin r → ℕ) → ℕ} {its : ℕ → List Item}
    (col : V → V → Fin r) (q : Fin (b + 2) → V) :
    patV k n U its (pat col q) = valAt r b k n U its (root r (num col) (lst (Fin.init (Fin.init q))))
      (patt r (num col) (lst (Fin.init (Fin.init q))) (q (Fin.last b).castSucc))
      (patt r (num col) (lst (Fin.init (Fin.init q))) (q (Fin.last (b + 1)))) := by
  have e : lst (Fin.init (Fin.init q)) = (lst (Fin.init (Fin.init
      (id : Fin (b + 2) → Fin (b + 2))))).map q := by
    rw [lst_map]
    rfl
  rw [e, root_map, patt_map, patt_map]
  rfl

theorem points_wide {r b : ℕ} {reps : List ℕ} {k : Fin r → ℕ} {n : ℕ}
    {U : (Fin r → ℕ) → ℕ} {its : ℕ → List Item} (hU : ∀ k', U k' ≠ 0 → Bound k' (U k'))
    (cov : Cov r (b + 2) reps) (hb : b + 2 ≤ n)
    (hok : ∀ ρ, ∀ it ∈ its ρ, it.ok r b k U ρ = true)
    (h : ∀ m ∈ reps, forbidden r (b + 2) k m = true ∨ ((lists (b + 2) (b + 2)).map fun L =>
      valIdx r b k n U its (idx r b (colOf r m) L)).sum < 0) : Bound k n := by
  intro V _ col sym S₀ hS₀
  obtain ⟨S, hS, hcard⟩ := exists_subset_card_eq hS₀
  by_contra none
  have free : Free col S k := fun c T hT ht hm => none ⟨c, T, hT.trans hS, ht, hm⟩
  refine absurd_of_points sym free (N := b + 2) (by omega) (patV k n U its) ?_ ?_
  · simp only [patV_pat]
    rw [sum_tuples_two (S := S) (b := b) fun z u w => valAt r b k n U its (root r (num col) (lst z))
      (patt r (num col) (lst z) u) (patt r (num col) (lst z) w)]
    refine sum_nonneg fun z hz => ?_
    have h1 := cert_nonneg (n := n) sym free hcard (by omega) hU hz
      [⟨root r (num col) (lst z), its (root r (num col) (lst z))⟩] fun B hB => by
        rw [List.mem_singleton.1 hB]
        exact List.all_eq_true.2 (hok _)
    simpa [certVal, valAt] using h1
  · intro x xsym ha
    have hnod : (lst (id : Fin (b + 2) → Fin (b + 2))).Nodup := by
      have : ∀ {n : ℕ} (q : Fin n → Fin (b + 2)), Function.Injective q → (lst q).Nodup := by
        intro n
        induction n with
        | zero => intro _ _; exact List.nodup_nil
        | succ n ih =>
          intro q hq
          refine List.nodup_cons.2 ⟨fun h => ?_, ih _ fun i j e => Fin.castSucc_injective _ (hq e)⟩
          obtain ⟨i, hi⟩ := mem_lst.1 h
          exact absurd (hq hi) (Fin.castSucc_lt_last i).ne
      exact this _ Function.injective_id
    obtain ⟨l', hp, hm⟩ := cov (num x) (num_lt x) (fun a c => by rw [num, xsym]; rfl)
      (lst (id : Fin (b + 2) → Fin (b + 2))) hnod (length_lst _)
    have hlen : l'.length = b + 2 := by rw [hp.length_eq, length_lst]
    have hnod' : l'.Nodup := hp.nodup_iff.2 hnod
    let d : Fin (b + 2) := 0
    let τ : Fin (b + 2) → Fin (b + 2) := fun i => at' d l' i
    have hτ : τ ∈ tuples (univ : Finset (Fin (b + 2))) (b + 2) := by
      refine mem_tuples.2 ⟨fun _ => mem_univ _, fun i j e => ?_⟩
      have h1 := map_at' d l'
      have h2 : ((List.range l'.length).map (at' d l')).Nodup := h1.nodup_iff.2 hnod'
      have := List.inj_on_of_nodup_map h2 (List.mem_range.2 (by rw [hlen]; exact i.isLt))
        (List.mem_range.2 (by rw [hlen]; exact j.isLt)) e
      exact Fin.ext this
    set m := root r (num x) l' with hmdef
    have hcol : ∀ i j : Fin (b + 2), i ≠ j → colOf r m i j = num x (τ i) (τ j) := fun i j hij =>
      colOf_eq (num_lt x) (fun a c => by rw [num, xsym]; rfl) d (fun e => hij (Fin.ext e))
        (by rw [hlen]; exact i.isLt) (by rw [hlen]; exact j.isLt)
    have hsum : ∑ q ∈ tuples (univ : Finset (Fin (b + 2))) (b + 2), patV k n U its (pat x q) =
        ∑ q ∈ tuples (univ : Finset (Fin (b + 2))) (b + 2), patV k n U its (pat x (τ ∘ q)) :=
      (sum_precomp hτ fun q => patV k n U its (pat x q)).symm
    have hval : ∀ q ∈ tuples (univ : Finset (Fin (b + 2))) (b + 2),
        patV k n U its (pat x (τ ∘ q)) =
          valIdx r b k n U its (idx r b (colOf r m) ((lst q).map Fin.val)) := by
      intro q hq
      have hinj := (mem_tuples.1 hq).2
      have e0 : (lst q).map Fin.val = (q (Fin.last (b + 1))).val :: (q (Fin.last b).castSucc).val ::
          (lst (Fin.init (Fin.init q))).map Fin.val := rfl
      have hz : ∀ i, i ∈ lst (Fin.init (Fin.init q)) → ∃ j : Fin b, q j.castSucc.castSucc = i :=
        fun i hi => mem_lst.1 hi
      have hzn : (lst (Fin.init (Fin.init q))).Nodup := by
        have : (lst q).Nodup := by
          have e : lst q = (lst (id : Fin (b + 2) → Fin (b + 2))).map q := by
            rw [lst_map]
            rfl
          rw [e]
          exact hnod.map hinj
        exact (List.nodup_cons.1 (List.nodup_cons.1 this).2).2
      have hp1 : ∀ (v : Fin (b + 2)), (∀ j : Fin b, q j.castSucc.castSucc ≠ v) →
          patt r (colOf r m) ((lst (Fin.init (Fin.init q))).map Fin.val) v.val =
            patt r (num x) (lst (Fin.init (Fin.init (τ ∘ q)))) (τ v) := by
        intro v hv
        rw [patt_map Fin.val (colOf r m) v,
          show lst (Fin.init (Fin.init (τ ∘ q))) = (lst (Fin.init (Fin.init q))).map τ by
            rw [lst_map]; rfl, patt_map τ (num x) v]
        refine patt_congr fun i hi => ?_
        obtain ⟨j, hj⟩ := hz i hi
        exact hcol i v fun e => hv j (hj.trans e)
      have hr1 : root r (colOf r m) ((lst (Fin.init (Fin.init q))).map Fin.val) =
          root r (num x) (lst (Fin.init (Fin.init (τ ∘ q)))) := by
        rw [root_map Fin.val (colOf r m),
          show lst (Fin.init (Fin.init (τ ∘ q))) = (lst (Fin.init (Fin.init q))).map τ by
            rw [lst_map]; rfl, root_map τ (num x)]
        exact root_congr hzn fun i _ j _ hij => hcol i j hij
      have hu := hp1 (q (Fin.last b).castSucc) fun j e => by
        have := hinj e
        exact absurd (Fin.castSucc_injective _ this) (Fin.castSucc_lt_last j).ne
      have hw := hp1 (q (Fin.last (b + 1))) fun j e =>
        absurd (hinj e) (Fin.castSucc_lt_last _).ne
      rw [patV_pat, e0]
      simp only [idx]
      have b1 := patt_lt (num_lt x) ((τ ∘ q) (Fin.last b).castSucc) (lst (Fin.init (Fin.init (τ ∘ q))))
      have b2 := patt_lt (num_lt x) ((τ ∘ q) (Fin.last (b + 1))) (lst (Fin.init (Fin.init (τ ∘ q))))
      rw [length_lst] at b1 b2
      rw [hu, hw, hr1]
      exact (valIdx_mk b1 b2).symm
    rw [hsum, sum_congr rfl hval,
      sum_lists (b + 2) fun L => valIdx r b k n U its (idx r b (colOf r m) L)]
    have hfb : forbidden r (b + 2) k m = false :=
      not_forbidden (x := fun i j => x (τ i) (τ j)) (fun i j => xsym _ _)
        (fun c T hT hc => ha c (T.image τ)
          ((card_image_of_injective _ (mem_tuples.1 hτ).2).trans hT) fun i hi j hj hij => by
            obtain ⟨i', hi', rfl⟩ := mem_image.1 hi
            obtain ⟨j', hj', rfl⟩ := mem_image.1 hj
            exact hc i' hi' j' hj' fun e => hij (congrArg τ e))
        fun i j hij => hcol i j hij
    rcases h m hm with h1 | h1
    · rw [hfb] at h1
      exact absurd h1 (by decide)
    · exact h1

end LeapsInBounds.Proofs.RamseyPoints
