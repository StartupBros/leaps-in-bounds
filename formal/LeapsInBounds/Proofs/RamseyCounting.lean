module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import LeapsInBounds.Statements.Ramsey
public import LeapsInBounds.Statements.ThreeColorRamsey
import Mathlib.Tactic.FinCases

/-!
# Colorings without monochromatic cliques

`Bound k n` says `R(k) ≤ n` for colorings of the pairs of any finite set, `nbhd` is the
neighborhood of a point in one color, and `Free` says that a set has no forbidden clique. Here
are the facts the counting of `RamseyEdgeCounting` rests on: trivial cells, permutations of the
colors, the degrees of a free set, the classical neighborhood recursion with its parity
refinement (`step`), and the translation to and from the registry's statements.
-/

namespace LeapsInBounds.Proofs.RamseyCounting

open Finset

public section

variable {r n m M : ℕ} {k : Fin r → ℕ}

/-- `R(k) ≤ n`: whenever the pairs of at least `n` points have colors in `Fin r`, there are a
color `c` and `k c` of the points whose pairs all have color `c`. -/
def Bound (k : Fin r → ℕ) (n : ℕ) : Prop :=
  ∀ (V : Type) [DecidableEq V] (col : V → V → Fin r), (∀ x y, col x y = col y x) →
    ∀ S : Finset V, n ≤ #S →
      ∃ c, ∃ T ⊆ S, #T = k c ∧ ∀ x ∈ T, ∀ y ∈ T, x ≠ y → col x y = c

theorem Bound.mono (h : Bound k n) (hnm : n ≤ m) : Bound k m :=
  fun V _ col sym S hS => h V col sym S (le_trans hnm hS)

/-! ### Trivial cases and symmetries -/

lemma fin2_eq_one : ∀ i : Fin 2, i ≠ 0 → i = 1 := by decide

lemma fin3_eq_one : ∀ i : Fin 3, i ≠ 0 → i ≠ 2 → i = 1 := by decide

theorem one (c : Fin r) (hc : k c ≤ 1) : Bound k 1 := by
  intro V _ col _ S hS
  obtain ⟨T, hT, hcard⟩ := exists_subset_card_eq (le_trans hc hS)
  exact ⟨c, T, hT, hcard, fun x hx y hy ne => absurd (card_le_one.1 (hcard ▸ hc) x hx y hy) ne⟩

theorem drop2 {s t : ℕ} (h : Bound ![s, t] n) : Bound ![2, s, t] n := by
  intro V _ col sym S hS
  by_cases h0 : ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ col x y = 0
  · obtain ⟨x, hx, y, hy, hne, hc⟩ := h0
    refine ⟨0, {x, y}, ?_, card_pair hne, ?_⟩
    · simp [insert_subset_iff, hx, hy]
    · intro a ha b hb hab
      simp only [mem_insert, mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · exact hc
      · rw [sym]
        exact hc
      · exact absurd rfl hab
  · obtain ⟨c, T, hT, hcard, hmono⟩ :=
      h V (fun x y => if col x y = 2 then 1 else 0) (fun x y => by simp only [sym x y]) S hS
    have h0' : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → col a b ≠ 0 :=
      fun a ha b hb hab e => h0 ⟨a, hT ha, b, hT hb, hab, e⟩
    fin_cases c
    · refine ⟨1, T, hT, hcard, fun a ha b hb hab => ?_⟩
      have e := hmono a ha b hb hab
      have f := h0' a ha b hb hab
      split_ifs at e with g
      · exact absurd e (by decide)
      · exact fin3_eq_one _ f g
    · refine ⟨2, T, hT, hcard, fun a ha b hb hab => ?_⟩
      have e := hmono a ha b hb hab
      split_ifs at e with g
      · exact g
      · exact absurd e (by decide)

theorem perm (σ : Equiv.Perm (Fin r)) (h : Bound (k ∘ σ) n) : Bound k n := by
  intro V _ col sym S hS
  obtain ⟨c, T, hT, hcard, hmono⟩ :=
    h V (fun x y => σ.symm (col x y)) (fun x y => by simp only [sym x y]) S hS
  refine ⟨σ c, T, hT, hcard, fun a ha b hb hab => ?_⟩
  rw [← hmono a ha b hb hab, Equiv.apply_symm_apply]

/-! ### Neighborhoods -/

section
variable {V : Type} [DecidableEq V] (col : V → V → Fin r) (S : Finset V)

/-- The points of `S` joined to `v` in color `c`. -/
def nbhd (c : Fin r) (v : V) : Finset V := S.filter fun w => v ≠ w ∧ col v w = c

/-- No color `c` has a clique on `k c` points of `S`. -/
def Free (k : Fin r → ℕ) : Prop :=
  ∀ c, ∀ T ⊆ S, #T = k c → ¬ ∀ x ∈ T, ∀ y ∈ T, x ≠ y → col x y = c

variable {col S}

/-- A clique of color `c` on neighbors of `v` in that color grows by `v`. -/
lemma extend (sym : ∀ x y, col x y = col y x) {T : Finset V} {v : V} {c : Fin r}
    (hT : T ⊆ nbhd col S c v) (hmono : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → col x y = c) :
    #(insert v T) = #T + 1 ∧ ∀ x ∈ insert v T, ∀ y ∈ insert v T, x ≠ y → col x y = c := by
  have h : ∀ w ∈ T, v ≠ w ∧ col v w = c := fun w hw => (mem_filter.1 (hT hw)).2
  refine ⟨card_insert_of_notMem fun hv => (h v hv).1 rfl, fun x hx y hy hxy => ?_⟩
  rcases mem_insert.1 hx with ex | hx' <;> rcases mem_insert.1 hy with ey | hy'
  · exact absurd (ex.trans ey.symm) hxy
  · rw [ex]
    exact (h y hy').2
  · rw [ey, sym]
    exact (h x hx').2
  · exact hmono x hx' y hy' hxy

lemma card_nbhd (sym : ∀ x y, col x y = col y x) (free : Free col S k) {c : Fin r}
    (hk : 1 ≤ k c) (h : Bound (Function.update k c (k c - 1)) m) {v : V} (hv : v ∈ S) :
    #(nbhd col S c v) < m := by
  by_contra! hm
  obtain ⟨c', T, hT, hcard, hmono⟩ := h V col sym _ hm
  have hTS : T ⊆ S := hT.trans (filter_subset _ _)
  by_cases e : c' = c
  · subst c'
    rw [Function.update_self] at hcard
    obtain ⟨h1, h2⟩ := extend sym hT hmono
    exact free c (insert v T) (insert_subset hv hTS) (by omega) h2
  · rw [Function.update_of_ne e] at hcard
    exact free c' T hTS hcard hmono

/-- The neighborhoods of `v` in the `r` colors partition the other points. -/
lemma sum_card_nbhd {v : V} (hv : v ∈ S) : ∑ c, #(nbhd col S c v) = #S - 1 := by
  rw [← card_erase_of_mem hv,
    card_eq_sum_card_fiberwise (f := fun w => col v w) (t := univ) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun c _ => congrArg card ?_
  ext w
  simp only [nbhd, mem_filter, mem_erase, ne_comm (a := v)]
  tauto

/-- A symmetric relation without loops holds for an even number of ordered pairs. -/
lemma even_sum_card (E : V → V → Prop) [DecidableRel E] (sym : ∀ x y, E x y → E y x)
    (irr : ∀ x, ¬ E x x) (S : Finset V) : Even (∑ v ∈ S, #(S.filter (E v))) := by
  induction S using Finset.induction with
  | empty => simp
  | insert a S ha ih =>
    have h1 : ∀ v ∈ S, #((insert a S).filter (E v)) =
        #(S.filter (E v)) + if E a v then 1 else 0 := by
      intro v _
      rw [filter_insert]
      by_cases e : E v a
      · rw [ite_eq_left e, card_insert_of_notMem (fun h => ha (mem_filter.1 h).1), ite_eq_left (sym _ _ e)]
      · rw [ite_eq_right e, ite_eq_right (fun h => e (sym _ _ h)), add_zero]
    rw [sum_insert ha, filter_insert, ite_eq_right (irr a), sum_congr rfl h1, sum_add_distrib,
      ← card_filter]
    obtain ⟨t, ht⟩ := ih
    have e : #(S.filter fun v => E a v) = #(S.filter (E a)) := rfl
    exact ⟨t + #(S.filter (E a)), by rw [e, ht]; omega⟩

end

/-! ### The recursion -/

/-- The neighborhood recursion: `R(k) ≤ ∑ c, (R(k - e_c) - 1) + 2`, and one less if the number of
points so obtained is odd and some of the terms is odd. -/
theorem step (hk : ∀ c, 1 ≤ k c) {D : Fin r → ℕ}
    (h1 : ∀ c, Bound (Function.update k c (k c - 1)) (D c + 1))
    (hn : ∑ c, D c + 2 ≤ n ∨ ∑ c, D c + 1 = n ∧ n % 2 = 1 ∧ ∃ c, D c % 2 = 1) : Bound k n := by
  intro V _ col sym S₀ hS₀
  obtain ⟨S, hS, hcard⟩ := exists_subset_card_eq hS₀
  by_contra none
  have free : Free col S k := fun c T hT ht hm => none ⟨c, T, hT.trans hS, ht, hm⟩
  have hD : ∀ v ∈ S, ∀ c, #(nbhd col S c v) ≤ D c := fun v hv c =>
    Nat.le_of_lt_succ (card_nbhd sym free (hk c) (h1 c) hv)
  have hpos : 0 < #S := by omega
  obtain ⟨v, hv⟩ := card_pos.1 hpos
  have htot : ∀ v ∈ S, ∑ c, #(nbhd col S c v) = n - 1 := fun v hv => by
    rw [sum_card_nbhd hv, hcard]
  have hle : ∑ c, #(nbhd col S c v) ≤ ∑ c, D c := sum_le_sum fun c _ => hD v hv c
  have := htot v hv
  rcases hn with hn | ⟨hn, hodd, c, hc⟩
  · omega
  have hfull : ∀ v ∈ S, #(nbhd col S c v) = D c := by
    intro w hw
    have e : ∑ c, #(nbhd col S c w) = ∑ c, D c := by
      rw [htot w hw]
      omega
    exact (sum_eq_sum_iff_of_le fun c _ => hD w hw c).1 e c (mem_univ _)
  have heven : Even (∑ v ∈ S, #(nbhd col S c v)) :=
    even_sum_card (fun v w => v ≠ w ∧ col v w = c)
      (fun x y h => ⟨h.1.symm, (sym y x).trans h.2⟩) (fun x h => h.1 rfl) S
  rw [sum_congr rfl hfull, sum_const, hcard, smul_eq_mul, Nat.even_iff, Nat.mul_mod, hodd,
    hc] at heven
  exact absurd heven (by decide)

/-! ### The registry's statements -/

theorem ofUpper2 {s t n : ℕ} (h : Ramsey.UpperBound s t n) : Bound ![s, t] n := by
  intro V _ col sym S hS
  classical
  obtain ⟨T, hT, hcard⟩ := exists_subset_card_eq hS
  obtain ⟨f⟩ : Nonempty (Fin n ≃ T) := ⟨(T.equivFinOfCardEq hcard).symm⟩
  let g : Fin n ↪ V := f.toEmbedding.trans (Function.Embedding.subtype _)
  have hg : ∀ i, g i ∈ S := fun i => hT (f i).2
  let G : SimpleGraph (Fin n) :=
    { Adj := fun i j => i ≠ j ∧ col (g i) (g j) = 0
      symm := ⟨fun i j h => ⟨h.1.symm, (sym _ _).trans h.2⟩⟩
      loopless := ⟨fun i h => h.1 rfl⟩ }
  have key : ∀ (c : Fin 2) (t : ℕ) (H : SimpleGraph (Fin n)),
      (∀ i j, H.Adj i j → col (g i) (g j) = c) → ¬ H.CliqueFree t →
      ∃ U ⊆ S, #U = t ∧ ∀ x ∈ U, ∀ y ∈ U, x ≠ y → col x y = c := by
    intro c t H hH hfree
    obtain ⟨U, hU⟩ : ∃ U, H.IsNClique t U := by
      simpa [SimpleGraph.CliqueFree] using hfree
    refine ⟨U.map g, fun x hx => ?_, by rw [card_map, hU.card_eq], fun x hx y hy hxy => ?_⟩
    · obtain ⟨i, _, rfl⟩ := mem_map.1 hx
      exact hg i
    · obtain ⟨i, hi, rfl⟩ := mem_map.1 hx
      obtain ⟨j, hj, rfl⟩ := mem_map.1 hy
      exact hH i j (hU.isClique hi hj fun e => hxy (by rw [e]))
  rcases h G with h' | h'
  · exact ⟨0, key 0 s G (fun i j h => h.2) h'⟩
  · refine ⟨1, key 1 t Gᶜ (fun i j h => ?_) h'⟩
    exact fin2_eq_one _ fun e => h.2 ⟨h.1, e⟩

theorem ofUpper3 {s t u n : ℕ} (h : ThreeColorRamsey.UpperBound s t u n) : Bound ![s, t, u] n := by
  intro V _ col sym S hS
  obtain ⟨T, hT, hcard⟩ := exists_subset_card_eq hS
  obtain ⟨f⟩ : Nonempty (Fin n ≃ T) := ⟨(T.equivFinOfCardEq hcard).symm⟩
  let g : Fin n ↪ V := f.toEmbedding.trans (Function.Embedding.subtype _)
  have hg : ∀ i, g i ∈ S := fun i => hT (f i).2
  have key : ∀ (c : Fin 3) (t : ℕ),
      ThreeColorRamsey.HasMonoClique n (fun i j => col (g i) (g j)) c t →
      ∃ U ⊆ S, #U = t ∧ ∀ x ∈ U, ∀ y ∈ U, x ≠ y → col x y = c := by
    rintro c t ⟨U, hU, hmono⟩
    refine ⟨U.map g, fun x hx => ?_, by rw [card_map, hU], fun x hx y hy hxy => ?_⟩
    · obtain ⟨i, _, rfl⟩ := mem_map.1 hx
      exact hg i
    · obtain ⟨i, hi, rfl⟩ := mem_map.1 hx
      obtain ⟨j, hj, rfl⟩ := mem_map.1 hy
      rcases lt_trichotomy i j with hij | hij | hij
      · exact hmono i hi j hj hij
      · exact absurd (congrArg g hij) hxy
      · exact (sym _ _).trans (hmono j hj i hi hij)
  rcases h (fun i j => col (g i) (g j)) with h' | h' | h'
  · exact ⟨0, key 0 s h'⟩
  · exact ⟨1, key 1 t h'⟩
  · exact ⟨2, key 2 u h'⟩

theorem toUpper2 {s t n : ℕ} (h : Bound ![s, t] n) : Ramsey.UpperBound s t n := by
  intro G
  classical
  obtain ⟨c, T, -, hcard, hmono⟩ := h (Fin n) (fun i j => if G.Adj i j then 0 else 1)
    (fun i j => by simp only [G.adj_comm i j]) univ (by simp)
  fin_cases c
  · refine .inl fun hf => hf T ⟨fun i hi j hj hij => ?_, hcard⟩
    have e := hmono i hi j hj hij
    split_ifs at e with g
    · exact g
    · exact absurd e (by decide)
  · refine .inr fun hf => hf T ⟨fun i hi j hj hij => ⟨hij, fun g => ?_⟩, hcard⟩
    have e := hmono i hi j hj hij
    rw [ite_eq_left g] at e
    exact absurd e (by decide)

theorem toUpper3 {s t u n : ℕ} (h : Bound ![s, t, u] n) :
    ThreeColorRamsey.UpperBound s t u n := by
  intro C
  have sym : ∀ x y : Fin n, C (min x y) (max x y) = C (min y x) (max y x) := fun x y => by
    rw [min_comm, max_comm]
  obtain ⟨c, T, -, hcard, hmono⟩ :=
    h (Fin n) (fun x y => C (min x y) (max x y)) sym univ (by simp)
  have key : ThreeColorRamsey.HasMonoClique n C c (![s, t, u] c) := by
    refine ⟨T, hcard, fun a ha b hb hab => ?_⟩
    have e := hmono a ha b hb hab.ne
    rwa [min_eq_left hab.le, max_eq_right hab.le] at e
  fin_cases c
  · exact .inl key
  · exact .inr (.inl key)
  · exact .inr (.inr key)

end

end LeapsInBounds.Proofs.RamseyCounting
