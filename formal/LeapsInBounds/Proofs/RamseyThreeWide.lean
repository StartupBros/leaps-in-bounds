import LeapsInBounds.Proofs.RamseyPointsWide
import LeapsInBounds.Proofs.RamseyThreeReps

/-!
# Three colors on six points: sums over all orders, from tables

The 720 orders of six points are 15 choices of the two further points `u`, `w`, 24 orders of the base
and the exchange of `u` and `w`. The code of the base under an order `s` and the patterns of `u`, `w`
are looked up; only orders that turn the base into one of the 66 representatives count.
-/

namespace LeapsInBounds.Proofs.RamseyPoints

open Finset LeapsInBounds.Proofs.RamseyCounting

/-! ### Trees -/

/-- A binary tree that holds a value for each number: 0 at the root, `2 n + 1` at the place `n` of
the left part and `2 n + 2` at the place `n` of the right part. -/
inductive Tree (α : Type) where
  | nil : Tree α
  | node (v : α) (l r : Tree α) : Tree α

noncomputable def Tree.get {α : Type} (d : α) (t : Tree α) : ℕ → α :=
  Tree.rec (motive := fun _ => ℕ → α) (fun _ => d)
    (fun v _ _ gl gr n => Nat.rec (motive := fun _ => α) v
      (fun k _ => Nat.rec (motive := fun _ => α) (gl (k / 2)) (fun _ _ => gr (k / 2)) (k % 2)) n) t

open Lean in
/-- The tree with the terms `f i`, `i < n`; this part holds `f (a * j + b)` at the place `j`. -/
partial def treeE (ty : Expr) (f : ℕ → Expr) (n : ℕ) (a : ℕ := 1) (b : ℕ := 0) : Expr :=
  if n ≤ b then mkApp (mkConst ``Tree.nil) ty
  else mkApp4 (mkConst ``Tree.node) ty (f b) (treeE ty f n (2 * a) (a + b)) (treeE ty f n (2 * a) (2 * a + b))

/-! ### Orders of the base -/

/-- The orders of four places. -/
def ords : List (List ℕ) := lists 4 4

/-- The choices of `w > u` and the other points, the last one first. -/
def bases : List (ℕ × ℕ × List ℕ) :=
  (List.range 6).flatMap fun w => (List.range w).map fun u =>
    (w, u, ((List.range 6).filter fun i => !(i == u || i == w)).reverse)

/-- All orders of six points. -/
def allOrders : List (List ℕ) := bases.flatMap fun a => ords.flatMap fun s =>
  [a.1 :: a.2.1 :: s.map (at' 0 a.2.2), a.2.1 :: a.1 :: s.map (at' 0 a.2.2)]

lemma nodup_lists (N : ℕ) : ∀ n, (lists N n).Nodup
  | 0 => List.nodup_singleton _
  | n + 1 => by
    rw [lists, List.nodup_flatMap]
    refine ⟨fun l _ => ?_, (nodup_lists N n).imp fun {l l'} hne => ?_⟩
    · exact (List.nodup_range.filter _).map fun a c h => (List.cons.inj h).1
    · intro x hx hx'
      obtain ⟨a, _, rfl⟩ := List.mem_map.1 hx
      obtain ⟨c, _, h⟩ := List.mem_map.1 hx'
      exact hne (List.cons.inj h).2.symm

/-- Is `l` in `allOrders`? -/
def inOrders : List ℕ → Bool
  | w :: u :: z => bases.any fun a => ((a.1 == w && a.2.1 == u) || (a.1 == u && a.2.1 == w)) &&
      ords.any fun s => s.map (at' 0 a.2.2) == z
  | _ => false

lemma mem_allOrders : ∀ {l : List ℕ}, inOrders l = true → l ∈ allOrders
  | w :: u :: z, h => by
    simp only [inOrders, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨a, ha, h1, s, hs, rfl⟩ := h
    refine List.mem_flatMap.2 ⟨a, ha, List.mem_flatMap.2 ⟨s, hs, ?_⟩⟩
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  | [], h => by simp [inOrders] at h
  | [_], h => by simp [inOrders] at h

set_option maxRecDepth 100000 in
lemma inOrders_all : (lists 6 6).all inOrders = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma length_all : allOrders.length ≤ (lists 6 6).length := by decide +kernel

lemma lists_perm : (lists 6 6).Perm allOrders :=
  ((nodup_lists 6 6).subperm fun _ hl =>
    mem_allOrders (List.all_eq_true.1 inOrders_all _ hl)).perm_of_length_le length_all

/-- The pattern `p` after the base is put in the order `s`. -/
def pPat (s : List ℕ) (p : ℕ) : ℕ := patt 3 (fun i _ => digit 3 p i) s 0

/-- The code `ρ` after the base is put in the order `s`. -/
def pRoot (s : List ℕ) (ρ : ℕ) : ℕ := root 3 (colOf 3 ρ) s

lemma patt_order {x : ℕ → ℕ → ℕ} (hx : ∀ a b, x a b < 3) (z : List ℕ) (u : ℕ) :
    ∀ s : List ℕ, (∀ i ∈ s, i < z.length) →
      patt 3 x (s.map (at' 0 z)) u = pPat s (patt 3 x z u)
  | [], _ => rfl
  | i :: s, h => by
    have ih := patt_order hx z u s fun i hi => h i (List.mem_cons_of_mem _ hi)
    rw [pPat] at ih ⊢
    simp only [List.map_cons, patt, List.length_map]
    rw [ih, digit_patt hx 0 u z i (h i List.mem_cons_self)]

lemma root_order {x : ℕ → ℕ → ℕ} (hx : ∀ a b, x a b < 3) (sym : ∀ a b, x a b = x b a) (z s : List ℕ)
    (hs : s.Nodup) (h : ∀ i ∈ s, i < z.length) :
    root 3 x (s.map (at' 0 z)) = pRoot s (root 3 x z) := by
  rw [root_map, pRoot]
  exact root_congr hs fun i hi j hj hij => (colOf_eq hx sym 0 hij (h i hi) (h j hj)).symm

lemma colOf_comm (r m i j : ℕ) : colOf r m i j = colOf r m j i := by
  unfold colOf
  rcases lt_trichotomy i j with h | h | h
  · rw [ite_eq_left_iff.2 fun h' => absurd h h', ite_eq_right_iff.2 fun h' => absurd h' (by omega)]
  · rw [h]
  · rw [ite_eq_right_iff.2 fun h' => absurd h' (by omega), ite_eq_left_iff.2 fun h' => absurd h h']

lemma colOf_lt {r : ℕ} (hr : 0 < r) (m i j : ℕ) : colOf r m i j < r := by
  unfold colOf digit
  split_ifs <;> exact Nat.mod_lt _ hr

lemma ords_spec : ∀ s ∈ ords, s.Nodup ∧ ∀ i ∈ s, i < 4 := by decide +kernel

lemma bases_spec : ∀ a ∈ bases, a.2.2.length = 4 := by decide +kernel

lemma sum_flat {α β : Type} (g : α → List β) (F : β → ℤ) : ∀ L : List α,
    ((L.flatMap g).map F).sum = (L.map fun a => ((g a).map F).sum).sum
  | [] => rfl
  | a :: L => by
    rw [List.flatMap_cons, List.map_append, List.sum_append, sum_flat g F L, List.map_cons,
      List.sum_cons]

lemma sum_mul_two {α : Type} (F : α → ℤ) : ∀ L : List α,
    (L.map fun a => 2 * F a).sum = 2 * (L.map F).sum
  | [] => rfl
  | a :: L => by simp only [List.map_cons, List.sum_cons, sum_mul_two F L]; ring

section Values
variable {k : Fin 3 → ℕ} {n : ℕ} {U : (Fin 3 → ℕ) → ℕ} {its : ℕ → List Item}

lemma fn_symm (hm : 1 ≤ n - 4) (ρ : ℕ) (it : Item) (p q : ℕ) :
    it.fn 3 4 k n U ρ p q = it.fn 3 4 k n U ρ q p := by
  cases it with
  | sq a => rw [fn_sq hm, fn_sq hm]; ring
  | mul v t t' => rw [fn_mul hm, fn_mul hm]; ring
  | slack v t t' => rw [fn_slack hm, fn_slack hm]; ring

lemma valAt_symm (hm : 1 ≤ n - 4) (ρ p q : ℕ) :
    valAt 3 4 k n U its ρ p q = valAt 3 4 k n U its ρ q p :=
  congrArg List.sum (List.map_congr_left fun it _ => fn_symm hm ρ it p q)

/-- The sum over the orders of the base, for the code `i` of a base with two points. -/
def baseSum (k : Fin 3 → ℕ) (n : ℕ) (U : (Fin 3 → ℕ) → ℕ) (its : ℕ → List Item) (i : ℕ) : ℤ :=
  (ords.map fun s => valAt 3 4 k n U its (pRoot s (i / 6561)) (pPat s (i % 81)) (pPat s (i / 81 % 81))).sum

theorem sum_orders (hm : 1 ≤ n - 4) (m : ℕ) :
    ((lists 6 6).map fun L => valIdx 3 4 k n U its (idx 3 4 (colOf 3 m) L)).sum =
      2 * (bases.map fun a =>
        baseSum k n U its (idx 3 4 (colOf 3 m) (a.1 :: a.2.1 :: a.2.2))).sum := by
  have hx : ∀ a b, colOf 3 m a b < 3 := colOf_lt (by norm_num) m
  have sym := colOf_comm 3 m
  rw [(lists_perm.map _).sum_eq, allOrders, sum_flat, ← sum_mul_two]
  refine congrArg _ (List.map_congr_left fun a ha => ?_)
  obtain ⟨w, u, z⟩ := a
  have hz : z.length = 4 := bases_spec _ ha
  have hu := patt_lt hx u z
  have hw := patt_lt hx w z
  rw [hz] at hu hw
  have e : idx 3 4 (colOf 3 m) (w :: u :: z) = patt 3 (colOf 3 m) z u + 3 ^ 4 * patt 3 (colOf 3 m) z w +
    3 ^ 4 * 3 ^ 4 * root 3 (colOf 3 m) z := rfl
  rw [baseSum, sum_flat, ← sum_mul_two]
  refine congrArg _ (List.map_congr_left fun s hs => ?_)
  obtain ⟨h1, h2⟩ := ords_spec s hs
  have h3 : ∀ i ∈ s, i < z.length := by rw [hz]; exact h2
  have hlen : (s.map (at' 0 z)).length = 4 := by
    have : ∀ s ∈ ords, s.length = 4 := by decide +kernel
    rw [List.length_map, this s hs]
  have b1 := patt_lt hx u (s.map (at' 0 z))
  have b2 := patt_lt hx w (s.map (at' 0 z))
  rw [hlen] at b1 b2
  have g1 : idx 3 4 (colOf 3 m) (w :: u :: z) / 6561 = root 3 (colOf 3 m) z := by rw [e]; omega
  have g2 : idx 3 4 (colOf 3 m) (w :: u :: z) % 81 = patt 3 (colOf 3 m) z u := by rw [e]; omega
  have g3 : idx 3 4 (colOf 3 m) (w :: u :: z) / 81 % 81 = patt 3 (colOf 3 m) z w := by rw [e]; omega
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, idx]
  simp only [idx] at g1 g2 g3
  rw [valIdx_mk b1 b2, valIdx_mk b2 b1, g1, g2, g3, ← patt_order hx z u s h3, ← patt_order hx z w s h3,
    ← root_order hx sym z s h1 h3, valAt_symm hm _ (patt 3 (colOf 3 m) (s.map (at' 0 z)) w)]
  ring

end Values

end LeapsInBounds.Proofs.RamseyPoints
