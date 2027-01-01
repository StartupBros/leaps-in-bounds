module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.List.Lemmas
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring

public import LeapsInBounds.Statements.BookRamsey

/-!
Five-vertex flag verifier, adapted from the BookRamseyRooted and BookRamseyClasses
proofs in this repository at 4ed82d2. This self-contained version uses the Lean
4.36 names for the conditional and set lemmas and drops unused hypotheses and
tactics. The separate namespace allows joint replay with the original proofs.
-/

@[expose] public section

section
/- Codes -/
/-! Codes of small coloured graphs. Vertex `i` of an ordered `u`-tuple owns the
bits `tri i + j`: adjacency to the earlier vertex `j < i`, and at `j = i` the
bit "not a red neighbour of the root". -/

namespace LeapsInBounds.Proofs.BookRamsey613.Tuples

def tri (i : ℕ) : ℕ := i * (i + 1) / 2

theorem tri_succ (i : ℕ) : tri (i + 1) = tri i + (i + 1) := by
  unfold tri
  rw [show (i + 1) * (i + 1 + 1) = i * (i + 1) + 2 * (i + 1) by ring,
    Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]

theorem tri_mono {a b : ℕ} (h : a ≤ b) : tri a ≤ tri b := by
  unfold tri
  exact Nat.div_le_div_right (Nat.mul_le_mul h (by omega))

def pos (a b : ℕ) : ℕ := if a < b then tri b + a else tri a + b

theorem pos_comm (a b : ℕ) : pos a b = pos b a := by
  unfold pos
  rcases Nat.lt_trichotomy a b with h | h | h
  · rw [ite_eq_left h, ite_eq_right (by omega)]
  · subst h; rfl
  · rw [ite_eq_right (by omega), ite_eq_left h]

def fromBits : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * fromBits l

theorem fromBits_lt (l : List Bool) : fromBits l < 2 ^ l.length := by
  induction l with
  | nil => simp [fromBits]
  | cons b l ih =>
    have : b.toNat ≤ 1 := Bool.toNat_le b
    simp only [fromBits, List.length_cons, pow_succ]
    omega

theorem testBit_fromBits (l : List Bool) (i : ℕ) : (fromBits l).testBit i = l.getD i false := by
  induction l generalizing i with
  | nil => simp [fromBits]
  | cons b l ih =>
    cases i with
    | zero =>
      rw [Nat.testBit_zero]
      cases b <;> simp [fromBits, Bool.toNat]
    | succ i =>
      rw [Nat.testBit_succ]
      have : (fromBits (b :: l)) / 2 = fromBits l := by
        have : b.toNat ≤ 1 := Bool.toNat_le b
        simp only [fromBits]
        omega
      rw [this, ih]
      simp

/-- The bits of one vertex `w` over the earlier vertices `ψ`. -/
def blk {V : Type*} (c : V → Bool) (adj : V → V → Bool) {t : ℕ} (ψ : Fin t → V) (w : V) : ℕ :=
  fromBits (List.ofFn (fun j => adj w (ψ j)) ++ [!c w])

theorem blk_lt {V : Type*} (c : V → Bool) (adj : V → V → Bool) {t : ℕ} (ψ : Fin t → V) (w : V) :
    blk c adj ψ w < 2 ^ (t + 1) := by
  refine lt_of_lt_of_eq (fromBits_lt _) ?_
  simp

theorem testBit_blk {V : Type*} (c : V → Bool) (adj : V → V → Bool) {t : ℕ} (ψ : Fin t → V) (w : V)
    (j : Fin t) : (blk c adj ψ w).testBit j = adj w (ψ j) := by
  rw [blk, testBit_fromBits, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by simp)]
  simp [j.isLt]

theorem testBit_blk_self {V : Type*} (c : V → Bool) (adj : V → V → Bool) {t : ℕ} (ψ : Fin t → V)
    (w : V) : (blk c adj ψ w).testBit t = !c w := by
  rw [blk, testBit_fromBits, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by simp)]
  simp

def code {V : Type*} (c : V → Bool) (adj : V → V → Bool) : (u : ℕ) → (Fin u → V) → ℕ
  | 0, _ => 0
  | u + 1, f => code c adj u (Fin.init f) + 2 ^ tri u * blk c adj (Fin.init f) (f (Fin.last u))

section
variable {V : Type*} (c : V → Bool) (adj : V → V → Bool)

theorem code_lt (u : ℕ) (f : Fin u → V) : code c adj u f < 2 ^ tri u := by
  induction u with
  | zero => simp [code, tri]
  | succ u ih =>
    have h1 := ih (Fin.init f)
    have h2 := blk_lt c adj (Fin.init f) (f (Fin.last u))
    rw [code, tri_succ, pow_add]
    calc _ < 2 ^ tri u + 2 ^ tri u * blk c adj (Fin.init f) (f (Fin.last u)) := by omega
      _ = 2 ^ tri u * (blk c adj (Fin.init f) (f (Fin.last u)) + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h2

theorem code_snoc (u : ℕ) (f : Fin u → V) (w : V) :
    code c adj (u + 1) (Fin.snoc f w) = code c adj u f + 2 ^ tri u * blk c adj f w := by
  simp only [code, Fin.init_snoc, Fin.snoc_last]

theorem testBit_code (hsym : ∀ x y, adj x y = adj y x) (u : ℕ) (f : Fin u → V) (a b : Fin u) :
    (code c adj u f).testBit (pos a b) = if a = b then !c (f a) else adj (f a) (f b) := by
  induction u with
  | zero => exact a.elim0
  | succ u ih =>
    have low : ∀ a b : Fin (u + 1), (a : ℕ) ≤ b →
        (code c adj (u + 1) f).testBit (pos a b) = if a = b then !c (f a) else adj (f a) (f b) := by
      intro a b hab
      have e : code c adj (u + 1) f =
          2 ^ tri u * blk c adj (Fin.init f) (f (Fin.last u)) + code c adj u (Fin.init f) := by
        rw [code]; ring
      have hp : pos (a : ℕ) b = tri (b : ℕ) + a := by
        rw [pos_comm]
        unfold pos
        rw [ite_eq_right (by omega)]
      rw [e, Nat.testBit_two_pow_mul_add _ (code_lt c adj u _), hp]
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp b.isLt) with hb | hb
      · have ha : (a : ℕ) < u := by omega
        have lt : tri (b : ℕ) + a < tri u := by
          have := tri_mono (show (b : ℕ) + 1 ≤ u by omega)
          rw [tri_succ] at this
          omega
        rw [ite_eq_left lt, ← hp]
        have := ih (Fin.init f) ⟨a, ha⟩ ⟨b, hb⟩
        simpa [Fin.init, Fin.ext_iff] using this
      · have nlt : ¬ tri (b : ℕ) + a < tri u := by rw [hb]; omega
        rw [ite_eq_right nlt, hb, Nat.add_sub_cancel_left]
        have bl : b = Fin.last u := Fin.ext hb
        rcases lt_or_eq_of_le hab with h | h
        · have ha : (a : ℕ) < u := by omega
          have ne : a ≠ b := fun e => by rw [e] at h; omega
          rw [ite_eq_right ne, testBit_blk c adj _ _ ⟨a, ha⟩, hsym (f a), bl]
          rfl
        · have ab : a = b := Fin.ext h
          rw [ite_eq_left ab, h, hb, testBit_blk_self, ab, bl]
    rcases le_total (a : ℕ) b with h | h
    · exact low a b h
    · rw [pos_comm, low b a h]
      by_cases e : a = b
      · subst e; rfl
      · rw [ite_eq_right e, ite_eq_right (Ne.symm e), hsym]

/-- The code of the tuple picked out by `π`, computed from the code of the whole tuple. -/
def sub {k : ℕ} : (u : ℕ) → (Fin u → Fin k) → ℕ → ℕ
  | 0, _, _ => 0
  | u + 1, π, H => sub u (Fin.init π) H + 2 ^ tri u *
      fromBits (List.ofFn (fun j : Fin u => H.testBit (pos (π (Fin.last u)) (π j.castSucc))) ++
        [H.testBit (pos (π (Fin.last u)) (π (Fin.last u)))])

theorem sub_code (hsym : ∀ x y, adj x y = adj y x) {k : ℕ} (f : Fin k → V) :
    ∀ (u : ℕ) (π : Fin u → Fin k), Function.Injective π →
      sub u π (code c adj k f) = code c adj u (f ∘ π) := by
  intro u
  induction u with
  | zero => intro π _; rfl
  | succ u ih =>
    intro π hπ
    have inj : Function.Injective (Fin.init π) := fun a b h =>
      Fin.castSucc_injective _ (hπ h)
    have ne : ∀ j : Fin u, π (Fin.last u) ≠ π j.castSucc := fun j h =>
      (Fin.castSucc_lt_last j).ne (hπ h).symm
    have he : (fun j : Fin u => (code c adj k f).testBit (pos (π (Fin.last u)) (π j.castSucc)))
        = fun j => adj ((f ∘ π) (Fin.last u)) (Fin.init (f ∘ π) j) := by
      funext j
      rw [testBit_code c adj hsym k f, ite_eq_right (ne j)]
      rfl
    have hs : (code c adj k f).testBit (pos (π (Fin.last u)) (π (Fin.last u)))
        = !c ((f ∘ π) (Fin.last u)) := by
      rw [testBit_code c adj hsym k f, ite_eq_left rfl]
      rfl
    rw [sub, code, ih (Fin.init π) inj, he, hs]
    rfl

end

end LeapsInBounds.Proofs.BookRamsey613.Tuples
end

section
/- Counting -/
/-! Sums over ordered tuples of distinct vertices. -/

open Finset

namespace LeapsInBounds.Proofs.BookRamsey613.Tuples

variable {V : Type*} [Fintype V] [DecidableEq V]

def inj (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) : Finset (Fin k → V) :=
  univ.filter Function.Injective

theorem mem_inj {k : ℕ} {f : Fin k → V} : f ∈ inj V k ↔ Function.Injective f := by
  simp [inj]

def out {k : ℕ} (f : Fin k → V) : Finset V := univ \ univ.image f

theorem mem_out {k : ℕ} {f : Fin k → V} {w : V} : w ∈ out f ↔ ∀ i, f i ≠ w := by
  simp [out]

theorem card_out {k : ℕ} {f : Fin k → V} (hf : Function.Injective f) :
    (out f).card = Fintype.card V - k := by
  rw [out, card_sdiff_of_subset (subset_univ _), card_image_of_injective _ hf]
  simp

theorem sum_inj_succ (k : ℕ) (G : (Fin (k + 1) → V) → ℤ) :
    ∑ g ∈ inj V (k + 1), G g = ∑ f ∈ inj V k, ∑ w ∈ out f, G (Fin.snoc f w) := by
  rw [sum_sigma']
  refine sum_nbij' (fun g => ⟨Fin.init g, g (Fin.last k)⟩) (fun p => Fin.snoc p.1 p.2)
    ?_ ?_ ?_ ?_ ?_
  · intro g hg
    rw [mem_inj] at hg
    rw [mem_sigma, mem_inj, mem_out]
    refine ⟨fun a b h => Fin.castSucc_injective _ (hg h), fun i h => ?_⟩
    exact (Fin.castSucc_lt_last i).ne (hg h)
  · rintro ⟨f, w⟩ h
    rw [mem_sigma, mem_inj, mem_out] at h
    rw [mem_inj]
    refine Fin.snoc_injective_of_injective h.1 ?_
    rintro ⟨i, hi⟩
    exact h.2 i hi
  · intro g _
    exact Fin.snoc_init_self g
  · rintro ⟨f, w⟩ _
    simp
  · intro g _
    rw [Fin.snoc_init_self]

theorem sum_inj_perm {k : ℕ} (σ : Equiv.Perm (Fin k)) (g : (Fin k → V) → ℤ) :
    ∑ f ∈ inj V k, g (f ∘ σ) = ∑ f ∈ inj V k, g f := by
  refine sum_nbij' (fun f => f ∘ σ) (fun f => f ∘ σ.symm) ?_ ?_ ?_ ?_ ?_
  · intro f hf
    rw [mem_inj] at hf ⊢
    exact hf.comp σ.injective
  · intro f hf
    rw [mem_inj] at hf ⊢
    exact hf.comp σ.symm.injective
  · intro f _
    funext i
    simp
  · intro f _
    funext i
    simp
  · intro f _
    rfl

theorem card_inj (k : ℕ) : (inj V k).card = (Fintype.card V).descFactorial k := by
  induction k with
  | zero =>
    rw [Nat.descFactorial_zero, card_eq_one]
    refine ⟨fun i => i.elim0, eq_singleton_iff_unique_mem.mpr ⟨?_, fun f _ => ?_⟩⟩
    · rw [mem_inj]; exact fun a => a.elim0
    · funext i; exact i.elim0
  | succ k ih =>
    have h := sum_inj_succ (V := V) k (fun _ => 1)
    have e : ∑ f ∈ inj V k, ∑ w ∈ out f, (1 : ℤ)
        = ((inj V k).card : ℤ) * ((Fintype.card V - k : ℕ) : ℤ) := by
      rw [sum_congr rfl (g := fun _ => ((Fintype.card V - k : ℕ) : ℤ))]
      · rw [sum_const, nsmul_eq_mul]
      · intro f hf
        rw [sum_const, card_out (mem_inj.mp hf), nsmul_eq_mul, mul_one]
    rw [e, sum_const, nsmul_eq_mul, mul_one] at h
    have h' : (inj V (k + 1)).card = (inj V k).card * (Fintype.card V - k) := by exact_mod_cast h
    rw [h', ih, Nat.descFactorial_succ, mul_comm]

/-- Every injective selection of positions sees each tuple equally often. -/
theorem sum_inj_comp {k u : ℕ} (π : Fin u → Fin k) (hπ : Function.Injective π)
    (g : (Fin u → V) → ℤ) :
    ∑ f ∈ inj V k, g (f ∘ π)
      = ((Fintype.card V - u).descFactorial (k - u) : ℤ) * ∑ h ∈ inj V u, g h := by
  have huk : u ≤ k := by simpa using Fintype.card_le_of_injective π hπ
  have maps : ∀ f ∈ inj V k, f ∘ π ∈ inj V u := fun f hf =>
    mem_inj.mpr ((mem_inj.mp hf).comp hπ)
  rcases Nat.lt_or_ge (Fintype.card V) u with small | big
  · have e1 : inj V u = ∅ := by
      rw [← card_eq_zero, card_inj, Nat.descFactorial_eq_zero_iff_lt]
      exact small
    have e2 : inj V k = ∅ := by
      rw [← card_eq_zero, card_inj, Nat.descFactorial_eq_zero_iff_lt]
      omega
    rw [e1, e2]
    simp
  · let F : (Fin u → V) → Finset (Fin k → V) := fun h => (inj V k).filter (fun f => f ∘ π = h)
    have same : ∀ h ∈ inj V u, ∀ h' ∈ inj V u, (F h).card = (F h').card := by
      intro h hh h' hh'
      obtain ⟨e, he⟩ := Equiv.Perm.exists_extending_pair h h' (mem_inj.mp hh) (mem_inj.mp hh')
      refine card_nbij' (fun f => e ∘ f) (fun f => e.symm ∘ f) ?_ ?_ ?_ ?_
      · intro f hf
        simp only [F, coe_filter, Set.mem_ofPred_eq, mem_inj] at hf ⊢
        refine ⟨e.injective.comp hf.1, ?_⟩
        funext i
        have : f (π i) = h i := congrFun hf.2 i
        simp [this, he]
      · intro f hf
        simp only [F, coe_filter, Set.mem_ofPred_eq, mem_inj] at hf ⊢
        refine ⟨e.symm.injective.comp hf.1, ?_⟩
        funext i
        have : f (π i) = h' i := congrFun hf.2 i
        simp [this, ← he]
      · intro f _
        funext i
        simp
      · intro f _
        funext i
        simp
    have total : ∑ h ∈ inj V u, (F h).card = (inj V k).card :=
      (card_eq_sum_card_fiberwise maps).symm
    have hne : (inj V u).Nonempty := by
      rw [← card_pos, card_inj, Nat.pos_iff_ne_zero, Ne, Nat.descFactorial_eq_zero_iff_lt]
      omega
    obtain ⟨h0, hh0⟩ := hne
    have each : ∀ h ∈ inj V u, (F h).card = (Fintype.card V - u).descFactorial (k - u) := by
      intro h hh
      rw [sum_congr rfl (fun h' hh' => same h' hh' h hh), sum_const, smul_eq_mul, card_inj,
        card_inj, ← Nat.descFactorial_mul_descFactorial (n := Fintype.card V) huk,
        mul_comm] at total
      refine Nat.eq_of_mul_eq_mul_right ?_ total
      rw [Nat.pos_iff_ne_zero, Ne, Nat.descFactorial_eq_zero_iff_lt]
      omega
    rw [← sum_fiberwise_of_maps_to maps, mul_sum]
    refine sum_congr rfl fun h hh => ?_
    rw [sum_congr rfl (g := fun _ => g h) (fun f hf => by rw [(mem_filter.mp hf).2]),
      sum_const, nsmul_eq_mul]
    congr 2
    exact each h hh

/-- Number of positions of `f` carrying a vertex of colour `true`. -/
def reds (c : V → Bool) {k : ℕ} (f : Fin k → V) : ℕ := (univ.filter fun i => c (f i) = true).card

/-- `cb a M k F` is the sum of `F (reds f)` over injective `k`-tuples when `a` of the `M`
vertices are red. -/
def cb (a M : ℤ) : ℕ → (ℕ → ℤ) → ℤ
  | 0, F => F 0
  | k + 1, F => cb a M k fun j => (a - j) * F (j + 1) + (M - a - (k - j)) * F j

omit [Fintype V] [DecidableEq V] in
theorem reds_snoc (c : V → Bool) {k : ℕ} (f : Fin k → V) (w : V) :
    reds c (Fin.snoc f w : Fin (k + 1) → V) = reds c f + if c w then 1 else 0 := by
  unfold reds
  rw [card_filter, card_filter, Fin.sum_univ_castSucc]
  simp

theorem card_filter_out (c : V → Bool) {k : ℕ} (f : Fin k → V) (hf : Function.Injective f) :
    ((out f).filter fun w => c w = true).card + reds c f = (univ.filter fun w => c w = true).card := by
  have e : reds c f = ((univ.image f).filter fun w => c w = true).card := by
    unfold reds
    rw [filter_image, card_image_of_injective _ hf]
  have d : (out f).filter (fun w => c w = true)
      = (univ.filter fun w => c w = true) \ (univ.image f).filter (fun w => c w = true) := by
    ext w
    simp only [out, mem_filter, mem_sdiff, mem_univ, true_and]
    tauto
  have s : (univ.image f).filter (fun w => c w = true) ⊆ univ.filter fun w => c w = true :=
    filter_subset_filter _ (subset_univ _)
  rw [e, d, card_sdiff_add_card_eq_card s]

theorem sum_reds (c : V → Bool) (k : ℕ) (F : ℕ → ℤ) :
    ∑ f ∈ inj V k, F (reds c f)
      = cb ((univ.filter fun w => c w = true).card) (Fintype.card V) k F := by
  induction k generalizing F with
  | zero =>
    have one : (inj V 0).card = 1 := by rw [card_inj, Nat.descFactorial_zero]
    have zero : ∀ f ∈ inj V 0, F (reds c f) = F 0 := fun f _ => by
      have : reds c f = 0 := by simp [reds]
      rw [this]
    rw [sum_congr rfl zero, sum_const, one, one_smul, cb]
  | succ k ih =>
    rw [sum_inj_succ, cb, ← ih]
    refine sum_congr rfl fun f hf => ?_
    have inj' := mem_inj.mp hf
    set a := (univ.filter fun w => c w = true).card with ha
    have h1 := card_filter_out c f inj'
    have h2 := card_filter_add_card_filter_not (s := out f) (fun w => c w = true)
    rw [card_out inj'] at h2
    have le : k ≤ Fintype.card V := by simpa using Fintype.card_le_of_injective f inj'
    have r : ∀ w ∈ out f, F (reds c (Fin.snoc f w : Fin (k + 1) → V))
        = if c w = true then F (reds c f + 1) else F (reds c f) := by
      intro w _
      rw [reds_snoc]
      split <;> simp_all
    rw [sum_congr rfl r, sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    congr 2
    · omega
    · omega

end LeapsInBounds.Proofs.BookRamsey613.Tuples
end

section
/- Sound -/
open Finset
open LeapsInBounds.Proofs.BookRamsey613.Tuples
namespace LeapsInBounds.Proofs.BookRamsey613.Flags
structure Poly where
  q0 : ℤ
  q1 : ℕ → ℤ
  q2 : ℕ → ℕ → ℤ
structure Block where
  t : ℕ
  sig : ℕ
  P : Poly
variable {V : Type*} [Fintype V] [DecidableEq V] (c : V → Bool) (adj : V → V → Bool)
def Poly.val (P : Poly) {t : ℕ} (ψ : Fin t → V) : ℤ :=
  P.q0 + (∑ w ∈ out ψ, P.q1 (blk c adj ψ w)) +
    ∑ w ∈ out ψ, ∑ w' ∈ (out ψ).erase w, P.q2 (blk c adj ψ w) (blk c adj ψ w')
def Block.total (B : Block) : ℤ :=
  ∑ ψ ∈ inj V B.t, if code c adj B.t ψ = B.sig then B.P.val c adj ψ else 0
def phis (z : ℕ) : (t : ℕ) → List (Fin t → Fin z)
  | 0 => [fun i => i.elim0]
  | t + 1 => (phis z t).flatMap fun φ =>
      ((List.finRange z).filter fun a => decide (∀ j, φ j ≠ a)).map fun a =>
        (Fin.snoc φ a : Fin (t + 1) → Fin z)
theorem mem_phis {z : ℕ} : ∀ {t : ℕ} {φ : Fin t → Fin z}, φ ∈ phis z t ↔ Function.Injective φ := by
  intro t
  induction t with
  | zero =>
    intro φ
    refine ⟨fun _ a => a.elim0, fun _ => ?_⟩
    rw [phis, List.mem_singleton]
    funext i
    exact i.elim0
  | succ t ih =>
    intro φ
    simp only [phis, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq]
    constructor
    · rintro ⟨ψ, hψ, a, ha, rfl⟩
      refine Fin.snoc_injective_of_injective (ih.mp hψ) ?_
      rintro ⟨j, hj⟩
      exact ha j hj
    · intro h
      refine ⟨Fin.init φ, ih.mpr (fun a b e => Fin.castSucc_injective _ (h e)),
        φ (Fin.last t), fun j e => (Fin.castSucc_lt_last j).ne (h e), Fin.snoc_init_self φ⟩
theorem nodup_phis (z t : ℕ) : (phis z t).Nodup := by
  induction t with
  | zero => simp [phis]
  | succ t ih =>
    rw [phis, List.nodup_flatMap]
    constructor
    · intro φ _
      refine ((List.nodup_finRange z).filter _).map fun a b e => ?_
      have := congrFun e (Fin.last t)
      simpa using this
    · refine ih.imp fun {φ ψ} ne => ?_
      rw [Function.onFun, List.disjoint_left]
      intro x hx hy
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨b, _, e⟩ := List.mem_map.mp hy
      have := congrArg Fin.init e
      simp only [Fin.init_snoc] at this
      exact ne this.symm
def alpha0 (M t : ℕ) : ℤ := 60 * (M.descFactorial t : ℤ)
def alpha1 (z M t : ℕ) : ℤ := ((60 / (z - t) : ℕ) : ℤ) * (M.descFactorial (t + 1) : ℤ)
def alpha2 (z M t : ℕ) : ℤ := ((60 / ((z - t) * (z - 1 - t)) : ℕ) : ℤ) * (M.descFactorial (t + 2) : ℤ)
def extH {z : ℕ} (t : ℕ) (φ : Fin t → Fin z) (a : Fin z) (H : ℕ) : ℕ :=
  fromBits (List.ofFn (fun j : Fin t => H.testBit (pos a (φ j))) ++ [H.testBit (pos a a)])
def Block.value (z M : ℕ) (B : Block) (H : ℕ) : ℤ :=
  ((phis z B.t).map fun φ =>
    if sub B.t (fun i => φ i) H = B.sig then
      alpha0 M B.t * B.P.q0
        + alpha1 z M B.t * (∑ a ∈ out φ, B.P.q1 (extH B.t φ a H))
        + alpha2 z M B.t * (∑ a ∈ out φ, ∑ b ∈ (out φ).erase a,
            B.P.q2 (extH B.t φ a H) (extH B.t φ b H))
    else 0).sum
def value (z M : ℕ) (Bs : List Block) (H : ℕ) : ℤ := (Bs.map fun B => B.value z M H).sum
def Block.valueF {z : ℕ} (M : ℕ) (B : Block) (g : Fin z → V) : ℤ :=
  ((phis z B.t).map fun φ =>
    if code c adj B.t (g ∘ φ) = B.sig then
      alpha0 M B.t * B.P.q0
        + alpha1 z M B.t * (∑ a ∈ out φ, B.P.q1 (blk c adj (g ∘ φ) (g a)))
        + alpha2 z M B.t * (∑ a ∈ out φ, ∑ b ∈ (out φ).erase a,
            B.P.q2 (blk c adj (g ∘ φ) (g a)) (blk c adj (g ∘ φ) (g b)))
    else 0).sum
variable (hsym : ∀ x y, adj x y = adj y x)
include hsym
omit [Fintype V] [DecidableEq V] in
theorem extH_code {z : ℕ} (g : Fin z → V) {t : ℕ} (φ : Fin t → Fin z) (a : Fin z) (ha : a ∈ out φ) :
    extH t φ a (code c adj z g) = blk c adj (g ∘ φ) (g a) := by
  rw [mem_out] at ha
  have e : (fun j : Fin t => (code c adj z g).testBit (pos a (φ j)))
      = fun j => adj (g a) ((g ∘ φ) j) := by
    funext j
    rw [testBit_code c adj hsym z g, ite_eq_right (Ne.symm (ha j))]
    rfl
  have s : (code c adj z g).testBit (pos a a) = !c (g a) := by
    rw [testBit_code c adj hsym z g, ite_eq_left rfl]
  rw [extH, e, s, blk]
omit [Fintype V] [DecidableEq V] in
theorem value_code {z : ℕ} (M : ℕ) (B : Block) (g : Fin z → V) :
    B.value z M (code c adj z g) = B.valueF c adj M g := by
  unfold Block.value Block.valueF
  congr 1
  refine List.map_congr_left fun φ hφ => ?_
  have s : sub B.t (fun i => φ i) (code c adj z g) = code c adj B.t (g ∘ φ) :=
    sub_code c adj hsym g B.t _ (mem_phis.mp hφ)
  have e : ∀ a ∈ out φ, extH B.t φ a (code c adj z g) = blk c adj (g ∘ φ) (g a) :=
    fun a ha => extH_code c adj hsym g φ a ha
  rw [s]
  refine if_congr Iff.rfl ?_ rfl
  congr 1
  · congr 2
    exact sum_congr rfl fun a ha => by rw [e a ha]
  · congr 1
    refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
    rw [e a ha, e b (mem_of_mem_erase hb)]
omit hsym
theorem out_comp {z : ℕ} (σ : Equiv.Perm (Fin z)) {t : ℕ} (φ : Fin t → Fin z) :
    out (σ ∘ φ) = (out φ).map σ.toEmbedding := by
  ext a
  rw [mem_map_equiv, mem_out, mem_out]
  refine forall_congr' fun i => not_congr ?_
  exact ⟨fun h => by rw [← h]; simp, fun h => by simp [h]⟩
omit [Fintype V] [DecidableEq V] in
theorem valueF_perm {z : ℕ} (M : ℕ) (B : Block) (g : Fin z → V) (σ : Equiv.Perm (Fin z)) :
    B.valueF c adj M (g ∘ σ) = B.valueF c adj M g := by
  unfold Block.valueF
  have p : ((phis z B.t).map fun φ => σ ∘ φ).Perm (phis z B.t) := by
    refine (List.perm_ext_iff_of_nodup ((nodup_phis _ _).map fun a b h => ?_) (nodup_phis _ _)).mpr
      fun φ => ?_
    · funext i
      exact σ.injective (congrFun h i)
    · rw [List.mem_map, mem_phis]
      constructor
      · rintro ⟨ψ, hψ, rfl⟩
        exact σ.injective.comp (mem_phis.mp hψ)
      · intro h
        refine ⟨σ.symm ∘ φ, mem_phis.mpr (σ.symm.injective.comp h), ?_⟩
        funext i
        simp
  symm
  rw [← (p.map _).sum_eq, List.map_map]
  symm
  congr 1
  refine List.map_congr_left fun φ _ => ?_
  simp only [Function.comp_apply, out_comp, sum_map, Equiv.coe_toEmbedding]
  refine if_congr Iff.rfl ?_ rfl
  congr 1
  congr 1
  refine sum_congr rfl fun a _ => ?_
  rw [← Equiv.coe_toEmbedding, ← map_erase, sum_map]
  rfl
theorem sum_valueF_phi {z : ℕ} (hz : z ≤ 6) (B : Block) (ht : B.t + 2 ≤ z)
    (φ : Fin B.t → Fin z) (hφ : Function.Injective φ) :
    (∑ g ∈ inj V z,
      if code c adj B.t (g ∘ φ) = B.sig then
        alpha0 (Fintype.card V) B.t * B.P.q0
          + alpha1 z (Fintype.card V) B.t * (∑ a ∈ out φ, B.P.q1 (blk c adj (g ∘ φ) (g a)))
          + alpha2 z (Fintype.card V) B.t * (∑ a ∈ out φ, ∑ b ∈ (out φ).erase a,
              B.P.q2 (blk c adj (g ∘ φ) (g a)) (blk c adj (g ∘ φ) (g b)))
      else 0)
      = 60 * ((Fintype.card V).descFactorial z : ℤ) * B.total c adj := by
  obtain ⟨t, sig, P⟩ := B
  dsimp only at ht φ hφ ⊢
  set M := Fintype.card V with hM
  set D : ℤ := 60 * (M.descFactorial z : ℤ) with hD
  have cardo : (out φ).card = z - t := by rw [card_out hφ, Fintype.card_fin]
  have div1 : ∀ n < 7, 2 ≤ n → n ∣ 60 := by decide
  have div2 : ∀ n < 7, 2 ≤ n → n * (n - 1) ∣ 60 := by decide
  have p0 : (∑ g ∈ inj V z, if code c adj t (g ∘ φ) = sig then alpha0 M t * P.q0 else 0)
      = D * ∑ ψ ∈ inj V t, if code c adj t ψ = sig then P.q0 else 0 := by
    rw [sum_inj_comp φ hφ (fun h => if code c adj t h = sig then alpha0 M t * P.q0 else 0),
      mul_sum, mul_sum]
    refine sum_congr rfl fun ψ _ => ?_
    split
    · rw [hD, alpha0, ← hM,
        ← Nat.descFactorial_mul_descFactorial (n := M) (show t ≤ z by omega)]
      push_cast
      ring
    · simp
  have p1 : (∑ g ∈ inj V z, if code c adj t (g ∘ φ) = sig then
        alpha1 z M t * (∑ a ∈ out φ, P.q1 (blk c adj (g ∘ φ) (g a))) else 0)
      = D * ∑ ψ ∈ inj V t, if code c adj t ψ = sig then
          ∑ w ∈ out ψ, P.q1 (blk c adj ψ w) else 0 := by
    let G : (Fin (t + 1) → V) → ℤ := fun h =>
      if code c adj t (Fin.init h) = sig then P.q1 (blk c adj (Fin.init h) (h (Fin.last t))) else 0
    have one : ∀ g : Fin z → V, (if code c adj t (g ∘ φ) = sig then
          alpha1 z M t * (∑ a ∈ out φ, P.q1 (blk c adj (g ∘ φ) (g a))) else 0)
        = alpha1 z M t * ∑ a ∈ out φ, G (g ∘ (Fin.snoc φ a : Fin (t + 1) → Fin z)) := by
      intro g
      have e : ∀ a, G (g ∘ (Fin.snoc φ a : Fin (t + 1) → Fin z))
          = if code c adj t (g ∘ φ) = sig then P.q1 (blk c adj (g ∘ φ) (g a)) else 0 := by
        intro a
        simp only [G, Fin.comp_snoc, Fin.init_snoc, Fin.snoc_last]
      simp only [e]
      split <;> simp
    rw [sum_congr rfl fun g _ => one g, ← mul_sum, sum_comm]
    have each : ∀ a ∈ out φ, ∑ g ∈ inj V z, G (g ∘ (Fin.snoc φ a : Fin (t + 1) → Fin z))
        = ((M - (t + 1)).descFactorial (z - (t + 1)) : ℤ) * ∑ h ∈ inj V (t + 1), G h := by
      intro a ha
      refine sum_inj_comp _ ?_ G
      refine Fin.snoc_injective_of_injective hφ ?_
      rintro ⟨j, hj⟩
      exact (mem_out.mp ha) j hj
    have split : ∑ h ∈ inj V (t + 1), G h
        = ∑ ψ ∈ inj V t, if code c adj t ψ = sig then
            ∑ w ∈ out ψ, P.q1 (blk c adj ψ w) else 0 := by
      rw [sum_inj_succ]
      refine sum_congr rfl fun ψ _ => ?_
      simp only [G, Fin.init_snoc, Fin.snoc_last]
      split <;> simp
    rw [sum_congr rfl each, sum_const, cardo, nsmul_eq_mul, split, ← mul_assoc, ← mul_assoc]
    congr 1
    have d : 60 / (z - t) * (z - t) = 60 :=
      Nat.div_mul_cancel (div1 _ (by omega) (by omega))
    rw [hD, alpha1, ← Nat.descFactorial_mul_descFactorial (n := M) (show t + 1 ≤ z by omega)]
    have d' : (((60 / (z - t) : ℕ)) : ℤ) * ((z - t : ℕ) : ℤ) = 60 := by exact_mod_cast d
    rw [Nat.cast_mul]
    generalize ((60 / (z - t) : ℕ) : ℤ) = q at d' ⊢
    generalize ((z - t : ℕ) : ℤ) = s at d' ⊢
    rw [← d']
    ring
  have p2 : (∑ g ∈ inj V z, if code c adj t (g ∘ φ) = sig then
        alpha2 z M t * (∑ a ∈ out φ, ∑ b ∈ (out φ).erase a,
          P.q2 (blk c adj (g ∘ φ) (g a)) (blk c adj (g ∘ φ) (g b))) else 0)
      = D * ∑ ψ ∈ inj V t, if code c adj t ψ = sig then
          ∑ w ∈ out ψ, ∑ w' ∈ (out ψ).erase w,
            P.q2 (blk c adj ψ w) (blk c adj ψ w') else 0 := by
    let G : (Fin (t + 2) → V) → ℤ := fun h =>
      if code c adj t (Fin.init (Fin.init h)) = sig then
        P.q2 (blk c adj (Fin.init (Fin.init h)) (Fin.init h (Fin.last t)))
          (blk c adj (Fin.init (Fin.init h)) (h (Fin.last (t + 1))))
      else 0
    let π : Fin z → Fin z → Fin (t + 2) → Fin z := fun a b =>
      Fin.snoc (Fin.snoc φ a : Fin (t + 1) → Fin z) b
    have one : ∀ g : Fin z → V, (if code c adj t (g ∘ φ) = sig then
          alpha2 z M t * (∑ a ∈ out φ, ∑ b ∈ (out φ).erase a,
            P.q2 (blk c adj (g ∘ φ) (g a)) (blk c adj (g ∘ φ) (g b))) else 0)
        = alpha2 z M t * ∑ a ∈ out φ, ∑ b ∈ (out φ).erase a, G (g ∘ π a b) := by
      intro g
      have e : ∀ a b, G (g ∘ π a b) = if code c adj t (g ∘ φ) = sig then
          P.q2 (blk c adj (g ∘ φ) (g a)) (blk c adj (g ∘ φ) (g b)) else 0 := by
        intro a b
        simp only [G, π, Fin.comp_snoc, Fin.init_snoc, Fin.snoc_last]
      simp only [e]
      split <;> simp
    rw [sum_congr rfl fun g _ => one g, ← mul_sum, sum_comm]
    have each : ∀ a ∈ out φ, ∀ b ∈ (out φ).erase a, ∑ g ∈ inj V z, G (g ∘ π a b)
        = ((M - (t + 2)).descFactorial (z - (t + 2)) : ℤ) * ∑ h ∈ inj V (t + 2), G h := by
      intro a ha b hb
      refine sum_inj_comp _ ?_ G
      have ia : Function.Injective (Fin.snoc φ a : Fin (t + 1) → Fin z) := by
        refine Fin.snoc_injective_of_injective hφ ?_
        rintro ⟨j, hj⟩
        exact (mem_out.mp ha) j hj
      refine Fin.snoc_injective_of_injective ia ?_
      rintro ⟨j, hj⟩
      cases j using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last] at hj
        exact (mem_erase.mp hb).1 hj.symm
      | cast j =>
        rw [Fin.snoc_castSucc] at hj
        exact (mem_out.mp (mem_erase.mp hb).2) j hj
    have each' : ∀ a ∈ out φ, ∑ g ∈ inj V z, ∑ b ∈ (out φ).erase a, G (g ∘ π a b)
        = ((z - 1 - t : ℕ) : ℤ) *
            (((M - (t + 2)).descFactorial (z - (t + 2)) : ℤ) * ∑ h ∈ inj V (t + 2), G h) := by
      intro a ha
      rw [sum_comm, sum_congr rfl (each a ha), sum_const, card_erase_of_mem ha, cardo,
        nsmul_eq_mul, show z - t - 1 = z - 1 - t by omega]
    have split : ∑ h ∈ inj V (t + 2), G h
        = ∑ ψ ∈ inj V t, if code c adj t ψ = sig then
            ∑ w ∈ out ψ, ∑ w' ∈ (out ψ).erase w,
              P.q2 (blk c adj ψ w) (blk c adj ψ w') else 0 := by
      rw [sum_inj_succ, sum_inj_succ]
      refine sum_congr rfl fun ψ hψ => ?_
      have o : ∀ w ∈ out ψ, out (Fin.snoc ψ w : Fin (t + 1) → V) = (out ψ).erase w := by
        intro w _
        ext x
        rw [mem_erase, mem_out, mem_out]
        constructor
        · intro h
          refine ⟨fun e => h (Fin.last t) (by simp [e]), fun i e => h i.castSucc (by simpa using e)⟩
        · rintro ⟨ne, h⟩ i
          cases i using Fin.lastCases with
          | last => simpa using Ne.symm ne
          | cast i => simpa using h i
      have G' : ∀ w w', G (Fin.snoc (Fin.snoc ψ w : Fin (t + 1) → V) w')
          = if code c adj t ψ = sig then P.q2 (blk c adj ψ w) (blk c adj ψ w') else 0 := by
        intro w w'
        simp only [G, Fin.init_snoc, Fin.snoc_last]
      simp only [G']
      split
      · exact sum_congr rfl fun w hw => by rw [o w hw]
      · simp
    rw [sum_congr rfl each', sum_const, cardo, nsmul_eq_mul, split, ← mul_assoc, ← mul_assoc,
      ← mul_assoc]
    congr 1
    have d : 60 / ((z - t) * (z - 1 - t)) * ((z - t) * (z - 1 - t)) = 60 := by
      refine Nat.div_mul_cancel ?_
      rw [show z - 1 - t = z - t - 1 by omega]
      exact div2 _ (by omega) (by omega)
    rw [hD, alpha2, ← Nat.descFactorial_mul_descFactorial (n := M) (show t + 2 ≤ z by omega)]
    have d' : (((60 / ((z - t) * (z - 1 - t)) : ℕ)) : ℤ)
        * (((z - t : ℕ) : ℤ) * ((z - 1 - t : ℕ) : ℤ)) = 60 := by exact_mod_cast d
    rw [Nat.cast_mul]
    generalize ((60 / ((z - t) * (z - 1 - t)) : ℕ) : ℤ) = q at d' ⊢
    generalize ((z - t : ℕ) : ℤ) = s at d' ⊢
    generalize ((z - 1 - t : ℕ) : ℤ) = s' at d' ⊢
    rw [← d']
    ring
  have all : ∀ g : Fin z → V, (if code c adj t (g ∘ φ) = sig then
        alpha0 M t * P.q0
          + alpha1 z M t * (∑ a ∈ out φ, P.q1 (blk c adj (g ∘ φ) (g a)))
          + alpha2 z M t * (∑ a ∈ out φ, ∑ b ∈ (out φ).erase a,
              P.q2 (blk c adj (g ∘ φ) (g a)) (blk c adj (g ∘ φ) (g b)))
      else 0)
      = (if code c adj t (g ∘ φ) = sig then alpha0 M t * P.q0 else 0)
        + (if code c adj t (g ∘ φ) = sig then
            alpha1 z M t * (∑ a ∈ out φ, P.q1 (blk c adj (g ∘ φ) (g a))) else 0)
        + (if code c adj t (g ∘ φ) = sig then
            alpha2 z M t * (∑ a ∈ out φ, ∑ b ∈ (out φ).erase a,
              P.q2 (blk c adj (g ∘ φ) (g a)) (blk c adj (g ∘ φ) (g b))) else 0) := by
    intro g
    split <;> simp
  rw [sum_congr rfl fun g _ => all g, sum_add_distrib, sum_add_distrib, p0, p1, p2,
    ← mul_add, ← mul_add, ← sum_add_distrib, ← sum_add_distrib, Block.total]
  congr 1
  refine sum_congr rfl fun ψ _ => ?_
  dsimp only
  split
  · rfl
  · simp
theorem sum_list_comm {α β : Type*} (s : Finset α) (l : List β) (f : α → β → ℤ) :
    ∑ a ∈ s, (l.map (f a)).sum = (l.map fun b => ∑ a ∈ s, f a b).sum := by
  induction l with
  | nil => simp
  | cons b l ih => simp [sum_add_distrib, ih]
theorem sum_valueF {z : ℕ} (hz : z ≤ 6) (B : Block) (ht : B.t + 2 ≤ z) :
    ∑ g ∈ inj V z, B.valueF c adj (Fintype.card V) g
      = (phis z B.t).length * (60 * ((Fintype.card V).descFactorial z : ℤ) * B.total c adj) := by
  unfold Block.valueF
  rw [sum_list_comm, List.map_congr_left (g := fun _ =>
    60 * ((Fintype.card V).descFactorial z : ℤ) * B.total c adj)]
  · rw [List.map_const', List.sum_replicate, nsmul_eq_mul]
  · intro φ hφ
    exact sum_valueF_phi c adj hz B ht φ (mem_phis.mp hφ)
def redsH (z H : ℕ) : ℕ := (univ.filter fun i : Fin z => H.testBit (pos i i) = false).card
include hsym
omit [Fintype V] [DecidableEq V] in
theorem redsH_code {z : ℕ} (g : Fin z → V) : redsH z (code c adj z g) = reds c g := by
  unfold redsH reds
  congr 1
  refine filter_congr fun i _ => ?_
  rw [testBit_code c adj hsym z g, ite_eq_left rfl]
  simp
theorem contradiction_k {z : ℕ} (hz : z ≤ 6) (Bs : List Block) (ht : ∀ B ∈ Bs, B.t + 2 ≤ z)
    (nn : ∀ B ∈ Bs, 0 ≤ B.total c adj) (bnd : ℕ → ℤ)
    (le : ∀ g ∈ inj V z,
      value z (Fintype.card V) Bs (code c adj z g) ≤ bnd (redsH z (code c adj z g)))
    (neg : cb ((univ.filter fun w => c w = true).card) (Fintype.card V) z bnd < 0) : False := by
  have lower : 0 ≤ ∑ g ∈ inj V z, value z (Fintype.card V) Bs (code c adj z g) := by
    unfold value
    rw [sum_list_comm]
    refine List.sum_nonneg fun x hx => ?_
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hx
    rw [sum_congr rfl fun g _ => value_code c adj hsym (Fintype.card V) B g,
      sum_valueF c adj hz B (ht B hB)]
    have := nn B hB
    positivity
  have upper : ∑ g ∈ inj V z, value z (Fintype.card V) Bs (code c adj z g)
      ≤ ∑ g ∈ inj V z, bnd (reds c g) := by
    refine sum_le_sum fun g hg => ?_
    rw [← redsH_code c adj hsym g]
    exact le g hg
  rw [sum_reds] at upper
  omega
omit [Fintype V] [DecidableEq V] in
theorem value_perm {z : ℕ} (M : ℕ) (Bs : List Block) (g : Fin z → V) (σ : Equiv.Perm (Fin z)) :
    value z M Bs (code c adj z (g ∘ σ)) = value z M Bs (code c adj z g) := by
  unfold value
  congr 1
  refine List.map_congr_left fun B _ => ?_
  rw [value_code c adj hsym, value_code c adj hsym, valueF_perm]
end LeapsInBounds.Proofs.BookRamsey613.Flags
end

section
/- Cover -/
open LeapsInBounds.Proofs.BookRamsey613.Tuples
namespace LeapsInBounds.Proofs.BookRamsey613.Flags
def half (a b : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => (if n = a then 0 else half a b n) ||| (if n = b then 0 else half a b n <<< 2 ^ n)
theorem testBit_half (a b n x : ℕ) : (half a b n).testBit x
    = decide (x < 2 ^ n ∧ (a < n → x.testBit a = true) ∧ (b < n → x.testBit b = false)) := by
  induction n generalizing x with
  | zero =>
    have : (1 : ℕ) = 2 ^ 0 := rfl
    rw [half, this, Nat.testBit_two_pow, decide_eq_decide]
    exact ⟨fun h => ⟨by omega, by omega, by omega⟩, fun h => by omega⟩
  | succ n ih =>
    have big : ∀ i, x < 2 ^ n → n ≤ i → x.testBit i = false := fun i h hi =>
      Nat.testBit_lt_two_pow (lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) hi))
    have low : ∀ i < n, x.testBit i = (x - 2 ^ n).testBit i ∨ ¬ 2 ^ n ≤ x := fun i hi => by
      by_cases h : 2 ^ n ≤ x
      · left
        conv_lhs => rw [show x = 2 ^ n + (x - 2 ^ n) by omega]
        rw [Nat.testBit_two_pow_add_gt hi]
      · exact Or.inr h
    have p : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; omega
    have z : ∀ y, (0 : ℕ).testBit y = false := Nat.zero_testBit
    have top : 2 ^ n ≤ x → x < 2 ^ (n + 1) → x.testBit n = true := fun h h' => by
      conv_lhs => rw [show x = 2 ^ n + (x - 2 ^ n) by omega]
      rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow (by omega)]
      rfl
    rw [half, Nat.testBit_or]
    rcases Nat.lt_or_ge x (2 ^ n) with h | h
    · have e : (if n = b then 0 else half a b n <<< 2 ^ n).testBit x = false := by
        split
        · exact z _
        · rw [Nat.testBit_shiftLeft, decide_eq_false (by omega), Bool.false_and]
      have x1 : x < 2 ^ (n + 1) := by omega
      rw [e, Bool.or_false]
      split
      · next q =>
        subst q
        rw [z, eq_comm, decide_eq_false_iff_not]
        intro c
        rw [big n h le_rfl] at c
        exact absurd (c.2.1 (by omega)) (by simp)
      · next q =>
        rw [ih, decide_eq_decide]
        constructor
        · rintro ⟨_, ca, cb⟩
          refine ⟨x1, fun _ => ca (by omega), fun hb => ?_⟩
          rcases Nat.lt_or_ge b n with l | l
          · exact cb l
          · exact big b h l
        · rintro ⟨_, ca, cb⟩
          exact ⟨h, fun _ => ca (by omega), fun _ => cb (by omega)⟩
    · have e : (if n = a then 0 else half a b n).testBit x = false := by
        split
        · exact z _
        · rw [ih, decide_eq_false_iff_not]; omega
      rw [e, Bool.false_or]
      split
      · next q =>
        subst q
        rw [z, eq_comm, decide_eq_false_iff_not]
        rintro ⟨x1, _, c⟩
        exact absurd (c (by omega)) (by rw [top h x1]; simp)
      · next q =>
        rw [Nat.testBit_shiftLeft, decide_eq_true (show x ≥ 2 ^ n from h), Bool.true_and, ih,
          decide_eq_decide]
        have same : ∀ i < n, (x - 2 ^ n).testBit i = x.testBit i := fun i hi =>
          ((low i hi).resolve_right (fun c => c h)).symm
        constructor
        · rintro ⟨x1, ca, cb⟩
          have x2 : x < 2 ^ (n + 1) := by omega
          refine ⟨x2, fun ha => ?_, fun hb => ?_⟩
          · rcases Nat.lt_or_ge a n with l | l
            · rw [← same a l]; exact ca l
            · rw [show a = n by omega]; exact top h x2
          · have l : b < n := by omega
            rw [← same b l]; exact cb l
        · rintro ⟨x2, ca, cb⟩
          refine ⟨by omega, fun l => ?_, fun l => ?_⟩
          · rw [same a l]; exact ca (by omega)
          · rw [same b l]; exact cb (by omega)
theorem xor_two_pow (a : ℕ) : ∀ x : ℕ, x.testBit a = false → x ^^^ 2 ^ a = x + 2 ^ a := by
  induction a with
  | zero =>
    intro x h
    rw [Nat.testBit_zero, decide_eq_false_iff_not] at h
    have h1 := Nat.xor_mod_two_eq (m := x) (n := 1)
    have h2 : (x ^^^ 1) / 2 = x / 2 := by rw [Nat.xor_div_two]; simp
    rw [pow_zero]
    omega
  | succ a ih =>
    intro x h
    rw [Nat.testBit_succ] at h
    have h1 := Nat.xor_mod_two_eq (m := x) (n := 2 ^ (a + 1))
    have h2 : (x ^^^ 2 ^ (a + 1)) / 2 = x / 2 + 2 ^ a := by
      rw [Nat.xor_div_two, show 2 ^ (a + 1) / 2 = 2 ^ a by rw [pow_succ]; omega, ih _ h]
    have h3 : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [pow_succ]; omega
    omega
def swapBit (a b x : ℕ) : ℕ := if x.testBit a = x.testBit b then x else x ^^^ 2 ^ a ^^^ 2 ^ b
theorem testBit_swapBit (a b x i : ℕ) :
    (swapBit a b x).testBit i = x.testBit (if i = a then b else if i = b then a else i) := by
  unfold swapBit
  split
  · next h =>
    split
    · next e => rw [e, h]
    · split
      · next e => rw [e, h]
      · rfl
  · next h =>
    have n : a ≠ b := fun e => h (by rw [e])
    rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_two_pow, Nat.testBit_two_pow]
    by_cases ea : i = a
    · subst ea
      rw [ite_eq_left rfl, decide_eq_true rfl, decide_eq_false (Ne.symm n)]
      revert h
      cases x.testBit i <;> cases x.testBit b <;> simp
    · rw [ite_eq_right ea, decide_eq_false (Ne.symm ea)]
      by_cases eb : i = b
      · subst eb
        rw [ite_eq_left rfl, decide_eq_true rfl]
        revert h
        cases x.testBit i <;> cases x.testBit a <;> simp
      · rw [ite_eq_right eb, decide_eq_false (Ne.symm eb)]
        simp
theorem swapBit_lt {a b x n : ℕ} (ha : a < n) (hb : b < n) (hx : x < 2 ^ n) :
    swapBit a b x < 2 ^ n := by
  unfold swapBit
  split
  · exact hx
  · exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hx (Nat.pow_lt_pow_right (by norm_num) ha))
      (Nat.pow_lt_pow_right (by norm_num) hb)
def dswap (n a b S : ℕ) : ℕ :=
  let h := half a b n
  let d := 2 ^ b - 2 ^ a
  (S ^^^ (S &&& (h ||| h <<< d))) ||| (S &&& h) <<< d ||| (S >>> d) &&& h
theorem testBit_dswap (n a b S x : ℕ) (ab : a < b) (hb : b < n) (hx : x < 2 ^ n) :
    (dswap n a b S).testBit x = S.testBit (swapBit a b x) := by
  have le : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) (le_of_lt ab)
  have mem : ∀ y, (half a b n).testBit y = true
      ↔ y < 2 ^ n ∧ y.testBit a = true ∧ y.testBit b = false := fun y => by
    rw [testBit_half, decide_eq_true_eq]
    exact ⟨fun h => ⟨h.1, h.2.1 (by omega), h.2.2 hb⟩, fun h => ⟨h.1, fun _ => h.2.1,
      fun _ => h.2.2⟩⟩
  have up : ∀ y, y.testBit a = true → y.testBit b = false →
      swapBit a b y = y + (2 ^ b - 2 ^ a) := fun y ya yb => by
    have z : (y ^^^ 2 ^ a).testBit a = false := by
      rw [Nat.testBit_xor, ya, Nat.testBit_two_pow_self]; rfl
    have z' : (y ^^^ 2 ^ a).testBit b = false := by
      rw [Nat.testBit_xor, yb, Nat.testBit_two_pow_of_ne (by omega)]; rfl
    have e := xor_two_pow a _ z
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at e
    rw [swapBit, ite_eq_right (by rw [ya, yb]; simp), xor_two_pow b _ z']
    omega
  have inv : swapBit a b (swapBit a b x) = x := by
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [testBit_swapBit, testBit_swapBit]
    congr 1
    split_ifs <;> omega
  have down : (2 ^ b - 2 ^ a ≤ x ∧ (half a b n).testBit (x - (2 ^ b - 2 ^ a)) = true)
      ↔ (x.testBit a = false ∧ x.testBit b = true) := by
    constructor
    · rintro ⟨l, h⟩
      obtain ⟨_, ya, yb⟩ := (mem _).mp h
      have e := up _ ya yb
      rw [Nat.sub_add_cancel l] at e
      rw [← e, testBit_swapBit, testBit_swapBit, ite_eq_left rfl, ite_eq_right (by omega), ite_eq_left rfl]
      exact ⟨yb, ya⟩
    · rintro ⟨xa, xb⟩
      have ya : (swapBit a b x).testBit a = true := by rw [testBit_swapBit, ite_eq_left rfl, xb]
      have yb : (swapBit a b x).testBit b = false := by
        rw [testBit_swapBit, ite_eq_right (by omega), ite_eq_left rfl, xa]
      have e := up _ ya yb
      rw [inv] at e
      have ylt : swapBit a b x < 2 ^ n := by omega
      have q : x - (2 ^ b - 2 ^ a) = swapBit a b x := by omega
      exact ⟨by omega, (mem _).mpr (q ▸ ⟨ylt, ya, yb⟩)⟩
  unfold dswap
  simp only [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight]
  have low : (half a b n).testBit x = (x.testBit a && !x.testBit b) := by
    rw [Bool.eq_iff_iff, mem]
    simp
    exact fun _ _ => hx
  have high : (decide (x ≥ 2 ^ b - 2 ^ a) && (half a b n).testBit (x - (2 ^ b - 2 ^ a)))
      = (!x.testBit a && x.testBit b) := by
    rw [Bool.eq_iff_iff]
    simpa using down
  have mid : (decide (x ≥ 2 ^ b - 2 ^ a)
        && (S.testBit (x - (2 ^ b - 2 ^ a)) && (half a b n).testBit (x - (2 ^ b - 2 ^ a))))
      = (S.testBit (x - (2 ^ b - 2 ^ a)) && (!x.testBit a && x.testBit b)) := by
    rw [← high]
    cases S.testBit (x - (2 ^ b - 2 ^ a)) <;> simp
  rw [mid, high, low]
  cases xa : x.testBit a <;> cases xb : x.testBit b
  · simp [swapBit, xa, xb]
  · have e := up (swapBit a b x) (by rw [testBit_swapBit, ite_eq_left rfl, xb])
      (by rw [testBit_swapBit, ite_eq_right (by omega), ite_eq_left rfl, xa])
    rw [inv] at e
    rw [show x - (2 ^ b - 2 ^ a) = swapBit a b x by omega]
    simp
  · rw [up x xa xb, Nat.add_comm x]
    simp
  · simp [swapBit, xa, xb]
def Fine (z : ℕ) (reps : List ℕ) (x : ℕ) : Prop :=
  ∀ (V : Type) (c : V → Bool) (adj : V → V → Bool), (∀ u v, adj u v = adj v u) →
    ∀ g : Fin z → V, code c adj z g = x →
      ∃ σ : Fin z → Fin z, Function.Injective σ ∧ code c adj z (g ∘ σ) ∈ reps
def Inv (z : ℕ) (reps : List ℕ) (S : ℕ) : Prop :=
  ∀ x < 2 ^ tri z, S.testBit x = true → Fine z reps x
def pairs (z i : ℕ) : List (ℕ × ℕ) :=
  (pos i i, pos (i + 1) (i + 1)) :: (List.range z).filterMap fun x =>
    if x = i ∨ x = i + 1 then none else some (pos i x, pos (i + 1) x)
def step (z i S : ℕ) : ℕ :=
  S ||| (pairs z i).foldr (fun q T => dswap (tri z) q.1 q.2 T) S
theorem testBit_fold (n : ℕ) (l : List (ℕ × ℕ)) (S : ℕ) (hl : ∀ q ∈ l, q.1 < q.2 ∧ q.2 < n) :
    ∀ x < 2 ^ n, (l.foldr (fun q T => dswap n q.1 q.2 T) S).testBit x
      = S.testBit (l.foldl (fun y q => swapBit q.1 q.2 y) x) := by
  induction l with
  | nil => intro x _; rfl
  | cons q l ih =>
    intro x hx
    obtain ⟨ab, hb⟩ := hl q (List.mem_cons_self ..)
    have lt : swapBit q.1 q.2 x < 2 ^ n := swapBit_lt (by omega) hb hx
    rw [List.foldr_cons, testBit_dswap n q.1 q.2 _ x ab hb hx,
      ih (fun r hr => hl r (List.mem_cons_of_mem _ hr)) _ lt]
    rfl
theorem foldl_lt (n : ℕ) (l : List (ℕ × ℕ)) (hl : ∀ q ∈ l, q.1 < q.2 ∧ q.2 < n) :
    ∀ y < 2 ^ n, l.foldl (fun y q => swapBit q.1 q.2 y) y < 2 ^ n := by
  induction l with
  | nil => exact fun y h => h
  | cons q l ih =>
    intro y hy
    obtain ⟨ab, qb⟩ := hl q (List.mem_cons_self ..)
    exact ih (fun r hr => hl r (List.mem_cons_of_mem _ hr)) _ (swapBit_lt (by omega) qb hy)
def Moves (z : ℕ) : Prop :=
  (∀ i : Fin z, (i : ℕ) + 1 < z → (∀ q ∈ pairs z i, q.1 < q.2 ∧ q.2 < tri z) ∧
    ∀ a b : Fin z, (pairs z i).foldr (fun q p => if p = q.1 then q.2 else if p = q.2 then q.1 else p)
        (pos a b)
      = pos (if (a : ℕ) = i then i + 1 else if (a : ℕ) = i + 1 then i else a)
          (if (b : ℕ) = i then i + 1 else if (b : ℕ) = i + 1 then i else b)) ∧
  ∀ p < tri z, ∃ a b : Fin z, pos (a : ℕ) b = p
theorem testBit_foldl (l : List (ℕ × ℕ)) (x p : ℕ) :
    (l.foldl (fun y q => swapBit q.1 q.2 y) x).testBit p
      = x.testBit (l.foldr (fun q p => if p = q.1 then q.2 else if p = q.2 then q.1 else p) p) := by
  induction l generalizing x with
  | nil => rfl
  | cons q l ih => rw [List.foldl_cons, ih, testBit_swapBit]; rfl
theorem inv_step {z : ℕ} (m : Moves z) (reps : List ℕ) (i : ℕ) (hi : i + 1 < z) (S : ℕ)
    (h : Inv z reps S) : Inv z reps (step z i S) := by
  intro x hx hb V c adj hsym g hg
  unfold step at hb
  rw [Nat.testBit_or, Bool.or_eq_true] at hb
  rcases hb with hb | hb
  · exact h x hx hb V c adj hsym g hg
  set τ : Equiv.Perm (Fin z) := Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩ with hτ
  obtain ⟨ok, mv⟩ := m.1 ⟨i, by omega⟩ hi
  have τv : ∀ a : Fin z, (τ a : ℕ)
      = if (a : ℕ) = i then i + 1 else if (a : ℕ) = i + 1 then i else a := by
    intro a
    rw [hτ, Equiv.swap_apply_def]
    simp only [Fin.ext_iff]
    split_ifs <;> rfl
  have e : (pairs z i).foldl (fun y q => swapBit q.1 q.2 y) x = code c adj z (g ∘ τ) := by
    refine Nat.eq_of_testBit_eq fun p => ?_
    have l1 := foldl_lt (tri z) _ ok x hx
    have l2 : code c adj z (g ∘ τ) < 2 ^ tri z := code_lt c adj z _
    rcases Nat.lt_or_ge p (tri z) with hp | hp
    · obtain ⟨a, b, rfl⟩ := m.2 p hp
      have k := mv a b
      rw [← τv a, ← τv b] at k
      rw [testBit_foldl, k, ← hg, testBit_code c adj hsym, testBit_code c adj hsym]
      simp only [Function.comp_apply, τ.injective.eq_iff]
    · have q : 2 ^ tri z ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le l1 q),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le l2 q)]
  rw [testBit_fold _ _ _ ok x hx, e] at hb
  obtain ⟨σ, hσ, mem⟩ := h _ (code_lt c adj z _) hb V c adj hsym (g ∘ τ) rfl
  exact ⟨τ ∘ σ, τ.injective.comp hσ, mem⟩
def maskOf : List ℕ → ℕ
  | [] => 0
  | r :: l => maskOf l ||| 2 ^ r
theorem mem_of_testBit_maskOf (l : List ℕ) (x : ℕ) (h : (maskOf l).testBit x = true) : x ∈ l := by
  induction l with
  | nil => simp [maskOf] at h
  | cons r l ih =>
    rw [maskOf, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at h
    rcases h with h | h
    · exact List.mem_cons_of_mem _ (ih h)
    · exact h ▸ List.mem_cons_self ..
def word : ℕ → List ℕ
  | 0 => []
  | n + 1 => List.range n ++ word n
def full (z : ℕ) (reps : List ℕ) : Bool :=
  (word z).foldr (step z) (maskOf reps) == 2 ^ 2 ^ tri z - 1
theorem word_lt (z : ℕ) : ∀ i ∈ word z, i + 1 < z := by
  induction z with
  | zero => simp [word]
  | succ n ih =>
    intro i hi
    rcases List.mem_append.mp hi with h | h
    · have := List.mem_range.mp h; omega
    · have := ih i h; omega
theorem cover_of {z : ℕ} (m : Moves z) (reps : List ℕ) (f : full z reps = true)
    {V : Type} (c : V → Bool) (adj : V → V → Bool) (hsym : ∀ x y, adj x y = adj y x)
    (g : Fin z → V) :
    ∃ σ : Fin z → Fin z, Function.Injective σ ∧ code c adj z (g ∘ σ) ∈ reps := by
  have start : Inv z reps (maskOf reps) := fun x _ hb V c adj _ g hg =>
    ⟨id, Function.injective_id, by
      rw [Function.comp_id, hg]; exact mem_of_testBit_maskOf _ _ hb⟩
  have all : ∀ l : List ℕ, (∀ i ∈ l, i + 1 < z) → Inv z reps (l.foldr (step z) (maskOf reps)) := by
    intro l
    induction l with
    | nil => exact fun _ => start
    | cons i l ih =>
      intro hl
      exact inv_step m reps i (hl i (List.mem_cons_self ..)) _
        (ih fun j hj => hl j (List.mem_cons_of_mem _ hj))
  have lt : code c adj z g < 2 ^ tri z := code_lt c adj z g
  refine all (word z) (word_lt z) _ lt ?_ V c adj hsym g rfl
  rw [eq_of_beq f, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true lt
end LeapsInBounds.Proofs.BookRamsey613.Flags
end

section
/- Cover5 -/
namespace LeapsInBounds.Proofs.BookRamsey613.Flags
def reps5 : List ℕ := [0,1,2,3,5,7,10,11,12,13,14,15,26,27,29,31,37,39,47,63,74,75,76,77,78,79,80,81,82,83,85,87,90,91,92,93,94,95,100,101,102,103,110,111,116,117,118,119,126,127,216,217,218,219,221,223,226,227,229,231,234,235,236,237,238,239,249,250,251,253,255,474,475,477,479,485,487,495,511,549,551,559,575,623,629,631,639,765,767,1023,1098,1099,1100,1101,1102,1103,1104,1105,1106,1107,1108,1109,1110,1111,1114,1115,1116,1117,1118,1119,1124,1125,1126,1127,1134,1135,1140,1141,1142,1143,1150,1151,1176,1177,1178,1179,1181,1183,1184,1185,1186,1187,1189,1191,1192,1193,1194,1195,1196,1197,1198,1199,1208,1209,1210,1211,1213,1215,1240,1241,1242,1243,1244,1245,1246,1247,1250,1251,1252,1253,1254,1255,1258,1259,1260,1261,1262,1263,1264,1265,1266,1267,1268,1269,1270,1271,1272,1273,1274,1275,1276,1277,1278,1279,1424,1425,1426,1427,1428,1429,1430,1431,1434,1435,1436,1437,1438,1439,1444,1445,1446,1447,1454,1455,1460,1461,1462,1463,1470,1471,1498,1499,1500,1501,1502,1503,1508,1509,1510,1511,1518,1519,1524,1525,1526,1527,1534,1535,1572,1573,1574,1575,1582,1583,1588,1589,1590,1591,1598,1599,1646,1647,1652,1653,1654,1655,1662,1663,1716,1717,1718,1719,1724,1725,1726,1727,1788,1789,1790,1791,1972,1973,1974,1975,1982,1983,2046,2047,3288,3289,3290,3291,3293,3295,3296,3297,3298,3299,3301,3303,3304,3305,3306,3307,3308,3309,3310,3311,3320,3321,3322,3323,3325,3327,3402,3403,3404,3405,3406,3407,3408,3409,3410,3411,3413,3415,3418,3419,3420,3421,3422,3423,3428,3429,3430,3431,3438,3439,3444,3445,3446,3447,3454,3455,3544,3545,3546,3547,3549,3551,3553,3554,3555,3557,3559,3560,3561,3562,3563,3564,3565,3566,3567,3576,3577,3578,3579,3581,3583,3618,3619,3621,3623,3626,3627,3628,3629,3630,3631,3641,3642,3643,3645,3647,3690,3691,3692,3693,3694,3695,3697,3698,3699,3701,3703,3705,3706,3707,3708,3709,3710,3711,3832,3833,3834,3835,3837,3839,3874,3875,3877,3879,3882,3883,3885,3886,3887,3898,3899,3901,3903,3946,3947,3948,3949,3950,3951,3953,3954,3955,3957,3959,3961,3962,3963,3964,3965,3966,3967,4088,4089,4090,4091,4093,4095,7626,7627,7628,7629,7630,7631,7642,7643,7645,7647,7653,7655,7663,7679,7706,7707,7709,7711,7717,7719,7727,7743,7770,7771,7772,7773,7774,7775,7781,7782,7783,7790,7791,7797,7798,7799,7806,7807,7897,7898,7899,7901,7903,7909,7911,7914,7915,7916,7917,7918,7919,7929,7930,7931,7933,7935,8142,8143,8154,8155,8157,8159,8165,8167,8175,8191,15834,15835,15837,15839,15845,15847,15855,15871,15909,15911,15919,15935,15983,15989,15991,15999,16125,16127,16383,16933,16935,16943,16959,17007,17013,17015,17023,17149,17151,17407,18031,18037,18039,18047,18109,18111,18173,18175,18357,18359,18367,18431,20221,20223,20335,20341,20343,20351,20477,20479,24559,24575,32767]
theorem moves5 : Moves 5 := by
  unfold Moves
  decide +kernel
theorem full5 : full 5 reps5 = true := by decide +kernel
end LeapsInBounds.Proofs.BookRamsey613.Flags
end

section
/- Walk -/
open Finset LeapsInBounds.Proofs.BookRamsey613.Tuples
namespace LeapsInBounds.Proofs.BookRamsey613.Flags
set_option maxRecDepth 100000
abbrev Vec := ℕ → ℤ
structure Tri where
  y : ℤ
  a : Vec
  b : Vec
structure Case where
  M : ℕ
  k : ℕ
  items : ℕ → ℕ → List Tri
  bnd : List ℤ
  salt : ℕ
def qform (items : List Tri) (i j : ℕ) : ℤ := (items.map fun q => q.y * q.a i * q.b j).sum
def bitL (H k : ℕ) : Bool := H.testBit k
def extL (H : ℕ) (φ : List ℕ) (a : ℕ) : ℕ :=
  fromBits (φ.map (fun p => bitL H (pos a p)) ++ [bitL H (pos a a)])
def codeL (H : ℕ) : List ℕ → List ℕ → ℕ → ℕ
  | [], _, _ => 0
  | a :: rest, prev, u => extL H prev a * 2 ^ tri u + codeL H rest (prev ++ [a]) (u + 1)
def restL (z : ℕ) (φ : List ℕ) : List ℕ := (List.range z).filter fun a => !φ.contains a
def extend (z : ℕ) (l : List (List ℕ)) : List (List ℕ) :=
  l.flatMap fun φ => (restL z φ).map fun a => φ ++ [a]
def phisL (z : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | t + 1 => extend z (phisL z t)
def toL {z t : ℕ} (φ : Fin t → Fin z) : List ℕ := List.ofFn fun i => (φ i).val
theorem toL_snoc {z t : ℕ} (φ : Fin t → Fin z) (a : Fin z) :
    toL (Fin.snoc φ a : Fin (t + 1) → Fin z) = toL φ ++ [a.val] := by
  unfold toL
  rw [List.ofFn_succ', List.concat_eq_append]
  simp
theorem restL_toL {z t : ℕ} (φ : Fin t → Fin z) :
    restL z (toL φ) = ((List.finRange z).filter fun a => decide (a ∈ out φ)).map Fin.val := by
  have base : List.range z = (List.finRange z).map Fin.val := List.map_coe_finRange_eq_range.symm
  unfold restL
  rw [base, List.filter_map]
  congr 1
  refine List.filter_congr fun a _ => ?_
  have : (a.val ∈ toL φ) ↔ ∃ i, φ i = a := by
    simp [toL, List.mem_ofFn, Fin.val_inj]
  rw [Bool.eq_iff_iff]
  simp [this, mem_out]
theorem phisL_eq (z t : ℕ) : (phis z t).map toL = phisL z t := by
  induction t with
  | zero => simp [phis, phisL, toL]
  | succ t ih =>
    rw [phisL, extend, ← ih, phis, List.map_flatMap, List.flatMap_map]
    congr 1
    funext φ
    rw [restL_toL, List.map_map, List.map_map]
    have f : (List.finRange z).filter (fun a => decide (∀ j, φ j ≠ a))
        = (List.finRange z).filter fun a => decide (a ∈ out φ) :=
      List.filter_congr fun a _ => by simp [mem_out]
    rw [f]
    exact List.map_congr_left fun a _ => toL_snoc φ a
theorem codeL_append (H : ℕ) (φ prev : List ℕ) (a u : ℕ) :
    codeL H (φ ++ [a]) prev u = codeL H φ prev u + extL H (prev ++ φ) a * 2 ^ tri (u + φ.length) := by
  induction φ generalizing prev u with
  | nil => simp [codeL]
  | cons b rest ih =>
    simp only [List.cons_append, codeL, ih, List.append_assoc, List.length_cons]
    rw [show u + 1 + rest.length = u + (rest.length + 1) by omega]
    simp only [List.nil_append]
    ring
theorem sub_eq_codeL {z : ℕ} (H : ℕ) : ∀ (t : ℕ) (φ : Fin t → Fin z),
    sub t (fun i => φ i) H = codeL H (toL φ) [] 0 := by
  intro t
  induction t with
  | zero => intro φ; rfl
  | succ t ih =>
    intro φ
    have s : toL φ = toL (Fin.init φ) ++ [(φ (Fin.last t)).val] := by
      rw [← toL_snoc, Fin.snoc_init_self]
    have len : (toL (Fin.init φ)).length = t := by simp [toL]
    rw [s, codeL_append, sub]
    have i : (Fin.init fun i => φ i) = Fin.init φ := rfl
    rw [i]
    have e := ih (Fin.init φ)
    rw [e, len, Nat.zero_add, List.nil_append, mul_comm (2 ^ tri t)]
    congr 2
    unfold extL toL bitL
    rw [List.map_ofFn]
    rfl
theorem extH_eq {z : ℕ} (t : ℕ) (φ : Fin t → Fin z) (a : Fin z) (H : ℕ) :
    extH t φ a H = extL H (toL φ) a := by
  unfold extH extL toL bitL
  rw [List.map_ofFn]
  rfl
theorem sum_out {z t : ℕ} (φ : Fin t → Fin z) (f : ℕ → ℤ) :
    ∑ a ∈ out φ, f a.val = ((restL z (toL φ)).map f).sum := by
  have set : ((List.finRange z).filter fun a => decide (a ∈ out φ)).toFinset = out φ := by
    ext a
    simp
  rw [restL_toL, List.map_map, ← set, List.sum_toFinset _ ((List.nodup_finRange z).filter _), set]
  rfl
theorem sum_out_erase {z t : ℕ} (φ : Fin t → Fin z) (a : Fin z) (_ha : a ∈ out φ) (f : ℕ → ℤ) :
    ∑ b ∈ (out φ).erase a, f b.val
      = ((restL z (toL φ)).map fun b => if b = a.val then 0 else f b).sum := by
  rw [← sum_out φ (fun b => if b = a.val then 0 else f b)]
  simp only [Fin.val_inj]
  rw [sum_ite, sum_const_zero, zero_add, filter_ne']
theorem sum_range_single (n s : ℕ) (h : s < n) (f : ℕ → ℤ) :
    ((List.range n).map fun x => if s = x then f x else 0).sum = f s := by
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range, sum_ite_eq]
  simp [h]
theorem sum_swap {α β : Type*} (l : List α) (l' : List β) (f : α → β → ℤ) :
    (l.map fun a => (l'.map (f a)).sum).sum = (l'.map fun b => (l.map fun a => f a b).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.sum_map_add, ih]
theorem sub_lt {k : ℕ} (t : ℕ) (π : Fin t → Fin k) (H : ℕ) : sub t π H < 2 ^ tri t := by
  induction t with
  | zero => simp [sub, tri]
  | succ t ih =>
    have h1 := ih (Fin.init π)
    have h2 := fromBits_lt
      (List.ofFn (fun j : Fin t => H.testBit (pos (π (Fin.last t)) (π j.castSucc))) ++
        [H.testBit (pos (π (Fin.last t)) (π (Fin.last t)))])
    simp only [List.length_append, List.length_ofFn, List.length_cons, List.length_nil,
      Nat.zero_add] at h2
    rw [sub, tri_succ, pow_add]
    calc _ < 2 ^ tri t + 2 ^ tri t * fromBits
          (List.ofFn (fun j : Fin t => H.testBit (pos (π (Fin.last t)) (π j.castSucc))) ++
            [H.testBit (pos (π (Fin.last t)) (π (Fin.last t)))]) := Nat.add_lt_add_right h1 _
      _ = 2 ^ tri t * (fromBits
          (List.ofFn (fun j : Fin t => H.testBit (pos (π (Fin.last t)) (π j.castSucc))) ++
            [H.testBit (pos (π (Fin.last t)) (π (Fin.last t)))]) + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h2
def redsL (z H : ℕ) : ℕ := ((List.range z).filter fun i => !bitL H (pos i i)).length
theorem redsH_eq (z H : ℕ) : redsH z H = redsL z H := by
  have base : List.range z = (List.finRange z).map Fin.val := List.map_coe_finRange_eq_range.symm
  unfold redsH redsL bitL
  rw [base, List.filter_map, List.length_map, ← List.toFinset_card_of_nodup
    ((List.nodup_finRange z).filter _)]
  congr 1
  ext i
  simp
def forceNat {α : Sort*} (x : ℕ) (k : ℕ → α) : α :=
  match x with
  | 0 => k 0
  | m + 1 => k (m + 1)
theorem forceNat_eq {α : Sort*} (x : ℕ) (k : ℕ → α) : forceNat x k = k x := by
  cases x <;> rfl
def forceNats {α : Sort*} : List ℕ → (List ℕ → α) → α
  | [], k => k []
  | x :: xs, k => forceNat x fun y => forceNats xs fun ys => k (y :: ys)
theorem forceNats_eq {α : Sort*} (l : List ℕ) (k : List ℕ → α) : forceNats l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons x xs ih => simp only [forceNats, forceNat_eq, ih]
def forceInt {α : Sort*} (x : ℤ) (k : ℤ → α) : α :=
  match x with
  | .ofNat 0 => k (.ofNat 0)
  | .ofNat (m + 1) => k (.ofNat (m + 1))
  | .negSucc 0 => k (.negSucc 0)
  | .negSucc (m + 1) => k (.negSucc (m + 1))
theorem forceInt_eq {α : Sort*} (x : ℤ) (k : ℤ → α) : forceInt x k = k x := by
  rcases x with (_ | n) | (_ | n) <;> rfl
def forceList {α : Sort*} : List ℤ → (List ℤ → α) → α
  | [], k => k []
  | x :: xs, k => forceInt x fun y => forceList xs fun ys => k (y :: ys)
theorem forceList_eq {α : Sort*} (l : List ℤ) (k : List ℤ → α) : forceList l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons x xs ih => simp only [forceList, forceInt_eq, ih]
def pack (B : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + 2 ^ B * pack B xs
section
variable {α : Type*} (B : ℕ)
theorem pack_le (l : List α) (x y : α → ℕ) (c : ℕ) (h : ∀ a ∈ l, x a ≤ y a + c) :
    pack B (l.map x) ≤ pack B (l.map y) + pack B (l.map fun _ => c) := by
  induction l with
  | nil => simp [pack]
  | cons a l ih =>
    have ha := h a (List.mem_cons_self ..)
    have i := Nat.mul_le_mul_left (2 ^ B) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [Nat.mul_add] at i
    simp only [List.map_cons, pack]
    omega
theorem digits_le (hB : 0 < B) (l : List α) (x y : α → ℕ)
    (hx : ∀ a ∈ l, x a < 2 ^ (B - 1)) (hy : ∀ a ∈ l, y a < 2 ^ (B - 1))
    (h : (pack B (l.map y) + pack B (l.map fun _ => 2 ^ (B - 1)) - pack B (l.map x))
        &&& pack B (l.map fun _ => 2 ^ (B - 1)) = pack B (l.map fun _ => 2 ^ (B - 1))) :
    ∀ a ∈ l, x a ≤ y a := by
  have two : 2 ^ B = 2 * 2 ^ (B - 1) := by
    conv_lhs => rw [show B = B - 1 + 1 by omega]
    rw [pow_succ, mul_comm]
  induction l with
  | nil => simp
  | cons a l ih =>
    have xa := hx a (List.mem_cons_self ..)
    have ya := hy a (List.mem_cons_self ..)
    have tx : ∀ b ∈ l, x b < 2 ^ (B - 1) := fun b hb => hx b (List.mem_cons_of_mem _ hb)
    have ty : ∀ b ∈ l, y b < 2 ^ (B - 1) := fun b hb => hy b (List.mem_cons_of_mem _ hb)
    have le := pack_le B l x y (2 ^ (B - 1)) fun b hb => by have := tx b hb; omega
    simp only [List.map_cons, pack] at h
    set X := pack B (l.map x) with hX
    set Y := pack B (l.map y) with hY
    set G := pack B (l.map fun _ => 2 ^ (B - 1)) with hG
    set e := 2 ^ (B - 1) with he
    set d0 := y a + e - x a with hd0
    have d0lt : d0 < 2 ^ B := by omega
    have elt : e < 2 ^ B := by omega
    have eq : y a + 2 ^ B * Y + (e + 2 ^ B * G) - (x a + 2 ^ B * X)
        = d0 + 2 ^ B * (Y + G - X) := by
      have m : 2 ^ B * X ≤ 2 ^ B * Y + 2 ^ B * G := by
        rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ le
      rw [Nat.mul_sub, Nat.mul_add]
      omega
    rw [eq] at h
    have pos : 0 < 2 ^ B := Nat.pow_pos (by norm_num)
    have low : d0 &&& e = e := by
      have := congrArg (· % 2 ^ B) h
      simp only [Nat.and_mod_two_pow, Nat.add_mul_mod_self_left] at this
      rwa [Nat.mod_eq_of_lt d0lt, Nat.mod_eq_of_lt elt] at this
    have high : (Y + G - X) &&& G = G := by
      have := congrArg (· / 2 ^ B) h
      simp only [Nat.and_div_two_pow, Nat.add_mul_div_left _ _ pos] at this
      rwa [Nat.div_eq_of_lt d0lt, Nat.div_eq_of_lt elt, Nat.zero_add, Nat.zero_add] at this
    have first : x a ≤ y a := by
      have : e ≤ d0 := low ▸ Nat.and_le_left
      omega
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact first
    · exact ih tx ty high b hb
end
def pairSum (f : ℕ → ℕ → ℤ) : List ℕ → ℤ
  | [] => 0
  | x :: xs => (xs.map fun z => f x z + f z x).sum + pairSum f xs
theorem pairSum_add_mul (f g : ℕ → ℕ → ℤ) (w : ℤ) (es : List ℕ) :
    pairSum (fun i j => f i j + w * g i j) es = pairSum f es + w * pairSum g es := by
  induction es with
  | nil => simp [pairSum]
  | cons x xs ih =>
    have e : (fun z => f x z + w * g x z + (f z x + w * g z x))
        = fun z => (f x z + f z x) + w * (g x z + g z x) := by
      funext z; ring
    simp only [pairSum, ih, e, List.sum_map_add, List.sum_map_mul_left]
    ring
theorem pairSum_mul (g : ℕ → ℕ → ℤ) (w : ℤ) (es : List ℕ) :
    pairSum (fun i j => w * g i j) es = w * pairSum g es := by
  have e : (fun i j => w * g i j) = fun i j => (fun _ _ => (0 : ℤ)) i j + w * g i j := by
    funext i j; ring
  have z : pairSum (fun _ _ => (0 : ℤ)) es = 0 := by
    induction es with
    | nil => rfl
    | cons x xs ih => simp [pairSum, ih]
  rw [e, pairSum_add_mul, z, zero_add]
def termQ (z M t : ℕ) (f : ℕ → ℕ → ℤ) (es : List ℕ) : ℤ :=
  alpha0 M t * f 0 0
    + alpha1 z M t * (es.map fun e => f 0 (e + 1) + f (e + 1) 0 + f (e + 1) (e + 1)).sum
    + alpha2 z M t * pairSum (fun e e' => f (e + 1) (e' + 1)) es
theorem termQ_add_mul (z M t : ℕ) (f g : ℕ → ℕ → ℤ) (w : ℤ) (es : List ℕ) :
    termQ z M t (fun i j => f i j + w * g i j) es = termQ z M t f es + w * termQ z M t g es := by
  have e : (fun e => f 0 (e + 1) + w * g 0 (e + 1) + (f (e + 1) 0 + w * g (e + 1) 0)
        + (f (e + 1) (e + 1) + w * g (e + 1) (e + 1)))
      = fun e => (f 0 (e + 1) + f (e + 1) 0 + f (e + 1) (e + 1))
        + w * (g 0 (e + 1) + g (e + 1) 0 + g (e + 1) (e + 1)) := by
    funext e; ring
  unfold termQ
  rw [e, pairSum_add_mul (fun e e' => f (e + 1) (e' + 1)) (fun e e' => g (e + 1) (e' + 1)),
    List.sum_map_add, List.sum_map_mul_left]
  ring
theorem termQ_zero (z M t : ℕ) (es : List ℕ) : termQ z M t (fun _ _ => 0) es = 0 := by
  have z : pairSum (fun _ _ => (0 : ℤ)) es = 0 := by
    induction es with
    | nil => rfl
    | cons x xs ih => simp [pairSum, ih]
  simp [termQ, z]
def weights (B : ℕ) : ℕ → List Case → List (ℕ × Case)
  | _, [] => []
  | c, C :: cs => (C.salt + 2 ^ (B * (c + 1)), C) :: weights B (c + 1) cs
def dot (wl : List (ℕ × Case)) (f : Case → ℕ) : ℕ := (wl.map fun x => x.1 * f x.2).sum
def dotZ (wl : List (ℕ × Case)) (f : Case → ℤ) : ℤ := (wl.map fun x => (x.1 : ℤ) * f x.2).sum
theorem dot_zero (wl : List (ℕ × Case)) : dot wl (fun _ => 0) = 0 := by
  induction wl with
  | nil => rfl
  | cons a l ih => simp [dot] at ih ⊢
theorem dot_add (wl : List (ℕ × Case)) (f g : Case → ℕ) :
    dot wl f + dot wl g = dot wl fun C => f C + g C := by
  unfold dot
  rw [← List.sum_map_add]
  exact congrArg List.sum (List.map_congr_left fun x _ => by ring)
theorem dotZ_add (wl : List (ℕ × Case)) (f g : Case → ℤ) :
    dotZ wl f + dotZ wl g = dotZ wl fun C => f C + g C := by
  unfold dotZ
  rw [← List.sum_map_add]
  exact congrArg List.sum (List.map_congr_left fun x _ => by ring)
theorem dotZ_mul (wl : List (ℕ × Case)) (a : ℤ) (f : Case → ℤ) :
    a * dotZ wl f = dotZ wl fun C => a * f C := by
  unfold dotZ
  rw [← List.sum_map_mul_left]
  exact congrArg List.sum (List.map_congr_left fun x _ => by ring)
theorem dotZ_nonneg (wl : List (ℕ × Case)) (f : Case → ℤ) (h : ∀ x ∈ wl, 0 ≤ f x.2) :
    0 ≤ dotZ wl f := by
  refine List.sum_nonneg fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  exact mul_nonneg (Int.natCast_nonneg _) (h x hx)
theorem dot_cast (wl : List (ℕ × Case)) (f : Case → ℤ) (h : ∀ x ∈ wl, 0 ≤ f x.2) :
    ((dot wl fun C => (f C).toNat : ℕ) : ℤ) = dotZ wl f := by
  unfold dot dotZ
  induction wl with
  | nil => rfl
  | cons a l ih =>
    have i := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul,
      i, Int.toNat_of_nonneg (h a (List.mem_cons_self ..))]
theorem mem_weights (B c : ℕ) (cs : List Case) : ∀ x ∈ weights B c cs, x.2 ∈ cs := by
  induction cs generalizing c with
  | nil => simp [weights]
  | cons C cs ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih _ x hx)
theorem dot_weights (B : ℕ) (f : Case → ℕ) (cs : List Case) (c : ℕ) :
    dot (weights B c cs) f
      = (cs.map fun C => C.salt * f C).sum + 2 ^ (B * (c + 1)) * pack B (cs.map f) := by
  induction cs generalizing c with
  | nil => simp [dot, weights, pack]
  | cons C cs ih =>
    have e : dot (weights B c (C :: cs)) f
        = (C.salt + 2 ^ (B * (c + 1))) * f C + dot (weights B (c + 1) cs) f := rfl
    rw [e, ih, List.map_cons, List.sum_cons, List.map_cons, pack,
      show B * (c + 1 + 1) = B * (c + 1) + B by ring, pow_add]
    ring
def packQ (t sig : ℕ) (wl : List (ℕ × Case)) (i j : ℕ) : ℤ :=
  dotZ wl fun C => qform (C.items t sig) i j
theorem termQ_packQ (z M t sig : ℕ) (wl : List (ℕ × Case)) (es : List ℕ) :
    termQ z M t (packQ t sig wl) es
      = dotZ wl fun C => termQ z M t (qform (C.items t sig)) es := by
  induction wl with
  | nil => exact termQ_zero z M t es
  | cons x wl ih =>
    have e : packQ t sig (x :: wl)
        = fun i j => packQ t sig wl i j + (x.1 : ℤ) * qform (x.2.items t sig) i j := by
      funext i j
      show (x.1 : ℤ) * qform (x.2.items t sig) i j + packQ t sig wl i j = _
      ring
    rw [e, termQ_add_mul, ih]
    show _ = (x.1 : ℤ) * termQ z M t (qform (x.2.items t sig)) es
      + dotZ wl fun C => termQ z M t (qform (C.items t sig)) es
    ring
theorem pairs_eq (g : ℕ → ℕ → ℤ) (h : ℕ → ℕ) (names : List ℕ) (nd : names.Nodup) :
    (names.map fun a => (names.map fun b => if b = a then 0 else g (h a) (h b)).sum).sum
      = pairSum g (names.map h) := by
  induction names with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨na, nl⟩ := List.nodup_cons.mp nd
    have first : (l.map fun b => if b = a then 0 else g (h a) (h b))
        = l.map fun b => g (h a) (h b) :=
      List.map_congr_left fun b hb => ite_eq_right fun (q : b = a) => na (q ▸ hb)
    have second : (l.map fun a' => ((a :: l).map fun b => if b = a' then 0 else g (h a') (h b)).sum)
        = l.map fun a' => g (h a') (h a)
            + (l.map fun b => if b = a' then 0 else g (h a') (h b)).sum :=
      List.map_congr_left fun a' ha' => by
        have ne : a ≠ a' := fun q => na (q ▸ ha')
        rw [List.map_cons, List.sum_cons, ite_eq_right ne]
    rw [List.map_cons, List.sum_cons, second, List.map_cons, List.sum_cons, ite_eq_left rfl,
      zero_add, first, List.sum_map_add, ih nl]
    simp only [List.map_cons, pairSum, List.map_map, Function.comp_def, List.sum_map_add]
    ring
theorem nodup_restL (z : ℕ) (φ : List ℕ) : (restL z φ).Nodup := List.nodup_range.filter _
noncomputable section
def nthD {α : Type} (l : List α) (n : ℕ) (d : α) : α :=
  List.rec (motive := fun _ => ℕ → α) (fun _ => d)
    (fun x _ ih n => Nat.casesOn (motive := fun _ => α) n x (fun m => ih m)) l n
theorem nthD_eq {α : Type} (l : List α) (n : ℕ) (d : α) : nthD l n d = l.getD n d := by
  induction l generalizing n with
  | nil => rfl
  | cons x xs ih =>
    cases n with
    | zero => rfl
    | succ m => exact ih m
def pp (z : ℤ) : ℕ := z.toNat
def np (z : ℤ) : ℕ := (-z).toNat
theorem pp_sub_np (z : ℤ) : (pp z : ℤ) - (np z : ℤ) = z := Int.toNat_sub_toNat_neg z
def addRowK {α : Sort*} (c d : ℕ) (r : List ℕ) : List ℕ → List ℕ → (List ℕ → α) → α :=
  List.rec (motive := fun _ => List ℕ → List ℕ → (List ℕ → α) → α) (fun _ _ k => k [])
    (fun x _ ih u v k =>
      List.casesOn (motive := fun _ => α) u (k []) fun y us =>
        List.casesOn (motive := fun _ => α) v (k []) fun z vs =>
          forceNat (x + c * y + d * z) fun w => ih us vs fun ws => k (w :: ws)) r
theorem addRowK_map {α : Sort*} (c d : ℕ) (f g h : ℕ → ℕ) (l : List ℕ) (k : List ℕ → α) :
    addRowK c d (l.map f) (l.map g) (l.map h) k = k (l.map fun j => f j + c * g j + d * h j) := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih =>
    show forceNat (f a + c * g a + d * h a) (fun w => addRowK c d (l.map f) (l.map g) (l.map h)
      fun ws => k (w :: ws)) = _
    rw [forceNat_eq, ih]
    rfl
def addMatK {α : Sort*} (w : ℕ) (U V : List ℕ) :
    List ℕ → List ℕ → List (List ℕ) → (List (List ℕ) → α) → α
  | x :: xs, z :: zs, r :: rs, k =>
    forceNat (w * x) fun c => forceNat (w * z) fun d =>
      bif Nat.beq (c + d) 0 then addMatK w U V xs zs rs fun M => k (r :: M)
      else addRowK c d r U V fun r' => addMatK w U V xs zs rs fun M => k (r' :: M)
  | _, _, M, k => k M
def matN (n : ℕ) (f : ℕ → ℕ → ℕ) : List (List ℕ) :=
  (List.range n).map fun i => (List.range n).map fun j => f i j
theorem addMatK_map {α : Sort*} (w n : ℕ) (u v x z : ℕ → ℕ) (f : ℕ → ℕ → ℕ) (l : List ℕ)
    (k : List (List ℕ) → α) :
    addMatK w ((List.range n).map u) ((List.range n).map v) (l.map x) (l.map z)
        (l.map fun i => (List.range n).map (f i)) k
      = k (l.map fun i => (List.range n).map fun j => f i j + w * x i * u j + w * z i * v j) := by
  induction l generalizing k with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons, addMatK, forceNat_eq]
    cases h : Nat.beq (w * x i + w * z i) 0
    · simp only [Bool.cond_false, addRowK_map, ih]
    · have h0 := Nat.eq_of_beq_eq_true h
      have a : w * x i = 0 := by omega
      have b : w * z i = 0 := by omega
      simp only [Bool.cond_true, ih]
      congr 2
      exact List.map_congr_left fun j _ => by rw [a, b]; simp
def lv (q : Tri) (i : ℕ) : ℤ := if q.y < 0 then -(q.a i) else q.a i
theorem lv_spec (q : Tri) (i : ℕ) : (q.y.natAbs : ℤ) * lv q i = q.y * q.a i := by
  unfold lv
  split
  · next h => rw [Int.ofNat_natAbs_of_nonpos (le_of_lt h)]; ring
  · next h => rw [Int.natAbs_of_nonneg (le_of_not_gt h)]
def qPos : List Tri → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | q :: rest, i, j => qPos rest i j + q.y.natAbs * pp (lv q i) * pp (q.b j)
      + q.y.natAbs * np (lv q i) * np (q.b j)
def qNeg : List Tri → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | q :: rest, i, j => qNeg rest i j + q.y.natAbs * pp (lv q i) * np (q.b j)
      + q.y.natAbs * np (lv q i) * pp (q.b j)
theorem qPos_sub_qNeg (items : List Tri) (i j : ℕ) :
    (qPos items i j : ℤ) - (qNeg items i j : ℤ) = qform items i j := by
  induction items with
  | nil => simp [qPos, qNeg, qform]
  | cons q rest ih =>
    have e : qform (q :: rest) i j = q.y * q.a i * q.b j + qform rest i j := rfl
    rw [e, ← ih, ← lv_spec q i]
    have a := pp_sub_np (lv q i)
    have b := pp_sub_np (q.b j)
    simp only [qPos, qNeg]
    generalize q.y.natAbs = w
    generalize lv q i = x at a ⊢
    generalize q.b j = y at b ⊢
    push_cast
    linear_combination (w : ℤ) * ((pp y : ℤ) - (np y : ℤ)) * a + (w : ℤ) * x * b
def buildW {α : Sort*} (w n : ℕ) :
    List Tri → List (List ℕ) → List (List ℕ) → (List (List ℕ) → List (List ℕ) → α) → α
  | [], P, N, k => k P N
  | q :: rest, P, N, k =>
    forceList ((List.range n).map (lv q)) fun a =>
    forceList ((List.range n).map q.b) fun b =>
    forceNats (a.map pp) fun ap => forceNats (a.map np) fun an =>
    forceNats (b.map pp) fun bp => forceNats (b.map np) fun bn =>
    forceNat (w * q.y.natAbs) fun c =>
      addMatK c bp bn ap an P fun P' =>
      addMatK c bn bp ap an N fun N' => buildW w n rest P' N' k
theorem buildW_eq {α : Sort*} (w n : ℕ) (items : List Tri)
    (f g : ℕ → ℕ → ℕ) (k : List (List ℕ) → List (List ℕ) → α) :
    buildW w n items (matN n f) (matN n g) k
      = k (matN n fun i j => f i j + w * qPos items i j)
          (matN n fun i j => g i j + w * qNeg items i j) := by
  induction items generalizing f g with
  | nil =>
    rw [buildW]
    congr 1
  | cons q rest ih =>
    rw [buildW]
    simp only [forceList_eq, forceNats_eq, forceNat_eq, List.map_map]
    unfold matN at ih ⊢
    rw [addMatK_map, addMatK_map, ih]
    congr 1 <;>
    · refine List.map_congr_left fun i _ => List.map_congr_left fun j _ => ?_
      simp only [qPos, qNeg, Function.comp_apply]
      ring
def buildCases {α : Sort*} (t sig n : ℕ) :
    List (ℕ × Case) → List (List ℕ) → List (List ℕ) → (List (List ℕ) → List (List ℕ) → α) → α
  | [], P, N, k => k P N
  | x :: wl, P, N, k =>
    buildW x.1 n (x.2.items t sig) P N fun P' N' => buildCases t sig n wl P' N' k
def packP (t sig : ℕ) (wl : List (ℕ × Case)) (i j : ℕ) : ℕ :=
  dot wl fun C => qPos (C.items t sig) i j
def packN (t sig : ℕ) (wl : List (ℕ × Case)) (i j : ℕ) : ℕ :=
  dot wl fun C => qNeg (C.items t sig) i j
theorem packP_sub_packN (t sig : ℕ) (wl : List (ℕ × Case)) (i j : ℕ) :
    (packP t sig wl i j : ℤ) - (packN t sig wl i j : ℤ) = packQ t sig wl i j := by
  induction wl with
  | nil => rfl
  | cons x wl ih =>
    have a : packP t sig (x :: wl) i j
        = x.1 * qPos (x.2.items t sig) i j + packP t sig wl i j := rfl
    have b : packN t sig (x :: wl) i j
        = x.1 * qNeg (x.2.items t sig) i j + packN t sig wl i j := rfl
    have c : packQ t sig (x :: wl) i j
        = (x.1 : ℤ) * qform (x.2.items t sig) i j + packQ t sig wl i j := rfl
    rw [a, b, c, ← ih, ← qPos_sub_qNeg]
    push_cast
    ring
theorem buildCases_eq {α : Sort*} (t sig n : ℕ) (wl : List (ℕ × Case))
    (f g : ℕ → ℕ → ℕ) (k : List (List ℕ) → List (List ℕ) → α) :
    buildCases t sig n wl (matN n f) (matN n g) k
      = k (matN n fun i j => f i j + packP t sig wl i j)
          (matN n fun i j => g i j + packN t sig wl i j) := by
  induction wl generalizing f g with
  | nil =>
    rw [buildCases]
    congr 1
  | cons x wl ih =>
    rw [buildCases, buildW_eq, ih]
    congr 1 <;>
    · unfold matN
      refine List.map_congr_left fun i _ => List.map_congr_left fun j _ => ?_
      simp only [packP, packN, dot, List.map_cons, List.sum_cons]
      ring
inductive Tr where
  | leaf (v : ℕ)
  | node (l : List Tr)
def Tr.val : Tr → ℕ
  | .leaf v => v
  | .node _ => 0
def Tr.kids : Tr → List Tr
  | .leaf _ => []
  | .node l => l
def Tr.get (T : Tr) (es : List ℕ) : ℕ :=
  List.rec (motive := fun _ => Tr → ℕ) (fun T => T.val)
    (fun e _ ih T => ih (nthD T.kids e (.leaf 0))) es T
def zipAdd (a b : List ℕ) : List ℕ := List.zipWith (· + ·) a b
def tbuild (S : List (List ℕ)) : ℕ → ℕ → List ℕ → Tr
  | 0, p, _ => .leaf p
  | n + 1, p, acc =>
    .node (List.zipWith (fun a row => tbuild S n (p + a) (zipAdd acc row)) acc S)
def halfSum (s : ℕ → ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => (xs.map (s x)).sum + halfSum s xs
theorem get_tbuild (S : List (List ℕ)) (m : ℕ) (hS : S.length = m)
    (hr : ∀ x < m, (S.getD x []).length = m) (es : List ℕ) (p : ℕ) (acc : List ℕ)
    (ha : acc.length = m) (lt : ∀ e ∈ es, e < m) :
    (tbuild S es.length p acc).get es
      = p + (es.map fun e => acc.getD e 0).sum
        + halfSum (fun x z => (S.getD x []).getD z 0) es := by
  induction es generalizing p acc with
  | nil => rfl
  | cons e es ih =>
    have he := lt e (List.mem_cons_self ..)
    have rest : ∀ x ∈ es, x < m := fun x hx => lt x (List.mem_cons_of_mem _ hx)
    have step : (tbuild S (es.length + 1) p acc).get (e :: es)
        = (tbuild S es.length (p + acc.getD e 0) (zipAdd acc (S.getD e []))).get es := by
      show Tr.get (nthD (List.zipWith _ acc S) e (.leaf 0)) es = _
      rw [nthD_eq]
      have l1 : e < acc.length := by omega
      have l2 : e < S.length := by omega
      congr 1
      simp [List.getD_eq_getElem?_getD, l1, l2]
    have len : (zipAdd acc (S.getD e [])).length = m := by
      simp [zipAdd, ha, -List.getD_eq_getElem?_getD, hr e he]
    have entry : ∀ x ∈ es, (zipAdd acc (S.getD e [])).getD x 0
        = acc.getD x 0 + (S.getD e []).getD x 0 := by
      intro x hx
      have l1 : x < acc.length := by have := rest x hx; omega
      have l2 : x < (S.getD e []).length := by rw [hr e he]; exact rest x hx
      have l3 : x < (zipAdd acc (S.getD e [])).length := by rw [len]; exact rest x hx
      simp only [List.getD_eq_getElem?_getD] at l2 l3 ⊢
      rw [List.getElem?_eq_getElem l1, List.getElem?_eq_getElem l2, List.getElem?_eq_getElem l3]
      simp [zipAdd]
    rw [List.length_cons, step, ih _ _ len rest, List.map_congr_left entry, List.sum_map_add]
    simp only [List.map_cons, List.sum_cons, halfSum]
    ring
theorem halfSum_pair (f : ℕ → ℕ → ℤ) (s : ℕ → ℕ → ℕ) (o : ℤ) (es : List ℕ)
    (h : ∀ x ∈ es, ∀ z ∈ es, (s x z : ℤ) = f x z + f z x + o) :
    (halfSum s es : ℤ) = pairSum f es + ((es.length * (es.length - 1) / 2 : ℕ) : ℤ) * o := by
  induction es with
  | nil => simp [halfSum, pairSum]
  | cons a l ih =>
    have sub : ∀ z ∈ l, z ∈ a :: l := fun z hz => List.mem_cons_of_mem _ hz
    have i := ih fun x hx z hz => h x (sub x hx) z (sub z hz)
    have row : ((l.map (s a)).sum : ℤ) = (l.map fun z => f a z + f z a).sum + l.length * o := by
      have : ∀ m : List ℕ, (∀ z ∈ m, z ∈ l) →
          ((m.map (s a)).sum : ℤ) = (m.map fun z => f a z + f z a).sum + m.length * o := by
        intro m
        induction m with
        | nil => simp
        | cons b m ih2 =>
          intro hm
          have hb := hm b (List.mem_cons_self ..)
          have j := ih2 fun x hx => hm x (List.mem_cons_of_mem _ hx)
          rw [List.map_cons, List.sum_cons, Nat.cast_add, j,
            h a (List.mem_cons_self ..) b (sub b hb), List.map_cons, List.sum_cons,
            List.length_cons]
          push_cast
          ring
      exact this l fun z hz => hz
    have count : (l.length + 1) * (l.length + 1 - 1) / 2
        = l.length + l.length * (l.length - 1) / 2 := by
      have two : (l.length + 1) * (l.length + 1 - 1)
          = l.length * (l.length - 1) + l.length * 2 := by
        rcases Nat.eq_zero_or_pos l.length with h | h
        · rw [h]
        · obtain ⟨k, hk⟩ : ∃ k, l.length = k + 1 := ⟨l.length - 1, by omega⟩
          rw [hk]
          simp only [Nat.add_sub_cancel]
          ring
      rw [two, Nat.add_mul_div_right _ _ (by norm_num : 0 < 2), Nat.add_comm]
    rw [halfSum, pairSum, List.length_cons, count, Nat.cast_add, row, i]
    push_cast
    ring
inductive BT (α : Type) where
  | leaf (v : α)
  | node (l r : BT α)
noncomputable def BT.get {α : Type} (T : BT α) : ℕ → α :=
  BT.rec (motive := fun _ => ℕ → α) (fun v _ => v)
    (fun _ _ gl gr i => cond (Nat.beq (i % 2) 0) (gl (i / 2)) (gr (i / 2))) T
def specBT {α : Type} (val : ℕ → α) : ℕ → ℕ → ℕ → BT α
  | 0, a, _ => .leaf (val a)
  | d + 1, a, s => .node (specBT val d a (2 * s)) (specBT val d (a + s) (2 * s))
def mkBT {α : Type} {β : Sort*} (g : ℕ → (α → β) → β) : ℕ → ℕ → ℕ → (BT α → β) → β
  | 0, a, _, k => g a fun v => k (.leaf v)
  | d + 1, a, s, k =>
    mkBT g d a (2 * s) fun l => mkBT g d (a + s) (2 * s) fun r => k (.node l r)
theorem mkBT_eq {α : Type} {β : Sort*} (g : ℕ → (α → β) → β) (val : ℕ → α)
    (h : ∀ i k, g i k = k (val i)) (d a s : ℕ) (k : BT α → β) :
    mkBT g d a s k = k (specBT val d a s) := by
  induction d generalizing a s k with
  | zero => rw [mkBT, h, specBT]
  | succ d ih => simp only [mkBT, ih, specBT]
theorem get_specBT {α : Type} (val : ℕ → α) (d a s i : ℕ) (hi : i < 2 ^ d) :
    (specBT val d a s).get i = val (a + s * i) := by
  induction d generalizing a s i with
  | zero =>
    have : i = 0 := by simpa using hi
    subst this
    show val a = val (a + s * 0)
    rw [Nat.mul_zero, Nat.add_zero]
  | succ d ih =>
    have half : i / 2 < 2 ^ d := by rw [pow_succ] at hi; omega
    have e : (specBT val (d + 1) a s).get i
        = cond (Nat.beq (i % 2) 0) ((specBT val d a (2 * s)).get (i / 2))
            ((specBT val d (a + s) (2 * s)).get (i / 2)) := rfl
    rw [e, ih _ _ _ half, ih _ _ _ half]
    have dm := Nat.div_add_mod i 2
    rcases Nat.mod_two_eq_zero_or_one i with m | m <;> rw [m]
    · show val (a + 2 * s * (i / 2)) = val (a + s * i)
      congr 1
      conv_rhs => rw [← dm, m]
      ring
    · show val (a + s + 2 * s * (i / 2)) = val (a + s * i)
      congr 1
      conv_rhs => rw [← dm, m]
      ring
theorem packQ_empty (t sig : ℕ) (wl : List (ℕ × Case))
    (h : (wl.all fun x => (x.2.items t sig).isEmpty) = true) :
    packQ t sig wl = fun _ _ => 0 := by
  funext i j
  refine List.sum_eq_zero fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  have e := List.all_eq_true.mp h x hx
  rw [List.isEmpty_iff] at e
  dsimp only
  rw [e]
  simp [qform]
def entN (M : List (List ℕ)) (i j : ℕ) : ℕ := nthD (nthD M i []) j 0
theorem entN_mat (n : ℕ) (f : ℕ → ℕ → ℕ) (i j : ℕ) (hi : i < n) (hj : j < n) :
    entN (matN n f) i j = f i j := by
  simp [entN, nthD_eq, matN, hi, hj]
def A0 (M t : ℕ) : ℕ := (alpha0 M t).toNat
def A1 (z M t : ℕ) : ℕ := (alpha1 z M t).toNat
def A2 (z M t : ℕ) : ℕ := (alpha2 z M t).toNat
def c0N (M t Off : ℕ) (P N : List (List ℕ)) : ℕ :=
  Off + A0 M t * entN P 0 0 - A0 M t * entN N 0 0
def dN (z M t Off : ℕ) (P N : List (List ℕ)) : List ℕ :=
  (List.range (2 ^ (t + 1))).map fun e =>
    Off + A1 z M t * (entN P 0 (e + 1) + entN P (e + 1) 0 + entN P (e + 1) (e + 1))
      - A1 z M t * (entN N 0 (e + 1) + entN N (e + 1) 0 + entN N (e + 1) (e + 1))
def sN (z M t Off : ℕ) (P N : List (List ℕ)) : List (List ℕ) :=
  matN (2 ^ (t + 1)) fun x y0 =>
    Off + A2 z M t * (entN P (x + 1) (y0 + 1) + entN P (y0 + 1) (x + 1))
      - A2 z M t * (entN N (x + 1) (y0 + 1) + entN N (y0 + 1) (x + 1))
def blockTab {β : Sort*} (z M : ℕ) (wl : List (ℕ × Case)) (Off t sig : ℕ) (k : Tr → β) : β :=
  bif wl.all fun x => (x.2.items t sig).isEmpty then
    forceNat Off fun o =>
      k (tbuild (matN (2 ^ (t + 1)) fun _ _ => o) (z - t) o
        ((List.range (2 ^ (t + 1))).map fun _ => o))
  else
    buildCases t sig (2 ^ (t + 1) + 1) wl (matN (2 ^ (t + 1) + 1) fun _ _ => 0)
      (matN (2 ^ (t + 1) + 1) fun _ _ => 0) fun P N =>
        k (tbuild (sN z M t Off P N) (z - t) (c0N M t Off P N) (dN z M t Off P N))
def specBlock (z M : ℕ) (wl : List (ℕ × Case)) (Off t sig : ℕ) : Tr :=
  bif wl.all fun x => (x.2.items t sig).isEmpty then
    tbuild (matN (2 ^ (t + 1)) fun _ _ => Off) (z - t) Off
      ((List.range (2 ^ (t + 1))).map fun _ => Off)
  else
    tbuild (sN z M t Off (matN (2 ^ (t + 1) + 1) (packP t sig wl))
        (matN (2 ^ (t + 1) + 1) (packN t sig wl))) (z - t)
      (c0N M t Off (matN (2 ^ (t + 1) + 1) (packP t sig wl))
        (matN (2 ^ (t + 1) + 1) (packN t sig wl)))
      (dN z M t Off (matN (2 ^ (t + 1) + 1) (packP t sig wl))
        (matN (2 ^ (t + 1) + 1) (packN t sig wl)))
theorem blockTab_eq {β : Sort*} (z M : ℕ) (wl : List (ℕ × Case)) (Off t sig : ℕ) (k : Tr → β) :
    blockTab z M wl Off t sig k = k (specBlock z M wl Off t sig) := by
  unfold blockTab specBlock
  cases wl.all fun x => (x.2.items t sig).isEmpty
  · simp only [Bool.cond_false]
    rw [buildCases_eq]
    have y0 : ∀ f : ℕ → ℕ → ℕ,
        (matN (2 ^ (t + 1) + 1) fun i j => 0 + f i j) = matN (2 ^ (t + 1) + 1) f := by
      intro f
      congr 1
      funext i j
      simp
    rw [y0, y0]
  · simp only [Bool.cond_true, forceNat_eq]
def shifts (z t : ℕ) : ℕ := 1 + (z - t) + (z - t) * (z - t - 1) / 2
theorem toNat_part (Off A p q : ℕ) (x : ℤ) (h : (p : ℤ) - (q : ℤ) = x)
    (pos : 0 ≤ (Off : ℤ) + (A : ℤ) * x) :
    ((Off + A * p - A * q : ℕ) : ℤ) = (Off : ℤ) + (A : ℤ) * x := by
  have e : ((Off + A * p : ℕ) : ℤ) - ((A * q : ℕ) : ℤ) = (Off : ℤ) + (A : ℤ) * x := by
    rw [← h]; push_cast; ring
  have le : A * q ≤ Off + A * p := by
    have : ((A * q : ℕ) : ℤ) ≤ ((Off + A * p : ℕ) : ℤ) := by linarith
    exact_mod_cast this
  rw [Nat.cast_sub le, e]
theorem get_specBlock (z M : ℕ) (wl : List (ℕ × Case)) (Off t sig : ℕ) (es : List ℕ)
    (len : es.length = z - t) (lt : ∀ e ∈ es, e < 2 ^ (t + 1))
    (h0 : 0 ≤ (Off : ℤ) + alpha0 M t * packQ t sig wl 0 0)
    (h1 : ∀ e < 2 ^ (t + 1), 0 ≤ (Off : ℤ) + alpha1 z M t * (packQ t sig wl 0 (e + 1)
      + packQ t sig wl (e + 1) 0 + packQ t sig wl (e + 1) (e + 1)))
    (h2 : ∀ x < 2 ^ (t + 1), ∀ y0 < 2 ^ (t + 1), 0 ≤ (Off : ℤ) + alpha2 z M t
      * (packQ t sig wl (x + 1) (y0 + 1) + packQ t sig wl (y0 + 1) (x + 1))) :
    (((specBlock z M wl Off t sig).get es : ℕ) : ℤ)
      = termQ z M t (packQ t sig wl) es + shifts z t * (Off : ℤ) := by
  set m := 2 ^ (t + 1) with hm
  have mpos : 0 < m := Nat.pow_pos (by norm_num)
  have a0 : ((A0 M t : ℕ) : ℤ) = alpha0 M t := Int.toNat_of_nonneg (by unfold alpha0; positivity)
  have a1 : ((A1 z M t : ℕ) : ℤ) = alpha1 z M t := Int.toNat_of_nonneg (by unfold alpha1; positivity)
  have a2 : ((A2 z M t : ℕ) : ℤ) = alpha2 z M t := Int.toNat_of_nonneg (by unfold alpha2; positivity)
  have count : (shifts z t : ℤ) * (Off : ℤ) = (Off : ℤ) + es.length * (Off : ℤ)
      + ((es.length * (es.length - 1) / 2 : ℕ) : ℤ) * (Off : ℤ) := by
    rw [len, shifts]; push_cast; ring
  have core : ∀ (S : List (List ℕ)) (p : ℕ) (acc : List ℕ), S.length = m →
      (∀ x < m, (S.getD x []).length = m) → acc.length = m →
      (p : ℤ) = (Off : ℤ) + alpha0 M t * packQ t sig wl 0 0 →
      (∀ e < m, ((acc.getD e 0 : ℕ) : ℤ) = alpha1 z M t * (packQ t sig wl 0 (e + 1)
        + packQ t sig wl (e + 1) 0 + packQ t sig wl (e + 1) (e + 1)) + (Off : ℤ)) →
      (∀ x < m, ∀ y0 < m, (((S.getD x []).getD y0 0 : ℕ) : ℤ)
        = alpha2 z M t * packQ t sig wl (x + 1) (y0 + 1)
          + alpha2 z M t * packQ t sig wl (y0 + 1) (x + 1) + (Off : ℤ)) →
      (((tbuild S (z - t) p acc).get es : ℕ) : ℤ)
        = termQ z M t (packQ t sig wl) es + shifts z t * (Off : ℤ) := by
    intro S p acc hS hr ha hp hacc hs
    rw [← len, get_tbuild S m hS hr es p acc ha lt, Nat.cast_add, Nat.cast_add, hp, count]
    have s1 : ∀ l : List ℕ, (∀ e ∈ l, e < m) →
        (((l.map fun e => acc.getD e 0).sum : ℕ) : ℤ)
          = alpha1 z M t * (l.map fun e => packQ t sig wl 0 (e + 1) + packQ t sig wl (e + 1) 0
              + packQ t sig wl (e + 1) (e + 1)).sum + l.length * (Off : ℤ) := by
      intro l
      induction l with
      | nil => simp
      | cons b l ih =>
        intro hl
        rw [List.map_cons, List.sum_cons, Nat.cast_add, hacc b (hl b (List.mem_cons_self ..)),
          ih fun x hx => hl x (List.mem_cons_of_mem _ hx), List.map_cons, List.sum_cons,
          List.length_cons]
        push_cast
        ring
    have s2 := halfSum_pair (fun x y0 => alpha2 z M t * packQ t sig wl (x + 1) (y0 + 1))
      (fun x y0 => (S.getD x []).getD y0 0) (Off : ℤ) es fun x hx y0 hz => hs x (lt x hx) y0 (lt y0 hz)
    rw [s1 es lt, s2, pairSum_mul (fun x y0 => packQ t sig wl (x + 1) (y0 + 1))]
    unfold termQ
    ring
  unfold specBlock
  cases h : wl.all fun x => (x.2.items t sig).isEmpty
  · simp only [Bool.cond_false]
    have hP : ∀ i j, i < m + 1 → j < m + 1 → (entN (matN (m + 1) (packP t sig wl)) i j : ℤ)
        - (entN (matN (m + 1) (packN t sig wl)) i j : ℤ) = packQ t sig wl i j := by
      intro i j hi hj
      rw [entN_mat _ _ _ _ hi hj, entN_mat _ _ _ _ hi hj, packP_sub_packN]
    refine core _ _ _ (by simp [sN, matN, ← hm]) (fun x hx => ?_) (by simp [dN, ← hm]) ?_
      (fun e he => ?_) (fun x hx y0 hz => ?_)
    · simp [sN, matN, ← hm, hx]
    · rw [c0N, toNat_part Off (A0 M t) _ _ _ (hP 0 0 (by omega) (by omega)) (by rw [a0]; exact h0),
        a0]
    · have g : (dN z M t Off (matN (m + 1) (packP t sig wl))
          (matN (m + 1) (packN t sig wl))).getD e 0
          = Off + A1 z M t * (entN (matN (m + 1) (packP t sig wl)) 0 (e + 1)
              + entN (matN (m + 1) (packP t sig wl)) (e + 1) 0
              + entN (matN (m + 1) (packP t sig wl)) (e + 1) (e + 1))
            - A1 z M t * (entN (matN (m + 1) (packN t sig wl)) 0 (e + 1)
              + entN (matN (m + 1) (packN t sig wl)) (e + 1) 0
              + entN (matN (m + 1) (packN t sig wl)) (e + 1) (e + 1)) := by
        simp [dN, ← hm, he]
      rw [g, toNat_part Off (A1 z M t) _ _ (packQ t sig wl 0 (e + 1) + packQ t sig wl (e + 1) 0
          + packQ t sig wl (e + 1) (e + 1)) (by
        rw [← hP 0 (e + 1) (by omega) (by omega), ← hP (e + 1) 0 (by omega) (by omega),
          ← hP (e + 1) (e + 1) (by omega) (by omega)]
        push_cast
        ring) (by rw [a1]; exact h1 e he), a1]
      ring
    · have g : ((sN z M t Off (matN (m + 1) (packP t sig wl))
          (matN (m + 1) (packN t sig wl))).getD x []).getD y0 0
          = Off + A2 z M t * (entN (matN (m + 1) (packP t sig wl)) (x + 1) (y0 + 1)
              + entN (matN (m + 1) (packP t sig wl)) (y0 + 1) (x + 1))
            - A2 z M t * (entN (matN (m + 1) (packN t sig wl)) (x + 1) (y0 + 1)
              + entN (matN (m + 1) (packN t sig wl)) (y0 + 1) (x + 1)) := by
        simp [sN, matN, ← hm, hx, hz]
      rw [g, toNat_part Off (A2 z M t) _ _ (packQ t sig wl (x + 1) (y0 + 1)
          + packQ t sig wl (y0 + 1) (x + 1)) (by
        rw [← hP (x + 1) (y0 + 1) (by omega) (by omega), ← hP (y0 + 1) (x + 1) (by omega) (by omega)]
        push_cast
        ring) (by rw [a2]; exact h2 x hx y0 hz), a2]
      ring
  · simp only [Bool.cond_true]
    have q : packQ t sig wl = fun _ _ => 0 := packQ_empty t sig wl h
    refine core _ _ _ (by simp [matN, ← hm]) (fun x hx => by simp [matN, ← hm, hx])
      (by simp [← hm]) (by simp [q]) (fun e he => by simp [q, ← hm, he])
      (fun x hx y0 hz => by simp [q, matN, ← hm, hx, hz])
def sumMap {α : Type} (f : α → ℕ) (l : List α) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun x _ ih => f x + ih) l
theorem sumMap_cons {α : Type} (f : α → ℕ) (a : α) (l : List α) :
    sumMap f (a :: l) = f a + sumMap f l := rfl
theorem sumMap_map {α β : Type} (f : β → ℕ) (g : α → β) (l : List α) :
    sumMap f (l.map g) = sumMap (fun a => f (g a)) l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, sumMap_cons, sumMap_cons, ih]
theorem sumMap_congr {α : Type} (f g : α → ℕ) (l : List α) (h : ∀ a ∈ l, f a = g a) :
    sumMap f l = sumMap g l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [sumMap_cons, sumMap_cons, h a (List.mem_cons_self ..),
      ih fun x hx => h x (List.mem_cons_of_mem _ hx)]
theorem sumMap_dot {β : Type} (wl : List (ℕ × Case)) (g : Case → β → ℕ) (l : List β) :
    sumMap (fun b => dot wl fun C => g C b) l = dot wl fun C => sumMap (g C) l := by
  induction l with
  | nil =>
    show 0 = dot wl fun _ => 0
    rw [dot_zero]
  | cons b l ih =>
    rw [sumMap_cons, ih, dot_add]
    rfl
theorem sumMap_cast {α : Type} (f : α → ℤ) (off : ℤ) (l : List α)
    (h : ∀ a ∈ l, 0 ≤ f a + off) :
    ((sumMap (fun a => (f a + off).toNat) l : ℕ) : ℤ) = (l.map f).sum + l.length * off := by
  induction l with
  | nil => simp [sumMap]
  | cons a l ih =>
    have i := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    rw [sumMap_cons, Nat.cast_add, i, Int.toNat_of_nonneg (h a (List.mem_cons_self ..)),
      List.map_cons, List.sum_cons, List.length_cons]
    push_cast
    ring
def bitAt (H p : ℕ) : ℕ := (H >>> p) % 2
theorem bitAt_eq (H p : ℕ) : bitAt H p = (H.testBit p).toNat := by
  rw [bitAt, Nat.toNat_testBit, Nat.shiftRight_eq_div_pow]
theorem fromBits_append (l l' : List Bool) :
    fromBits (l ++ l') = fromBits l + 2 ^ l.length * fromBits l' := by
  induction l with
  | nil => simp [fromBits]
  | cons b l ih =>
    simp only [List.cons_append, fromBits, ih, List.length_cons, pow_succ]
    ring
def child (H p a : ℕ) (l : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  List.rec (motive := fun _ => List (ℕ × ℕ)) []
    (fun x _ ih => bif Nat.beq x.1 a then ih
      else (x.1, x.2 + (bitAt H (pos a x.1) + x.2 / p) * p) :: ih) l
def snds (l : List (ℕ × ℕ)) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) [] (fun x _ ih => x.2 :: ih) l
theorem snds_eq (l : List (ℕ × ℕ)) : snds l = l.map Prod.snd := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, ← ih]; rfl
def forceNatPairs {α : Sort*} : List (ℕ × ℕ) → (List (ℕ × ℕ) → α) → α
  | [], k => k []
  | x :: xs, k => forceNat x.1 fun a => forceNat x.2 fun b => forceNatPairs xs fun ys =>
      k ((a, b) :: ys)
theorem forceNatPairs_eq {α : Sort*} (l : List (ℕ × ℕ)) (k : List (ℕ × ℕ) → α) :
    forceNatPairs l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons x xs ih => simp only [forceNatPairs, forceNat_eq, ih, Prod.mk.eta]
def look (Ts : List (BT Tr)) (t sig : ℕ) (es : List ℕ) : ℕ :=
  ((nthD Ts t (.leaf (.leaf 0))).get sig).get es
def dfs (Ts : List (BT Tr)) (H n : ℕ) : ℕ → ℕ → List (ℕ × ℕ) → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List (ℕ × ℕ) → ℕ)
    (fun t sig rem => look Ts t sig (snds rem))
    (fun _ ih t sig rem => look Ts t sig (snds rem) + sumMap (fun q =>
      forceNat (sig + q.2 * 2 ^ tri t) fun s =>
        forceNatPairs (child H (2 ^ t) q.1 rem) fun r => ih (t + 1) s r) rem) n
def state (z H : ℕ) (φ : List ℕ) : List (ℕ × ℕ) := (restL z φ).map fun b => (b, extL H φ b)
theorem extL_step (H : ℕ) (φ : List ℕ) (a b : ℕ) :
    extL H (φ ++ [a]) b
      = extL H φ b + (bitAt H (pos a b) + extL H φ b / 2 ^ φ.length) * 2 ^ φ.length := by
  set F := fromBits (φ.map fun p => bitL H (pos b p)) with hF
  have lt : F < 2 ^ φ.length := by
    have := fromBits_lt (φ.map fun p => bitL H (pos b p))
    rwa [List.length_map] at this
  have e1 : extL H φ b = F + 2 ^ φ.length * (bitL H (pos b b)).toNat := by
    rw [extL, fromBits_append, List.length_map, ← hF]
    simp [fromBits]
  have e2 : extL H (φ ++ [a]) b
      = F + 2 ^ φ.length * ((bitL H (pos b a)).toNat + 2 * (bitL H (pos b b)).toNat) := by
    rw [extL, List.map_append, List.append_assoc, fromBits_append, List.length_map, ← hF]
    simp [fromBits]
  have d : extL H φ b / 2 ^ φ.length = (bitL H (pos b b)).toNat := by
    rw [e1, Nat.add_mul_div_left _ _ (Nat.pow_pos (by norm_num)), Nat.div_eq_of_lt lt, Nat.zero_add]
  have x : bitAt H (pos a b) = (bitL H (pos b a)).toNat := by
    rw [bitAt_eq, pos_comm]; rfl
  rw [d, x, e2, e1]
  ring
theorem restL_snoc (z : ℕ) (φ : List ℕ) (a : ℕ) :
    restL z (φ ++ [a]) = (restL z φ).filter fun b => !Nat.beq b a := by
  unfold restL
  rw [List.filter_filter]
  refine List.filter_congr fun b _ => ?_
  have : Nat.beq b a = decide (b = a) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl b⟩
  rw [this, Bool.eq_iff_iff]
  simp [and_comm]
theorem child_state (z H : ℕ) (φ : List ℕ) (a : ℕ) :
    child H (2 ^ φ.length) a (state z H φ) = state z H (φ ++ [a]) := by
  have key : ∀ l : List ℕ,
      child H (2 ^ φ.length) a (l.map fun b => (b, extL H φ b))
        = (l.filter fun b => !Nat.beq b a).map fun b => (b, extL H (φ ++ [a]) b) := by
    intro l
    induction l with
    | nil => rfl
    | cons b l ih =>
      have e : child H (2 ^ φ.length) a (((b :: l).map fun b => (b, extL H φ b)))
          = bif Nat.beq b a then child H (2 ^ φ.length) a (l.map fun b => (b, extL H φ b))
            else (b, extL H φ b + (bitAt H (pos a b) + extL H φ b / 2 ^ φ.length) * 2 ^ φ.length)
              :: child H (2 ^ φ.length) a (l.map fun b => (b, extL H φ b)) := rfl
      rw [e, ih, List.filter_cons, ← extL_step]
      cases Nat.beq b a <;> simp
  rw [state, key, state, restL_snoc]
def below (z : ℕ) (L : List ℕ → ℕ) : ℕ → List ℕ → ℕ
  | 0, φ => L φ
  | n + 1, φ => L φ + sumMap (fun a => below z L n (φ ++ [a])) (restL z φ)
theorem dfs_eq (Ts : List (BT Tr)) (z H n : ℕ) (φ : List ℕ) :
    dfs Ts H n φ.length (codeL H φ [] 0) (state z H φ)
      = below z (fun ψ => look Ts ψ.length (codeL H ψ [] 0) ((restL z ψ).map (extL H ψ))) n φ := by
  have es : ∀ ψ, snds (state z H ψ) = (restL z ψ).map (extL H ψ) := fun ψ => by
    rw [snds_eq, state, List.map_map]; rfl
  induction n generalizing φ with
  | zero =>
    show look Ts _ _ (snds _) = _
    rw [es]; rfl
  | succ n ih =>
    have e : dfs Ts H (n + 1) φ.length (codeL H φ [] 0) (state z H φ)
        = look Ts φ.length (codeL H φ [] 0) (snds (state z H φ)) + sumMap (fun q =>
            forceNat (codeL H φ [] 0 + q.2 * 2 ^ tri φ.length) fun s =>
              forceNatPairs (child H (2 ^ φ.length) q.1 (state z H φ)) fun r =>
                dfs Ts H n (φ.length + 1) s r) (state z H φ) := rfl
    rw [e, es, below]
    congr 1
    conv_lhs => arg 2; rw [state]
    rw [sumMap_map]
    refine sumMap_congr _ _ _ fun a _ => ?_
    simp only [forceNat_eq, forceNatPairs_eq, child_state]
    have c : codeL H φ [] 0 + extL H φ a * 2 ^ tri φ.length = codeL H (φ ++ [a]) [] 0 := by
      rw [codeL_append, Nat.zero_add, List.nil_append]
    have len : φ.length + 1 = (φ ++ [a]).length := by simp
    rw [c, len, ih]
theorem sumMap_append {α : Type} (f : α → ℕ) (l l' : List α) :
    sumMap f (l ++ l') = sumMap f l + sumMap f l' := by
  induction l with
  | nil => simp [sumMap]
  | cons a l ih => rw [List.cons_append, sumMap_cons, sumMap_cons, ih, Nat.add_assoc]
theorem sumMap_add {α : Type} (f g : α → ℕ) (l : List α) :
    sumMap (fun a => f a + g a) l = sumMap f l + sumMap g l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [sumMap_cons, sumMap_cons, sumMap_cons, ih]; omega
theorem sumMap_extend (z : ℕ) (f : List ℕ → ℕ) (l : List (List ℕ)) :
    sumMap (fun φ => sumMap (fun a => f (φ ++ [a])) (restL z φ)) l = sumMap f (extend z l) := by
  induction l with
  | nil => rfl
  | cons φ l ih =>
    have e : extend z (φ :: l) = ((restL z φ).map fun a => φ ++ [a]) ++ extend z l := by
      simp [extend]
    rw [sumMap_cons, ih, e, sumMap_append, sumMap_map]
theorem below_nil (z : ℕ) (L : List ℕ → ℕ) (n : ℕ) :
    below z L n [] = sumMap (fun t => sumMap L (phisL z t)) (List.range (n + 1)) := by
  have key : ∀ n t, sumMap (below z L n) (phisL z t)
      = sumMap (fun j => sumMap L (phisL z (t + j))) (List.range (n + 1)) := by
    intro n
    induction n with
    | zero => intro t; simp [below, sumMap, List.range_succ]
    | succ n ih =>
      intro t
      have e : sumMap (below z L (n + 1)) (phisL z t)
          = sumMap L (phisL z t) + sumMap (below z L n) (phisL z (t + 1)) := by
        rw [show phisL z (t + 1) = extend z (phisL z t) from rfl, ← sumMap_extend, ← sumMap_add]
        rfl
      rw [e, ih, List.range_succ_eq_map (n := n + 1), sumMap_cons, sumMap_map, Nat.add_zero]
      congr 1
      exact sumMap_congr _ _ _ fun j _ => by rw [Nat.add_right_comm, Nat.add_assoc]
  have := key n 0
  have one : sumMap (below z L n) (phisL z 0) = below z L n [] := by
    simp [phisL, sumMap]
  rw [one] at this
  simpa only [Nat.zero_add] using this
def mkTables {β : Sort*} (z M : ℕ) (wl : List (ℕ × Case)) (Off : ℕ) :
    List ℕ → (List (BT Tr) → β) → β
  | [], k => k []
  | t :: ts, k => mkBT (fun s k => blockTab z M wl Off t s k) (tri t) 0 1 fun T =>
      mkTables z M wl Off ts fun Ts => k (T :: Ts)
theorem mkTables_eq {β : Sort*} (z M : ℕ) (wl : List (ℕ × Case)) (Off : ℕ) (l : List ℕ)
    (k : List (BT Tr) → β) :
    mkTables z M wl Off l k = k (l.map fun t => specBT (specBlock z M wl Off t) (tri t) 0 1) := by
  induction l generalizing k with
  | nil => rfl
  | cons t ts ih =>
    rw [mkTables, mkBT_eq _ (specBlock z M wl Off t) (fun i k => blockTab_eq z M wl Off t i k), ih]
    rfl
def allB (f : ℕ → Bool) (l : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun x _ ih => bif f x then ih else false) l
theorem allB_mem (f : ℕ → Bool) (l : List ℕ) (h : allB f l = true) : ∀ x ∈ l, f x = true := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have e : allB f (a :: l) = bif f a then allB f l else false := rfl
    rw [e] at h
    cases ha : f a
    · rw [ha] at h; simp at h
    · rw [ha] at h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ha
      · exact ih h x hx
def chkRep (z : ℕ) (Ts : List ℕ) (G : ℕ) (W : ℕ → ℕ) (H : ℕ) : Bool :=
  forceNat (W H) fun w => forceNat (nthD Ts (redsL z H) 0 + G - w) fun d => Nat.beq (d &&& G) G
def shiftTot (z : ℕ) : ℕ :=
  ((List.range (z - 1)).map fun t => (phisL z t).length * shifts z t).sum
def start (z H : ℕ) : List (ℕ × ℕ) := (List.range z).map fun b => (b, bitAt H (pos b b))
def packedOk (z B M : ℕ) (cs : List Case) (reps : List ℕ) : Bool :=
  forceNat (2 ^ (B - 33)) fun off =>
  forceNat (dot (weights B 0 cs) fun _ => off) fun Off =>
  forceNat (2 ^ B * pack B (cs.map fun _ => 2 ^ (B - 1))) fun G =>
  forceNat (shiftTot z) fun S =>
  forceNats ((List.range (z + 1)).map fun k =>
    2 ^ (B - 1) + 2 ^ B * pack B (cs.map fun C => (C.bnd.getD k 0 + (S : ℤ) * (off : ℤ)).toNat))
    fun Th =>
  mkTables z M (weights B 0 cs) Off (List.range (z - 1)) fun Ts =>
  allB (chkRep z Th G fun H => forceNatPairs (start z H) fun r => dfs Ts H (z - 2) 0 0 r) reps
def tv (z : ℕ) (C : Case) (M H t : ℕ) (φ : List ℕ) : ℤ :=
  termQ z M t (qform (C.items t (codeL H φ [] 0))) ((restL z φ).map (extL H φ))
def valueQ (z : ℕ) (C : Case) (H : ℕ) : ℤ :=
  ((List.range (z - 1)).map fun t => ((phisL z t).map (tv z C C.M H t)).sum).sum
def coefT (z M t : ℕ) : ℤ :=
  alpha0 M t + alpha1 z M t * (3 * ((z - t : ℕ) : ℤ))
    + alpha2 z M t * (((z - t) * (z - 1 - t) : ℕ) : ℤ)
def vnorm (v : ℕ → ℤ) (l : List ℕ) : ℕ := l.foldr (fun i m => max (v i).natAbs m) 0
def itemBound (t : ℕ) (items : List Tri) : ℕ :=
  (items.map fun q => q.y.natAbs * vnorm q.a (List.range (2 ^ (t + 1) + 1))
    * vnorm q.b (List.range (2 ^ (t + 1) + 1))).sum
def caseOk (z B M : ℕ) (C : Case) : Bool :=
  decide (C.M = M) && decide (C.salt < 4096) &&
  ((List.range (z - 1)).all fun t => (List.range (2 ^ tri t)).all fun s =>
    decide (coefT z M t * itemBound t (C.items t s) ≤ ((2 ^ (B - 33) : ℕ) : ℤ))) &&
  ((List.range (z + 1)).all fun k =>
    decide ((C.bnd.getD k 0).natAbs ≤ shiftTot z * 2 ^ (B - 33)))
theorem le_vnorm (v : ℕ → ℤ) (l : List ℕ) (i : ℕ) (h : i ∈ l) : (v i).natAbs ≤ vnorm v l := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)
theorem abs_qform_le (t : ℕ) (items : List Tri) (i j : ℕ)
    (hi : i < 2 ^ (t + 1) + 1) (hj : j < 2 ^ (t + 1) + 1) :
    |qform items i j| ≤ (itemBound t items : ℤ) := by
  induction items with
  | nil => simp [qform, itemBound]
  | cons q items ih =>
    have e : qform (q :: items) i j = q.y * q.a i * q.b j + qform items i j := rfl
    have e' : itemBound t (q :: items)
        = q.y.natAbs * vnorm q.a (List.range (2 ^ (t + 1) + 1))
            * vnorm q.b (List.range (2 ^ (t + 1) + 1)) + itemBound t items := rfl
    have l := le_vnorm q.a _ i (List.mem_range.mpr hi)
    have r := le_vnorm q.b _ j (List.mem_range.mpr hj)
    have one : |q.y * q.a i * q.b j| ≤ ((q.y.natAbs * vnorm q.a (List.range (2 ^ (t + 1) + 1))
            * vnorm q.b (List.range (2 ^ (t + 1) + 1)) : ℕ) : ℤ) := by
      rw [abs_mul, abs_mul, Int.abs_eq_natAbs, Int.abs_eq_natAbs (q.a i), Int.abs_eq_natAbs (q.b j)]
      exact_mod_cast Nat.mul_le_mul (Nat.mul_le_mul le_rfl l) r
    rw [e, e', Nat.cast_add]
    exact le_trans (abs_add_le _ _) (add_le_add one ih)
theorem abs_sum_le_length (g : ℕ → ℤ) (c : ℤ) (es : List ℕ) (h : ∀ e ∈ es, |g e| ≤ c) :
    |(es.map g).sum| ≤ es.length * c := by
  induction es with
  | nil => simp
  | cons a l ih =>
    have i := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have ha := h a (List.mem_cons_self ..)
    rw [List.map_cons, List.sum_cons, List.length_cons]
    refine le_trans (abs_add_le _ _) (le_trans (add_le_add ha i) (le_of_eq ?_))
    push_cast
    ring
theorem abs_pairSum_le (g : ℕ → ℕ → ℤ) (c : ℤ) (es : List ℕ)
    (h : ∀ i ∈ es, ∀ j ∈ es, |g i j| ≤ c) :
    |pairSum g es| ≤ es.length * ((es.length : ℤ) - 1) * c := by
  induction es with
  | nil => simp [pairSum]
  | cons a l ih =>
    have sub : ∀ z ∈ l, z ∈ a :: l := fun z hz => List.mem_cons_of_mem _ hz
    have i := ih fun x hx y hy => h x (sub x hx) y (sub y hy)
    have ha : a ∈ a :: l := List.mem_cons_self ..
    have s := abs_sum_le_length (fun z => g a z + g z a) (2 * c) l fun z hz => by
      have p := h a ha z (sub z hz)
      have q := h z (sub z hz) a ha
      exact le_trans (abs_add_le _ _) (by omega)
    rw [pairSum, List.length_cons]
    refine le_trans (abs_add_le _ _) (le_trans (add_le_add s i) (le_of_eq ?_))
    push_cast
    ring
theorem alpha0_nonneg (M t : ℕ) : 0 ≤ alpha0 M t := by unfold alpha0; positivity
theorem alpha1_nonneg (z M t : ℕ) : 0 ≤ alpha1 z M t := by unfold alpha1; positivity
theorem alpha2_nonneg (z M t : ℕ) : 0 ≤ alpha2 z M t := by unfold alpha2; positivity
theorem abs_termQ_le (z M t : ℕ) (ht : t + 2 ≤ z) (f : ℕ → ℕ → ℤ) (c : ℤ) (es : List ℕ)
    (h : ∀ i j, i < 2 ^ (t + 1) + 1 → j < 2 ^ (t + 1) + 1 → |f i j| ≤ c)
    (lt : ∀ e ∈ es, e < 2 ^ (t + 1)) (len : es.length = z - t) :
    |termQ z M t f es| ≤ coefT z M t * c := by
  have pos : 0 < 2 ^ (t + 1) := Nat.pow_pos (by norm_num)
  have h0 := h 0 0 (by omega) (by omega)
  have h1 := abs_sum_le_length (fun e => f 0 (e + 1) + f (e + 1) 0 + f (e + 1) (e + 1)) (3 * c) es
    fun e he => by
      have l := lt e he
      have a := h 0 (e + 1) (by omega) (by omega)
      have b := h (e + 1) 0 (by omega) (by omega)
      have d := h (e + 1) (e + 1) (by omega) (by omega)
      exact le_trans (abs_add_three _ _ _) (by omega)
  have h2 := abs_pairSum_le (fun e e' => f (e + 1) (e' + 1)) c es fun i hi j hj => by
    have li := lt i hi
    have lj := lt j hj
    exact h _ _ (by omega) (by omega)
  have e2 : (es.length : ℤ) * ((es.length : ℤ) - 1) = (((z - t) * (z - 1 - t) : ℕ) : ℤ) := by
    rw [len, Nat.cast_mul, show z - 1 - t = z - t - 1 by omega,
      Nat.cast_sub (show 1 ≤ z - t by omega), Nat.cast_one]
  rw [e2] at h2
  rw [len] at h1
  have a0 := alpha0_nonneg M t
  have a1 := alpha1_nonneg z M t
  have a2 := alpha2_nonneg z M t
  unfold termQ coefT
  refine le_trans (abs_add_three _ _ _) ?_
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg a0, abs_of_nonneg a1, abs_of_nonneg a2]
  refine le_trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h0 a0)
    (mul_le_mul_of_nonneg_left h1 a1)) (mul_le_mul_of_nonneg_left h2 a2)) (le_of_eq ?_)
  ring
theorem parts_le (z M t : ℕ) (ht : t + 2 ≤ z) (c off : ℤ) (hc : 0 ≤ c)
    (h : coefT z M t * c ≤ off) :
    alpha0 M t * c ≤ off ∧ alpha1 z M t * (3 * c) ≤ off ∧ alpha2 z M t * (2 * c) ≤ off := by
  have a0 := alpha0_nonneg M t
  have a1 := alpha1_nonneg z M t
  have a2 := alpha2_nonneg z M t
  have k1 : (1 : ℤ) ≤ ((z - t : ℕ) : ℤ) := by exact_mod_cast (by omega : 1 ≤ z - t)
  have k2 : (2 : ℤ) ≤ (((z - t) * (z - 1 - t) : ℕ) : ℤ) := by
    exact_mod_cast (show 2 ≤ (z - t) * (z - 1 - t) from
      Nat.mul_le_mul (show 2 ≤ z - t by omega) (show 1 ≤ z - 1 - t by omega))
  have x0 : 0 ≤ alpha0 M t * c := mul_nonneg a0 hc
  have x1 : alpha1 z M t * (3 * c) ≤ alpha1 z M t * (3 * ((z - t : ℕ) : ℤ)) * c := by
    have : alpha1 z M t * (3 * c) * 1 ≤ alpha1 z M t * (3 * c) * ((z - t : ℕ) : ℤ) :=
      mul_le_mul_of_nonneg_left k1 (mul_nonneg a1 (by omega))
    linear_combination this
  have x2 : alpha2 z M t * (2 * c)
      ≤ alpha2 z M t * (((z - t) * (z - 1 - t) : ℕ) : ℤ) * c := by
    have : alpha2 z M t * c * 2 ≤ alpha2 z M t * c * (((z - t) * (z - 1 - t) : ℕ) : ℤ) :=
      mul_le_mul_of_nonneg_left k2 (mul_nonneg a2 hc)
    linear_combination this
  have y1 : 0 ≤ alpha1 z M t * (3 * c) := mul_nonneg a1 (by omega)
  have y2 : 0 ≤ alpha2 z M t * (2 * c) := mul_nonneg a2 (by omega)
  have s : coefT z M t * c = alpha0 M t * c + alpha1 z M t * (3 * ((z - t : ℕ) : ℤ)) * c
      + alpha2 z M t * (((z - t) * (z - 1 - t) : ℕ) : ℤ) * c := by unfold coefT; ring
  refine ⟨by omega, by omega, by omega⟩
theorem shape (z : ℕ) : ∀ t, ∀ φ ∈ phisL z t, φ.length = t ∧ (restL z φ).length = z - t := by
  intro t φ hφ
  rw [← phisL_eq] at hφ
  obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp hφ
  have inj := mem_phis.mp hψ
  refine ⟨by simp [toL], ?_⟩
  have set : ((List.finRange z).filter fun a => decide (a ∈ out ψ)).toFinset = out ψ := by
    ext a
    simp
  rw [restL_toL, List.length_map, ← List.toFinset_card_of_nodup
    ((List.nodup_finRange z).filter _), set, card_out inj, Fintype.card_fin]
theorem extL_lt (H : ℕ) (φ : List ℕ) (a : ℕ) : extL H φ a < 2 ^ (φ.length + 1) := by
  refine lt_of_lt_of_eq (fromBits_lt _) ?_
  simp
theorem codeL_lt_of_mem (z H t : ℕ) (φ : List ℕ) (h : φ ∈ phisL z t) :
    codeL H φ [] 0 < 2 ^ tri t := by
  rw [← phisL_eq] at h
  obtain ⟨ψ, _, rfl⟩ := List.mem_map.mp h
  rw [← sub_eq_codeL]
  exact sub_lt t _ H
theorem abs_sum_le_length' (l : List (List ℕ)) (g : List ℕ → ℤ) {c : ℤ}
    (h : ∀ φ ∈ l, |g φ| ≤ c) : |(l.map g).sum| ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have i := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have ha := h a (List.mem_cons_self ..)
    rw [List.map_cons, List.sum_cons, List.length_cons]
    refine le_trans (abs_add_le _ _) (le_trans (add_le_add ha i) (le_of_eq ?_))
    push_cast
    ring
theorem repsOk_of_packed (z B M : ℕ) (hz : 2 ≤ z) (hS : shiftTot z ≤ 3000) (hB : 33 ≤ B)
    (cs : List Case) (hcs : cs.length ≤ 64) (ok : cs.all (caseOk z B M) = true) (reps : List ℕ)
    (h : packedOk z B M cs reps = true) (C : Case) (hC : C ∈ cs) :
    ∀ H ∈ reps, valueQ z C H ≤ C.bnd.getD (redsL z H) 0 := by
  set off : ℕ := 2 ^ (B - 33) with hoff
  set wl := weights B 0 cs with hwl
  set Off : ℕ := dot wl fun _ => off with hOff
  set S := shiftTot z with hSS
  have inw : ∀ x ∈ wl, x.2 ∈ cs := mem_weights B 0 cs
  have OffZ : (Off : ℤ) = dotZ wl fun _ => (off : ℤ) := by
    rw [hOff]
    exact dot_cast wl (fun _ => (off : ℤ)) fun _ _ => Int.natCast_nonneg _
  have facts : ∀ C ∈ cs, C.M = M ∧ C.salt < 4096
      ∧ (∀ t < z - 1, ∀ s < 2 ^ tri t, coefT z M t * itemBound t (C.items t s) ≤ (off : ℤ))
      ∧ (∀ k < z + 1, (C.bnd.getD k 0).natAbs ≤ S * off) := by
    intro C hC
    have c := List.all_eq_true.mp ok C hC
    simp only [caseOk, Bool.and_eq_true, decide_eq_true_eq] at c
    obtain ⟨⟨⟨a, sl⟩, d⟩, e⟩ := c
    refine ⟨a, sl, fun t ht s hs => ?_, fun k hk => ?_⟩
    · have := List.all_eq_true.mp (List.all_eq_true.mp d t (List.mem_range.mpr ht)) s
        (List.mem_range.mpr hs)
      exact of_decide_eq_true this
    · have := List.all_eq_true.mp e k (List.mem_range.mpr hk)
      exact of_decide_eq_true this
  unfold packedOk at h
  simp only [forceNat_eq, forceNats_eq, forceNatPairs_eq, mkTables_eq] at h
  rw [← hoff, ← hwl, ← hOff, ← hSS] at h
  intro H hH
  have chk := allB_mem _ _ h H hH
  unfold chkRep at chk
  rw [forceNat_eq, forceNat_eq, nthD_eq] at chk
  replace chk := Nat.eq_of_beq_eq_true chk
  set Ts := (List.range (z - 1)).map fun t => specBT (specBlock z M wl Off t) (tri t) 0 1 with hTs
  set L : List ℕ → ℕ := fun ψ =>
    look Ts ψ.length (codeL H ψ [] 0) ((restL z ψ).map (extL H ψ)) with hL
  have walked : dfs Ts H (z - 2) 0 0 (start z H)
      = sumMap (fun t => sumMap L (phisL z t)) (List.range (z - 1)) := by
    have st : start z H = state z H [] := by
      unfold start state
      have r : restL z [] = List.range z := by
        unfold restL
        exact List.filter_eq_self.mpr fun a _ => by simp
      rw [r]
      refine List.map_congr_left fun b _ => ?_
      simp [extL, fromBits, bitAt_eq, bitL]
    have d := dfs_eq Ts z H (z - 2) []
    simp only [List.length_nil, codeL] at d
    rw [st, d, below_nil, show z - 2 + 1 = z - 1 by omega]
  have small : ∀ C ∈ cs, ∀ t < z - 1, ∀ φ ∈ phisL z t, |tv z C M H t φ| ≤ (off : ℤ) := by
    intro C hC t ht φ hφ
    obtain ⟨_, _, hb, _⟩ := facts C hC
    have s := codeL_lt_of_mem z H t φ hφ
    have sh := shape z t φ hφ
    refine le_trans (abs_termQ_le z M t (by omega) _ (itemBound t
      (C.items t (codeL H φ [] 0))) _ (fun i j hi hj => abs_qform_le _ _ _ _ hi hj)
      (fun e he => ?_) (by rw [List.length_map]; exact sh.2)) (hb t ht _ s)
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp he
    exact sh.1 ▸ extL_lt H φ a
  have count : ∀ t, 1 ≤ shifts z t := fun t => by unfold shifts; omega
  have nonneg : ∀ C ∈ cs, ∀ t < z - 1, ∀ φ ∈ phisL z t,
      0 ≤ tv z C M H t φ + shifts z t * (off : ℤ) := by
    intro C hC t ht φ hφ
    have a := (abs_le.mp (small C hC t ht φ hφ)).1
    have b : (off : ℤ) ≤ (shifts z t : ℤ) * off := by
      have := Nat.mul_le_mul_right off (count t)
      rw [one_mul] at this
      exact_mod_cast this
    omega
  have one : ∀ t < z - 1, ∀ φ ∈ phisL z t,
      L φ = dot wl fun C => (tv z C M H t φ + shifts z t * (off : ℤ)).toNat := by
    intro t ht φ hφ
    have sh := shape z t φ hφ
    have s := codeL_lt_of_mem z H t φ hφ
    set sig := codeL H φ [] 0 with hsig
    set es := (restL z φ).map (extL H φ) with hes
    have lts : ∀ e ∈ es, e < 2 ^ (t + 1) := by
      intro e he
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp he
      exact sh.1 ▸ extL_lt H φ a
    have len : es.length = z - t := by rw [hes, List.length_map]; exact sh.2
    have pq : ∀ C ∈ cs, ∀ i j, i < 2 ^ (t + 1) + 1 → j < 2 ^ (t + 1) + 1 →
        |qform (C.items t sig) i j| ≤ (itemBound t (C.items t sig) : ℤ) :=
      fun C _ i j hi hj => abs_qform_le _ _ _ _ hi hj
    have le : ∀ C ∈ cs, alpha0 M t * (itemBound t (C.items t sig) : ℤ) ≤ off
        ∧ alpha1 z M t * (3 * (itemBound t (C.items t sig) : ℤ)) ≤ off
        ∧ alpha2 z M t * (2 * (itemBound t (C.items t sig) : ℤ)) ≤ off := by
      intro C hC
      exact parts_le z M t (by omega) _ _ (Int.natCast_nonneg _) ((facts C hC).2.2.1 t ht sig s)
    have part : ∀ (A : ℤ) (f : Case → ℤ), (∀ C ∈ cs, |A * f C| ≤ (off : ℤ)) →
        0 ≤ (Off : ℤ) + A * dotZ wl f := fun A f hf => by
      rw [OffZ, dotZ_mul, dotZ_add]
      refine dotZ_nonneg _ _ fun x hx => ?_
      have := (abs_le.mp (hf x.2 (inw x hx))).1
      omega
    have mpos : 0 < 2 ^ (t + 1) := Nat.pow_pos (by norm_num)
    have absA : ∀ (A x y : ℤ), 0 ≤ A → |x| ≤ y → |A * x| ≤ A * y := fun A x y hA hx => by
      rw [abs_mul, abs_of_nonneg hA]; exact mul_le_mul_of_nonneg_left hx hA
    have v : (((specBlock z M wl Off t sig).get es : ℕ) : ℤ)
        = termQ z M t (packQ t sig wl) es + shifts z t * (Off : ℤ) := by
      refine get_specBlock z M wl Off t sig es len lts ?_ (fun e he => ?_) (fun x hx y hy => ?_)
      · exact part _ _ fun C hC => le_trans (absA _ _ _ (alpha0_nonneg M t)
          (pq C hC 0 0 (by omega) (by omega))) (le C hC).1
      · unfold packQ
        rw [dotZ_add, dotZ_add]
        refine part _ _ fun C hC => le_trans (absA _ _ _ (alpha1_nonneg z M t) ?_) (le C hC).2.1
        have a := pq C hC 0 (e + 1) (by omega) (by omega)
        have b := pq C hC (e + 1) 0 (by omega) (by omega)
        have d := pq C hC (e + 1) (e + 1) (by omega) (by omega)
        exact le_trans (abs_add_three _ _ _) (by omega)
      · unfold packQ
        rw [dotZ_add]
        refine part _ _ fun C hC => le_trans (absA _ _ _ (alpha2_nonneg z M t) ?_) (le C hC).2.2
        have a := pq C hC (x + 1) (y + 1) (by omega) (by omega)
        have b := pq C hC (y + 1) (x + 1) (by omega) (by omega)
        exact le_trans (abs_add_le _ _) (by omega)
    have tq : termQ z M t (packQ t sig wl) es + shifts z t * (Off : ℤ)
        = dotZ wl fun C => tv z C M H t φ + shifts z t * (off : ℤ) := by
      rw [termQ_packQ, OffZ, dotZ_mul, dotZ_add]
      rfl
    have look_eq : L φ = (specBlock z M wl Off t sig).get es := by
      have n : Ts.getD t (.leaf (.leaf 0)) = specBT (specBlock z M wl Off t) (tri t) 0 1 := by
        rw [hTs, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ht]
        rfl
      show look Ts φ.length sig es = _
      rw [look, nthD_eq, sh.1, n, get_specBT _ _ _ _ _ s, Nat.zero_add, Nat.one_mul]
    rw [look_eq]
    have d := dot_cast wl (fun C => tv z C M H t φ + shifts z t * (off : ℤ))
      fun x hx => nonneg x.2 (inw x hx) t ht φ hφ
    exact_mod_cast (v.trans tq).trans d.symm
  have level : ∀ t < z - 1, sumMap L (phisL z t)
      = dot wl fun C =>
          sumMap (fun φ => (tv z C M H t φ + shifts z t * (off : ℤ)).toNat) (phisL z t) := by
    intro t ht
    rw [sumMap_congr _ _ _ (one t ht), sumMap_dot]
  set val : Case → ℕ := fun C => (valueQ z C H + (S : ℤ) * (off : ℤ)).toNat with hval
  have total : ∀ C ∈ cs,
      sumMap (fun t => sumMap (fun φ => (tv z C M H t φ + shifts z t * (off : ℤ)).toNat)
          (phisL z t)) (List.range (z - 1)) = val C
      ∧ 0 ≤ valueQ z C H + (S : ℤ) * (off : ℤ)
      ∧ valueQ z C H ≤ (S : ℤ) * (off : ℤ) := by
    intro C hC
    obtain ⟨hM, _, _, _⟩ := facts C hC
    have key : ∀ l : List ℕ, (∀ t ∈ l, t < z - 1) →
        ((sumMap (fun t => sumMap (fun φ => (tv z C M H t φ + shifts z t * (off : ℤ)).toNat)
            (phisL z t)) l : ℕ) : ℤ)
          = (l.map fun t => ((phisL z t).map (tv z C M H t)).sum).sum
            + ((l.map fun t => (phisL z t).length * shifts z t).sum : ℕ) * (off : ℤ)
        ∧ |(l.map fun t => ((phisL z t).map (tv z C M H t)).sum).sum|
          ≤ ((l.map fun t => (phisL z t).length * shifts z t).sum : ℕ) * (off : ℤ) := by
      intro l
      induction l with
      | nil => simp [sumMap]
      | cons t l ih =>
        intro hl
        obtain ⟨i1, i2⟩ := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
        have ht := hl t (List.mem_cons_self ..)
        have c : ((sumMap (fun φ => (tv z C M H t φ + shifts z t * (off : ℤ)).toNat)
              (phisL z t) : ℕ) : ℤ)
            = ((phisL z t).map (tv z C M H t)).sum
              + (phisL z t).length * (shifts z t * (off : ℤ)) :=
          sumMap_cast _ _ _ (nonneg C hC t ht)
        have b : |((phisL z t).map (tv z C M H t)).sum| ≤ (phisL z t).length * (off : ℤ) :=
          abs_sum_le_length' _ _ (small C hC t ht)
        have b' : (phisL z t).length * (off : ℤ)
            ≤ (phisL z t).length * (shifts z t : ℤ) * (off : ℤ) := by
          refine mul_le_mul_of_nonneg_right ?_ (Int.natCast_nonneg _)
          have := Nat.mul_le_mul_left (phisL z t).length (count t)
          rw [mul_one] at this
          exact_mod_cast this
        refine ⟨?_, ?_⟩
        · rw [sumMap_cons, Nat.cast_add, c, i1, List.map_cons, List.sum_cons, List.map_cons,
            List.sum_cons]
          push_cast
          ring
        · rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
          refine le_trans (abs_add_le _ _) (le_trans (add_le_add (le_trans b b') i2) (le_of_eq ?_))
          push_cast
          ring
    obtain ⟨k1, k2⟩ := key (List.range (z - 1)) fun t ht => List.mem_range.mp ht
    have v : valueQ z C H
        = ((List.range (z - 1)).map fun t => ((phisL z t).map (tv z C M H t)).sum).sum := by
      rw [← hM]; rfl
    have s : ((List.range (z - 1)).map fun t => (phisL z t).length * shifts z t).sum = S := rfl
    rw [s, ← v] at k1 k2
    have k3 := abs_le.mp k2
    refine ⟨?_, by omega, by omega⟩
    rw [hval]
    dsimp only
    rw [← k1, Int.toNat_natCast]
  dsimp only at chk
  rw [walked, sumMap_congr _ _ _ (fun t ht => level t (List.mem_range.mp ht)), sumMap_dot]
    at chk
  set k := redsL z H with hk
  have kl : k < z + 1 := by
    have : redsL z H ≤ z := by
      unfold redsL
      exact le_trans (List.length_filter_le _ _) (by simp)
    omega
  have Tk : ((List.range (z + 1)).map fun k => 2 ^ (B - 1)
        + 2 ^ B * pack B (cs.map fun C => (C.bnd.getD k 0 + (S : ℤ) * (off : ℤ)).toNat)).getD k 0
      = 2 ^ (B - 1)
        + 2 ^ B * pack B (cs.map fun C => (C.bnd.getD k 0 + (S : ℤ) * (off : ℤ)).toNat) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range kl]
    rfl
  rw [Tk] at chk
  have walk : dot wl (fun C => sumMap (fun t => sumMap
        (fun φ => (tv z C M H t φ + shifts z t * (off : ℤ)).toNat) (phisL z t)) (List.range (z - 1)))
      = dot wl val := by
    unfold dot
    exact congrArg List.sum (List.map_congr_left fun x hx =>
      congrArg (x.1 * ·) (total x.2 (inw x hx)).1)
  rw [walk, hwl, dot_weights] at chk
  have opos : 0 < off := Nat.pow_pos (by norm_num)
  have big : 2 ^ (B - 1) = off * 4294967296 := by
    rw [hoff, show B - 1 = B - 33 + 32 by omega, pow_add]
    norm_num
  have big2 : 2 ^ B = 2 * 2 ^ (B - 1) := by
    conv_lhs => rw [show B = B - 1 + 1 by omega]
    rw [pow_succ, mul_comm]
  have So : S * off ≤ 3000 * off := Nat.mul_le_mul_right off hS
  have valle : ∀ C ∈ cs, val C ≤ 6000 * off := by
    intro C hC
    have t := total C hC
    have So' : (S : ℤ) * off ≤ 3000 * off := by exact_mod_cast So
    simp only [hval]
    omega
  have lowle : (cs.map fun C => C.salt * val C).sum ≤ 2 ^ (B - 1) := by
    have : ∀ l : List Case, (∀ C ∈ l, C ∈ cs) →
        (l.map fun C => C.salt * val C).sum ≤ l.length * (4096 * (6000 * off)) := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        intro hl
        have i := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
        have ha := hl a (List.mem_cons_self ..)
        have m := Nat.mul_le_mul (le_of_lt (facts a ha).2.1) (valle a ha)
        rw [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
        omega
    have a := this cs fun _ h => h
    have b := Nat.mul_le_mul_right (4096 * (6000 * off)) hcs
    rw [big]
    omega
  set low := (cs.map fun C => C.salt * val C).sum with hlow
  set X := pack B (cs.map val) with hX
  set Y := pack B (cs.map fun C => (C.bnd.getD k 0 + (S : ℤ) * (off : ℤ)).toNat) with hY
  set G := pack B (cs.map fun _ => 2 ^ (B - 1)) with hG
  rw [show B * (0 + 1) = B by ring] at chk
  have le : X ≤ Y + G := by
    refine pack_le B cs val _ (2 ^ (B - 1)) fun C hC => ?_
    have := valle C hC
    rw [big]; omega
  have pos : 0 < 2 ^ B := Nat.pow_pos (by norm_num)
  have d0 : 2 ^ (B - 1) - low < 2 ^ B := by omega
  have eq : 2 ^ (B - 1) + 2 ^ B * Y + 2 ^ B * G - (low + 2 ^ B * X)
      = (2 ^ (B - 1) - low) + 2 ^ B * (Y + G - X) := by
    have m : 2 ^ B * X ≤ 2 ^ B * Y + 2 ^ B * G := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ le
    rw [Nat.mul_sub, Nat.mul_add]
    omega
  rw [eq] at chk
  have high : (Y + G - X) &&& G = G := by
    have := congrArg (· / 2 ^ B) chk
    simp only [Nat.and_div_two_pow, Nat.add_mul_div_left _ _ pos, Nat.mul_div_cancel_left _ pos]
      at this
    rwa [Nat.div_eq_of_lt d0, Nat.zero_add] at this
  have bn : ∀ C ∈ cs, (C.bnd.getD k 0 + (S : ℤ) * (off : ℤ)).toNat < 2 ^ (B - 1)
      ∧ 0 ≤ C.bnd.getD k 0 + (S : ℤ) * (off : ℤ) := by
    intro C hC
    have b := (facts C hC).2.2.2 k kl
    have So' : (S : ℤ) * off ≤ 3000 * off := by exact_mod_cast So
    have b' : ((C.bnd.getD k 0).natAbs : ℤ) ≤ (S : ℤ) * off := by exact_mod_cast b
    rw [big]
    omega
  have d := digits_le B (by omega) cs val _ (fun C hC => by
      have := valle C hC
      rw [big]; omega) (fun C hC => (bn C hC).1) high C hC
  have t := total C hC
  have b := (bn C hC).2
  simp only [hval] at d
  omega
end
end LeapsInBounds.Proofs.BookRamsey613.Flags
end

section
/- Link -/
open Finset LeapsInBounds.Proofs.BookRamsey613.Tuples
namespace LeapsInBounds.Proofs.BookRamsey613.Flags
set_option maxRecDepth 100000
variable {V : Type*} [Fintype V] [DecidableEq V] (c : V → Bool) (adj : V → V → Bool)
def form (a : Vec) {t : ℕ} (ψ : Fin t → V) : ℤ := a 0 + ∑ w ∈ out ψ, a (blk c adj ψ w + 1)
def polyOf (items : List Tri) : Poly :=
  { q0 := qform items 0 0
    q1 := fun e => qform items 0 (e + 1) + qform items (e + 1) 0 + qform items (e + 1) (e + 1)
    q2 := fun e e' => qform items (e + 1) (e' + 1) }
theorem polyOf_cons (q : Tri) (items : List Tri) {t : ℕ} (ψ : Fin t → V) :
    (polyOf (q :: items)).val c adj ψ
      = q.y * form c adj q.a ψ * form c adj q.b ψ + (polyOf items).val c adj ψ := by
  set a := q.a with ha
  set b := q.b with hb
  set y := q.y with hy
  have e0 : ∀ i j, qform (q :: items) i j = y * a i * b j + qform items i j := fun i j => rfl
  have key : y * form c adj a ψ * form c adj b ψ
      = y * a 0 * b 0
        + (∑ w ∈ out ψ, (y * a 0 * b (blk c adj ψ w + 1) + y * a (blk c adj ψ w + 1) * b 0
            + y * a (blk c adj ψ w + 1) * b (blk c adj ψ w + 1)))
        + ∑ w ∈ out ψ, ∑ w' ∈ (out ψ).erase w,
            y * a (blk c adj ψ w + 1) * b (blk c adj ψ w' + 1) := by
    have sq : ∀ f g : V → ℤ, (∑ w ∈ out ψ, f w) * (∑ w ∈ out ψ, g w)
        = (∑ w ∈ out ψ, f w * g w) + ∑ w ∈ out ψ, ∑ w' ∈ (out ψ).erase w, f w * g w' := by
      intro f g
      rw [sum_mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun w hw => (add_sum_erase _ (fun w' => f w * g w') hw).symm
    have s := sq (fun w => a (blk c adj ψ w + 1)) (fun w => b (blk c adj ψ w + 1))
    have e1 : ∑ w ∈ out ψ, ∑ w' ∈ (out ψ).erase w,
          y * a (blk c adj ψ w + 1) * b (blk c adj ψ w' + 1)
        = y * ∑ w ∈ out ψ, ∑ w' ∈ (out ψ).erase w,
          a (blk c adj ψ w + 1) * b (blk c adj ψ w' + 1) := by
      rw [mul_sum]
      refine sum_congr rfl fun w _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun w' _ => by ring
    have e2 : ∑ w ∈ out ψ, (y * a 0 * b (blk c adj ψ w + 1) + y * a (blk c adj ψ w + 1) * b 0
          + y * a (blk c adj ψ w + 1) * b (blk c adj ψ w + 1))
        = y * a 0 * (∑ w ∈ out ψ, b (blk c adj ψ w + 1))
          + y * b 0 * (∑ w ∈ out ψ, a (blk c adj ψ w + 1))
          + y * ∑ w ∈ out ψ, a (blk c adj ψ w + 1) * b (blk c adj ψ w + 1) := by
      rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun w _ => by ring
    rw [e1, e2]
    unfold form
    linear_combination y * s
  rw [key]
  unfold polyOf Poly.val
  dsimp only
  simp only [e0, sum_add_distrib]
  ring
theorem polyOf_nonneg (items : List Tri) {t : ℕ} (ψ : Fin t → V)
    (h : ∀ q ∈ items, 0 ≤ q.y * form c adj q.a ψ * form c adj q.b ψ) :
    0 ≤ (polyOf items).val c adj ψ := by
  induction items with
  | nil => simp [polyOf, qform, Poly.val]
  | cons q items ih =>
    rw [polyOf_cons]
    exact add_nonneg (h q (List.mem_cons_self ..))
      (ih fun x hx => h x (List.mem_cons_of_mem _ hx))
def blocks (z : ℕ) (C : Case) : List Block :=
  (List.range (z - 1)).flatMap fun t =>
    (List.range (2 ^ tri t)).map fun s => ⟨t, s, polyOf (C.items t s)⟩
theorem value_blocks (z : ℕ) (C : Case) (H : ℕ) : value z C.M (blocks z C) H = valueQ z C H := by
  have level : ∀ t, (((List.range (2 ^ tri t)).map fun s =>
        (⟨t, s, polyOf (C.items t s)⟩ : Block)).map fun B => B.value z C.M H).sum
      = ((phisL z t).map (tv z C C.M H t)).sum := by
    intro t
    simp only [Function.comp_def, List.map_map, Block.value]
    rw [sum_swap, ← phisL_eq z t, List.map_map]
    congr 1
    refine List.map_congr_left fun φ _ => ?_
    simp only [Function.comp_apply]
    rw [sum_range_single _ _ (sub_lt t _ H) (fun s =>
      alpha0 C.M t * (polyOf (C.items t s)).q0
        + alpha1 z C.M t * (∑ a ∈ out φ, (polyOf (C.items t s)).q1 (extH t φ a H))
        + alpha2 z C.M t * (∑ a ∈ out φ, ∑ b ∈ (out φ).erase a,
            (polyOf (C.items t s)).q2 (extH t φ a H) (extH t φ b H))),
      sub_eq_codeL]
    unfold tv termQ polyOf
    dsimp only
    simp only [extH_eq]
    congr 1
    · congr 2
      rw [sum_out φ (fun a => qform (C.items t (codeL H (toL φ) [] 0)) 0 (extL H (toL φ) a + 1)
          + qform (C.items t (codeL H (toL φ) [] 0)) (extL H (toL φ) a + 1) 0
          + qform (C.items t (codeL H (toL φ) [] 0)) (extL H (toL φ) a + 1)
              (extL H (toL φ) a + 1)), List.map_map]
      rfl
    · congr 1
      rw [← pairs_eq (fun e e' => qform (C.items t (codeL H (toL φ) [] 0)) (e + 1) (e' + 1))
        (extL H (toL φ)) _ (nodup_restL z (toL φ)), ← sum_out φ (fun a => ((restL z (toL φ)).map
          fun b => if b = a then 0 else
            qform (C.items t (codeL H (toL φ) [] 0)) (extL H (toL φ) a + 1)
              (extL H (toL φ) b + 1)).sum)]
      exact sum_congr rfl fun a ha => sum_out_erase φ a ha (fun b =>
        qform (C.items t (codeL H (toL φ) [] 0)) (extL H (toL φ) a.val + 1) (extL H (toL φ) b + 1))
  unfold value blocks valueQ
  rw [List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map]
  congr 1
  exact List.map_congr_left fun t _ => level t
def Excluded (z : ℕ) (C : Case) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (c : V → Bool) (adj : V → V → Bool),
    (∀ x y, adj x y = adj y x) → Fintype.card V = C.M →
    (univ.filter fun x => c x = true).card = C.k →
    (∀ t, t + 2 ≤ z → ∀ ψ : Fin t → V, Function.Injective ψ → ∀ q ∈ C.items t (code c adj t ψ),
      0 ≤ q.y * form c adj q.a ψ * form c adj q.b ψ) → False
theorem excluded {z : ℕ} (hz : z ≤ 6) (m : Moves z) (reps : List ℕ) (f : full z reps = true)
    (C : Case) (ok : ∀ H ∈ reps, valueQ z C H ≤ C.bnd.getD (redsL z H) 0)
    (neg : cb C.k (C.M : ℤ) z (fun i => C.bnd.getD i 0) < 0) : Excluded z C := by
  intro V _ _ c adj hsym hM hk nn
  have mem : ∀ B ∈ blocks z C, B.t + 2 ≤ z ∧ ∃ s, B = ⟨B.t, s, polyOf (C.items B.t s)⟩ := by
    intro B hB
    obtain ⟨t, ht, hB⟩ := List.mem_flatMap.mp hB
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hB
    have := List.mem_range.mp ht
    exact ⟨show t + 2 ≤ z by omega, s, rfl⟩
  refine contradiction_k c adj hsym hz (blocks z C) (fun B hB => (mem B hB).1) ?_
    (fun i => C.bnd.getD i 0) ?_ ?_
  · intro B hB
    obtain ⟨ht, s, e⟩ := mem B hB
    rw [e]
    refine sum_nonneg fun ψ hψ => ?_
    dsimp only
    split
    · next h =>
      refine polyOf_nonneg c adj _ ψ fun q hq => ?_
      exact nn B.t ht ψ (mem_inj.mp hψ) q (h ▸ hq)
    · exact le_refl _
  · intro g _
    obtain ⟨σ, hσ, mem⟩ := cover_of m reps f c adj hsym g
    have bij := Finite.injective_iff_bijective.mp hσ
    have same := value_perm c adj hsym C.M (blocks z C) g (Equiv.ofBijective σ bij)
    have cnt : redsH z (code c adj z (g ∘ σ)) = redsH z (code c adj z g) := by
      rw [redsH_code c adj hsym, redsH_code c adj hsym]
      unfold reds
      refine card_bij (fun i _ => σ i) ?_ ?_ ?_
      · intro i hi
        rw [mem_filter] at hi ⊢
        exact ⟨mem_univ _, hi.2⟩
      · intro a _ b _ h
        exact hσ h
      · intro b hb
        obtain ⟨a, rfl⟩ := bij.2 b
        rw [mem_filter] at hb
        exact ⟨a, mem_filter.mpr ⟨mem_univ _, hb.2⟩, rfl⟩
    have e : ⇑(Equiv.ofBijective σ bij) = σ := rfl
    rw [e] at same
    rw [hM, ← same, ← cnt, redsH_eq, value_blocks]
    exact ok _ mem
  · rw [hk, hM]
    exact neg
theorem excluded_of_packed {z : ℕ} (hz : 2 ≤ z) (hz6 : z ≤ 6) (m : Moves z) (reps : List ℕ)
    (f : full z reps = true) (B M : ℕ) (hS : shiftTot z ≤ 3000) (hB : 33 ≤ B) (cs : List Case)
    (hcs : cs.length ≤ 64) (ok : cs.all (caseOk z B M) = true) (k n : ℕ)
    (h : ∀ j < n, packedOk z B M cs ((reps.drop (k * j)).take k) = true)
    (big : reps.length ≤ k * n) (C : Case) (hC : C ∈ cs)
    (neg : cb C.k (C.M : ℤ) z (fun i => C.bnd.getD i 0) < 0) : Excluded z C := by
  refine excluded hz6 m reps f C (fun H hH => ?_) neg
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hH
  have kpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · omega
    · exact h
  have dm := Nat.div_add_mod i k
  have md := Nat.mod_lt i kpos
  have jlt : i / k < n := by
    rw [Nat.div_lt_iff_lt_mul kpos, Nat.mul_comm]
    omega
  refine repsOk_of_packed z B M hz hS hB cs hcs ok _ (h (i / k) jlt) C hC _ ?_
  rw [List.mem_iff_getElem]
  have len : i % k < ((reps.drop (k * (i / k))).take k).length := by
    rw [List.length_take, List.length_drop]
    omega
  refine ⟨i % k, len, ?_⟩
  rw [List.getElem_take, List.getElem_drop]
  congr 1
theorem shift5 : shiftTot 5 ≤ 3000 := by decide +kernel
end LeapsInBounds.Proofs.BookRamsey613.Flags
end

section
/- Items -/
open Finset LeapsInBounds.Proofs.BookRamsey613.Tuples
namespace LeapsInBounds.Proofs.BookRamsey613.Flags
structure Prm where
  m : ℕ
  n : ℕ
  M : ℕ
  k : ℕ
  lo1 : ℕ
  hi1 : ℕ
  lo2 : ℕ
  hi2 : ℕ
  root : Bool
def Prm.lo (p : Prm) (b : Bool) : ℕ := bif b then p.lo1 else p.lo2
def Prm.hi (p : Prm) (b : Bool) : ℕ := bif b then p.hi1 else p.hi2
structure Good (p : Prm) (V : Type*) [Fintype V] [DecidableEq V] (c : V → Bool)
    (adj : V → V → Bool) : Prop where
  symm : ∀ x y, adj x y = adj y x
  irrefl : ∀ x, adj x x = false
  card : Fintype.card V = p.M
  trues : (univ.filter fun x => c x = true).card = p.k
  degHi : ∀ x, (p.root && c x).toNat + (univ.filter fun y => adj x y = true).card ≤ p.hi (c x)
  degLo : ∀ x, p.lo (c x) ≤ (p.root && c x).toNat + (univ.filter fun y => adj x y = true).card
  rootRed : p.root = true → ∀ x, c x = true →
    (univ.filter fun y => c y = true ∧ adj x y = true).card + 1 ≤ p.m
  rootBlue : p.root = true → ∀ x, c x = false →
    (univ.filter fun y => y ≠ x ∧ c y = false ∧ adj x y = false).card + 1 ≤ p.n
  red : ∀ x y, adj x y = true →
    (univ.filter fun z => adj x z = true ∧ adj y z = true).card
      + (p.root && c x && c y).toNat + 1 ≤ p.m
  blue : ∀ x y, x ≠ y → adj x y = false →
    (univ.filter fun z => z ≠ x ∧ z ≠ y ∧ adj x z = false ∧ adj y z = false).card
      + (p.root && !c x && !c y).toNat + 1 ≤ p.n
inductive Con where
  | deg (u : ℕ)
  | mindeg (u : ℕ)
  | rootred (u : ℕ)
  | rootblue (u : ℕ)
  | red (u w : ℕ)
  | blue (u w : ℕ)
def colS (sig u : ℕ) : Bool := !sig.testBit (pos u u)
def adjS (sig u x : ℕ) : Bool := sig.testBit (pos u x)
def colE (t e : ℕ) : Bool := !e.testBit t
def adjE (e j : ℕ) : Bool := e.testBit j
def cnt (t : ℕ) (q : ℕ → Bool) : ℕ := ((List.range t).filter q).length
theorem cnt_eq (t : ℕ) (q : ℕ → Bool) : cnt t q = (univ.filter fun x : Fin t => q x = true).card := by
  have base : List.range t = (List.finRange t).map Fin.val := List.map_coe_finRange_eq_range.symm
  rw [cnt, base, List.filter_map, List.length_map, ← List.toFinset_card_of_nodup
    ((List.nodup_finRange t).filter _)]
  congr 1
  ext i
  simp
def Con.ok (p : Prm) (t sig : ℕ) : Con → Bool
  | .deg u => decide (u < t)
  | .mindeg u => decide (u < t)
  | .rootred u => p.root && decide (u < t) && colS sig u
  | .rootblue u => p.root && decide (u < t) && !colS sig u
  | .red u w => decide (u < t) && decide (w < t) && decide (u ≠ w) && adjS sig u w
  | .blue u w => decide (u < t) && decide (w < t) && decide (u ≠ w) && !adjS sig u w
def Con.cap (p : Prm) (t sig : ℕ) : Con → ℤ
  | .deg u => (p.hi (colS sig u) : ℤ) - (p.root && colS sig u).toNat
      - cnt t (fun x => decide (x ≠ u) && adjS sig u x)
  | .mindeg u => (p.root && colS sig u).toNat + cnt t (fun x => decide (x ≠ u) && adjS sig u x)
      - (p.lo (colS sig u) : ℤ)
  | .rootred u => (p.m : ℤ) - 1 - cnt t (fun x => decide (x ≠ u) && adjS sig u x && colS sig x)
  | .rootblue u => (p.n : ℤ) - 1 - cnt t (fun x => decide (x ≠ u) && !adjS sig u x && !colS sig x)
  | .red u w => (p.m : ℤ) - 1
      - cnt t (fun x => decide (x ≠ u) && decide (x ≠ w) && adjS sig u x && adjS sig w x)
      - (p.root && colS sig u && colS sig w).toNat
  | .blue u w => (p.n : ℤ) - 1
      - cnt t (fun x => decide (x ≠ u) && decide (x ≠ w) && !adjS sig u x && !adjS sig w x)
      - (p.root && !colS sig u && !colS sig w).toNat
def Con.sel (t e : ℕ) : Con → Bool
  | .deg u => adjE e u
  | .mindeg u => adjE e u
  | .rootred u => colE t e && adjE e u
  | .rootblue u => !colE t e && !adjE e u
  | .red u w => adjE e u && adjE e w
  | .blue u w => !adjE e u && !adjE e w
def Con.sign : Con → ℤ
  | .mindeg _ => 1
  | _ => -1
def Con.vec (p : Prm) (t sig : ℕ) (g : Con) : Vec := fun i =>
  if i = 0 then g.cap p t sig else if g.sel t (i - 1) then g.sign else 0
def basis (e : ℕ) : Vec := fun i => if i = e then 1 else 0
inductive Item where
  | lin (y e : ℕ) (g : Con)
  | prod (y : ℕ) (g h : Con)
  | gap (y : ℕ) (a0 : ℤ) (a : List ℤ)
  | sos (y : ℕ) (v : List ℤ)
  | size (y : ℤ) (e : ℕ)
  | grp (g : Con) (w : List (ℕ × ℕ)) (h : List (ℕ × Con))
def sizeVec (p : Prm) (t sig : ℕ) : Vec := fun i =>
  if i = 0 then (p.k : ℤ) - cnt t (fun x => colS sig x)
  else if colE t (i - 1) then -1 else 0
def listVec (a0 : ℤ) (a : List ℤ) : Vec := fun i => if i = 0 then a0 else a.getD (i - 1) 0
def combo (l : List (ℕ × Vec)) : Vec := fun i => (l.map fun q => (q.1 : ℤ) * q.2 i).sum
def grpRight (p : Prm) (t sig : ℕ) (w : List (ℕ × ℕ)) (h : List (ℕ × Con)) : List (ℕ × Vec) :=
  w.map (fun q => (q.1, basis q.2)) ++
    (h.filter fun q => q.2.ok p t sig).map fun q => (q.1, q.2.vec p t sig)
def Item.tri (p : Prm) (t sig : ℕ) : Item → Tri
  | .lin y e g => if g.ok p t sig then ⟨y, basis e, g.vec p t sig⟩ else ⟨0, basis 0, basis 0⟩
  | .prod y g h =>
    if g.ok p t sig && h.ok p t sig then ⟨y, g.vec p t sig, h.vec p t sig⟩
    else ⟨0, basis 0, basis 0⟩
  | .gap y a0 a => ⟨y, listVec a0 a, listVec (a0 - 1) a⟩
  | .sos y v => ⟨y, listVec 0 v, listVec 0 v⟩
  | .size y e => ⟨y, sizeVec p t sig, basis e⟩
  | .grp g w h =>
    if g.ok p t sig then ⟨1, g.vec p t sig, combo (grpRight p t sig w h)⟩
    else ⟨0, basis 0, basis 0⟩
abbrev Items := ℕ → ℕ → List Item
def mkCase (p : Prm) (items : Items) (bnd : List ℤ) (salt : ℕ) : Case :=
  ⟨p.M, p.k, fun t s => (items t s).map (Item.tri p t s), bnd, salt⟩
section
variable {V : Type*} [Fintype V] [DecidableEq V] {c : V → Bool} {adj : V → V → Bool}
theorem form_basis_nonneg (e : ℕ) {t : ℕ} (ψ : Fin t → V) : 0 ≤ form c adj (basis e) ψ := by
  refine add_nonneg ?_ (sum_nonneg fun w _ => ?_)
  · unfold basis; split <;> decide
  · unfold basis; split <;> decide
theorem form_sum_zero {t : ℕ} (ψ : Fin t → V) :
    form c adj (combo []) ψ = 0 := by
  simp [form, combo]
theorem form_combo_nonneg (l : List (ℕ × Vec)) {t : ℕ} (ψ : Fin t → V)
    (h : ∀ q ∈ l, 0 ≤ form c adj q.2 ψ) : 0 ≤ form c adj (combo l) ψ := by
  induction l with
  | nil => rw [form_sum_zero]
  | cons q l ih =>
    have e : form c adj (combo (q :: l)) ψ
        = (q.1 : ℤ) * form c adj q.2 ψ + form c adj (combo l) ψ := by
      unfold form combo
      simp only [List.map_cons, List.sum_cons, sum_add_distrib, ← mul_sum]
      ring
    rw [e]
    exact add_nonneg (mul_nonneg (Int.natCast_nonneg _) (h q (List.mem_cons_self ..)))
      (ih fun x hx => h x (List.mem_cons_of_mem _ hx))
theorem form_ind (cap s : ℤ) (q : ℕ → Bool) {t : ℕ} (ψ : Fin t → V) :
    form c adj (fun i => if i = 0 then cap else if q (i - 1) then s else 0) ψ
      = cap + s * ((out ψ).filter fun w => q (blk c adj ψ w) = true).card := by
  unfold form
  simp only [ite_eq_left, Nat.add_sub_cancel, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    ite_false]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
theorem card_split {t : ℕ} {ψ : Fin t → V} (hψ : Function.Injective ψ) (q : V → Prop)
    [DecidablePred q] :
    (univ.filter q).card = (univ.filter fun x => q (ψ x)).card + ((out ψ).filter q).card := by
  have e : (univ.filter fun x => q (ψ x)).card = ((univ.image ψ).filter q).card := by
    rw [filter_image, card_image_of_injective _ hψ]
  have d : (out ψ).filter q = univ.filter q \ (univ.image ψ).filter q := by
    ext w
    simp only [out, mem_filter, mem_sdiff, mem_univ, true_and]
    tauto
  rw [e, d, add_comm, card_sdiff_add_card_eq_card (filter_subset_filter _ (subset_univ _))]
variable {p : Prm} (G : Good p V c adj)
include G
theorem adj_blk {t : ℕ} (ψ : Fin t → V) (w : V) {u : ℕ} (hu : u < t) :
    adj (ψ ⟨u, hu⟩) w = adjE (blk c adj ψ w) u := by
  rw [adjE, testBit_blk c adj ψ w ⟨u, hu⟩, G.symm]
omit G in
omit [Fintype V] [DecidableEq V] in
theorem col_blk {t : ℕ} (ψ : Fin t → V) (w : V) : c w = colE t (blk c adj ψ w) := by
  rw [colE, testBit_blk_self, Bool.not_not]
theorem col_type {t : ℕ} (ψ : Fin t → V) {sig : ℕ} (h : code c adj t ψ = sig) {u : ℕ}
    (hu : u < t) : c (ψ ⟨u, hu⟩) = colS sig u := by
  have := testBit_code c adj G.symm t ψ ⟨u, hu⟩ ⟨u, hu⟩
  rw [ite_eq_left rfl, h] at this
  simp only at this
  rw [colS, this, Bool.not_not]
theorem adj_type {t : ℕ} (ψ : Fin t → V) {sig : ℕ} (h : code c adj t ψ = sig) {u x : ℕ}
    (hu : u < t) (hx : x < t) (ne : x ≠ u) : adj (ψ ⟨u, hu⟩) (ψ ⟨x, hx⟩) = adjS sig u x := by
  have := testBit_code c adj G.symm t ψ ⟨u, hu⟩ ⟨x, hx⟩
  rw [ite_eq_right (by simp [Fin.ext_iff, Ne.symm ne]), h] at this
  simp only at this
  rw [adjS, this]
omit G in
theorem count_type {t : ℕ} {ψ : Fin t → V} (hψ : Function.Injective ψ) (q : V → Prop)
    [DecidablePred q] (r : ℕ → Bool) (h : ∀ x : Fin t, q (ψ x) ↔ r x = true) :
    (univ.filter q).card = cnt t r + ((out ψ).filter q).card := by
  rw [card_split hψ q, cnt_eq]
  congr 2
  exact filter_congr fun x _ => h x
theorem con_nonneg {t sig : ℕ} {ψ : Fin t → V} (hψ : Function.Injective ψ)
    (h : code c adj t ψ = sig) (g : Con) (ok : g.ok p t sig = true) :
    0 ≤ form c adj (g.vec p t sig) ψ := by
  unfold Con.vec
  rw [form_ind (c := c) (adj := adj) (g.cap p t sig) g.sign (fun e => g.sel t e) ψ]
  have nbr : ∀ u (hu : u < t), (univ.filter fun y => adj (ψ ⟨u, hu⟩) y = true).card
      = cnt t (fun x => decide (x ≠ u) && adjS sig u x)
        + ((out ψ).filter fun y => adj (ψ ⟨u, hu⟩) y = true).card := fun u hu =>
    count_type hψ _ _ fun x => by
      by_cases e : (x : ℕ) = u
      · have : ψ x = ψ ⟨u, hu⟩ := congrArg ψ (Fin.ext e)
        simp [this, G.irrefl, e]
      · have := adj_type G ψ h hu x.isLt e
        simp [e, this]
  cases g with
  | deg u =>
    simp only [Con.ok, decide_eq_true_eq] at ok
    have out_eq : (out ψ).filter (fun w => Con.sel t (blk c adj ψ w) (.deg u) = true)
        = (out ψ).filter (fun y => adj (ψ ⟨u, ok⟩) y = true) :=
      filter_congr fun w _ => by rw [Con.sel, adj_blk G ψ w ok]
    have hd := G.degHi (ψ ⟨u, ok⟩)
    rw [col_type G ψ h ok, nbr u ok] at hd
    rw [out_eq]
    simp only [Con.cap, Con.sign]
    omega
  | mindeg u =>
    simp only [Con.ok, decide_eq_true_eq] at ok
    have out_eq : (out ψ).filter (fun w => Con.sel t (blk c adj ψ w) (.mindeg u) = true)
        = (out ψ).filter (fun y => adj (ψ ⟨u, ok⟩) y = true) :=
      filter_congr fun w _ => by rw [Con.sel, adj_blk G ψ w ok]
    have hd := G.degLo (ψ ⟨u, ok⟩)
    rw [col_type G ψ h ok, nbr u ok] at hd
    rw [out_eq]
    simp only [Con.cap, Con.sign]
    omega
  | rootred u =>
    simp only [Con.ok, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨hr, hu⟩, hc⟩ := ok
    have tot := count_type hψ (fun y => c y = true ∧ adj (ψ ⟨u, hu⟩) y = true)
      (fun x => decide (x ≠ u) && adjS sig u x && colS sig x) (fun x => by
        by_cases e : (x : ℕ) = u
        · have : ψ x = ψ ⟨u, hu⟩ := congrArg ψ (Fin.ext e)
          simp [this, G.irrefl, e]
        · have a := adj_type G ψ h hu x.isLt e
          have b := col_type G ψ h x.isLt
          simp only [Fin.eta] at a b
          simp [e, a, b, and_comm])
    have out_eq : (out ψ).filter (fun w => Con.sel t (blk c adj ψ w) (.rootred u) = true)
        = (out ψ).filter (fun y => c y = true ∧ adj (ψ ⟨u, hu⟩) y = true) :=
      filter_congr fun w _ => by
        rw [Con.sel, adj_blk G ψ w hu, col_blk (c := c) (adj := adj) ψ w, Bool.and_eq_true]
    have hd := G.rootRed hr (ψ ⟨u, hu⟩) (by rw [col_type G ψ h hu]; exact hc)
    rw [tot] at hd
    rw [out_eq]
    simp only [Con.cap, Con.sign]
    omega
  | rootblue u =>
    simp only [Con.ok, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at ok
    obtain ⟨⟨hr, hu⟩, hc⟩ := ok
    have tot := count_type hψ
      (fun y => y ≠ ψ ⟨u, hu⟩ ∧ c y = false ∧ adj (ψ ⟨u, hu⟩) y = false)
      (fun x => decide (x ≠ u) && !adjS sig u x && !colS sig x) (fun x => by
        by_cases e : (x : ℕ) = u
        · have : ψ x = ψ ⟨u, hu⟩ := congrArg ψ (Fin.ext e)
          simp [this, e]
        · have a := adj_type G ψ h hu x.isLt e
          have b := col_type G ψ h x.isLt
          simp only [Fin.eta] at a b
          have ne : ψ x ≠ ψ ⟨u, hu⟩ := fun q => e (congrArg Fin.val (hψ q))
          simp [e, ne, a, b, and_comm])
    have out_eq : (out ψ).filter (fun w => Con.sel t (blk c adj ψ w) (.rootblue u) = true)
        = (out ψ).filter (fun y => y ≠ ψ ⟨u, hu⟩ ∧ c y = false ∧ adj (ψ ⟨u, hu⟩) y = false) :=
      filter_congr fun w hw => by
        have ne : w ≠ ψ ⟨u, hu⟩ := fun q => (mem_out.mp hw) _ q.symm
        rw [Con.sel, adj_blk G ψ w hu, col_blk (c := c) (adj := adj) ψ w, Bool.and_eq_true,
          Bool.not_eq_true', Bool.not_eq_true']
        simp [ne]
    have hd := G.rootBlue hr (ψ ⟨u, hu⟩) (by rw [col_type G ψ h hu]; exact hc)
    rw [tot] at hd
    rw [out_eq]
    simp only [Con.cap, Con.sign]
    omega
  | red u w =>
    simp only [Con.ok, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨hu, hw⟩, huw⟩, ha⟩ := ok
    have tot := count_type hψ
      (fun z => adj (ψ ⟨u, hu⟩) z = true ∧ adj (ψ ⟨w, hw⟩) z = true)
      (fun x => decide (x ≠ u) && decide (x ≠ w) && adjS sig u x && adjS sig w x) (fun x => by
        by_cases e : (x : ℕ) = u
        · have : ψ x = ψ ⟨u, hu⟩ := congrArg ψ (Fin.ext e)
          simp [this, G.irrefl, e]
        by_cases f : (x : ℕ) = w
        · have : ψ x = ψ ⟨w, hw⟩ := congrArg ψ (Fin.ext f)
          simp [this, G.irrefl, f]
        have a := adj_type G ψ h hu x.isLt e
        have b := adj_type G ψ h hw x.isLt f
        simp only [Fin.eta] at a b
        simp [e, f, a, b])
    have out_eq : (out ψ).filter (fun z => Con.sel t (blk c adj ψ z) (.red u w) = true)
        = (out ψ).filter (fun z => adj (ψ ⟨u, hu⟩) z = true ∧ adj (ψ ⟨w, hw⟩) z = true) :=
      filter_congr fun z _ => by
        rw [Con.sel, adj_blk G ψ z hu, adj_blk G ψ z hw, Bool.and_eq_true]
    have hd := G.red (ψ ⟨u, hu⟩) (ψ ⟨w, hw⟩)
      (by rw [adj_type G ψ h hu hw (Ne.symm huw)]; exact ha)
    rw [tot, col_type G ψ h hu, col_type G ψ h hw] at hd
    rw [out_eq]
    simp only [Con.cap, Con.sign]
    omega
  | blue u w =>
    simp only [Con.ok, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at ok
    obtain ⟨⟨⟨hu, hw⟩, huw⟩, ha⟩ := ok
    have tot := count_type hψ
      (fun z => z ≠ ψ ⟨u, hu⟩ ∧ z ≠ ψ ⟨w, hw⟩ ∧ adj (ψ ⟨u, hu⟩) z = false
        ∧ adj (ψ ⟨w, hw⟩) z = false)
      (fun x => decide (x ≠ u) && decide (x ≠ w) && !adjS sig u x && !adjS sig w x) (fun x => by
        by_cases e : (x : ℕ) = u
        · have : ψ x = ψ ⟨u, hu⟩ := congrArg ψ (Fin.ext e)
          simp [this, e]
        by_cases f : (x : ℕ) = w
        · have : ψ x = ψ ⟨w, hw⟩ := congrArg ψ (Fin.ext f)
          simp [this, f]
        have a := adj_type G ψ h hu x.isLt e
        have b := adj_type G ψ h hw x.isLt f
        simp only [Fin.eta] at a b
        have n1 : ψ x ≠ ψ ⟨u, hu⟩ := fun q => e (congrArg Fin.val (hψ q))
        have n2 : ψ x ≠ ψ ⟨w, hw⟩ := fun q => f (congrArg Fin.val (hψ q))
        simp [e, f, n1, n2, a, b])
    have out_eq : (out ψ).filter (fun z => Con.sel t (blk c adj ψ z) (.blue u w) = true)
        = (out ψ).filter (fun z => z ≠ ψ ⟨u, hu⟩ ∧ z ≠ ψ ⟨w, hw⟩ ∧ adj (ψ ⟨u, hu⟩) z = false
            ∧ adj (ψ ⟨w, hw⟩) z = false) :=
      filter_congr fun z hz => by
        have n1 : z ≠ ψ ⟨u, hu⟩ := fun q => (mem_out.mp hz) _ q.symm
        have n2 : z ≠ ψ ⟨w, hw⟩ := fun q => (mem_out.mp hz) _ q.symm
        rw [Con.sel, adj_blk G ψ z hu, adj_blk G ψ z hw, Bool.and_eq_true,
          Bool.not_eq_true', Bool.not_eq_true']
        simp [n1, n2]
    have ne : ψ ⟨u, hu⟩ ≠ ψ ⟨w, hw⟩ := fun q => huw (congrArg Fin.val (hψ q))
    have hd := G.blue (ψ ⟨u, hu⟩) (ψ ⟨w, hw⟩) ne
      (by rw [adj_type G ψ h hu hw (Ne.symm huw)]; exact ha)
    rw [tot, col_type G ψ h hu, col_type G ψ h hw] at hd
    rw [out_eq]
    simp only [Con.cap, Con.sign]
    omega
theorem size_zero {t sig : ℕ} {ψ : Fin t → V} (hψ : Function.Injective ψ)
    (h : code c adj t ψ = sig) : form c adj (sizeVec p t sig) ψ = 0 := by
  unfold sizeVec
  rw [form_ind (c := c) (adj := adj) _ (-1) (fun e => colE t e) ψ]
  have tot := count_type hψ (fun y => c y = true) (fun x => colS sig x)
    (fun x => by rw [col_type G ψ h x.isLt])
  have out_eq : (out ψ).filter (fun w => colE t (blk c adj ψ w) = true)
      = (out ψ).filter (fun y => c y = true) :=
    filter_congr fun w _ => by rw [← col_blk (c := c) (adj := adj) ψ w]
  have r := G.trues
  rw [tot] at r
  rw [out_eq]
  omega
theorem item_nonneg {t sig : ℕ} {ψ : Fin t → V} (hψ : Function.Injective ψ)
    (h : code c adj t ψ = sig) (it : Item) :
    0 ≤ (it.tri p t sig).y * form c adj (it.tri p t sig).a ψ
      * form c adj (it.tri p t sig).b ψ := by
  have con := fun g ok => con_nonneg G hψ h g ok
  cases it with
  | lin y e g =>
    by_cases ok : g.ok p t sig = true
    · simp only [Item.tri, ok, ite_true]
      exact mul_nonneg (mul_nonneg (Int.natCast_nonneg _) (form_basis_nonneg e ψ)) (con g ok)
    · simp [Item.tri, ok]
  | prod y g g' =>
    by_cases ok : (g.ok p t sig && g'.ok p t sig) = true
    · simp only [Item.tri, ok, ite_true]
      rw [Bool.and_eq_true] at ok
      exact mul_nonneg (mul_nonneg (Int.natCast_nonneg _) (con g ok.1)) (con g' ok.2)
    · simp only [Item.tri, ok]
      simp
  | gap y a0 a =>
    simp only [Item.tri]
    have e : form c adj (listVec (a0 - 1) a) ψ = form c adj (listVec a0 a) ψ - 1 := by
      unfold form listVec
      simp only [ite_true, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
        Nat.add_sub_cancel]
      ring
    rw [e, mul_assoc]
    refine mul_nonneg (Int.natCast_nonneg _) ?_
    generalize form c adj (listVec a0 a) ψ = L
    rcases le_or_gt L 0 with l | l
    · exact mul_nonneg_of_nonpos_of_nonpos l (by omega)
    · exact mul_nonneg (by omega) (by omega)
  | sos y v =>
    simp only [Item.tri]
    rw [mul_assoc]
    exact mul_nonneg (Int.natCast_nonneg _) (mul_self_nonneg _)
  | size y e =>
    simp only [Item.tri]
    rw [size_zero G hψ h, mul_zero, zero_mul]
  | grp g w hs =>
    by_cases ok : g.ok p t sig = true
    · simp only [Item.tri, ok, ite_true, one_mul]
      refine mul_nonneg (con g ok) (form_combo_nonneg _ ψ fun q hq => ?_)
      unfold grpRight at hq
      rcases List.mem_append.mp hq with hq | hq
      · obtain ⟨a, _, rfl⟩ := List.mem_map.mp hq
        exact form_basis_nonneg _ ψ
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq
        exact con a.2 (List.mem_filter.mp ha).2
    · simp [Item.tri, ok]
end
theorem no_good {V : Type} [Fintype V] [DecidableEq V] {c : V → Bool} {adj : V → V → Bool}
    {z : ℕ} {p : Prm} {items : Items} {bnd : List ℤ} {salt : ℕ}
    (h : Excluded z (mkCase p items bnd salt)) (G : Good p V c adj) : False := by
  refine h V c adj G.symm G.card G.trues fun t _ ψ hψ q hq => ?_
  obtain ⟨it, _, rfl⟩ := List.mem_map.mp hq
  exact item_nonneg G hψ rfl it
end LeapsInBounds.Proofs.BookRamsey613.Flags
end

section
/- Graph -/
open Finset LeapsInBounds.BookRamsey
namespace LeapsInBounds.Proofs.BookRamsey613.Flags
variable {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
theorem pages_lt {m : ℕ} (H : SimpleGraph (Fin N)) [DecidableRel H.Adj] (h : ¬ HasBook H m)
    {u v : Fin N} (uv : H.Adj u v) :
    (univ.filter fun w => H.Adj u w ∧ H.Adj v w).card < m := by
  by_contra c
  obtain ⟨s, hs, card⟩ := exists_subset_card_eq (le_of_not_gt c)
  exact h ⟨u, v, uv, s, card, fun w hw => (mem_filter.mp (hs hw)).2⟩
abbrev Other (v : Fin N) := {x : Fin N // x ≠ v}
theorem card_other (v : Fin N) : Fintype.card (Other v) = N - 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
theorem card_subtype_filter (v : Fin N) (q : Fin N → Prop) [DecidablePred q] :
    (univ.filter fun x : Other v => q x.1).card = (univ.filter fun z => z ≠ v ∧ q z).card := by
  refine card_bij (fun x _ => x.1) ?_ ?_ ?_
  · intro x hx
    rw [mem_filter] at hx ⊢
    exact ⟨mem_univ _, x.2, hx.2⟩
  · intro x _ y _ h
    exact Subtype.ext h
  · intro z hz
    rw [mem_filter] at hz
    exact ⟨⟨z, hz.2.1⟩, mem_filter.mpr ⟨mem_univ _, hz.2.2⟩, rfl⟩
theorem degree_eq (x : Fin N) : G.degree x = (univ.filter fun z => G.Adj x z).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
theorem degree_split (v x : Fin N) :
    (decide (G.Adj v x)).toNat + (univ.filter fun y : Other v => decide (G.Adj x y.1) = true).card
      = G.degree x := by
  simp only [decide_eq_true_eq]
  rw [card_subtype_filter v (fun z => G.Adj x z), degree_eq]
  have e : (univ.filter fun z => z ≠ v ∧ G.Adj x z)
      = (univ.filter fun z => G.Adj x z).erase v := by
    ext z
    simp [mem_erase]
  by_cases a : G.Adj v x
  · have mem : v ∈ univ.filter fun z => G.Adj x z := by simp [a.symm]
    rw [e, card_erase_of_mem mem]
    have := card_pos.mpr ⟨v, mem⟩
    simp only [a, decide_true, Bool.toNat_true]
    omega
  · have nm : v ∉ univ.filter fun z => G.Adj x z := by
      simp only [mem_filter, mem_univ, true_and]
      exact fun h => a h.symm
    rw [e, erase_eq_of_notMem nm]
    simp [a]
theorem rootGood {m n d lo hi : ℕ} (hr : ¬ HasBook G m) (hb : ¬ HasBook Gᶜ n) (v : Fin N)
    (hd : G.degree v = d) (hlo : ∀ x, x ≠ v → lo ≤ G.degree x)
    (hhi : ∀ x, x ≠ v → G.degree x ≤ hi) :
    Good ⟨m, n, N - 1, d, lo, hi, lo, hi, true⟩ (Other v) (fun x => decide (G.Adj v x.1))
      (fun x y => decide (G.Adj x.1 y.1)) where
  symm x y := by simp only [G.adj_comm]
  irrefl x := by simp
  card := card_other v
  trues := by
    simp only [decide_eq_true_eq]
    rw [card_subtype_filter v (fun z => G.Adj v z), ← hd, degree_eq]
    congr 1
    ext z
    simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    exact fun h => h.ne'
  degHi x := by
    simp only [Bool.true_and, Prm.hi, Bool.cond_self]
    rw [degree_split G v x.1]
    exact hhi x.1 x.2
  degLo x := by
    simp only [Bool.true_and, Prm.lo, Bool.cond_self]
    rw [degree_split G v x.1]
    exact hlo x.1 x.2
  rootRed _ x hx := by
    simp only [decide_eq_true_eq] at hx ⊢
    rw [card_subtype_filter v (fun z => G.Adj v z ∧ G.Adj x.1 z)]
    refine lt_of_le_of_lt (card_le_card fun z hz => ?_) (pages_lt G hr hx)
    rw [mem_filter] at hz ⊢
    exact ⟨mem_univ _, hz.2.2⟩
  rootBlue _ x hx := by
    simp only [decide_eq_false_iff_not] at hx ⊢
    have c : Gᶜ.Adj v x.1 := ⟨Ne.symm x.2, hx⟩
    have e : (univ.filter fun y : Other v => y ≠ x ∧ ¬ G.Adj v y.1 ∧ ¬ G.Adj x.1 y.1)
        = univ.filter fun y : Other v => (y.1 ≠ x.1 ∧ ¬ G.Adj v y.1 ∧ ¬ G.Adj x.1 y.1) :=
      filter_congr fun y _ => by rw [Ne, Subtype.ext_iff]
    rw [e, card_subtype_filter v (fun z => z ≠ x.1 ∧ ¬ G.Adj v z ∧ ¬ G.Adj x.1 z)]
    refine lt_of_le_of_lt (card_le_card fun z hz => ?_) (pages_lt Gᶜ hb c)
    rw [mem_filter] at hz ⊢
    obtain ⟨_, zv, zx, a, b⟩ := hz
    exact ⟨mem_univ _, ⟨Ne.symm zv, a⟩, ⟨Ne.symm zx, b⟩⟩
  red x y hxy := by
    rw [Bool.true_and]
    simp only [decide_eq_true_eq] at hxy ⊢
    rw [card_subtype_filter v (fun z => G.Adj x.1 z ∧ G.Adj y.1 z)]
    have p := pages_lt G hr hxy
    set s := univ.filter fun z => G.Adj x.1 z ∧ G.Adj y.1 z with hs
    have e : (univ.filter fun z => z ≠ v ∧ G.Adj x.1 z ∧ G.Adj y.1 z) = s.erase v := by
      ext z
      simp only [hs, mem_filter, mem_univ, true_and, mem_erase]
    have mem : v ∈ s ↔ G.Adj v x.1 ∧ G.Adj v y.1 := by
      simp only [hs, mem_filter, mem_univ, true_and]
      rw [G.adj_comm x.1, G.adj_comm y.1]
    have t : (decide (G.Adj v x.1) && decide (G.Adj v y.1)).toNat = if v ∈ s then 1 else 0 := by
      by_cases h : v ∈ s
      · rw [ite_eq_left h]
        obtain ⟨a, b⟩ := mem.mp h
        simp [a, b]
      · rw [ite_eq_right h]
        rw [mem, not_and] at h
        by_cases a : G.Adj v x.1
        · simp [a, h a]
        · simp [a]
    rw [e, t]
    by_cases h : v ∈ s
    · have := card_pos.mpr ⟨v, h⟩
      rw [card_erase_of_mem h, ite_eq_left h]
      omega
    · rw [erase_eq_of_notMem h, ite_eq_right h]
      omega
  blue x y ne hxy := by
    rw [Bool.true_and]
    simp only [decide_eq_false_iff_not] at hxy ⊢
    have ne' : x.1 ≠ y.1 := fun h => ne (Subtype.ext h)
    have c : Gᶜ.Adj x.1 y.1 := ⟨ne', hxy⟩
    have e1 : (univ.filter fun z : Other v => z ≠ x ∧ z ≠ y ∧ ¬ G.Adj x.1 z.1 ∧ ¬ G.Adj y.1 z.1)
        = univ.filter fun z : Other v =>
            (z.1 ≠ x.1 ∧ z.1 ≠ y.1 ∧ ¬ G.Adj x.1 z.1 ∧ ¬ G.Adj y.1 z.1) :=
      filter_congr fun z _ => by rw [Ne, Ne, Subtype.ext_iff, Subtype.ext_iff]
    rw [e1, card_subtype_filter v
      (fun z => z ≠ x.1 ∧ z ≠ y.1 ∧ ¬ G.Adj x.1 z ∧ ¬ G.Adj y.1 z)]
    have p := pages_lt Gᶜ hb c
    set s := univ.filter fun z => Gᶜ.Adj x.1 z ∧ Gᶜ.Adj y.1 z with hs
    have e : (univ.filter fun z => z ≠ v ∧ z ≠ x.1 ∧ z ≠ y.1 ∧ ¬ G.Adj x.1 z ∧ ¬ G.Adj y.1 z)
        = s.erase v := by
      ext z
      simp only [hs, mem_filter, mem_univ, true_and, mem_erase, SimpleGraph.compl_adj]
      constructor
      · rintro ⟨a, b, c, d, f⟩
        exact ⟨a, ⟨Ne.symm b, d⟩, ⟨Ne.symm c, f⟩⟩
      · rintro ⟨a, ⟨b, d⟩, ⟨c, f⟩⟩
        exact ⟨a, Ne.symm b, Ne.symm c, d, f⟩
    have mem : v ∈ s ↔ ¬ G.Adj v x.1 ∧ ¬ G.Adj v y.1 := by
      simp only [hs, mem_filter, mem_univ, true_and, SimpleGraph.compl_adj]
      rw [G.adj_comm x.1, G.adj_comm y.1]
      constructor
      · rintro ⟨⟨_, a⟩, ⟨_, b⟩⟩
        exact ⟨a, b⟩
      · rintro ⟨a, b⟩
        exact ⟨⟨x.2, a⟩, ⟨y.2, b⟩⟩
    have t : (!decide (G.Adj v x.1) && !decide (G.Adj v y.1)).toNat = if v ∈ s then 1 else 0 := by
      by_cases h : v ∈ s
      · rw [ite_eq_left h]
        obtain ⟨a, b⟩ := mem.mp h
        simp [a, b]
      · rw [ite_eq_right h]
        rw [mem, not_and, not_not] at h
        by_cases a : G.Adj v x.1
        · simp [a]
        · simp [a, h a]
    rw [e, t]
    by_cases h : v ∈ s
    · have := card_pos.mpr ⟨v, h⟩
      rw [card_erase_of_mem h, ite_eq_left h]
      omega
    · rw [erase_eq_of_notMem h, ite_eq_right h]
      omega
theorem blue_pages_ge (u v : Fin N) (ne : u ≠ v) (_uv : ¬ G.Adj u v) :
    N - 2 - G.degree u - G.degree v ≤ (univ.filter fun w => Gᶜ.Adj u w ∧ Gᶜ.Adj v w).card := by
  have e : (univ.filter fun w => Gᶜ.Adj u w ∧ Gᶜ.Adj v w)
      = univ \ ({u, v} ∪ (univ.filter fun z => G.Adj u z) ∪ (univ.filter fun z => G.Adj v z)) := by
    ext w
    simp only [SimpleGraph.compl_adj, mem_filter, mem_univ, true_and, mem_sdiff, mem_union,
      mem_insert, mem_singleton, not_or]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩
      exact ⟨⟨⟨Ne.symm a, Ne.symm c⟩, b⟩, d⟩
    · rintro ⟨⟨⟨a, c⟩, b⟩, d⟩
      exact ⟨⟨Ne.symm a, b⟩, ⟨Ne.symm c, d⟩⟩
  rw [e, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, degree_eq, degree_eq]
  have h1 := card_union_le ({u, v} ∪ univ.filter fun z => G.Adj u z) (univ.filter fun z => G.Adj v z)
  have h2 := card_union_le ({u, v} : Finset (Fin N)) (univ.filter fun z => G.Adj u z)
  have h3 : ({u, v} : Finset (Fin N)).card = 2 := card_pair ne
  omega
theorem degree_ge {m n D : ℕ} (hr : ¬ HasBook G m) (hb : ¬ HasBook Gᶜ n) (hD : ∀ x, G.degree x ≤ D)
    (u : Fin N) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    N - 1 - n - D ≤ G.degree u ∧ N - m - 2 * n ≤ G.degree u := by
  have du : G.degree u < N := by
    have := G.degree_lt_card_verts u
    simpa using this
  constructor
  · by_cases full : ∀ w, w ≠ u → G.Adj u w
    · have : G.degree u = N - 1 := by
        rw [degree_eq]
        have : (univ.filter fun z => G.Adj u z) = univ.erase u := by
          ext z
          simp only [mem_filter, mem_univ, true_and, mem_erase, and_true]
          exact ⟨fun h => h.ne', full z⟩
        rw [this, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
      omega
    · push Not at full
      obtain ⟨w, ne, nadj⟩ := full
      have c : Gᶜ.Adj u w := ⟨Ne.symm ne, nadj⟩
      have p := pages_lt Gᶜ hb c
      have q := blue_pages_ge G u w (Ne.symm ne) nadj
      have := hD w
      omega
  ·
    set B := univ.filter fun z => Gᶜ.Adj u z with hB
    have size : B.card + G.degree u + 1 = N := by
      have e : B = univ \ insert u (univ.filter fun z => G.Adj u z) := by
        ext z
        simp only [hB, SimpleGraph.compl_adj, mem_filter, mem_univ, true_and, mem_sdiff,
          mem_insert, not_or]
        exact ⟨fun h => ⟨Ne.symm h.1, h.2⟩, fun h => ⟨Ne.symm h.1, h.2⟩⟩
      have nm : u ∉ univ.filter fun z => G.Adj u z := by simp
      rw [e, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
        card_insert_of_notMem nm, ← degree_eq]
      omega
    have key : B.card ≤ m + 2 * n - 1 := by
      by_contra big
      have inB : ∀ w ∈ B, (B.filter fun z => Gᶜ.Adj w z).card + 1 ≤ n := by
        intro w hw
        have uw : Gᶜ.Adj u w := (mem_filter.mp hw).2
        have p := pages_lt Gᶜ hb uw
        have : (B.filter fun z => Gᶜ.Adj w z) ⊆ univ.filter fun z => Gᶜ.Adj u z ∧ Gᶜ.Adj w z := by
          intro z hz
          rw [mem_filter] at hz ⊢
          exact ⟨mem_univ _, (mem_filter.mp hz.1).2, hz.2⟩
        have := card_le_card this
        omega
      have red : ∀ w ∈ B, B.card ≤ (B.filter fun z => G.Adj w z).card
          + (B.filter fun z => Gᶜ.Adj w z).card + 1 := by
        intro w hw
        have cover : B ⊆ (B.filter fun z => G.Adj w z) ∪ (B.filter fun z => Gᶜ.Adj w z) ∪ {w} := by
          intro z hz
          simp only [mem_union, mem_filter, mem_singleton, SimpleGraph.compl_adj]
          by_cases e : z = w
          · exact Or.inr e
          by_cases a : G.Adj w z
          · exact Or.inl (Or.inl ⟨hz, a⟩)
          · exact Or.inl (Or.inr ⟨hz, Ne.symm e, a⟩)
        have h1 := card_le_card cover
        have h2 := card_union_le ((B.filter fun z => G.Adj w z) ∪ (B.filter fun z => Gᶜ.Adj w z)) {w}
        have h3 := card_union_le (B.filter fun z => G.Adj w z) (B.filter fun z => Gᶜ.Adj w z)
        rw [card_singleton] at h2
        omega
      obtain ⟨w, hw⟩ : B.Nonempty := card_pos.mp (by omega)
      have some : (B.filter fun z => G.Adj w z).Nonempty := by
        have := red w hw
        have := inB w hw
        exact card_pos.mp (by omega)
      obtain ⟨z, hz⟩ := some
      rw [mem_filter] at hz
      obtain ⟨zB, wz⟩ := hz
      have p := pages_lt G hr wz
      have sub : B \ ((B.filter fun x => Gᶜ.Adj w x) ∪ (B.filter fun x => Gᶜ.Adj z x) ∪ {w, z})
          ⊆ univ.filter fun x => G.Adj w x ∧ G.Adj z x := by
        intro x hx
        simp only [mem_sdiff, mem_union, mem_filter, mem_insert, mem_singleton, not_or,
          SimpleGraph.compl_adj, mem_univ, true_and] at hx ⊢
        obtain ⟨xB, ⟨a, b⟩, c, d⟩ := hx
        constructor
        · by_contra h
          exact a ⟨xB, Ne.symm c, h⟩
        · by_contra h
          exact b ⟨xB, Ne.symm d, h⟩
      have h1 := card_le_card sub
      have h2 := le_card_sdiff
        ((B.filter fun x => Gᶜ.Adj w x) ∪ (B.filter fun x => Gᶜ.Adj z x) ∪ {w, z}) B
      have h3 := card_union_le
        ((B.filter fun x => Gᶜ.Adj w x) ∪ (B.filter fun x => Gᶜ.Adj z x)) {w, z}
      have h4 := card_union_le (B.filter fun x => Gᶜ.Adj w x) (B.filter fun x => Gᶜ.Adj z x)
      have h5 : ({w, z} : Finset (Fin N)).card ≤ 2 := card_le_two
      have h6 := inB w hw
      have h7 := inB z zB
      omega
    omega
theorem small_degree {n D : ℕ} (hb : ¬ HasBook Gᶜ n) (hD : ∀ x, G.degree x ≤ D) (v : Fin N)
    (hv : G.degree v = D) (lt : D + 1 < N) (small : 2 * D + n + 2 ≤ N) : False := by
  have : ∃ w, w ≠ v ∧ ¬ G.Adj v w := by
    by_contra h
    push Not at h
    have : (univ.erase v : Finset (Fin N)) ⊆ univ.filter fun z => G.Adj v z := by
      intro z hz
      exact mem_filter.mpr ⟨mem_univ _, h z (mem_erase.mp hz).1⟩
    have := card_le_card this
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, ← degree_eq] at this
    omega
  obtain ⟨w, ne, nadj⟩ := this
  have c : Gᶜ.Adj v w := ⟨Ne.symm ne, nadj⟩
  have p := pages_lt Gᶜ hb c
  have q := blue_pages_ge G v w (Ne.symm ne) nadj
  have := hD w
  omega
theorem large_degree {m n : ℕ} (hr : ¬ HasBook G m) (hb : ¬ HasBook Gᶜ n) (v : Fin N)
    (big : n + 2 * m ≤ G.degree v) (hm : 1 ≤ m) : False := by
  set A := univ.filter fun z => G.Adj v z with hA
  have size : A.card = G.degree v := (degree_eq G v).symm
  have inA : ∀ a ∈ A, (A.filter fun z => G.Adj a z).card < m := by
    intro a ha
    have va : G.Adj v a := (mem_filter.mp ha).2
    refine lt_of_le_of_lt (card_le_card fun z hz => ?_) (pages_lt G hr va)
    rw [mem_filter] at hz ⊢
    exact ⟨mem_univ _, (mem_filter.mp hz.1).2, hz.2⟩
  obtain ⟨a, ha⟩ : A.Nonempty := card_pos.mp (by omega)
  have : ∃ b ∈ A, b ≠ a ∧ ¬ G.Adj a b := by
    by_contra h
    push Not at h
    have : A.erase a ⊆ A.filter fun z => G.Adj a z := by
      intro z hz
      rw [mem_erase] at hz
      exact mem_filter.mpr ⟨hz.2, h z hz.2 hz.1⟩
    have := card_le_card this
    rw [card_erase_of_mem ha] at this
    have := inA a ha
    omega
  obtain ⟨b, hb', ne, nadj⟩ := this
  have c : Gᶜ.Adj a b := ⟨Ne.symm ne, nadj⟩
  have p := pages_lt Gᶜ hb c
  have sub : A \ ((A.filter fun z => G.Adj a z) ∪ (A.filter fun z => G.Adj b z) ∪ {a, b})
      ⊆ univ.filter fun w => Gᶜ.Adj a w ∧ Gᶜ.Adj b w := by
    intro x hx
    simp only [mem_sdiff, mem_union, mem_filter, mem_insert, mem_singleton, not_or,
      SimpleGraph.compl_adj, mem_univ, true_and] at hx ⊢
    obtain ⟨xA, ⟨h1, h2⟩, h3, h4⟩ := hx
    exact ⟨⟨Ne.symm h3, fun h => h1 ⟨xA, h⟩⟩, ⟨Ne.symm h4, fun h => h2 ⟨xA, h⟩⟩⟩
  have h1 := card_le_card sub
  have h2 := le_card_sdiff
    ((A.filter fun z => G.Adj a z) ∪ (A.filter fun z => G.Adj b z) ∪ {a, b}) A
  have h3 := card_union_le ((A.filter fun z => G.Adj a z) ∪ (A.filter fun z => G.Adj b z)) {a, b}
  have h4 := card_union_le (A.filter fun z => G.Adj a z) (A.filter fun z => G.Adj b z)
  have h5 : ({a, b} : Finset (Fin N)).card ≤ 2 := card_le_two
  have h6 := inA a ha
  have h7 := inA b hb'
  omega
theorem no_root {z m n d lo hi : ℕ} {items : Items} {bnd : List ℤ} {salt : ℕ}
    (h : Excluded z (mkCase ⟨m, n, N - 1, d, lo, hi, lo, hi, true⟩ items bnd salt))
    (hr : ¬ HasBook G m) (hb : ¬ HasBook Gᶜ n) (v : Fin N) (hd : G.degree v = d)
    (hlo : ∀ x, x ≠ v → lo ≤ G.degree x) (hhi : ∀ x, x ≠ v → G.degree x ≤ hi) : False :=
  no_good h (rootGood G hr hb v hd hlo hhi)
theorem lowGood {m n e D w : ℕ} (hr : ¬ HasBook G m) (hb : ¬ HasBook Gᶜ n)
    (hlo : ∀ x, e ≤ G.degree x) (hhi : ∀ x, G.degree x ≤ D)
    (hw : (univ.filter fun x => G.degree x < D).card = w) :
    Good ⟨m, n, N, w, e, D - 1, D, D, false⟩ (Fin N) (fun x => decide (G.degree x < D))
      (fun x y => decide (G.Adj x y)) where
  symm x y := by simp only [G.adj_comm]
  irrefl x := by simp
  card := Fintype.card_fin N
  trues := by simpa only [decide_eq_true_eq] using hw
  degHi x := by
    simp only [Bool.false_and, Bool.toNat_false, Nat.zero_add, decide_eq_true_eq]
    rw [← degree_eq]
    have := hhi x
    by_cases h : G.degree x < D
    · simp only [Prm.hi, h, decide_true, Bool.cond_true]; omega
    · simp only [Prm.hi, h, decide_false, Bool.cond_false]; omega
  degLo x := by
    simp only [Bool.false_and, Bool.toNat_false, Nat.zero_add, decide_eq_true_eq]
    rw [← degree_eq]
    have := hlo x
    by_cases h : G.degree x < D
    · simp only [Prm.lo, h, decide_true, Bool.cond_true]; omega
    · simp only [Prm.lo, h, decide_false, Bool.cond_false]; omega
  rootRed h := by simp at h
  rootBlue h := by simp at h
  red x y hxy := by
    simp only [decide_eq_true_eq] at hxy ⊢
    have := pages_lt G hr hxy
    simp only [Bool.false_and, Bool.toNat_false, Nat.add_zero]
    omega
  blue x y ne hxy := by
    simp only [decide_eq_false_iff_not] at hxy ⊢
    have c : Gᶜ.Adj x y := ⟨ne, hxy⟩
    have p := pages_lt Gᶜ hb c
    have s : (univ.filter fun z => z ≠ x ∧ z ≠ y ∧ ¬ G.Adj x z ∧ ¬ G.Adj y z)
        ⊆ univ.filter fun z => Gᶜ.Adj x z ∧ Gᶜ.Adj y z := by
      intro z hz
      simp only [mem_filter, mem_univ, true_and, SimpleGraph.compl_adj] at hz ⊢
      exact ⟨⟨Ne.symm hz.1, hz.2.2.1⟩, ⟨Ne.symm hz.2.1, hz.2.2.2⟩⟩
    have := card_le_card s
    simp only [Bool.false_and, Bool.toNat_false, Nat.add_zero]
    omega
theorem no_low {z m n e D w : ℕ} {items : Items} {bnd : List ℤ} {salt : ℕ}
    (h : Excluded z (mkCase ⟨m, n, N, w, e, D - 1, D, D, false⟩ items bnd salt))
    (hr : ¬ HasBook G m) (hb : ¬ HasBook Gᶜ n) (hlo : ∀ x, e ≤ G.degree x)
    (hhi : ∀ x, G.degree x ≤ D) (hw : (univ.filter fun x => G.degree x < D).card = w) : False :=
  no_good h (lowGood G hr hb hlo hhi hw)
end LeapsInBounds.Proofs.BookRamsey613.Flags
end
