module

public import LeapsInBounds.Statements.Schur
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Finset.Nat

/-!
Shared lemmas from Zining Li (kingsgold), WeakSchurStrictUpperBound.lean
in Leaps in Bounds, revision 40e0c4c356c04d3d39eb2a4dc5549fe85522b7e4.
This extract makes the argument independent of the earlier prefix tree.
The namespace is separate to permit both proofs to be imported.
MIT License

Copyright (c) 2025 Daniel Munro

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.WeakWordCore

open Schur

/-- The sequence `B`: `B 0 = 2`, `B (f + 1) = (f + 1) * B f + 2`. -/
def B : ℕ → ℕ
  | 0 => 2
  | f + 1 => (f + 1) * B f + 2

theorem B_zero : B 0 = 2 := rfl

theorem B_succ (f : ℕ) : B (f + 1) = (f + 1) * B f + 2 := rfl

/-! ### Basic weak Schur equality -/

theorem eq_of_same_color {k N : ℕ} {χ : ℕ → Fin k} (H : ¬ HasWeakMonoSum k N χ)
    {x y : ℕ} {c : Fin k} (hx : 0 < x) (hy : 0 < y) (hxy : x + y ≤ N)
    (cx : χ x = c) (cy : χ y = c) (cxy : χ (x + y) = c) : x = y := by
  rcases Nat.lt_trichotomy x y with h | h | h
  · exact absurd ⟨x, y, hx, h, hxy, cx.trans cy.symm, cxy.trans cx.symm⟩ H
  · exact h
  · refine absurd ⟨y, x, hy, h, by omega, cy.trans cx.symm, ?_⟩ H
    rw [Nat.add_comm]
    exact cxy.trans cy.symm

/-! ### Generalized translated patterns (without hypothesis (c)) -/

/-- The support of a pattern `P` (pairs `(pivot, color)`) within `1, …, N`. -/
def patSet {k : ℕ} (N : ℕ) (χ : ℕ → Fin k) (P : List (ℕ × Fin k)) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun s => ∀ pc ∈ P, pc.1 < s ∧ χ (s - pc.1) = pc.2)

/-- The finite set of colors used by a pattern `P`. -/
def patColors {k : ℕ} (P : List (ℕ × Fin k)) : Finset (Fin k) :=
  (P.map Prod.snd).toFinset

theorem mem_patColors {k : ℕ} {P : List (ℕ × Fin k)} {c : Fin k} :
    c ∈ patColors P ↔ ∃ p : ℕ, (p, c) ∈ P := by
  simp [patColors]

theorem card_patColors {k : ℕ} {P : List (ℕ × Fin k)} (hnd : (P.map Prod.snd).Nodup) :
    (patColors P).card = P.length := by
  rw [patColors, List.toFinset_card_of_nodup hnd, List.length_map]

theorem mem_patSet_unique_pivot {k : ℕ} {P : List (ℕ × Fin k)}
    (hnd : (P.map Prod.snd).Nodup) {q q' : ℕ} {c : Fin k}
    (hq : (q, c) ∈ P) (hq' : (q', c) ∈ P) : q = q' := by
  induction P with
  | nil => cases hq
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.1 hq with h1 | h1
    · rcases List.mem_cons.1 hq' with h2 | h2
      · exact congrArg Prod.fst (h1.trans h2.symm)
      · exfalso
        have hhd : hd.2 = c := congrArg Prod.snd h1.symm
        rw [hhd] at hnd
        exact hnd.1 (List.mem_map.2 ⟨(q', c), h2, rfl⟩)
    · rcases List.mem_cons.1 hq' with h2 | h2
      · exfalso
        have hhd : hd.2 = c := congrArg Prod.snd h2.symm
        rw [hhd] at hnd
        exact hnd.1 (List.mem_map.2 ⟨(q, c), h1, rfl⟩)
      · exact ih hnd.2 h1 h2

theorem pat_lemmaA {k N : ℕ} {χ : ℕ → Fin k} (H : ¬ HasWeakMonoSum k N χ)
    {P : List (ℕ × Fin k)} {p s q : ℕ} {c : Fin k}
    (hp : p ∈ patSet N χ P) (hs : s ∈ patSet N χ P) (hps : p < s)
    (hqc : (q, c) ∈ P) (hcol : χ (s - p) = c) : s - p = p - q := by
  simp only [patSet, Finset.mem_filter, Finset.mem_Icc] at hp hs
  obtain ⟨hp_q, hp_c⟩ := hp.2 (q, c) hqc
  obtain ⟨hs_q, hs_c⟩ := hs.2 (q, c) hqc
  have heq : (p - q) + (s - p) = s - q := by omega
  have h := eq_of_same_color H (x := p - q) (y := s - p) (by omega) (by omega)
    (by omega) hp_c hcol (by rw [heq]; exact hs_c)
  exact h.symm

theorem pat_lemmaC {k N : ℕ} {χ : ℕ → Fin k} (H : ¬ HasWeakMonoSum k N χ)
    {P : List (ℕ × Fin k)} (hnd : (P.map Prod.snd).Nodup)
    {p : ℕ} (hp : p ∈ patSet N χ P) :
    ((patSet N χ P).filter (fun s => p < s ∧ χ (s - p) ∈ patColors P)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro s hs s' hs'
  rw [Finset.mem_filter] at hs hs'
  obtain ⟨hsS, hps, hcs⟩ := hs
  obtain ⟨hsS', hps', hcs'⟩ := hs'
  rw [mem_patColors] at hcs hcs'
  obtain ⟨q, hqc⟩ := hcs
  obtain ⟨q', hqc'⟩ := hcs'
  have eA := pat_lemmaA H hp hsS hps hqc rfl
  have eA' := pat_lemmaA H hp hsS' hps' hqc' rfl
  have hs_all := (Finset.mem_filter.1 hsS).2
  have hs'_all := (Finset.mem_filter.1 hsS').2
  obtain ⟨hq_p, _⟩ := (Finset.mem_filter.1 hp).2 (q, χ (s - p)) hqc
  obtain ⟨hq'_p, _⟩ := (Finset.mem_filter.1 hp).2 (q', χ (s' - p)) hqc'
  obtain ⟨hq'_s, hc_sq'⟩ := hs_all (q', χ (s' - p)) hqc'
  obtain ⟨hq_s', hc_s'q⟩ := hs'_all (q, χ (s - p)) hqc
  have hdiff : s - q' = s' - q := by omega
  have hcol_eq : χ (s - p) = χ (s' - p) := by
    have ha : χ (s - q') = χ (s' - p) := hc_sq'
    have hb : χ (s' - q) = χ (s - p) := hc_s'q
    rw [← hb, ← hdiff, ha]
  rw [hcol_eq] at hqc
  have hqq' : q = q' := mem_patSet_unique_pivot hnd hqc hqc'
  omega

theorem pat_descent {k N : ℕ} {χ : ℕ → Fin k}
    {P : List (ℕ × Fin k)} {p : ℕ} {c : Fin k}
    (_hp : p ∈ patSet N χ P) :
    patSet N χ ((p, c) :: P) = (patSet N χ P).filter (fun s => p < s ∧ χ (s - p) = c) := by
  ext s
  simp only [patSet, Finset.mem_filter, Finset.mem_Icc, List.mem_cons]
  constructor
  · rintro ⟨hsIcc, hall⟩
    refine ⟨⟨hsIcc, fun pc hpc => hall pc (Or.inr hpc)⟩, hall (p, c) (Or.inl rfl)⟩
  · rintro ⟨⟨hsIcc, hall⟩, hps, hcol⟩
    refine ⟨hsIcc, fun pc hpc => ?_⟩
    rcases hpc with rfl | hpc
    · exact ⟨hps, hcol⟩
    · exact hall pc hpc

theorem pat_card_split {k N : ℕ} (χ : ℕ → Fin k) (P : List (ℕ × Fin k)) (p : ℕ)
    (hmin : ∀ s ∈ patSet N χ P, p ≤ s) (hp : p ∈ patSet N χ P) :
    (patSet N χ P).card ≤ 1 + ((patSet N χ P).filter (fun s => p < s ∧ χ (s - p) ∈ patColors P)).card +
      ∑ c ∈ (patColors P)ᶜ, (patSet N χ ((p, c) :: P)).card := by
  have hsub : patSet N χ P ⊆ ({p} ∪ (patSet N χ P).filter (fun s => p < s ∧ χ (s - p) ∈ patColors P)) ∪
      (patColors P)ᶜ.biUnion (fun c => patSet N χ ((p, c) :: P)) := by
    intro s hs
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
      Finset.mem_biUnion]
    rcases Nat.eq_or_lt_of_le (hmin s hs) with h | h
    · exact Or.inl (Or.inl h.symm)
    · by_cases hU : χ (s - p) ∈ patColors P
      · exact Or.inl (Or.inr ⟨hs, h, hU⟩)
      · refine Or.inr ⟨χ (s - p), Finset.mem_compl.2 hU, ?_⟩
        rw [pat_descent hp, Finset.mem_filter]
        exact ⟨hs, h, rfl⟩
  refine (Finset.card_le_card hsub).trans ?_
  refine (Finset.card_union_le _ _).trans ?_
  refine Nat.add_le_add ((Finset.card_union_le _ _).trans ?_) Finset.card_biUnion_le
  rw [Finset.card_singleton]

theorem pat_card_le {k N : ℕ} {χ : ℕ → Fin k} (H : ¬ HasWeakMonoSum k N χ) :
    ∀ (f : ℕ) (P : List (ℕ × Fin k)), P ≠ [] → (P.map Prod.snd).Nodup →
      P.length + f = k → (patSet N χ P).card ≤ B f := by
  intro f
  induction f with
  | zero =>
    intro P _hPne hnd hlen
    rcases (patSet N χ P).eq_empty_or_nonempty with hE | hS
    · rw [hE, Finset.card_empty]; exact Nat.zero_le _
    · have hp := (patSet N χ P).min'_mem hS
      have hd := pat_card_split χ P ((patSet N χ P).min' hS) (fun s hs => (patSet N χ P).min'_le s hs) hp
      have hC := pat_lemmaC H hnd hp
      have hcpl : (patColors P)ᶜ = ∅ := by
        rw [← Finset.card_eq_zero, Finset.card_compl, Fintype.card_fin, card_patColors hnd]
        omega
      rw [hcpl, Finset.sum_empty] at hd
      rw [B_zero]
      omega
  | succ f ih =>
    intro P hPne hnd hlen
    rcases (patSet N χ P).eq_empty_or_nonempty with hE | hS
    · rw [hE, Finset.card_empty]; exact Nat.zero_le _
    · let p := (patSet N χ P).min' hS
      have hp : p ∈ patSet N χ P := (patSet N χ P).min'_mem hS
      have hd := pat_card_split χ P p (fun s hs => (patSet N χ P).min'_le s hs) hp
      have hC := pat_lemmaC H hnd hp
      have hcpl_card : (patColors P)ᶜ.card = f + 1 := by
        rw [Finset.card_compl, Fintype.card_fin, card_patColors hnd]
        omega
      have hterm : ∀ c ∈ (patColors P)ᶜ, (patSet N χ ((p, c) :: P)).card ≤ B f := by
        intro c hc
        rw [Finset.mem_compl] at hc
        have hnd' : (((p, c) :: P).map Prod.snd).Nodup := by
          simp only [List.map_cons, List.nodup_cons]
          refine ⟨?_, hnd⟩
          simpa [patColors] using hc
        exact ih ((p, c) :: P) (List.cons_ne_nil _ _) hnd' (by simp; omega)
      have hsum : ∑ c ∈ (patColors P)ᶜ, (patSet N χ ((p, c) :: P)).card ≤ (f + 1) * B f :=
        calc ∑ c ∈ (patColors P)ᶜ, (patSet N χ ((p, c) :: P)).card
            ≤ ∑ _c ∈ (patColors P)ᶜ, B f := Finset.sum_le_sum hterm
          _ = (patColors P)ᶜ.card * B f := Finset.sum_const_nat (fun _ _ => rfl)
          _ = (f + 1) * B f := by rw [hcpl_card]
      rw [B_succ]
      omega

theorem patSet_singleton {k N : ℕ} (χ : ℕ → Fin k) (c : Fin k) :
    patSet N χ [(0, c)] = (Finset.Icc 1 N).filter (fun s => χ s = c) := by
  ext s
  simp only [patSet, Finset.mem_filter, Finset.mem_Icc, List.mem_singleton]
  constructor
  · rintro ⟨⟨h1, hN⟩, hall⟩
    have h := hall (0, c) rfl
    rw [Nat.sub_zero] at h
    exact ⟨⟨h1, hN⟩, h.2⟩
  · rintro ⟨⟨h1, hN⟩, hcol⟩
    refine ⟨⟨h1, hN⟩, ?_⟩
    rintro ⟨p, d⟩ hpc
    cases hpc
    rw [Nat.sub_zero]
    exact ⟨by omega, hcol⟩

/-- Keep elements `y` of a list with `forb (y - x) = false`. -/
def dropForb (forb : ℕ → Bool) (x : ℕ) : List ℕ → List ℕ
  | [] => []
  | y :: ys => if !forb (y - x) then y :: dropForb forb x ys else dropForb forb x ys

theorem dropForb_length (forb : ℕ → Bool) (x : ℕ) (xs : List ℕ) :
    (dropForb forb x xs).length ≤ xs.length := by
  induction xs with
  | nil => simp [dropForb]
  | cons y ys ih =>
    simp only [dropForb]
    split_ifs <;> simp only [List.length_cons] <;> omega

theorem mem_dropForb {forb : ℕ → Bool} {x z : ℕ} {xs : List ℕ} :
    z ∈ xs → !forb (z - x) = true → z ∈ dropForb forb x xs := by
  intro hz hf
  induction xs with
  | nil => cases hz
  | cons y ys ih =>
    simp only [dropForb]
    rcases List.mem_cons.1 hz with rfl | hys
    · split_ifs with hc
      · exact List.mem_cons_self
      · exfalso; exact hc (by simpa using hf)
    · split_ifs
      · exact List.mem_cons_of_mem _ (ih hys)
      · exact ih hys

theorem mem_of_mem_dropForb {forb : ℕ → Bool} {x z : ℕ} {xs : List ℕ} :
    z ∈ dropForb forb x xs → z ∈ xs := by
  intro hz
  induction xs with
  | nil => simp [dropForb] at hz
  | cons y ys ih =>
    simp only [dropForb] at hz
    split_ifs at hz
    · rcases List.mem_cons.1 hz with rfl | hmem
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hmem)
    · exact List.mem_cons_of_mem _ (ih hz)

theorem pairwise_dropForb {forb : ℕ → Bool} {x : ℕ} {xs : List ℕ}
    (hpw : xs.Pairwise (· < ·)) : (dropForb forb x xs).Pairwise (· < ·) := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons y ys ih =>
    rw [List.pairwise_cons] at hpw
    simp only [dropForb]
    split_ifs
    · rw [List.pairwise_cons]
      exact ⟨fun z hz => hpw.1 z (mem_of_mem_dropForb hz), ih hpw.2⟩
    · exact ih hpw.2

/-- Fuel-indexed structural version of `maxIndep` for fast kernel reduction. -/
def maxIndepAux (forb : ℕ → Bool) : ℕ → List ℕ → ℕ
  | 0, _ => 0
  | _, [] => 0
  | fuel + 1, x :: xs =>
    max (maxIndepAux forb fuel xs) (1 + maxIndepAux forb fuel (dropForb forb x xs))

/-- Maximum size of a subset of `L` with no pair `i < j` having `forb (j - i) = true`. -/
def maxIndep (forb : ℕ → Bool) (L : List ℕ) : ℕ :=
  maxIndepAux forb L.length L

theorem card_le_maxIndepAux (forb : ℕ → Bool) :
    ∀ (fuel : ℕ) (L : List ℕ) (A : Finset ℕ), L.length ≤ fuel → L.Pairwise (· < ·) →
      (∀ z ∈ A, z ∈ L) → (∀ i ∈ A, ∀ j ∈ A, i < j → forb (j - i) = false) →
      A.card ≤ maxIndepAux forb fuel L := by
  intro fuel
  induction fuel with
  | zero =>
    intro L A hlen _ hsub _
    have hnil : L = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    have hE : A = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro z hz
      exact List.not_mem_nil (hsub z hz)
    rw [hE, Finset.card_empty]
    exact Nat.zero_le _
  | succ fuel ih =>
    intro L A hlen hpw hsub hno
    cases L with
    | nil =>
      have hE : A = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro z hz
        exact List.not_mem_nil (hsub z hz)
      rw [hE, Finset.card_empty]
      exact Nat.zero_le _
    | cons x xs =>
      rw [List.pairwise_cons] at hpw
      simp only [List.length_cons] at hlen
      simp only [maxIndepAux]
      by_cases hx : x ∈ A
      · refine le_trans ?_ (le_max_right _ _)
        have hcard : A.card = (A.erase x).card + 1 := (Finset.card_erase_add_one hx).symm
        rw [hcard, Nat.add_comm 1]
        refine Nat.add_le_add_right ?_ 1
        refine ih (dropForb forb x xs) (A.erase x)
          (le_trans (dropForb_length forb x xs) (by omega)) (pairwise_dropForb hpw.2) ?_ ?_
        · intro z hz
          rw [Finset.mem_erase] at hz
          have hzL := hsub z hz.2
          rw [List.mem_cons] at hzL
          rcases hzL with rfl | hzxs
          · exact absurd rfl hz.1
          · exact mem_dropForb hzxs (by simp [hno x hx z hz.2 (hpw.1 z hzxs)])
        · intro i hi j hj hij
          exact hno i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj) hij
      · refine le_trans ?_ (le_max_left _ _)
        refine ih xs A (by omega) hpw.2 ?_ hno
        intro z hz
        have hzL := hsub z hz
        rw [List.mem_cons] at hzL
        rcases hzL with rfl | hzxs
        · exact absurd hz hx
        · exact hzxs

theorem card_le_maxIndep (forb : ℕ → Bool)
    (L : List ℕ) (A : Finset ℕ) (hpw : L.Pairwise (· < ·))
    (hsub : ∀ z ∈ A, z ∈ L) (hno : ∀ i ∈ A, ∀ j ∈ A, i < j → forb (j - i) = false) :
    A.card ≤ maxIndep forb L :=
  card_le_maxIndepAux forb L.length L A (le_refl _) hpw hsub hno

theorem range'_pairwise (start len : ℕ) : (List.range' start len).Pairwise (· < ·) := by
  induction len generalizing start with
  | zero => simp
  | succ len ih =>
    rw [List.range'_succ, List.pairwise_cons]
    refine ⟨fun b hb => ?_, ih (start + 1)⟩
    rw [List.mem_range'] at hb
    omega

/-- Read 1-based position `pos` (`1 ≤ pos ≤ w.length`) from reversed prefix list `w`. -/
def getAt (w : List ℕ) (pos : ℕ) : ℕ :=
  w.getD (w.length - pos) 0

theorem getAt_cons_lt {w : List ℕ} {c pos : ℕ} (_h1 : 1 ≤ pos) (hle : pos ≤ w.length) :
    getAt (c :: w) pos = getAt w pos := by
  simp only [getAt, List.length_cons]
  rw [show w.length + 1 - pos = (w.length - pos) + 1 by omega]
  rfl

theorem getAt_cons_top {w : List ℕ} {c : ℕ} :
    getAt (c :: w) (w.length + 1) = c := by
  simp [getAt]

def matchesPrefixBool (w : List ℕ) (pivots : List (ℕ × ℕ)) (y : ℕ) : Bool :=
  pivots.all (fun pc => Nat.blt pc.1 y && (getAt w (y - pc.1) == pc.2))

/-- `φ : ℕ → Fin k` injectively embeds alphabet `0..m-1` matching prefix word `w[1..n]`. -/
def MatchesWord {k : ℕ} (w : List ℕ) (n m : ℕ) (φ : ℕ → Fin k) (χ : ℕ → Fin k) : Prop :=
  w.length = n ∧
  (∀ i j, i < m → j < m → φ i = φ j → i = j) ∧
  (∀ pos, 1 ≤ pos → pos ≤ n → getAt w pos < m ∧ χ pos = φ (getAt w pos))

def mapPivots {k : ℕ} (φ : ℕ → Fin k) (pivots : List (ℕ × ℕ)) : List (ℕ × Fin k) :=
  pivots.map (fun pc => (pc.1, φ pc.2))

theorem MatchesWord.extend_old {k : ℕ} {w : List ℕ} {n m c : ℕ}
    {φ : ℕ → Fin k} {χ : ℕ → Fin k}
    (hMW : MatchesWord w n m φ χ) (hcm : c < m) (hcol : χ (n + 1) = φ c) :
    MatchesWord (c :: w) (n + 1) m φ χ := by
  refine ⟨by simp [hMW.1], hMW.2.1, fun pos h1 hle => ?_⟩
  rcases Nat.eq_or_lt_of_le hle with rfl | hlt
  · have htop : getAt (c :: w) (n + 1) = c := by rw [← hMW.1]; exact getAt_cons_top
    rw [htop]
    exact ⟨hcm, hcol⟩
  · rw [getAt_cons_lt h1 (by rw [hMW.1]; omega)]
    exact hMW.2.2 pos h1 (by omega)

theorem MatchesWord.extend_fresh {k : ℕ} {w : List ℕ} {n m : ℕ}
    {φ : ℕ → Fin k} {χ : ℕ → Fin k}
    (hMW : MatchesWord w n m φ χ) (hfresh : ∀ j < m, χ (n + 1) ≠ φ j) :
    MatchesWord (m :: w) (n + 1) (m + 1) (fun i => if i = m then χ (n + 1) else φ i) χ := by
  refine ⟨by simp [hMW.1], ?_, fun pos h1 hle => ?_⟩
  · intro i j hi hj heq
    by_cases him : i = m <;> by_cases hjm : j = m
    · exact him.trans hjm.symm
    · simp only [him, ↓reduceIte, hjm] at heq
      exact absurd heq (hfresh j (by omega))
    · simp only [him, ↓reduceIte, hjm] at heq
      exact absurd heq.symm (hfresh i (by omega))
    · simp only [him, ↓reduceIte, hjm] at heq
      exact hMW.2.1 i j (by omega) (by omega) heq
  · rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · have htop : getAt (m :: w) (n + 1) = m := by rw [← hMW.1]; exact getAt_cons_top
      rw [htop]
      exact ⟨by omega, by simp⟩
    · rw [getAt_cons_lt h1 (by rw [hMW.1]; omega)]
      have hpos := hMW.2.2 pos h1 (by omega)
      refine ⟨by omega, ?_⟩
      simp [Nat.ne_of_lt hpos.1, hpos.2]

end LeapsInBounds.Proofs.WeakWordCore
