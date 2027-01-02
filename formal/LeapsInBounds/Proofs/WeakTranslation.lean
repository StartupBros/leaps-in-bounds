module
public import LeapsInBounds.Proofs.WeakWordCore
import Mathlib.Tactic

/-!
Translated patterns with an unrestricted new pivot.

Previously selected pivots lie to the left of every element of the
support. We split at any position x whose distances to the old pivots
have the required colours. A point s > x of the old support using an
old colour at s - x must be a specific candidate, even if x precedes
some old pivots. Points no later than x are charged explicitly.

We reuse the translated-pattern bound, the prefix representation and
the independent-set bound of WeakSchurStrictUpperBound.
-/
@[expose] public section
namespace LeapsInBounds.Proofs.WeakTranslation
open Schur WeakWordCore Finset
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000

abbrev Pattern := List (ℕ × ℕ)
variable {k N n m h : ℕ} {χ : ℕ → Fin k} {φ : ℕ → Fin k}
    {w : List ℕ} {P : Pattern}

def sep (x q : ℕ) := if q < x then x-q else q-x
def candidate (x q : ℕ) := if q < x then 2*x-q else 2*q-x

/-- Both orientations follow from the distinct-summand restriction. -/
theorem forced (H : ¬ HasWeakMonoSum k N χ) {x q s : ℕ} {c : Fin k}
    (hne : 0 < sep x q) (hs : s ≤ N) (hxs : x < s) (hqs : q < s)
    (hχ : χ (sep x q) = c) (hx : χ (s-x) = c) (hq : χ (s-q) = c) :
    s = candidate x q := by
  unfold sep at hne hχ
  unfold candidate
  split_ifs at * with h
  · have a := eq_of_same_color H (x := x-q) (y := s-x) (by omega) (by omega)
      (by omega) hχ hx (by rw [show x-q+(s-x) = s-q by omega]; exact hq)
    omega
  · have a := eq_of_same_color H (x := q-x) (y := s-q) (by omega) (by omega)
      (by omega) hχ hq (by rw [show q-x+(s-q) = s-x by omega]; exact hx)
    omega

/-- Check an anchored colour if the distance is visible in the prefix. -/
def agree (w : List ℕ) (n y : ℕ) (qc : ℕ × ℕ) : Bool :=
  decide (qc.1 < y) && (decide (n < y-qc.1) || (getAt w (y-qc.1) == qc.2))

def usable (w : List ℕ) (n x : ℕ) (P : Pattern) : Bool :=
  P.all fun qc =>
    let d := sep x qc.1
    decide (0 < d) && decide (d ≤ n) && (getAt w d == qc.2)

def early (w : List ℕ) (h x : ℕ) (P : Pattern) :=
  (List.range' (h+1) (x-h)).filter (matchesPrefixBool w P)

def late (w : List ℕ) (n x : ℕ) (P : Pattern) :=
  (P.filter fun qc =>
    let y := candidate x qc.1
    agree w n y (x,qc.2) && P.all (agree w n y)).map fun qc => candidate x qc.1

def Valid (m : ℕ) (P : Pattern) : Prop :=
  P ≠ [] ∧ (P.map Prod.snd).Nodup ∧ ∀ a ∈ P, a.2 < m

theorem lifted (hw : MatchesWord w n m φ χ) (hp : Valid m P) :
    ((mapPivots φ P).map Prod.snd).Nodup := by
  have e : (mapPivots φ P).map Prod.snd = (P.map Prod.snd).map φ := by
    simp [mapPivots, List.map_map, Function.comp_def]
  rw [e]
  refine hp.2.1.map_on ?_
  intro a ha b hb heq
  obtain ⟨p,hp',rfl⟩ := List.mem_map.mp ha
  obtain ⟨q,hq',rfl⟩ := List.mem_map.mp hb
  exact hw.2.1 _ _ (hp.2.2 _ hp') (hp.2.2 _ hq') heq

theorem access {s : ℕ} (hs : s ∈ patSet N χ (mapPivots φ P)) :
    ∀ b ∈ P, b.1 < s ∧ χ (s-b.1) = φ b.2 := by
  intro b hb
  exact (mem_filter.mp hs).2 (b.1,φ b.2) (List.mem_map.mpr ⟨b,hb,rfl⟩)

theorem known (hw : MatchesWord w n m φ χ) {s a : ℕ} (ha : a < m)
    (hs : 1 ≤ s) (h : s ≤ n) (hc : χ s = φ a) : getAt w s = a := by
  obtain ⟨hg,hg'⟩ := hw.2.2 _ hs h
  exact hw.2.1 _ _ hg ha (hg'.symm.trans hc)

theorem agrees (hw : MatchesWord w n m φ χ) {y : ℕ} {b : ℕ × ℕ} (hb : b.2 < m)
    (hq : b.1 < y) (hc : χ (y-b.1) = φ b.2) : agree w n y b = true := by
  simp only [agree, hq, decide_true, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact or_iff_not_imp_left.mpr fun h => known hw hb (by omega) (by omega) hc

theorem split_pattern (H : ¬ HasWeakMonoSum k N χ)
    (hw : MatchesWord w n m φ χ) (hp : Valid m P)
    (hb : ∀ s ∈ patSet N χ (mapPivots φ P), h < s)
    {x : ℕ} (hx : x ≤ n) (hu : usable w n x P = true) :
    (patSet N χ (mapPivots φ P)).card ≤
      (early w h x P).length + (late w n x P).length +
        ∑ c ∈ (patColors (mapPivots φ P))ᶜ, (patSet N χ ((x,c) :: mapPivots φ P)).card := by
  classical
  let S := patSet N χ (mapPivots φ P)
  let T := (patColors (mapPivots φ P))ᶜ
  let kids := fun c => patSet N χ ((x,c) :: mapPivots φ P)
  have sub : S ⊆ ((early w h x P).toFinset ∪ (late w n x P).toFinset) ∪ T.biUnion kids := by
    intro s hs
    have Hs := access hs
    have hn := mem_Icc.mp (mem_filter.mp hs).1
    by_cases e : s ≤ x
    · refine mem_union_left _ (mem_union_left _ (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨?_,?_⟩)))
      · have h0 := hb s hs
        exact List.mem_range'.mpr ⟨s-(h+1),by omega,by omega⟩
      · apply List.all_eq_true.mpr
        intro b hbc
        obtain ⟨hz,hc⟩ := Hs b hbc
        have hk := known hw (hp.2.2 b hbc) (by omega) (by omega) hc
        simp [hz,hk]
    by_cases old : χ (s-x) ∈ patColors (mapPivots φ P)
    · obtain ⟨q,hq⟩ := mem_patColors.mp old
      obtain ⟨b,hb',he⟩ := List.mem_map.mp hq
      change (b.1,φ b.2) = (q,χ (s-x)) at he
      have hc := (Prod.mk.inj he).2.symm
      have ha := List.all_eq_true.mp hu b hb'
      simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ha
      have hd : χ (sep x b.1) = φ b.2 :=
        (hw.2.2 _ ha.1.1 ha.1.2).2.trans (congrArg φ ha.2)
      have hs' := forced H ha.1.1 hn.2 (by omega) (Hs b hb').1 hd hc (Hs b hb').2
      refine mem_union_left _ (mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr
        ⟨b,List.mem_filter.mpr ⟨hb',?_⟩,hs'.symm⟩)))
      simp only [← hs',Bool.and_eq_true,List.all_eq_true]
      exact ⟨agrees hw (hp.2.2 b hb') (show x < s by omega) hc,
        fun p hpc => agrees hw (hp.2.2 p hpc) (Hs p hpc).1 (Hs p hpc).2⟩
    · refine mem_union_right _ (mem_biUnion.mpr ⟨χ (s-x),mem_compl.mpr old,?_⟩)
      exact mem_filter.mpr ⟨(mem_filter.mp hs).1, by
        intro pc hpc
        rcases List.mem_cons.mp hpc with rfl | ht
        · exact ⟨by simpa using Nat.lt_of_not_ge e,rfl⟩
        · exact (mem_filter.mp hs).2 pc ht⟩
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add
      (List.toFinset_card_le _) (List.toFinset_card_le _))) card_biUnion_le))

/-- Sum the claims on distinct branches and use the ordinary upper bound
on all branches omitted from a certificate. -/
theorem charge {α : Type} (L : List (ℕ × α)) (amt : α → ℕ)
    (g : Fin k → ℕ) (F : Finset (Fin k)) (b : ℕ) (φ : ℕ → Fin k)
    (hn : (L.map fun z => φ z.1).Nodup)
    (hf : ∀ z ∈ L, φ z.1 ∈ F ∧ g (φ z.1) + amt z.2 ≤ b)
    (hg : ∀ d ∈ F, g d ≤ b) :
    (∑ d ∈ F, g d) + (L.map (fun z => amt z.2)).sum ≤ F.card*b := by
  induction L generalizing F with
  | nil =>
    simpa using (sum_le_sum hg : (∑ d ∈ F, g d) ≤ ∑ _ ∈ F, b)
  | cons z L ih =>
    rw [List.map_cons,List.nodup_cons] at hn
    obtain ⟨hF,hz⟩ := hf z (List.mem_cons_self ..)
    have step := ih (F.erase (φ z.1)) hn.2 (by
      intro t ht
      obtain ⟨hh,hg'⟩ := hf t (List.mem_cons_of_mem _ ht)
      exact ⟨mem_erase.mpr ⟨fun e => hn.1 (List.mem_map.mpr ⟨t,ht,e⟩),hh⟩,hg'⟩)
      (fun d hd => hg d (mem_erase.mp hd).2)
    have hcard : F.card = (F.erase (φ z.1)).card + 1 := (card_erase_add_one hF).symm
    rw [← sum_erase_add _ _ hF, List.map_cons, List.sum_cons,hcard, Nat.add_mul, Nat.one_mul]
    omega

theorem nodup_labels {α : Type} (L : List (ℕ × α))
    (hw : MatchesWord w n m φ χ)
    (hne : (L.map Prod.fst).Nodup)
    (hl : ∀ z ∈ L, z.1 < m) : (L.map (fun z => φ z.1)).Nodup := by
  rw [show L.map (fun z => φ z.1) = (L.map Prod.fst).map φ by simp [List.map_map,Function.comp_def]]
  refine hne.map_on ?_
  intro a ha b hb H
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hb
  exact hw.2.1 _ _ (hl _ hu) (hl _ hv) H

end LeapsInBounds.Proofs.WeakTranslation
