module
public import LeapsInBounds.Proofs.WeakInterior
import Mathlib.Tactic

/-!
Shift an individual colour class by r. At most an independent subset
of the terminal interval falls outside [1,N]. Each certificate on the
shifted class therefore supplies a lower bound on the deficit of that
colour. Add the contributions for distinct colours.
-/
@[expose] public section
namespace LeapsInBounds.Proofs.WeakTranslation
open Schur WeakWordCore Finset
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000

def suffixBound (w : List ℕ) (a r : ℕ) : ℕ :=
  maxIndep (fun i => getAt w i == a) (List.range' 1 r)

variable {k N n m h : ℕ} {χ : ℕ → Fin k} {φ : ℕ → Fin k} {w : List ℕ}

def count (N : ℕ) (χ : ℕ → Fin k) (c : Fin k) :=
  ((Icc 1 N).filter fun x => χ x = c).card

theorem shift (H : ¬ HasWeakMonoSum k N χ) (hw : MatchesWord w n m φ χ)
    (hb : 2*n ≤ N) {r a : ℕ} (hr : r ≤ n) :
    count N χ (φ a) ≤ (patSet N χ [(r,φ a)]).card + suffixBound w a r := by
  let C := (Icc 1 N).filter fun x => χ x = φ a
  let D := C.filter fun x => x ≤ N-r
  let E := C.filter fun x => ¬ x ≤ N-r
  have split : D.card + E.card = C.card := card_filter_add_card_filter_not (s := C) (fun x => x ≤ N-r)
  have hd : D.card ≤ (patSet N χ [(r,φ a)]).card := by
    let J := D.image (fun x => x+r)
    have hJ : J.card = D.card := card_image_of_injective D (fun _ _ h => Nat.add_right_cancel h)
    rw [← hJ]
    apply card_le_card
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    simp only [D,C,mem_filter,mem_Icc] at hx
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
    intro p hp
    obtain rfl := List.mem_singleton.mp hp
    exact ⟨show r < x + r by omega,by simpa using hx.1.2⟩
  have he : E.card ≤ suffixBound w a r := by
    let A := E.image (fun x => x-(N-r))
    have eq : A.card = E.card := by
      refine card_image_of_injOn fun x hx y hy e => ?_
      have hx' : x ∈ E := hx
      have hy' : y ∈ E := hy
      simp only [E,mem_filter] at hx' hy'
      change x-(N-r) = y-(N-r) at e
      omega
    rw [← eq]
    apply card_le_maxIndep _ _ _ (range'_pairwise 1 r)
    · intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      simp only [C,E,mem_filter,mem_Icc] at hx
      exact List.mem_range'.mpr ⟨x-(N-r)-1, by omega, by omega⟩
    · intro i hi j hj hij
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
      simp only [C,E,mem_filter,mem_Icc] at hx hy
      let d := y-(N-r)-(x-(N-r))
      apply Bool.eq_false_iff.mpr
      intro h
      have e : getAt w d = a := beq_iff_eq.mp h
      have hc : χ d = φ a := (hw.2.2 d (by unfold d; omega) (by unfold d; omega)).2.trans
        (congrArg φ e)
      have hm : d + x = y := by unfold d; omega
      have he := eq_of_same_color H (by unfold d; omega) (by omega) (by omega) hc hx.1.2
        (by rw [hm]; exact hy.1.2)
      unfold d at he
      omega
  change C.card ≤ _
  omega

structure Entry where
  shift : ℕ
  bound : ℕ
  proof : Step

def Entry.value (e : Entry) := e.proof.amount - e.bound

def entriesOK (w : List ℕ) (n m target : ℕ) (L : List (ℕ × Entry)) : Bool :=
  decide (target ≤ (L.map fun z => z.2.value).sum) && decide ((L.map Prod.fst).Nodup) &&
    L.all fun e =>
      let a := e.1
      let r := e.2.shift
      decide (a < m) && decide (r ≤ n) && decide (suffixBound w a r ≤ e.2.bound) &&
        checkStep w n m 16 r [(r,a)] e.2.proof

theorem entries_sound (H : ¬ HasWeakMonoSum k N χ) (hw : MatchesWord w n m φ χ)
    (hb : 2*n ≤ N) {L : List (ℕ × Entry)} {target : ℕ}
    (ht : entriesOK w n m target L = true) :
    N + target ≤ k * B (k-1) := by
  have ordinary (c : Fin k) : count N χ c ≤ B (k-1) := by
    have h := base H (List.cons_ne_nil (0,c) []) (by simp)
    rw [patSet_singleton] at h
    exact h
  simp only [entriesOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ht
  obtain ⟨⟨ht,hnd⟩,hh⟩ := ht
  have hf : ∀ z ∈ L, φ z.1 ∈ (univ : Finset (Fin k)) ∧
      count N χ (φ z.1) + z.2.value ≤ B (k-1) := by
    intro z hz
    obtain ⟨⟨⟨ha,hr⟩,hs⟩,hc⟩ := hh z hz
    refine ⟨mem_univ _,?_⟩
    have h := shift (a := z.1) H hw hb hr
    have hP : Valid m [(z.2.shift,z.1)] := by simp [Valid,ha]
    have hbound : ∀ s ∈ patSet N χ (mapPivots φ [(z.2.shift,z.1)]), z.2.shift < s :=
      fun _ hmem => (access hmem (z.2.shift,z.1) (List.mem_singleton_self _)).1
    have hv := step_sound H hw 16 _ _ _ hP hbound hc
    change (patSet N χ [(z.2.shift,φ z.1)]).card + z.2.proof.amount ≤ B (k-1) at hv
    have ho := ordinary (φ z.1)
    unfold Entry.value
    omega
  have h := charge L Entry.value (count N χ) univ (B (k-1)) φ
    (nodup_labels L hw hnd fun e he => (hh e he).1.1.1) hf (fun d _ => ordinary d)
  have hs : (∑ a, count N χ a) = N := by
    unfold count
    rw [sum_card_fiberwise_eq_card_filter (Icc 1 N) univ χ]
    simp
  rw [hs,card_univ,Fintype.card_fin] at h
  omega

end LeapsInBounds.Proofs.WeakTranslation
