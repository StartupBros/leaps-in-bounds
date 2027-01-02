module
public import LeapsInBounds.Proofs.WeakTranslation
import Mathlib.Tactic

/-!
A pattern certificate records the pivot, a claimed deficit and the
children contributing to the deficit. Distinctness and the arithmetic
are checked at every node. Unlisted colours use the ordinary bound.
-/
@[expose] public section
namespace LeapsInBounds.Proofs.WeakTranslation
open Schur WeakWordCore Finset
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000

inductive Step where
  | mk (x deficit : ℕ) (kids : List (ℕ × Step))

def Step.amount : Step → ℕ
  | .mk _ v _ => v

def checkStep (w : List ℕ) (n m : ℕ) : ℕ → ℕ → Pattern → Step → Bool
  | 0, _, _, _ => false
  | d+1, h, P, .mk x v kids =>
      decide (x ≤ n) && usable w n x P &&
      decide (v + (early w h x P).length + (late w n x P).length ≤
        2 + (kids.map fun e => e.2.amount).sum) &&
      decide ((kids.map Prod.fst).Nodup) &&
      kids.all (fun e => decide (e.1 < m) && decide (e.1 ∉ P.map Prod.snd) &&
        checkStep w n m d (max h x) ((x,e.1) :: P) e.2)

variable {k N n m h : ℕ} {χ : ℕ → Fin k} {φ : ℕ → Fin k}
    {w : List ℕ} {P : Pattern}

theorem total (f : ℕ) : f * B (f-1) + 2 = B f := by
  cases f <;> simp [B]

theorem base (H : ¬ HasWeakMonoSum k N χ)
    {Q : List (ℕ × Fin k)} (hne : Q ≠ []) (hnd : (Q.map Prod.snd).Nodup) :
    (patSet N χ Q).card ≤ B (k-Q.length) := by
  have ha := card_le_univ (patColors Q)
  rw [card_patColors hnd,Fintype.card_fin] at ha
  exact pat_card_le H _ Q hne hnd (by omega)

theorem child_free (hw : MatchesWord w n m φ χ) (hp : Valid m P)
    {a : ℕ} (ha : a < m) (h : a ∉ P.map Prod.snd) :
    φ a ∈ (patColors (mapPivots φ P))ᶜ := by
  refine mem_compl.mpr ?_
  intro hc
  obtain ⟨q,hq⟩ := mem_patColors.mp hc
  obtain ⟨b,hb,he⟩ := List.mem_map.mp hq
  change (b.1,φ b.2) = (q,φ a) at he
  exact h (List.mem_map.mpr ⟨b,hb,hw.2.1 _ _ (hp.2.2 _ hb) ha (Prod.mk.inj he).2⟩)

theorem step_sound (H : ¬ HasWeakMonoSum k N χ) (hw : MatchesWord w n m φ χ)
    (d : ℕ) (h : ℕ) (P : Pattern) (t : Step)
    (hp : Valid m P)
    (hb : ∀ s ∈ patSet N χ (mapPivots φ P), h < s)
    (ok : checkStep w n m d h P t = true) :
    (patSet N χ (mapPivots φ P)).card + t.amount ≤ B (k-P.length) := by
  classical
  induction d generalizing P h t with
  | zero => simp [checkStep] at ok
  | succ d ih =>
    obtain ⟨x,v,kids⟩ := t
    simp only [checkStep,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
    obtain ⟨⟨⟨⟨hx,hu⟩,hnum⟩,hnd⟩,hk⟩ := ok
    have calc1 := split_pattern H hw hp hb hx hu
    let F := (patColors (mapPivots φ P))ᶜ
    let g := fun c => (patSet N χ ((x,c) :: mapPivots φ P)).card
    have card : F.card = k-P.length := by
      unfold F
      rw [card_compl,Fintype.card_fin,card_patColors (lifted hw hp),mapPivots,List.length_map]
    have hkids : ∀ e ∈ kids, φ e.1 ∈ F ∧ g (φ e.1) + e.2.amount ≤ B (k-P.length-1) := by
      intro e he
      obtain ⟨⟨ha,hn⟩,hcheck⟩ := hk e he
      refine ⟨child_free hw hp ha hn,?_⟩
      have hv : Valid m ((x,e.1) :: P) := by
        refine ⟨List.cons_ne_nil _ _,List.nodup_cons.mpr ⟨hn,hp.2.1⟩,?_⟩
        intro b hb'
        rcases List.mem_cons.mp hb' with rfl | u
        · exact ha
        · exact hp.2.2 _ u
      have bound : ∀ s ∈ patSet N χ (mapPivots φ ((x,e.1) :: P)), max h x < s := by
        intro s hs
        have z := mem_filter.mp hs
        have z' : ∀ pc ∈ (x,φ e.1) :: mapPivots φ P, pc.1 < s ∧ χ (s-pc.1) = pc.2 := z.2
        refine max_lt (hb s (mem_filter.mpr ⟨z.1,?_⟩)) (z' _ (List.mem_cons_self ..)).1
        exact fun p u => z' _ (List.mem_cons_of_mem _ u)
      have hi := ih _ _ e.2 hv bound hcheck
      rw [List.length_cons,← Nat.sub_sub] at hi
      exact hi
    have hskip : ∀ c ∈ F, g c ≤ B (k-P.length-1) := by
      intro c hc
      have hf := mem_compl.mp hc
      unfold patColors at hf
      rw [List.mem_toFinset] at hf
      have hnd' : (((x,c) :: mapPivots φ P).map Prod.snd).Nodup :=
        List.nodup_cons.mpr ⟨hf,lifted hw hp⟩
      have hi := base H (List.cons_ne_nil _ _) hnd'
      rw [List.length_cons,← Nat.sub_sub] at hi
      simpa only [mapPivots,List.length_map,g] using hi
    have calc2 := charge kids Step.amount g F (B (k-P.length-1)) φ
      (nodup_labels kids hw hnd (fun e he => (hk e he).1.1)) hkids hskip
    rw [card] at calc2
    change _ ≤ _ + _ + ∑ c ∈ F, g c at calc1
    rw [← total (k-P.length)]
    simp only [Step.amount]
    omega

end LeapsInBounds.Proofs.WeakTranslation
