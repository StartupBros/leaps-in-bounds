module
public import LeapsInBounds.Proofs.Staircase.Places
set_option maxHeartbeats 2400000
@[expose] public section
noncomputable section
namespace Gaps.Patches.Diagram.Twin
open Finset
local instance finJ {α:Type} [Finite α] {β:α→Type} [h:∀ i, Finite (β i)] :
    Finite (Σ i, β i):= finSigma h
lemma fibre {α:Type} {β:α→Type} [Finite α] [h:∀ i, Finite (β i)] {K:ℕ}
    (P:α→Prop) (Q:(Σ i, β i)→Prop)
    (e:∀ z, Q z→P z.1)
    (k:∀ i, P i→Nat.card {b:β i // Q ⟨i,b⟩} = K) :
    Nat.card {z // Q z} = Nat.card {i // P i} * K:= by
  let B:= fun i:{a // P a} => {b:β i.val // Q ⟨i.val,b⟩}
  have a:Nat.card {z // Q z} = Nat.card (Σ i, B i):= by
    exact Nat.card_congr {
      toFun:= fun z => ⟨⟨z.val.1,e _ z.property⟩,⟨z.val.2,z.property⟩⟩
      invFun:= fun z => ⟨⟨z.1.val,z.2.val⟩,z.2.property⟩
      left_inv:= fun _ => rfl
      right_inv:= fun _ => rfl }
  exact a.trans (sigma_const (β:=B) (fun z => k z.val z.property))
lemma joint {α β:Type} [Finite α] [Finite β] (P:α→Prop) (Q:β→Prop) :
    Nat.card {z:α × β // P z.1 ∧ Q z.2} =
      Nat.card {i // P i} * Nat.card {j // Q j}:= by
  rw [← Nat.card_prod]
  exact Nat.card_congr {
    toFun:= fun z => (⟨z.val.1,z.property.1⟩,⟨z.val.2,z.property.2⟩)
    invFun:= fun z => ⟨(z.1.val,z.2.val),z.1.property,z.2.property⟩
    left_inv:= fun _ => rfl
    right_inv:= fun _ => rfl }
variable {N k a l p t r:ℕ} {H S R:Levels N} {c:Hue} {x y:Fin N}
abbrev Reds (T:Tone N c r) (t:ℕ):=
  Σ f:On (redSet c T.val), Pick (eligible c f.val) t
lemma red_fixed (u:present c≤N) (T:Tone N c r) (t:ℕ) (P:On (redSet c T.val)→Prop) :
    Nat.card {z:Reds T t // P z.1} = Nat.card {f // P f} * r.choose t:= by
  let Q:= fun z:Reds T t => P z.1
  exact fibre P Q (fun _ h => h) (fun i hi => by
    have g:Nat.card (Pick (eligible c i.val) t) = r.choose t:= by rw [pick_card,eligible_card u T i]
    rw [← g]
    exact Nat.card_congr {
      toFun:= Subtype.val
      invFun:= fun b => ⟨b,hi⟩
      left_inv:= fun _ => rfl
      right_inv:= fun _ => rfl })
lemma red_free (u:present c≤N) (T:Tone N c r) (t:ℕ) :
    Nat.card (Reds T t) = catalan (r+hot c)*r.choose t:= by
  have g (f:On (redSet c T.val)):Nat.card (Pick (eligible c f.val) t) = r.choose t:= by
    rw [pick_card,eligible_card u T f]
  rw [Reds,sigma_const (β:=fun f:On (redSet c T.val) => Pick (eligible c f.val) t) g,
    On.card _ (red_card u T)]
lemma sub_picks (h:R ⊆ S) (k:ℕ) :
    Nat.card {T:Pick S k // T.val ⊆ R} = R.card.choose k:= by
  rw [← pick_card]
  exact Nat.card_congr {
    toFun:= fun T => ⟨T.val.val,mem_powersetCard.mpr ⟨T.property,Pick.size T.val⟩⟩
    invFun:= fun T => ⟨⟨T.val,mem_powersetCard.mpr ⟨(Pick.sub T).trans h,Pick.size T⟩⟩,Pick.sub T⟩
    left_inv:= fun _ => rfl
    right_inv:= fun _ => rfl }
lemma required_picks (h:R ⊆ S) (b:x∈R) (k:ℕ) :
    Nat.card {T:Pick S (k+1) // T.val ⊆ R ∧ x∈T.val} = (R.erase x).card.choose k:= by
  rw [← pick_card]
  refine Nat.card_congr {
    toFun:= fun T => ⟨T.val.val.erase x,mem_powersetCard.mpr ⟨erase_subset_erase _ T.property.1,?_⟩⟩
    invFun:= fun T => ⟨⟨insert x T.val,mem_powersetCard.mpr ⟨?_,?_⟩⟩,?_,mem_insert_self _ _⟩
    left_inv:= fun T => Subtype.ext (Subtype.ext (insert_erase T.property.2))
    right_inv:= fun T => Subtype.ext (erase_insert (fun j => notMem_erase _ _ (Pick.sub T j))) }
  · rw [card_erase_of_mem T.property.2,Pick.size];rfl
  · exact (insert_subset b ((Pick.sub T).trans (erase_subset _ _))).trans h
  · rw [card_insert_of_notMem (fun j => notMem_erase _ _ (Pick.sub T j)),Pick.size]
  · exact insert_subset b ((Pick.sub T).trans (erase_subset _ _))
def Occurs (H:Levels N) (z:Deck N c r t):= ∀ i∈H, z.2.2.val i=step i
lemma used (s:Free a l H) (g:a+l≤N) {z:Deck N c r t}
    (w:Occurs H z):ends H ⊆ blueSet c z.1.val:= by
  have j (i) (hi:i∈H):i∈blueSet c z.1.val:= by
    have:= s i hi
    have:= step_eq (x:=i) (by omega)
    apply (On.active z.2.2).mpr
    rw [w i hi]
    omega
  intro x hx
  rcases mem_union.mp hx with h|h
  · exact j x h
  obtain ⟨i,hi,rfl⟩:= mem_image.mp h
  rw [← w i hi]
  exact On.partner z.2.2 (j i hi)
lemma spare (u:ends H ⊆ room N c) {T:Tone N c r} :
    ends H ⊆ blueSet c T.val ↔ T.val ⊆ room N c \ ends H:= by
  constructor
  · exact fun h _ k => mem_sdiff.mpr ⟨Pick.sub T k,fun j =>
      (mem_sdiff.mp (h j)).2 (mem_union_left _ k)⟩
  intro h i j
  refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
  intro w
  rcases mem_union.mp w with v|v
  · exact (mem_sdiff.mp (h v)).2 j
  have x:= (mem_sdiff.mp (u j)).2
  split at v
  · exact x v
  simp at v
end Gaps.Patches.Diagram.Twin
