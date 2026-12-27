module
public import LeapsInBounds.Proofs.Staircase.Fibres
set_option maxHeartbeats 2400000
@[expose] public section
noncomputable section
namespace Gaps.Patches.Diagram.Twin
open Finset
attribute [local instance] finJ
lemma prod_right {α β:Type} [Finite α] [Finite β] (P:β→Prop) :
    Nat.card {z:α × β // P z.2} = Nat.card α * Nat.card {j // P j}:= by
  rw [← Nat.card_prod]
  exact Nat.card_congr {
    toFun:= fun z => (z.val.1,⟨z.val.2,z.property⟩)
    invFun:= fun z => ⟨(z.1,z.2.val),z.2.property⟩
    left_inv:= fun _ => rfl
    right_inv:= fun _ => rfl }
variable {N k p t r:ℕ} {H:Levels N} {c:Hue} {x y:Fin N}
abbrev Cell (T:Tone N c r) (t:ℕ):= Reds T t × On (blueSet c T.val)
lemma blue_card (len:N=2*(p+t+present c)) (l:r≤p) (T:Tone N c (r+t)) :
    (blueSet c T.val).card=2*(p-r+cool c):= by
  have u:present c≤N:= by omega
  rw [blueSet,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,red_card u T]
  have:= both c
  omega
lemma room_span (len:N=2*(p+t+present c)) {a:ℕ}
    (b:Free a (2*(p+t)+present c-a) H) (m:a≤2*(p+t)+present c) :
    ends H ⊆ room N c:= by
  intro i hi
  have v:= b.span (by omega) hi
  refine mem_sdiff.mpr ⟨mem_univ _,fun h => ?_⟩
  have u:= pin_mem i |>.mp h
  have:present c=1:= by cases c with
    | none => exact (u.1 rfl).elim
    | some l => rfl
  omega
theorem count_all (len:N=2*(p+t+present c)) (l:H.card≤p-r) (v:r≤p)
    (b:Free 0 (2*(p+t)+present c) H) :
    Nat.card {z:Deck N c (r+t) t // Occurs H z} = entry c (p-H.card) t r:= by
  let I:= room N c \ ends H
  have u:present c≤N:= by omega
  have g:0+(2*(p+t)+present c)≤N:= by omega
  have s:ends H ⊆ room N c:= room_span len (a:=0) b (Nat.zero_le _)
  have m:I.card=2*(p-H.card+t)+present c:= by
    rw [show I=room N c \ ends H from rfl,card_sdiff_of_subset s,room_card u,b.size g]
    omega
  let P:= fun T:Tone N c (r+t) => T.val ⊆ I
  let Q:= fun z:Deck N c (r+t) t => Occurs H z
  have d:Nat.card {i // P i} = (2*(p-H.card+t)+present c).choose (2*(r+t)+hot c):=
    (sub_picks (show I ⊆ room N c from sdiff_subset) _).trans (by rw [m])
  unfold entry
  rw [← d,show p-H.card-r+cool c=p-r+cool c-H.card by omega]
  refine fibre (β:=fun T:Tone N c (r+t) => Cell T t) P Q
    (fun _ f => (spare s).mp (used b g f)) ?_
  intro T h
  have a:= b.short g ((spare s).mpr h)
  have e:= a.forced (blue_card len v T)
  let R:= fun F:On (blueSet c T.val) => ∀ i∈H, F.val i=step i
  exact (prod_right (α:=Reds T t) R).trans (by rw [red_free u T t,show Nat.card {j // R j}=_ from e])
end Gaps.Patches.Diagram.Twin
