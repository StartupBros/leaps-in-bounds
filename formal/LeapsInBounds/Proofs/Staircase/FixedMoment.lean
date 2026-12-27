module
public import LeapsInBounds.Proofs.Staircase.Closed
set_option maxHeartbeats 2400000
@[expose] public section
noncomputable section
namespace Gaps.Patches.Diagram.Twin
open Finset
attribute [local instance] finJ
variable {N p t r:ℕ} {H:Levels N} {c:Hue} {x y:Fin N}
theorem count_cold (len:N=2*(p+t+1)) (l:H.card≤p-r) (v:r≤p)
    (hx:x.val=0) (hy:y.val+1=N) (w:x<y) (b:Free 1 (2*(p+t)) H) :
    Nat.card {z:Deck N cold (r+t) t // startsClosed (showDeck z)=true ∧ Occurs H z}
      = entry none (p-H.card) t r:= by
  have u:present cold≤N:= by change 1≤N;omega
  have g:1+2*(p+t)≤N:= by omega
  let I:= room N cold \ ends H
  obtain ⟨s,j,m,k⟩:= room_closed len (c:=cold) (by simp [cold]) hx hy (by omega:H.card≤p) b
  let P:= fun T:Tone N cold (r+t) => T.val ⊆ I.erase x
  let Q:= fun z:Deck N cold (r+t) t => z.2.2.val x=y ∧ Occurs H z
  have d:Nat.card {i // P i} = (2*(p-H.card+t)).choose (2*(r+t)):= by
    change Nat.card {T:Pick (room N cold) (2*(r+t)) // T.val ⊆ I.erase x} = _
    rw [sub_picks ((erase_subset _ _).trans (show I ⊆ room N cold from sdiff_subset)),m]
  have a:∀ z, Q z→P z.1:= by
    intro z h i hi
    have e:x∈blueSet cold z.1.val:= (crosses_pin w h.1).1
    exact mem_erase.mpr ⟨fun j => (mem_sdiff.mp e).2 (mem_union_left _ (j ▸ hi)),
      (spare s).mp (used b g h.2) hi⟩
  refine (congr_card (Q:=Q) (fun z => and_congr_left' (marked_cold hx hy w z))).trans ?_
  change Nat.card {z // Q z} =
    (2*(p-H.card+t)).choose (2*(r+t)) * (catalan (r+t) * (r+t).choose t * catalan (p-H.card-r))
  rw [← d, show p-H.card-r=p-r-H.card by omega]
  refine fibre (β:=fun T:Tone N cold (r+t) => Cell T t) P Q a ?_
  intro T h
  have x0:x∉T.val:= fun hx => notMem_erase _ _ (h hx)
  have x1:x∈blueSet cold T.val:= by simp [blueSet,redSet,cold,x0]
  have y1:y∈blueSet cold T.val:= mem_sdiff.mpr ⟨mem_univ _,cold_pin T hy⟩
  have o:(Column.rem (blueSet cold T.val) x y).card=2*(p-r):= by
    have e:= blue_card (c:=cold) len v T
    change (blueSet cold T.val).card=2*(p-r+1) at e
    rw [Column.rem_card x1 y1 w.ne,e];omega
  have sub:= (spare s).mpr (show T.val ⊆ I from h.trans (erase_subset _ _))
  have f:= (b.short g (k _ sub)).around hx hy w x1 y1 o
  let R:= fun F:On (blueSet cold T.val) => F.val x=y ∧ ∀ i∈H, F.val i=step i
  exact (prod_right (α:=Reds T t) R).trans
    (congrArg₂ (· * ·) (red_free u T t) f)
theorem count_fire (len:N=2*(p+t+1)) (l:H.card≤p-r) (v:r≤p)
    (hx:x.val=0) (hy:y.val+1=N) (w:x<y) (b:Free 1 (2*(p+t)) H) :
    Nat.card {z:Deck N fire (r+t) t // startsClosed (showDeck z)=true ∧ Occurs H z}
      = entry none (p-H.card) t r:= by
  have u:present fire≤N:= by change 1≤N;omega
  have g:1+2*(p+t)≤N:= by omega
  let I:= room N fire \ ends H
  obtain ⟨s,j,m,k⟩:= room_closed len (c:=fire) (by simp [fire]) hx hy (by omega:H.card≤p) b
  let P:= fun T:Tone N fire (r+t) => T.val ⊆ I ∧ x∈T.val
  let Q:= fun z:Deck N fire (r+t) t => z.2.1.1.val x=y ∧ Occurs H z
  have d:Nat.card {i // P i} = (2*(p-H.card+t)).choose (2*(r+t)):=
    (required_picks (show I ⊆ room N fire from sdiff_subset) j (2*(r+t))).trans (by rw [m])
  have a:∀ z, Q z→P z.1:= by
    intro z h
    refine ⟨(spare s).mp (used b g h.2),?_⟩
    have e:x∈redSet fire z.1.val:= (crosses_pin w h.1).1
    rcases mem_union.mp e with e|e
    · exact e
    have j:x∈pin N fire:= e
    have:= (pin_mem _).mp j
    omega
  refine (congr_card (Q:=Q) (fun z => and_congr_left' (marked_fire hx hy w z))).trans ?_
  change Nat.card {z // Q z} =
    (2*(p-H.card+t)).choose (2*(r+t)) * (catalan (r+t) * (r+t).choose t * catalan (p-H.card-r))
  rw [← d, show p-H.card-r=p-r-H.card by omega]
  refine fibre (β:=fun T:Tone N fire (r+t) => Cell T t) P Q a ?_
  intro T h
  let B:= fun F:On (blueSet fire T.val) => ∀ i∈H, F.val i=step i
  let A:= fun F:Reds T t => F.1.val x=y
  have o:(blueSet fire T.val).card=2*(p-r):= blue_card (c:=fire) len v T
  have blue:= (b.short g ((spare s).mpr h.1)).forced o
  have red:Nat.card {f // A f} = catalan (r+t) * (r+t).choose t:=
    (red_fixed u T t (fun f => f.val x=y)).trans
      (congrArg (· * (r+t).choose t) (red_outer u T hx hy w (mem_union_left _ h.2)))
  exact (joint A B).trans (congrArg₂ (· * ·) red blue)
theorem count_marked (hc:c≠none) (len:N=2*(p+t+present c)) (l:H.card≤p-r) (v:r≤p)
    (b:Free 1 (2*(p+t)) H) :
    Nat.card {z:Deck N c (r+t) t // startsClosed (showDeck z)=true ∧ Occurs H z}
      = entry none (p-H.card) t r:= by
  have w:present c=1:= by cases c with
    | none => exact (hc rfl).elim
    | some a => rfl
  rw [w] at len
  let x:Fin N:= ⟨0,by omega⟩
  let y:Fin N:= ⟨N-1,by omega⟩
  have hx:x.val=0:= rfl
  have hy:y.val+1=N:= by dsimp [y];omega
  have h:x<y:= by omega
  rcases c with _|(_|_)
  · exact (hc rfl).elim
  · exact count_cold len l v hx hy h b
  exact count_fire len l v hx hy h b
end Gaps.Patches.Diagram.Twin
