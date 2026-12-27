module
public import LeapsInBounds.Proofs.Staircase.RawMoment
set_option maxHeartbeats 2400000
@[expose] public section
noncomputable section
namespace Gaps.Patches.Diagram.Twin
open Finset
attribute [local instance] finJ
variable {N k a l p t r:ℕ} {H S R:Levels N} {c:Hue} {x y:Fin N}
abbrev fire:Hue:= some true
lemma marked (hc:c≠none) (hx:x.val=0) (hy:y.val+1=N) (w:x<y) (z:Deck N c r t) :
    startsClosed (showDeck z)=true ↔
      (if x∈redSet c z.1.val then z.2.1.1.val x else z.2.2.val x) = y:= by
  have b:0<N:= by omega
  have g:pin N c={y}:= by rw [pin_single hc b,show (⟨N-1,by omega⟩:Fin N)=y from Fin.ext (show N-1=y.val by omega)]
  rw [startsClosed,showDeck,write,dite_eq_left b,show (⟨0,b⟩:Fin N)=x from Fin.ext hx.symm]
  rw [beq_iff_eq,Option.map_some,Option.some.injEq]
  change decide (x∉pin N c ∧ (if x∈redSet c z.1.val then z.2.1.1.val x else z.2.2.val x)
    ∉pin N c)=false ↔ _
  simp [g,w.ne]
lemma cold_pin (T:Tone N cold r) (hy:y.val+1=N):y∉redSet cold T.val:= by
  have m:y∈pin N cold:= (pin_mem _).mpr ⟨by simp [cold],hy⟩
  have h:y∉T.val:= fun v => (mem_sdiff.mp (Pick.sub T v)).2 m
  simp [redSet,cold,h]
lemma fire_pin (T:Tone N fire r) (hy:y.val+1=N):y∈redSet fire T.val:= by
  exact mem_union_right _ (by simp [fire,hy])
lemma crosses_pin {f:On S} (w:x<y) (e:f.val x=y):x∈S ∧ y∈S:= by
  have v:x∈S:= (On.active f).mpr (by rw [e];exact w.ne')
  exact ⟨v,e ▸ (On.partner f v)⟩
lemma marked_cold (hx:x.val=0) (hy:y.val+1=N) (w:x<y) (z:Deck N cold r t) :
    startsClosed (showDeck z)=true ↔ z.2.2.val x=y:= by
  rw [marked (by simp [cold]) hx hy w]
  split
  · rename_i a
    exact iff_of_false (fun e => cold_pin z.1 hy (crosses_pin w e).2)
      (fun e => (mem_sdiff.mp (crosses_pin w e).1).2 a)
  rfl
lemma marked_fire (hx:x.val=0) (hy:y.val+1=N) (w:x<y) (z:Deck N fire r t) :
    startsClosed (showDeck z)=true ↔ z.2.1.1.val x=y:= by
  rw [marked (by simp [fire]) hx hy w]
  split
  · rfl
  rename_i a
  exact iff_of_false (fun e => (mem_sdiff.mp (crosses_pin w e).2).2 (fire_pin z.1 hy))
    (fun e => a (crosses_pin w e).1)
lemma room_closed (len:N=2*(p+t+1)) (hc:c≠none)
    (hx:x.val=0) (hy:y.val+1=N) (v:H.card≤p)
    (b:Free 1 (2*(p+t)) H) :
    ends H ⊆ room N c ∧ x∈room N c \ ends H ∧
    ((room N c \ ends H).erase x).card=2*(p-H.card+t) ∧
    ∀ S:Levels N, ends H ⊆ S→ends H ⊆ Column.rem S x y:= by
  have g:1+2*(p+t)≤N:= by omega
  have s:ends H ⊆ room N c:= by
    intro i hi
    have h:= b.span g hi
    exact mem_sdiff.mpr ⟨mem_univ _,fun w => by have:= (pin_mem _).mp w;omega⟩
  have j:x∈room N c \ ends H:= by
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,fun w => by have:= (pin_mem _).mp w;omega⟩,?_⟩
    intro h
    have:= b.span g h
    omega
  have h:present c=1:= by cases c with
    | none => exact (hc rfl).elim
    | some l => rfl
  refine ⟨s,j,?_,?_⟩
  · rw [card_erase_of_mem j,card_sdiff_of_subset s,room_card (by omega),b.size g];omega
  intro S u i hi
  have:= b.span g hi
  exact Column.mem_rem.mpr ⟨u hi,by omega,by omega⟩
lemma congr_card {α:Type} {P Q:α→Prop} (e:∀ a, P a ↔ Q a) :
    Nat.card {a // P a} = Nat.card {a // Q a}:= by
  rw [show P=Q from funext fun x => propext (e x)]
lemma red_outer (u:present fire≤N) (T:Tone N fire r)
    (hx:x.val=0) (hy:y.val+1=N) (w:x<y) (p:x∈redSet fire T.val) :
    Nat.card {f:On (redSet fire T.val) // f.val x=y} = catalan r:= by
  have q:= fire_pin T hy
  have k:(Column.rem (redSet fire T.val) x y).card=2*r:= by
    have a:hot fire=1:= rfl
    rw [Column.rem_card p q w.ne,red_card u T,a];omega
  have j:Short (Column.rem (redSet fire T.val) x y) ∅ step:=
    ⟨empty_subset _,by simp,by simp,by simp⟩
  simpa using j.around hx hy w p q k
end Gaps.Patches.Diagram.Twin
