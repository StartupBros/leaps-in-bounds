module
public import LeapsInBounds.Proofs.Staircase.FixedMoment
set_option maxHeartbeats 2300000
@[expose] public section
noncomputable section
namespace Gaps.Patches.Diagram.Twin
open Finset
variable {N p t r a m k:ℕ} {H:Levels N} {c:Hue}
def ticks (z:Deck N c r t):=
  univ.filter fun x:Fin N => x.val+1 < N-present c ∧ z.2.2.val x=step x
lemma tick_occur {z:Deck N c r t} (s:H ⊆ ticks z):Occurs H z:=
  fun _ h => (mem_filter.mp (s h)).2.2
lemma tick_sub (h:Free a m H) (b:a+m≤N-present c) {z:Deck N c r t} (u:Occurs H z) :
    H ⊆ ticks z:= fun i hi => mem_filter.mpr ⟨mem_univ _,by have:= h i hi;omega,u i hi⟩
lemma tick_free (z:Deck N c r t):Free 0 (N-present c) (ticks z):= by
  intro i hi
  obtain ⟨l,e⟩:= (mem_filter.mp hi).2
  refine ⟨Nat.zero_le _,by omega,?_⟩
  intro k
  obtain ⟨m,g⟩:= (mem_filter.mp k).2
  have:= step_eq (x:=i) (by omega)
  have:= step_eq (x:=step i) (by omega)
  nth_rw 1 [← e] at g
  rw [z.2.2.property.1.inv] at g
  omega
lemma tick_closed (len:N=2*(p+t+present c)) (hc:c≠none)
    (z:Deck N c r k) (s:startsClosed (showDeck z)=true) :
    Free 1 (2*(p+t)) (ticks z):= by
  have u:present c=1:= by cases c with
    | none => exact (hc rfl).elim
    | some _ => rfl
  intro i hi
  obtain ⟨_,h,d⟩:= tick_free z i hi
  refine ⟨?_,by omega,d⟩
  by_contra! e
  let y:Fin N:= ⟨N-1,by omega⟩
  have hy:y.val+1=N:= by dsimp [y];omega
  have v:= (marked hc (x:=i) (by omega) hy (by omega) z).mp s
  have b:= (mem_filter.mp hi).2.2
  have j:= step_eq (x:=i) (by omega)
  have l:i∈blueSet c z.1.val:= (On.active z.2.2).mpr (by rw [b];omega)
  rw [ite_eq_right (mem_sdiff.mp l).2,b] at v
  omega
lemma Free.sub (u:Free a m H) {S:Levels N} (g:S ⊆ H):Free a m S:=
  fun i h => ⟨(u i (g h)).1,(u i (g h)).2.1,fun b => (u i (g h)).2.2 (g b)⟩
lemma indicators {α:Type} [Fintype α] (P:α→Prop) [DecidablePred P] :
    (∑ i, if P i then 1 else 0) = Nat.card {i // P i}:= by
  rw [sum_boole,Nat.card_eq_fintype_card,Fintype.card_subtype]
  rfl
lemma incidence {α:Type} [Fintype α] (P:α→Prop) [DecidablePred P]
    (v:α→Levels N) (n:a+m≤N) (w:∀ i, P i→Free a m (v i)) (C:ℕ)
    (g:∀ H:Places N a m k, Nat.card {i // P i ∧ H.val ⊆ v i} = C) :
    (∑ i, if P i then (v i).card.choose k else 0)=(m-k).choose k * C:= by
  classical
  let:= Fintype.ofFinite (Places N a m k)
  have e (i):(if P i then (v i).card.choose k else 0) =
      ∑ H:Places N a m k, if P i ∧ H.val ⊆ v i then 1 else 0:= by
    by_cases f:P i
    · rw [ite_eq_left f, indicators,← pick_card]
      exact Nat.card_congr {
        toFun:= fun T => ⟨⟨T.val,Pick.size T,(w i f).sub (Pick.sub T)⟩,f,Pick.sub T⟩
        invFun:= fun T => ⟨T.val.val,mem_powersetCard.mpr ⟨T.property.2,T.val.property.1⟩⟩
        left_inv:= fun _ => rfl
        right_inv:= fun _ => rfl }
    simp [f]
  simp only [e]
  rw [sum_comm]
  simp only [indicators,g,sum_const,smul_eq_mul,card_univ,← Nat.card_eq_fintype_card,places_count n]
lemma raw_fact (len:N=2*(p+t+present c)) (l:k≤p-r) (v:r≤p)
    [Fintype (Deck N c (r+t) t)] :
    (∑ z:Deck N c (r+t) t, (ticks z).card.choose k) =
    (2*(p+t)+present c-k).choose k * entry c (p-k) t r:= by
  have m:N-present c=2*(p+t)+present c:= by omega
  have b:= incidence (k:=k) (a:=0) (m:=2*(p+t)+present c)
    (fun _:Deck N c (r+t) t => True) ticks (by omega)
    (fun z _ => by rw [← m];exact tick_free z) (entry c (p-k) t r)
  simp only [ite_true] at b
  apply b
  intro H
  have l':H.val.card≤p-r:= by rw [H.property.1];exact l
  have e:= count_all len l' v H.property.2
  rw [H.property.1] at e
  rw [← e]
  exact congr_card fun _ => ⟨fun f => tick_occur f.2,fun u => ⟨trivial,tick_sub H.property.2 (by omega) u⟩⟩
lemma mark_fact (len:N=2*(p+t+present c)) (l:k≤p-r) (v:r≤p) (hc:c≠none)
    [Fintype (Deck N c (r+t) t)] :
    (∑ z:Deck N c (r+t) t, if startsClosed (showDeck z) then (ticks z).card.choose k else 0) =
    (2*(p+t)-k).choose k * entry none (p-k) t r:= by
  have j:present c=1:= by cases c with
    | none => exact (hc rfl).elim
    | some _ => rfl
  refine incidence (a:=1) _ ticks (by omega) (tick_closed len hc) _ ?_
  intro H
  have l':H.val.card≤p-r:= by rw [H.property.1];exact l
  have e:= count_marked hc len l' v H.property.2
  rw [H.property.1] at e
  rw [← e]
  exact congr_card fun _ => ⟨fun f => ⟨f.1,tick_occur f.2⟩,fun u => ⟨u.1,tick_sub H.property.2 (by omega) u.2⟩⟩
end Gaps.Patches.Diagram.Twin
