module
public import LeapsInBounds.Proofs.Staircase.Tether
/-! Disjoint adjacent pairs in an interval of arbitrary offset. -/
set_option maxHeartbeats 2400000
@[expose] public section
noncomputable section
namespace Gaps.Patches.Diagram.Twin
open Finset
variable {N a l k:ℕ} {H S:Levels N} {x y:Fin N}
def step (x:Fin N):Fin N:= if h:x.val+1<N then ⟨x.val+1,h⟩ else x
lemma step_eq (h:x.val+1<N):(step x).val=x.val+1:= by rw [step,dite_eq_left h]
def Free (a l:ℕ) (H:Levels N):= ∀ x∈H, a≤x.val ∧ x.val+1<a+l ∧ step x∉H
abbrev Places (N a l k:ℕ):= {H:Levels N // H.card=k ∧ Free a l H}
lemma places_add (h:a+l+2 ≤ N) :
    Nat.card (Places N a (l+2) (k+1)) =
      Nat.card (Places N (a+2) l k) + Nat.card (Places N (a+1) (l+1) (k+1)):= by
  classical
  let z:Fin N:= ⟨a,by omega⟩
  have hz:z.val=a:= rfl
  have w:= step_eq (x:=z) (by omega)
  let P:= fun T:Places N a (l+2) (k+1) => z∈T.val
  have g (T:Places N a (l+2) (k+1)) (u:P T) :
      (T.val.erase z).card=k ∧ Free (a+2) l (T.val.erase z):= by
    rw [card_erase_of_mem u,T.property.1]
    refine ⟨rfl,?_⟩
    intro i hi
    obtain ⟨b,d⟩:= mem_erase.mp hi
    obtain ⟨m,n,v⟩:= T.property.2 _ d
    have e:step z≠i:= fun t => (T.property.2 z u).2.2 (t.symm ▸ d)
    exact ⟨by omega,by omega,fun j => v (mem_of_mem_erase j)⟩
  have s (T:Places N (a+2) l k) :
      (insert z T.val).card=k+1 ∧ Free a (l+2) (insert z T.val):= by
    have u:z∉T.val:= by intro f;have:= T.property.2 z f;omega
    rw [card_insert_of_notMem u,T.property.1]
    refine ⟨rfl,?_⟩
    intro i hi
    rcases mem_insert.mp hi with rfl|d
    · refine ⟨by omega,by omega,?_⟩
      intro j
      rcases mem_insert.mp j with e|e
      · omega
      have:= T.property.2 _ e
      omega
    obtain ⟨m,n,v⟩:= T.property.2 _ d
    have:= step_eq (x:=i) (by omega)
    exact ⟨by omega,by omega,fun j => (mem_insert.mp j).elim (by omega) v⟩
  have b:Nat.card {T // P T} = Nat.card (Places N (a+2) l k):= by
    exact Nat.card_congr {
      toFun:= fun T => ⟨_,g T.val T.property⟩
      invFun:= fun T => ⟨⟨_,s T⟩,mem_insert_self _ _⟩
      left_inv:= fun T => Subtype.ext (Subtype.ext (insert_erase T.property))
      right_inv:= fun T => Subtype.ext (erase_insert (show z∉T.val by
        intro f;have:= T.property.2 z f;omega)) }
  have e:Nat.card {T // ¬ P T} = Nat.card (Places N (a+1) (l+1) (k+1)):= by
    refine Nat.card_congr {
      toFun:= fun T => ⟨T.val.val,T.val.property.1,?_⟩
      invFun:= fun T => ⟨⟨T.val,T.property.1,?_⟩,?_⟩
      left_inv:= fun _ => rfl
      right_inv:= fun _ => rfl }
    · intro i hi
      obtain ⟨m,n,v⟩:= T.val.property.2 _ hi
      have d:i≠z:= fun u => T.property (show z∈T.val.val from u ▸ hi)
      exact ⟨by omega,by omega,v⟩
    · intro i hi
      obtain ⟨m,n,v⟩:= T.property.2 _ hi
      exact ⟨by omega,by omega,v⟩
    · intro u
      have:= T.property.2 z u
      omega
  rw [← b,← e,← Nat.card_sum,Nat.card_congr (Equiv.sumCompl P)]
theorem places_count (h:a+l≤N) :
    Nat.card (Places N a l k)=(l-k).choose k:= by
  induction l using Nat.strong_induction_on generalizing a k with
  | ind l ih =>
    cases k with
    | zero =>
      rw [Nat.choose_zero_right,← show Nat.card Unit=1 from Nat.card_unique]
      exact Nat.card_congr {
        toFun:= fun _ => ()
        invFun:= fun _ => ⟨∅,rfl,by simp [Free]⟩
        left_inv:= fun T => Subtype.ext (card_eq_zero.mp T.property.1).symm
        right_inv:= fun _ => rfl }
    | succ k =>
      by_cases v:l<2
      · have ne:IsEmpty (Places N a l (k+1)):= ⟨fun T => by
          obtain ⟨i,hi⟩:= card_pos.mp (show 0<T.val.card by rw [T.property.1];omega)
          have:= T.property.2 _ hi
          omega⟩
        rw [Nat.card_eq_zero.mpr (.inl ne),Nat.choose_eq_zero_of_lt (by omega)]
      obtain ⟨s,rfl⟩:∃ s, l=s+2:= ⟨l-2,by omega⟩
      rw [places_add (by omega),ih s (by omega) (by omega),ih (s+1) (by omega) (by omega)]
      by_cases u:k≤s
      · rw [show s+2-(k+1)=(s-k)+1 by omega,Nat.choose_succ_succ,show s+1-(k+1)=s-k by omega]
      rw [Nat.choose_eq_zero_of_lt (show s-k<k by omega),
        Nat.choose_eq_zero_of_lt (show s+1-(k+1)<k+1 by omega),
        Nat.choose_eq_zero_of_lt (show s+2-(k+1)<k+1 by omega),Nat.add_zero]
def ends (H:Levels N):= H ∪ H.image step
lemma Free.span (b:Free a l H) (g:a+l≤N) (v:x ∈ ends H) :
    a≤x.val ∧ x.val<a+l:= by
  rcases mem_union.mp v with h|h
  · have:= b _ h;omega
  obtain ⟨i,hi,rfl⟩:= mem_image.mp h
  have:= b _ hi
  have:= step_eq (x:=i) (by omega)
  omega
lemma Free.size (b:Free a l H) (g:a+l≤N):(ends H).card=2*H.card:= by
  have d:Disjoint H (H.image step):= by
    apply disjoint_left.mpr
    intro i hi w
    obtain ⟨j,hj,rfl⟩:= mem_image.mp w
    exact (b j hj).2.2 hi
  have e:Set.InjOn (@step N) ↑H:= by
    intro i hi j hj u
    have:= b i hi
    have:= b j hj
    have:= step_eq (x:=i) (by omega)
    have:= step_eq (x:=j) (by omega)
    omega
  rw [ends,card_union_of_disjoint d,card_image_of_injOn e,two_mul]
lemma Free.short (b:Free a l H) (g:a+l≤N) (v:ends H ⊆ S) :
    Short S H step:= by
  refine ⟨fun _ h => v (mem_union_left _ h),fun i h => v (mem_union_right _ (mem_image_of_mem _ h)),
    fun i h => ?_,fun i h => (b i h).2.2⟩
  have:= b _ h
  exact nextOn_of_succ (step_eq (by omega))
end Gaps.Patches.Diagram.Twin
