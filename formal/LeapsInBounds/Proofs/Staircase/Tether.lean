module
public import LeapsInBounds.Proofs.Staircase.Shortcuts
/-! Count prescribed disjoint pairs. An outer pair, when present, can be removed first. -/
set_option maxHeartbeats 2000000
@[expose] public section
noncomputable section
namespace Gaps.Patches
open Finset
variable {N r:ℕ} {S H:Levels N} {x y:Fin N} {F:Fin N→Fin N}
abbrev Forced (S H:Levels N) (F:Fin N→Fin N):=
  {f:On S // ∀ i∈H, f.val i = F i}
lemma force_pair (P:On S→Prop) (T:On (Column.rem S x y)→On S)
    (t:∀ g i, (T g).val i=if i=x then y else if i=y then x else g.val i)
    (a:∀ f, P f→f.val x=y)
    (e:∀ g, P (T g) ↔ ∀ i∈H, g.val i=F i) :
    Nat.card {f:On S // P f} = Nat.card (Forced (Column.rem S x y) H F):= by
  let L:Forced (Column.rem S x y) H F→{f:On S // P f}:=
    fun g => ⟨T g.val,(e _).mpr g.property⟩
  have bij:Function.Bijective L:= by
    constructor
    · intro g h b
      apply Subtype.ext
      apply Subtype.ext
      funext i
      by_cases u:i ∈ Column.rem S x y
      · have c:= (Column.mem_rem.mp u).2
        have k:= congrArg (fun s => s.val.val i) b
        simpa only [L,t,ite_eq_right c.1,ite_eq_right c.2] using k
      exact ((g.val.property.2 i).mpr u).trans ((h.val.property.2 i).mpr u).symm
    intro f
    have c:= a f.val f.property
    obtain ⟨g,v⟩:= undo f.val c
    have s:T g=f.val:= by
      apply Subtype.ext
      funext i
      rw [t]
      split
      · rename_i h
        rw [h,c]
      split
      · rename_i h
        rw [h,← c,f.val.property.1.inv]
      exact v _ (by assumption) (by assumption)
    exact ⟨⟨g,(e g).mp (by rw [s];exact f.property)⟩,Subtype.ext s⟩
  exact (Nat.card_congr (Equiv.ofBijective L bij)).symm
lemma Short.forced (u:Short S H F) (w:S.card=2*r) :
    Nat.card (Forced S H F) = catalan (r-H.card):= by
  induction H using Finset.strongInductionOn generalizing S r with
  | _ H ih =>
    by_cases b:H.Nonempty
    · obtain ⟨x,v⟩:= b
      have a:= (u.remove v).2
      have d:= u.gap _ v
      have l:(Column.rem S x (F x)).card=2*(r-1):= by
        rw [Column.rem_card (u.left v) (u.right _ v) d.1.ne,w]
        omega
      rw [← card_erase_add_one v, Nat.add_comm (H.erase x).card,← Nat.sub_sub,
        ← ih _ (erase_ssubset v) a l]
      refine force_pair (fun f:On S => ∀ i∈H, f.val i=F i)
        (attach (u.left v) (u.right _ v) d) (attached _ _ _) (fun _ h => h x v) ?_
      intro g
      constructor
      · intro h i hi
        have k:= (Column.mem_rem.mp (a.left hi)).2
        simpa only [attached,ite_eq_right k.1,ite_eq_right k.2] using h i (mem_of_mem_erase hi)
      intro h i hi
      by_cases k:i=x
      · rw [k,attached,ite_eq_left rfl]
      rw [attached,ite_eq_right k,ite_eq_right (show i≠F x from fun w => u.away x v (w ▸ hi))]
      exact h i (mem_erase.mpr ⟨k,hi⟩)
    have g:= not_nonempty_iff_eq_empty.mp b
    subst H
    rw [card_empty,Nat.sub_zero,← On.card S w]
    exact Nat.card_congr {
      toFun:= Subtype.val
      invFun:= fun f => ⟨f,by simp⟩
      left_inv:= fun _ => rfl
      right_inv:= fun _ => rfl }
lemma Short.around (u:Short (Column.rem S x y) H F)
    (hx:x.val=0) (hy:y.val+1=N) (w:x<y)
    (p:x∈S) (q:y∈S) (k:(Column.rem S x y).card=2*r) :
    Nat.card {f:On S // f.val x=y ∧ ∀ i∈H, f.val i=F i} = catalan (r-H.card):= by
  rw [← u.forced k]
  refine force_pair (fun f:On S => f.val x=y ∧ ∀ i∈H, f.val i=F i)
    (outside hx hy w p q) (outside_at _ _ _ _ _) (fun _ h => h.1) ?_
  intro g
  constructor
  · intro h i hi
    have z:= (Column.mem_rem.mp (u.left hi)).2
    simpa only [outside_at,ite_eq_right z.1,ite_eq_right z.2] using h.2 i hi
  intro h
  refine ⟨by rw [outside_at,ite_eq_left rfl],?_⟩
  intro i hi
  have z:= (Column.mem_rem.mp (u.left hi)).2
  rw [outside_at,ite_eq_right z.1,ite_eq_right z.2,h i hi]
end Gaps.Patches
