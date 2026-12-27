module
public import LeapsInBounds.Proofs.Staircase.Frames
/-! Record opening and closing signs and omitted ranks. The reconstruction keeps the ordering information. -/
set_option maxHeartbeats 2400000
@[expose] public section
noncomputable section
namespace Gaps.Patches
open Finset Squares
variable {N:ℕ}
structure Diagram (N:ℕ) where
  M:PM N
  f:Fin N→Fin N
  h:Layer M f
namespace Diagram
variable (d:Diagram N)
def page (b:Bool):Fin N→Fin N:= if b then d.M.val else d.f
lemma mat (b):Matching (d.page b):= by
  cases b
  · exact d.h.mat
  exact d.M.property.1
def red (x:Fin N):Bool:=
  if d.f x=x then true else decide ((d.M.val x < d.f x) ↔ d.M.val (d.f x) < x)
def slot (x:Fin N):= d.page (!d.red x) x
def bridge (x:Fin N):= d.page (d.red x) x
def across (x:Fin N):= d.M.val (d.f x)
lemma within {u:Fin N→Fin N} (h:Matching u) {x y:Fin N}
    (a:x < y) (b:y < u x):x < u y ∧ u y < u x:= by
  have e:u y ≠ u x:= h.inv.injective.ne a.ne'
  have j:u y ≠ x:= fun z => b.ne (by simpa only [h.inv y] using congrArg u z)
  constructor
  · exact lt_of_le_of_ne (le_of_not_gt fun v => h.nest y x v a b) j.symm
  exact lt_of_le_of_ne (le_of_not_gt fun v =>
    h.nest (u x) y (by rwa [h.inv]) b v) e
lemma red_m (x:Fin N):d.red (d.M.val x) = d.red x:= by
  have e:d.f (d.M.val x) = d.M.val x ↔ d.f x=x:= by
    rw [d.h.comm,d.M.property.1.inv.injective.eq_iff]
  by_cases v:d.f x=x
  · simp only [red,ite_eq_left v,ite_eq_left (e.mpr v)]
  have b:= d.h.apart x
  have j:d.M.val (d.f x) ≠ x:= by
    intro q
    have k:= congrArg d.M.val q
    rw [d.M.property.1.inv] at k
    exact b k
  rw [red,red,ite_eq_right (mt e.mp v),ite_eq_right v]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,d.h.comm,d.M.property.1.inv _]
  omega
lemma red_f (x:Fin N):d.red (d.f x) = d.red x:= by
  by_cases v:d.f x=x
  · rw [v]
  rw [red,red,ite_eq_right (mt d.h.mat.inv.injective.eq_iff.mp v),ite_eq_right v]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,d.h.mat.inv _]
  exact iff_comm
lemma red_page (b x):d.red (d.page b x) = d.red x:= by
  cases b
  · exact d.red_f _
  exact d.red_m _
@[simp] lemma red_slot (x):d.red (d.slot x) = d.red x:= d.red_page _ _
@[simp] lemma red_bridge (x):d.red (d.bridge x) = d.red x:= d.red_page _ _
@[simp] lemma red_across (x):d.red (d.across x) = d.red x:=
  (d.red_m _).trans (d.red_f _)
@[simp] lemma slot_slot (x):d.slot (d.slot x) = x:= by
  unfold slot
  rw [red_page,(d.mat _).inv]
@[simp] lemma bridge_bridge (x):d.bridge (d.bridge x) = x:= by
  unfold bridge
  rw [red_page,(d.mat _).inv]
@[simp] lemma bridge_slot (x):d.bridge (d.slot x) = d.across x:= by
  unfold bridge
  rw [red_slot]
  unfold slot
  cases d.red x
  · exact d.h.comm _
  rfl
@[simp] lemma slot_bridge (x):d.slot (d.bridge x) = d.across x:= by
  unfold slot
  rw [red_bridge]
  unfold bridge
  cases d.red x
  · rfl
  exact d.h.comm _
@[simp] lemma across_slot (x):d.across (d.slot x) = d.bridge x:= by
  rw [← bridge_slot,slot_slot]
@[simp] lemma across_bridge (x):d.across (d.bridge x) = d.slot x:= by
  rw [← slot_bridge,bridge_bridge]
@[simp] lemma bridge_across (x):d.bridge (d.across x) = d.slot x:= by
  rw [← bridge_slot,bridge_bridge]
@[simp] lemma slot_across (x):d.slot (d.across x) = d.bridge x:= by
  rw [← slot_bridge,slot_slot]
@[simp] lemma across_across (x):d.across (d.across x) = x:= by
  rw [← bridge_slot,slot_across,bridge_bridge]
lemma single (x:Fin N):d.slot x=x ↔ d.f x=x:= by
  by_cases u:d.f x=x
  · simp [red,slot,page,u]
  unfold slot page
  cases d.red x <;> simp [d.M.property.2,u]
lemma single_red {x:Fin N} (h:d.slot x=x):d.red x=true:= by
  simp [red,(d.single x).mp h]
lemma order (x:Fin N) (openx:x ≤ d.slot x) :
    (d.slot x < d.across x ∧ d.across x ≤ d.bridge x) ∨
    (d.across x ≤ d.bridge x ∧ d.bridge x < x):= by
  by_cases t:d.f x=x
  · have e:d.red x=true:= by simp [red,t]
    have a:= d.M.property.2 x
    simp only [slot,across,bridge,e,page,t,Bool.not_true,ite_true,Bool.false_eq_true,ite_false]
    omega
  have m:= d.M.property.1
  have f:= d.h.mat
  have a:= d.M.property.2 x
  have b:= d.h.apart x
  have w:= d.M.property.2 (d.f x)
  have i:= m.inv.injective.ne t
  have j:d.M.val (d.f x) ≠ x:= by
    intro e
    have k:= congrArg d.M.val e
    rw [m.inv] at k
    exact b k
  have c1:= within m (x:=x) (y:=d.f x)
  have c2:= within m (x:=d.M.val x) (y:=d.f x)
  rw [m.inv] at c2
  have c3:= within f (x:=x) (y:=d.M.val x)
  have c4:= within f (x:=d.f x) (y:=d.M.val x)
  rw [d.h.comm] at c3
  rw [f.inv,d.h.comm] at c4
  have c5:= within m (x:=x) (y:=d.M.val (d.f x))
  have c6:= within m (x:=d.M.val x) (y:=d.M.val (d.f x))
  rw [m.inv] at c5
  rw [m.inv,m.inv] at c6
  have c7:= within f (x:=x) (y:=d.f (d.M.val x))
  have c8:= within f (x:=d.f x) (y:=d.f (d.M.val x))
  rw [f.inv,d.h.comm] at c7
  rw [f.inv,f.inv,d.h.comm] at c8
  cases e:d.red x <;>
    simp only [slot,bridge,page,e,across,Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_false,ite_true] at openx ⊢ <;>
    simp only [red,ite_eq_right t,decide_eq_true_eq,decide_eq_false_iff_not] at e <;> omega
end Diagram
end Gaps.Patches
namespace Gaps.Patches.Diagram
open Finset
variable {N:ℕ} (d:Diagram N) {a b x y:Fin N}
def interior (a x:Fin N):= a<x ∧ x<d.slot a
lemma no_overlap (a:Fin N) (h:a≤d.slot a) :
    d.slot a < d.across a ∨ d.bridge a < a:= by
  rcases d.order a h with u|u
  · exact Or.inl u.1
  exact Or.inr u.2
lemma opens_across (h:a≤d.slot a):d.across a ≤ d.slot (d.across a):= by
  rw [slot_across]
  rcases d.order a h with u|u
  · exact u.2
  exact u.1
lemma local_inside (hx:d.interior a x):d.interior a (d.page (!d.red a) x):=
  within (d.mat _) hx.1 hx.2
lemma trapped (e:a<d.slot a) (u:d.slot a<d.across a) (x:Fin N)
    (hx:d.interior a x ∨ d.interior (d.across a) x) :
    d.interior a (d.page (d.red a) x) ∨ d.interior (d.across a) (d.page (d.red a) x):= by
  let f:= d.page (d.red a)
  have h:Matching f:= d.mat (d.red a)
  have v:d.across a ≤ d.bridge a:= by simpa only [slot_across] using d.opens_across e.le
  have first:f a=d.bridge a:= rfl
  have last:f (d.slot a)=d.across a:= by
    change d.page (d.red a) (d.slot a) = _
    simpa only [bridge,red_slot] using d.bridge_slot a
  simp only [interior,slot_across] at hx ⊢
  have z:a<f x ∧ f x<d.bridge a:= by
    rw [← first]
    exact within h (by omega) (by rw [first];omega)
  have p:f x ≠ d.slot a:= by
    intro m
    have k:x = d.across a:= by rw [← last,← m];exact (h.inv x).symm
    omega
  have q:f x ≠ d.across a:= by
    rw [← last]
    exact h.inv.injective.ne (by omega)
  have w:d.slot a < f x→f x < d.across a→False:= by
    intro b c
    have t:= within h (x:=d.slot a) b (show f x<f (d.slot a) by rwa [last])
    rw [last,h.inv] at t
    omega
  by_cases k:f x < d.slot a
  · exact .inl ⟨z.1,k⟩
  exact .inr ⟨lt_of_le_of_ne (le_of_not_gt (w (lt_of_le_of_ne (le_of_not_gt k) p.symm)))
    q.symm,z.2⟩
lemma bridge_inside (hx:d.interior a x) :
    d.interior a (d.page (d.red a) x) ∨ d.interior (d.across a) (d.page (d.red a) x):= by
  have u:= hx.1.trans hx.2
  rcases d.no_overlap _ u.le with h|h
  · exact d.trapped u h x (.inl hx)
  have l:d.across a < d.slot (d.across a):= lt_of_le_of_ne (d.opens_across u.le)
    (fun e => by have z:= congrArg d.across e;rw [across_across,slot_across,across_bridge] at z;exact u.ne z)
  have p:= d.trapped l (by rw [slot_across,across_across];exact h) x
    (Or.inr (by rw [across_across];exact hx))
  rw [red_across,across_across] at p
  exact p.symm
lemma closed (hx:d.interior a x) (c:Bool) :
    d.interior a (d.page c x) ∨ d.interior (d.across a) (d.page c x):= by
  by_cases p:c=d.red a
  · rw [p]
    exact d.bridge_inside hx
  have e:c=(!d.red a):= by revert p;cases c <;> cases d.red a <;> decide
  rw [e]
  exact .inl (d.local_inside hx)
lemma slots (hx:d.interior a x):d.interior a (d.slot x):= by
  by_cases e:d.red x=d.red a
  · unfold slot
    rw [e]
    exact d.local_inside hx
  rcases d.closed hx (!d.red x) with k|k
  · exact k
  change d.interior (d.across a) (d.slot x) at k
  have rel:d.red x=(!d.red a):= by revert e;cases d.red x <;> cases d.red a <;> decide
  have b:d.interior a (d.bridge x):= by
    unfold bridge
    rw [rel]
    exact d.local_inside hx
  have c:d.interior (d.across a) (d.across x):= by
    have t:= d.local_inside k
    rw [red_across,← rel,← d.red_slot x] at t
    change d.interior (d.across a) (d.bridge (d.slot x)) at t
    rwa [bridge_slot] at t
  have v:= d.no_overlap _ (hx.1.trans hx.2).le
  simp only [interior,slot_across] at hx k b c
  exfalso
  rcases le_total x (d.slot x) with u|u
  · have j:= d.order _ u
    omega
  have j:= d.order (d.slot x) (by rwa [slot_slot])
  rw [slot_slot,across_slot,bridge_slot] at j
  omega
lemma other_in (hx:d.interior a x) :
    d.interior a (d.across x) ∨ d.interior (d.across a) (d.across x):= by
  have t:= d.closed (d.slots hx) (d.red (d.slot x))
  change d.interior a (d.bridge (d.slot x)) ∨ d.interior (d.across a) (d.bridge (d.slot x)) at t
  rwa [bridge_slot] at t
def start (x:Fin N):= x ≤ d.slot x
instance (x:Fin N):Decidable (d.start x):= by unfold start; infer_instance
def key (x:Fin N):= min x (d.across x)
def first:= univ.filter (fun x => x < d.slot x ∧ x < d.across x)
def singles:= univ.filter (fun x => d.slot x=x ∧ x<d.across x)
def number (x:Fin N):= (d.first.filter fun i => i ≤ x).card
def label (x:Fin N):= d.number (d.key x)
@[simp] lemma key_across (x):d.key (d.across x) = d.key x:= by simp [key,min_comm]
@[simp] lemma label_across (x):d.label (d.across x) = d.label x:= by simp [label]
@[simp] lemma mem_first (x):x ∈ d.first ↔ x<d.slot x ∧ x<d.across x:= by simp [first]
@[simp] lemma mem_single (x):x ∈ d.singles ↔ d.slot x=x ∧ x<d.across x:= by simp [singles]
lemma companion (hx:d.start x):d.start (d.across x):= d.opens_across hx
lemma starts_first (h:a<d.slot a):d.key a ∈ d.first:= by
  rcases d.order _ h.le with p|p
  · rw [key,min_eq_left (by omega),mem_first]
    exact ⟨h,by omega⟩
  rw [key,min_eq_right (by omega),mem_first,slot_across,across_across]
  have j:d.across a ≠ d.bridge a:= by
    intro e
    have i:= congrArg d.across e
    rw [across_across,across_bridge] at i
    exact h.ne i
  constructor <;> omega
lemma starts_key (h:a∈d.first):d.key a=a:= min_eq_left ((d.mem_first a).mp h).2.le
lemma number_pos (h:x∈d.first):1 ≤ d.number x:=
  card_pos.mpr ⟨x,mem_filter.mpr ⟨h,le_rfl⟩⟩
lemma number_le (x):d.number x ≤ d.first.card:= card_le_card (filter_subset _ _)
lemma number_lt (h:x<y) (e:y∈d.first):d.number x < d.number y:= by
  refine card_lt_card ⟨?_,?_⟩
  · exact fun a m => mem_filter.mpr ⟨(mem_filter.mp m).1,(mem_filter.mp m).2.trans h.le⟩
  exact fun sub => h.not_ge (mem_filter.mp (sub (mem_filter.mpr ⟨e,le_rfl⟩))).2
lemma number_inj (a:x∈d.first) (b:y∈d.first) (h:d.number x=d.number y):x=y:= by
  rcases lt_trichotomy x y with l|e|l
  · exact ((d.number_lt l b).ne h).elim
  · exact e
  exact ((d.number_lt l a).ne' h).elim
lemma key_lt (h:d.interior a x):d.key a < d.key x:= by
  apply lt_min
  · exact (min_le_left _ _).trans_lt h.1
  rcases d.other_in h with e|e
  · exact (min_le_left _ _).trans_lt e.1
  exact (min_le_right _ _).trans_lt e.1
lemma below (h:d.interior a x) (u:x<d.slot x):d.label a < d.label x:=
  d.number_lt (d.key_lt h) (d.starts_first u)
def active (x:Fin N):= univ.filter fun a => a<x ∧ x≤d.slot a
def tag (x:Fin N):= (d.active x).sup d.label
@[simp] lemma pending (a x):a∈d.active x ↔ a<x ∧ x≤d.slot a:= by simp [active]
lemma onStack (h:a∈d.active x):a<d.slot a:=
  ((d.pending _ _).mp h).1.trans_le ((d.pending _ _).mp h).2
lemma holds (h:a∈d.active x):d.label a ≤ d.tag x:= le_sup h
lemma tagged (x):d.tag x ≤ d.first.card:= Finset.sup_le fun _ _ => d.number_le _
lemma older (ha:a∈d.active x) (hb:b∈d.active x) (e:a<b):d.label a < d.label b:=
  d.below ⟨e,((d.pending _ _).mp hb).1.trans_le ((d.pending _ _).mp ha).2⟩ (d.onStack hb)
lemma active_inside (hx:d.start x) (h:a∈d.active x):d.interior a x:= by
  obtain ⟨u,v⟩:= (d.pending _ _).mp h
  refine ⟨u,lt_of_le_of_ne v ?_⟩
  intro e
  have p:x≤d.slot x:= hx
  rw [e,slot_slot] at p
  omega
lemma under (u:x<d.slot x):d.tag x < d.label x:= by
  have one:1 ≤ d.label x:= d.number_pos (d.starts_first u)
  have down:d.tag x ≤ d.label x - 1:=
    Finset.sup_le fun i h => Nat.le_sub_one_of_lt (d.below (d.active_inside u.le h) u)
  omega
lemma closes (u:x<d.slot x):d.tag (d.slot x) = d.label x:= by
  have hx:x ∈ d.active (d.slot x):= (d.pending _ _).mpr ⟨u,le_rfl⟩
  refine le_antisymm (Finset.sup_le ?_) (d.holds hx)
  intro a ha
  rcases lt_trichotomy a x with e|e|e
  · exact (d.older ha hx e).le
  · rw [e]
  have v:= (d.pending _ _).mp ha
  have t:= d.slots (a:=x) (x:=a) ⟨e,v.1⟩
  exact (v.2.not_gt t.2).elim
lemma transport (u:d.start x):d.tag x ≤ d.tag (d.across x):= by
  refine Finset.sup_le ?_
  intro a ha
  rcases d.other_in (d.active_inside u ha) with t|t
  · exact d.holds ((d.pending _ _).mpr ⟨t.1,t.2.le⟩)
  rw [← d.label_across a]
  exact d.holds ((d.pending _ _).mpr ⟨t.1,t.2.le⟩)
lemma same (u:d.start x):d.tag x = d.tag (d.across x):= by
  have a:= d.transport (d.companion u)
  rw [across_across] at a
  exact le_antisymm (d.transport u) a
def edge (x:Fin N):= if d.start x then d.red x else !d.red x
lemma same_label (ha:a<d.slot a) (hb:b<d.slot b) (h:d.label a=d.label b) :
    b=a ∨ b=d.across a:= by
  have t:= d.number_inj (d.starts_first ha) (d.starts_first hb) h
  unfold key at t
  rcases min_choice a (d.across a) with ea|ea <;>
    rcases min_choice b (d.across b) with eb|eb <;> rw [ea,eb] at t
  · exact .inl t.symm
  · exact .inr (by rw [t,across_across])
  · exact .inr t.symm
  exact .inl (Function.Involutive.injective (f:=d.across) d.across_across t.symm)
lemma owner (h:0 < d.tag x):∃ a∈d.active x, d.label a=d.tag x:= by
  have q:(d.active x).Nonempty:= by
    by_contra t
    simp [tag,not_nonempty_iff_eq_empty.mp t] at h
  obtain ⟨a,ha,e⟩:= exists_mem_eq_sup _ q d.label
  exact ⟨a,ha,e.symm⟩
lemma home (h:d.slot x<x):d.tag x=d.label (d.slot x):= by
  simpa only [slot_slot] using d.closes (x:=d.slot x) (by rwa [slot_slot])
lemma mark_pos (h:d.slot x<x):0<d.tag x:= by
  rw [d.home h]
  exact d.number_pos (d.starts_first (by rwa [slot_slot]))
lemma replay (h:d.slot x<x) (e:d.tag y=d.tag x) :
    (d.slot x<y ∧ y≤x) ∨ (d.bridge x<y ∧ y≤d.across x):= by
  obtain ⟨a,ha,v⟩:= d.owner (x:=y) (e.symm ▸ d.mark_pos h)
  have u:d.label (d.slot x) = d.label a:= by rw [v,e,d.home h]
  have t:= (d.pending _ _).mp ha
  rcases d.same_label (by rwa [slot_slot]) (d.onStack ha) u with c|c
  · left
    simpa only [c,slot_slot] using t
  right
  simpa only [c,across_slot,slot_bridge] using t
lemma exact_end (h:d.slot x<x) (j:d.across x<x) (e:d.tag y=d.tag x):y ≤ x:= by
  rcases d.replay h e with t|t
  · exact t.2
  exact t.2.trans j.le
lemma before (h:d.slot x<x) (i:d.tag y=d.tag x) (a:y<x)
    (e:x<d.across x):d.interior (d.slot x) y:= by
  rcases d.replay h i with t|t
  · exact ⟨t.1,by rwa [slot_slot]⟩
  have v:= d.no_overlap (d.slot x) (by rw [slot_slot];exact h.le)
  rw [slot_slot,across_slot,bridge_slot] at v
  exfalso
  omega
@[simp] lemma start_across (x):d.start (d.across x) ↔ d.start x:=
  ⟨fun h => by simpa only [across_across] using d.companion h,d.companion⟩
@[simp] lemma end_across (x):d.slot (d.across x) < d.across x ↔ d.slot x < x:= by
  simpa only [start,not_le] using not_congr (d.start_across x)
@[simp] lemma edge_across (x):d.edge (d.across x)=d.edge x:= by simp [edge]
@[simp] lemma tag_across (x):d.tag (d.across x)=d.tag x:= by
  rcases le_or_gt x (d.slot x) with u|u
  · exact (d.same u).symm
  rw [d.home ((d.end_across _).mpr u),d.home u,← d.label_across (d.slot x),
    across_slot,slot_across]
lemma moved (x):d.across x≠x:= by
  intro e
  have t:= congrArg d.M.val e
  unfold across at t
  rw [d.M.property.1.inv] at t
  exact d.h.apart x t
lemma clear (_a:d.start x) (l:x<y) (e:d.tag x=d.tag y):d.slot x < y:= by
  by_contra k
  have h:x ∈ d.active y:= (d.pending _ _).mpr ⟨l,le_of_not_gt k⟩
  exact (d.under (d.onStack h)).not_ge ((d.holds h).trans_eq e.symm)
lemma uncross (e:d.tag x=d.tag y) (c:d.edge x = d.edge y)
    (l:d.across x<y) (m:y<x) (r:x<d.across y):False:= by
  have hx:d.start x:= by
    by_contra k
    exact r.not_ge (d.exact_end (lt_of_not_ge k) (l.trans m) ((d.tag_across y).trans e.symm))
  have small:= d.clear (d.companion hx) l ((d.tag_across x).trans e)
  rw [slot_across] at small
  rcases le_or_gt y (d.slot y) with u|u
  · rw [edge,edge,ite_eq_left hx,ite_eq_left (show d.start y from u)] at c
    have a:= d.companion (x:=y) u
    have b:x<d.bridge y:= r.trans_le (by simpa only [start,slot_across] using a)
    unfold bridge at small b
    rw [← c] at b
    exact (d.mat _).nest x y small m b
  rw [edge,edge,ite_eq_left hx,ite_eq_right (show ¬d.start y from not_le.mpr u)] at c
  have z:= d.before u ((d.tag_across x).trans e) l (m.trans r)
  have w:= (d.local_inside z).2
  rw [slot_slot,red_slot,← c,← d.red_across x] at w
  change d.bridge (d.across x)<y at w
  rw [bridge_across] at w
  exact m.not_ge ((show x ≤ d.slot x from hx).trans w.le)
section
structure Sign where
  tone:Bool
  token:Bool
  one:Bool
  left:Bool
deriving DecidableEq
def tick (x:Fin N):Sign:= ⟨d.red x,decide (d.start x),decide (d.slot x=x),decide (x<d.across x)⟩
lemma bridge_dir (x):x<d.bridge x ↔ x<d.across x:= by
  rcases le_total x (d.slot x) with u|u
  · have t:= d.order _ u
    omega
  have t:= d.order (d.slot x) (by rwa [slot_slot])
  rw [slot_slot,across_slot,bridge_slot] at t
  omega
lemma clock (x):x ≤ d.bridge x ↔ x < d.bridge x:= by
  have h:d.bridge x ≠ x:= by
    by_cases u:d.f x=x
    · rw [bridge,d.single_red ((d.single x).mpr u)]
      exact d.M.property.2 x
    unfold bridge
    cases d.red x
    · exact u
    exact d.M.property.2 x
  omega
lemma local_rule (x) (c:Bool):d.page c x =
    if c=d.red x then d.bridge x else d.slot x:= by
  unfold bridge slot
  cases c <;> cases d.red x <;> rfl
lemma read_open (x) (c:Bool):x<d.page c x ↔
    (if c=(d.tick x).tone then (d.tick x).left=true
      else (d.tick x).token=true ∧ (d.tick x).one=false):= by
  rw [local_rule]
  simp only [tick,start,decide_eq_true_eq,decide_eq_false_iff_not]
  split <;> [exact d.bridge_dir x;omega]
lemma read_late (x) (c:Bool):x≤d.page c x ↔
    (if c=(d.tick x).tone then (d.tick x).left=true else (d.tick x).token=true):= by
  rw [local_rule]
  simp only [tick,start,decide_eq_true_eq]
  split <;> [exact (d.clock x).trans (d.bridge_dir x);rfl]
lemma marked (x):x∈d.first ↔
    (d.tick x).token=true ∧ (d.tick x).one=false ∧ (d.tick x).left=true:= by
  simp only [mem_first,tick,start,decide_eq_true_eq,decide_eq_false_iff_not]
  omega
omit d in
lemma agree {f g:Fin N→Fin N} (u:Matching f) (v:Matching g)
    (i:ℕ)
    (p:∀ x:Fin N, x.val < i→(x<f x ↔ x<g x))
    (q:∀ x:Fin N, x.val < i→(x≤f x ↔ x≤g x))
    {y:Fin N} (hy:y.val < i) (h:f y ≤ y):f y=g y:= by
  induction y using WellFoundedLT.induction with
  | ind y ih =>
    have j:g y ≤ y:= le_of_not_gt (fun k => h.not_gt ((p _ hy).mpr k))
    rcases h.eq_or_lt with h|h
    · exact h.trans (le_antisymm ((q _ hy).mp h.ge) j)
    have z:g y < y:= lt_of_not_ge (fun k => h.not_ge ((q _ hy).mpr k))
    rcases lt_trichotomy (f y) (g y) with a|a|a
    · have m:g y < f (g y):= (p _ (by omega)).mpr (by rw [v.inv];exact z)
      have w:= within u (x:=f y) a (by rwa [u.inv])
      rw [u.inv] at w
      have k:= ih (f (g y)) w.2 (by omega) (by rw [u.inv];exact m.le)
      rw [u.inv] at k
      exact (w.2.ne (v.inv.injective k.symm)).elim
    · exact a
    have m:f y < g (f y):= (p _ (by omega)).mp (by rw [u.inv];exact h)
    have w:= within v (x:=g y) a (by rwa [v.inv])
    rw [v.inv] at w
    have k:f (g (f y)) ≤ g (f y):=
      le_of_not_gt (fun t => m.not_ge (by simpa only [v.inv _] using ((p _ (by omega)).mp t).le))
    have b:= ih (g (f y)) w.2 (by omega) k
    rw [v.inv] at b
    exact (w.2.ne (u.inv.injective b)).elim
variable {d} {e:Diagram N} {i:ℕ}
def Common (d e:Diagram N) (i:ℕ):= ∀ y:Fin N, y.val < i→d.tick y = e.tick y
lemma Common.symm (h:Common d e i):Common e d i:= fun y hy => (h y hy).symm
lemma Common.at_page (h:Common d e i) (hx:x.val < i)
    (c:Bool) (v:d.page c x ≤ x):d.page c x=e.page c x:= by
  apply agree (d.mat c) (e.mat c) i _ _ hx v
  · intro y t
    rw [read_open,read_open,h y t]
  intro y t
  rw [read_late,read_late,h y t]
lemma Common.at_slot (h:Common d e i) (hx:x.val < i)
    (v:d.slot x≤x):d.slot x=e.slot x:= by
  have r:d.red x=e.red x:= congrArg Sign.tone (h x hx)
  unfold slot
  rw [h.at_page hx _ v,r]
lemma Common.active_sub (h:Common d e i) (hx:x.val ≤ i) :
    d.active x ⊆ e.active x:= by
  intro a ha
  obtain ⟨p,u⟩:= (d.pending _ _).mp ha
  rw [pending]
  refine ⟨p,le_of_not_gt ?_⟩
  intro k
  have z:e.slot a≤a:= by
    by_contra j
    have q:= h.symm.at_slot (x:=e.slot a) (by omega)
      (by rw [slot_slot];omega)
    rw [slot_slot] at q
    have y:= congrArg d.slot q
    rw [slot_slot] at y
    omega
  have t:= h.symm.at_slot (x:=a) (by omega) z
  omega
lemma Common.stack (h:Common d e i) (hx:x.val ≤ i):d.active x=e.active x:=
  Subset.antisymm (h.active_sub hx) (h.symm.active_sub hx)
lemma Common.key_at (h:Common d e i) (hx:x.val < i) (s:x<d.slot x) :
    d.key x=e.key x:= by
  have t:= h x hx
  have l:(x<d.across x) ↔ x<e.across x:= by
    simpa only [tick,decide_eq_decide] using congrArg Sign.left t
  by_cases u:x<d.across x
  · rw [key,key,min_eq_left u.le,min_eq_left (l.mp u).le]
  have a:d.bridge x<x:= by
    rcases d.order x s.le with j|j
    · omega
    exact j.2
  have b:d.slot (d.bridge x) ≤ d.bridge x:= by
    rw [slot_bridge]
    simpa only [start,slot_across] using d.companion (x:=x) s.le
  have eq:d.bridge x=e.bridge x:= by
    unfold bridge
    have r:d.red x=e.red x:= congrArg Sign.tone t
    rw [h.at_page hx _ a.le,r]
  have w:= h.at_slot (x:=d.bridge x) (by omega) b
  rw [slot_bridge,eq,slot_bridge] at w
  rw [key,key,w]
lemma Common.label_at (h:Common d e i) (hx:x.val < i) (s:x<d.slot x) :
    d.label x=e.label x:= by
  have eq:= h.key_at hx s
  rw [label,label,← eq,number,number]
  have w:d.first.filter (fun a => a ≤ d.key x) =
      e.first.filter (fun a => a ≤ d.key x):= by
    ext y
    simp only [mem_filter]
    by_cases b:y≤d.key x
    · have u:y≤x:= b.trans (min_le_left _ _)
      rw [marked,marked,h y (by omega)]
    exact ⟨fun z => False.elim (b z.2),fun z => False.elim (b z.2)⟩
  rw [w]
lemma Common.at_tag (h:Common d e i) (hx:x.val ≤ i) :
    d.tag x=e.tag x:= by
  rw [tag,tag,← h.stack hx]
  refine Finset.sup_congr rfl ?_
  intro y hy
  have m:= ((d.pending _ _).mp hy).1
  exact h.label_at (by omega) (d.onStack hy)
lemma by_ticks (h:Common d e N):d=e:= by
  have g (c:Bool):d.page c = e.page c:= by
    funext x
    rcases le_total (d.page c x) x with a|a
    · exact h.at_page x.isLt c a
    have t:= h.at_page (d.page c x).isLt c (by rw [(d.mat c).inv];exact a)
    rw [(d.mat c).inv] at t
    exact ((congrArg (e.page c) t).trans ((e.mat c).inv _)).symm
  have j:d.M=e.M:= Subtype.ext (g true)
  have k:d.f=e.f:= g false
  cases d
  cases e
  congr
end
section
def chunk (k:ℕ):= univ.filter fun x => d.tag x=k
@[simp] lemma chunk_mem (x k):x ∈ d.chunk k ↔ d.tag x=k:= by simp [chunk]
abbrev Report:= ℕ→Option Sign
def write {t:ℕ} (v:Fin t→Sign) (j:ℕ):= if h:j<t then some (v ⟨j,h⟩) else none
def record (k:ℕ):Report:= write (d.tick ∘ On.enum (d.chunk k))
omit d in
lemma prior (F:Finset (Fin N)) (i:Fin F.card) :
    (F.filter fun x => x<On.enum F i).card = i.val:= by
  have e:(Iio i).image (On.enum F) = F.filter fun x => x<On.enum F i:= by
    ext x
    constructor
    · intro a
      obtain ⟨j,hj,rfl⟩:= mem_image.mp a
      exact mem_filter.mpr ⟨On.mem _ _ ,On.strict F (mem_Iio.mp hj)⟩
    intro a
    obtain ⟨j,rfl⟩:= On.onto F (mem_filter.mp a).1
    exact mem_image.mpr ⟨j,mem_Iio.mpr ((On.strict F).lt_iff_lt.mp (mem_filter.mp a).2),rfl⟩
  rw [← e,card_image_of_injective _ (On.strict F).injective,Fin.card_Iio]
lemma read_record (x:Fin N) :
    d.record (d.tag x) ((d.chunk (d.tag x)).filter fun y => y<x).card = some (d.tick x):= by
  let k:= d.tag x
  have h:x ∈ d.chunk k:= (d.chunk_mem _ k).mpr rfl
  obtain ⟨j,hj⟩:= On.onto _ h
  have e:= prior (d.chunk k) j
  rw [hj] at e
  change d.record k ((d.chunk k).filter fun y => y<x).card = _
  rw [e,record,write,dite_eq_left j.isLt]
  exact congrArg some (congrArg d.tick hj)
lemma realize {k:ℕ} (h:0<k) (u:k≤d.first.card) :
    ∃ a∈d.first, d.number a=k:= by
  let j:Fin d.first.card:= ⟨k-1,by omega⟩
  let a:= On.enum d.first j
  have ha:= On.mem d.first j
  refine ⟨a,ha,?_⟩
  have t:d.first.filter (fun b => b≤a) = insert a (d.first.filter fun b => b<a):= by
    ext b
    simp only [mem_filter,mem_insert]
    constructor
    · rintro ⟨hb,l⟩
      exact l.eq_or_lt.imp_right (fun v => ⟨hb,v⟩)
    rintro (rfl|⟨hb,l⟩)
    · exact ⟨ha,le_rfl⟩
    exact ⟨hb,l.le⟩
  rw [number,t,card_insert_of_notMem (by simp),prior d.first j]
  exact Nat.sub_add_cancel h
variable {d} {e:Diagram N} {k:ℕ}
def Before (d e:Diagram N) (k:ℕ):= ∀ j<k, d.record j=e.record j
lemma Before.extend (h:Before d e k) (t:d.record k=e.record k):Before d e (k+1):= by
  intro j hj
  rcases (Nat.le_of_lt_succ hj).eq_or_lt with e|e
  · rw [e,t]
  exact h _ e
lemma Before.equal (h:Before d e k) {i:ℕ}
    (small:∀ y:Fin N, y.val < i→d.tag y<k):Common d e i:= by
  intro x
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    intro u
    have p:Common d e x.val:= fun y v => ih y v (v.trans u)
    have a:= p.at_tag (x:=x) le_rfl
    have z:(d.chunk (d.tag x)).filter (fun y => y<x) =
        (e.chunk (e.tag x)).filter (fun y => y<x):= by
      ext y
      simp only [mem_filter,chunk_mem,a]
      by_cases v:y<x
      · rw [p.at_tag v.le]
      simp [v]
    have w:= d.read_record x
    rw [z,h _ (small x u),a,e.read_record] at w
    exact (Option.some.inj w).symm
lemma Before.inject (h:Before d e (d.first.card+1)):d=e:=
  by_ticks (h.equal fun x _ => Nat.lt_succ_of_le (d.tagged x))
lemma Before.first (h:Before d e k) (u:x∈d.first) (t:d.number x=k) :
    x∈e.first ∧ e.number x=k ∧ d.red x=e.red x:= by
  have p:Common d e (x.val+1):= by
    apply h.equal
    intro y hy
    by_cases v:0 < d.tag y
    · obtain ⟨a,ha,he⟩:= d.owner v
      have w:d.key a<x:= (min_le_left _ _).trans_lt
        ((((d.pending _ _).mp ha).1).trans_le (show y≤x by omega))
      rw [← he,← t]
      exact d.number_lt w u
    have:= d.number_pos u
    omega
  have r:= p x (by omega)
  have w:d.first.filter (fun a => a≤x) = e.first.filter (fun a => a≤x):= by
    ext a
    by_cases b:a≤x
    · simp only [mem_filter,marked,p a (by omega)]
    simp [b]
  refine ⟨by rwa [e.marked,← r,← d.marked],?_,congrArg Sign.tone r⟩
  rw [← t,number,number,w]
end
section
abbrev Hue:= Option Bool
def present:Hue→ℕ
  | none => 0
  | some _ => 1
def hot (c:Hue):= if c=some true then 1 else 0
def cool (c:Hue):= if c=some false then 1 else 0
lemma both (c:Hue):hot c + cool c = present c:= by
  rcases c with _|(_|_) <;> rfl
def Front (k:ℕ) (c:Hue):Prop:=
  (k=0 ∧ c=none) ∨ (∃ a∈d.first, d.number a=k ∧ c=some (!d.red a))
variable {d} {e:Diagram N} {k:ℕ} {c:Hue}
lemma Front.change (f:d.Front k c) (h:Before d e k):e.Front k c:= by
  rcases f with w|⟨a,u,v,r⟩
  · exact .inl w
  obtain ⟨s,t,p⟩:= h.first u v
  exact .inr ⟨a,s,t,by rwa [← p]⟩
def endSite (d:Diagram N) (x:Fin N):= ¬d.start x ∧ d.across x < x
instance (d:Diagram N) (x):Decidable (d.endSite x):= by unfold endSite;infer_instance
lemma endSite.mono (u:d.endSite x) (e:d.tag y=d.tag x):y≤x:=
  d.exact_end (lt_of_not_ge u.1) u.2 e
lemma tail_end (u:x∈d.first) :
    d.tag (d.bridge x)=d.number x ∧ d.endSite (d.bridge x) ∧
      d.edge (d.bridge x)=(!d.red x):= by
  have a:= (d.mem_first x).mp u
  have z:= d.order x a.1.le
  have r:d.across x ≠ d.bridge x:= by
    intro h
    have b:= congrArg d.across h
    rw [across_across,across_bridge] at b
    exact a.1.ne b
  rw [← across_slot,tag_across,d.closes a.1,label,d.starts_key u,across_slot]
  have t:¬d.start (d.bridge x):= by
    rw [start,slot_bridge]
    omega
  refine ⟨rfl,⟨t,by rw [across_bridge];omega⟩,?_⟩
  rw [edge,ite_eq_right t,red_bridge]
lemma Front.empty (h:d.Front k c) (t:d.tag x=k) (u:d.endSite x):c≠none:= by
  have:= d.mark_pos (x:=x) (lt_of_not_ge u.1)
  rcases h with ⟨rfl,_⟩|⟨_,_,_,rfl⟩
  · omega
  simp
lemma Front.last (h:d.Front k c) (v:c≠none) :
    ∃ x, d.tag x=k ∧ d.endSite x ∧ c=some (d.edge x):= by
  rcases h with w|⟨a,u,v',r⟩
  · exact (v w.2).elim
  have p:= tail_end u
  exact ⟨_,p.1.trans v',p.2.1,by rwa [p.2.2]⟩
lemma Front.color (h:d.Front k c) (t:d.tag x=k) (u:d.endSite x) :
    c=some (d.edge x):= by
  obtain ⟨y,hy,v,r⟩:= h.last (h.empty t u)
  have z:= le_antisymm (v.mono (t.trans hy.symm)) (u.mono (hy.trans t.symm))
  rwa [z]
lemma front_token (x:Fin N):d.start x ↔ ¬d.endSite x ∧ ¬d.endSite (d.across x):= by
  rw [endSite,endSite,start_across,across_across]
  have:= d.moved x
  by_cases w:d.start x
  · simp [w]
  constructor
  · exact fun u => (w u).elim
  rintro ⟨h,g⟩
  exact (this (le_antisymm (le_of_not_gt fun v => g ⟨w,v⟩) (le_of_not_gt fun v => h ⟨w,v⟩))).elim
end
omit d in
lemma doubled (D:Finset (Fin N)) (f:Fin N→Fin N) (h:Function.Involutive f)
    (u:∀ x∈D, f x≠x) (v:∀ x∈D, f x∈D) :
    D.card=2*(D.filter fun x => x<f x).card:= by
  let F:= D.filter fun x => x<f x
  have p:D = F ∪ F.image f:= by
    ext x
    constructor
    · intro w
      rcases lt_or_gt_of_ne (u x w) with r|r
      · exact mem_union.mpr (.inr (mem_image.mpr ⟨f x,mem_filter.mpr ⟨v _ w,by rwa [h]⟩, h x⟩))
      exact mem_union.mpr (.inl (mem_filter.mpr ⟨w,r⟩))
    intro a
    rcases mem_union.mp a with w|w
    · exact (mem_filter.mp w).1
    obtain ⟨y,hy,rfl⟩:= mem_image.mp w
    exact v _ (mem_filter.mp hy).1
  have e:Disjoint F (F.image f):= by
    apply disjoint_left.mpr
    intro x hx b
    obtain ⟨y,hy,rfl⟩:= mem_image.mp b
    exact (mem_filter.mp hy).2.not_gt (by simpa only [h y] using (mem_filter.mp hx).2)
  exact (congrArg card p).trans (by rw [card_union_of_disjoint e,
    card_image_of_injective _ h.injective,two_mul])
@[simp] lemma eq_single_across (x):d.slot (d.across x)=d.across x ↔ d.slot x=x:= by
  rw [← (show Function.Involutive d.across from d.across_across).injective.eq_iff
    (a:=d.slot (d.across x)) (b:=d.across x),slot_across,across_bridge,across_across]
lemma wide_across (x):d.across x < d.slot (d.across x) ↔ x<d.slot x:= by
  rw [lt_iff_le_and_ne,lt_iff_le_and_ne,ne_comm,ne_comm (a:=x) (b:=d.slot x)]
  simp only [ne_eq,d.eq_single_across]
  exact and_congr_left' (d.start_across x)
lemma singles_eq_skip:d.singles=Squares.skip d.M d.f:= by
  ext x
  rw [mem_single,single,Squares.skip,mem_filter,opens]
  unfold across
  constructor
  · rintro ⟨a,b⟩
    exact ⟨by rwa [a] at b,a⟩
  rintro ⟨a,b⟩
  exact ⟨b,by rwa [b]⟩
lemma length:N=4*d.first.card + 2*d.singles.card:= by
  let D:= univ.filter (fun x => d.slot x ≠ x)
  let A:= univ.filter (fun x => x<d.slot x)
  have eq:(D.filter (fun x => x<d.slot x)) = A:= by
    ext x
    simp only [A,D,mem_filter,mem_univ,true_and]
    exact and_iff_right_of_imp fun t => t.ne'
  have u:= doubled D d.slot d.slot_slot (fun x h => (mem_filter.mp h).2)
    (fun x h => mem_filter.mpr ⟨mem_univ _,by rw [slot_slot];exact Ne.symm (mem_filter.mp h).2⟩)
  rw [eq] at u
  have e:A.filter (fun x => x<d.across x) = d.first:= by ext;simp [A]
  have a:= doubled A d.across d.across_across (fun x _ => d.moved x)
    (fun x h => mem_filter.mpr ⟨mem_univ _,(d.wide_across x).mpr (mem_filter.mp h).2⟩)
  rw [e] at a
  have t:= card_filter_add_card_filter_not (s:=univ) (fun x => d.slot x=x)
  have w:(univ.filter fun x => d.slot x=x) = (univ.filter fun x => d.f x=x):= by ext;simp [single]
  rw [w,← d.h.skip_count,← d.singles_eq_skip,card_univ,Fintype.card_fin] at t
  change 2*d.singles.card+D.card=N at t
  omega
def raised (k:ℕ):= d.first.filter fun x => d.tag x=k
def leaves (k:ℕ):= d.singles.filter fun x => d.tag x=k
def warm (k:ℕ):= (d.raised k).filter fun x => d.red x=true
def bottom (k:ℕ):= (d.chunk k).filter fun x => d.endSite x
def colored (k:ℕ):= (d.chunk k).filter fun x => d.edge x=true
def lower (T:Finset (Fin N)):= T.filter fun x => x<d.across x
lemma warm_le (k):(d.warm k).card ≤ (d.raised k).card:= card_le_card (filter_subset _ _)
section
def ends (k:ℕ):= (d.lower (d.chunk k)).filter fun x => ¬d.start x
def mixed (k:ℕ):= (d.ends k).filter fun x => d.edge x=true
lemma mirrored (k:ℕ):d.ends k = (d.bottom k).image d.across:= by
  ext x
  simp only [ends,lower,bottom,mem_filter,chunk_mem,mem_image]
  simp only [endSite]
  constructor
  · rintro ⟨⟨a,b⟩,c⟩
    exact ⟨d.across x,by simp [a,b,c],d.across_across _⟩
  rintro ⟨y,⟨hy,t,u⟩,rfl⟩
  simp [hy,t,u]
lemma partition_at (k:ℕ):d.lower (d.chunk k) = d.raised k ∪ d.leaves k ∪ d.ends k:= by
  ext x
  simp only [raised,leaves,ends,lower,mem_union,mem_filter,mem_single,mem_first,
    chunk_mem]
  simp only [start,not_le]
  by_cases v:d.tag x=k <;> simp [v]
  omega
lemma is_sep (k:ℕ):Disjoint (d.raised k) (d.leaves k) ∧
    Disjoint (d.raised k ∪ d.leaves k) (d.ends k):= by
  simp only [disjoint_left,raised,leaves,ends,mem_filter,mem_first,mem_single,mem_union]
  simp only [start]
  constructor
  · rintro x ⟨⟨a,_⟩,_⟩ ⟨⟨b,_⟩,_⟩
    omega
  rintro x (⟨⟨a,_⟩,_⟩|⟨⟨a,_⟩,_⟩) ⟨_,v⟩ <;> omega
lemma both_sides (k:ℕ) :
    (d.lower (d.chunk k)).card = (d.raised k).card+(d.leaves k).card+(d.ends k).card ∧
    (d.lower (d.colored k)).card = (d.warm k).card+(d.leaves k).card+(d.mixed k).card:= by
  let p:= fun x => d.edge x=true
  have t:(d.raised k).filter p = d.warm k:= by
    ext x
    simp only [warm,mem_filter]
    exact and_congr_right fun h => by
      dsimp only [p]
      rw [edge,ite_eq_left (show d.start x from ((d.mem_first _).mp (mem_filter.mp h).1).1.le)]
  have s:(d.leaves k).filter p = d.leaves k:= by
    refine filter_true_of_mem ?_
    intro x hx
    have z:= ((d.mem_single _).mp (mem_filter.mp hx).1).1
    dsimp only [p]
    rw [edge,ite_eq_left (show d.start x from z.ge),d.single_red z]
  have e:d.lower (d.colored k) = (d.lower (d.chunk k)).filter p:= by
    ext x
    simp [lower,colored,p,and_comm,and_left_comm]
  have r (S T:Finset (Fin N)) (w:Disjoint S T) :
      ((S ∪ T).filter p).card=(S.filter p).card+(T.filter p).card:= by
    rw [filter_union,card_union_of_disjoint (w.mono (filter_subset _ _) (filter_subset _ _))]
  obtain ⟨h,u⟩:= d.is_sep k
  rw [e,d.partition_at,card_union_of_disjoint u,card_union_of_disjoint h,r _ _ u,r _ _ h,t,s]
  exact ⟨rfl,rfl⟩
variable {d} {k:ℕ} {c:Hue}
lemma Front.measure (f:d.Front k c) :
    (d.ends k).card=present c ∧ (d.mixed k).card=hot c:= by
  rw [mixed,mirrored]
  by_cases vc:c=none
  · have w:d.bottom k=∅:= by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact f.empty ((d.chunk_mem _ _).mp (mem_filter.mp hx).1) (mem_filter.mp hx).2 vc
    simp [vc,w,present,hot]
  obtain ⟨x,hx,v,hc⟩:= f.last vc
  have a:d.bottom k={x}:= by
    ext y
    simp only [bottom,mem_filter,chunk_mem,mem_singleton]
    constructor
    · rintro ⟨u,t⟩
      exact le_antisymm (v.mono (u.trans hx.symm)) (t.mono (hx.trans u.symm))
    rintro rfl
    exact ⟨hx,v⟩
  rw [a,hc]
  rw [image_singleton,filter_singleton]
  cases z:d.edge x <;> simp [present,hot,z]
lemma Front.sizes (f:d.Front k c) :
    (d.chunk k).card=2*((d.raised k).card+(d.leaves k).card+present c) ∧
    (d.colored k).card=2*((d.warm k).card+(d.leaves k).card+hot c):= by
  obtain ⟨u,v⟩:= f.measure
  obtain ⟨w,z⟩:= d.both_sides k
  rw [← u,← v,← w,← z]
  constructor
  · exact doubled _ _ d.across_across (fun x _ => d.moved x) fun x h => by simpa using h
  exact doubled _ _ d.across_across (fun x _ => d.moved x) fun x h => by simpa [colored] using h
end
section
def pin (n:ℕ) (c:Hue):= (univ:Finset (Fin n)).filter fun x => c≠none ∧ x.val+1=n
def room (n:ℕ) (c:Hue):= univ \ pin n c
variable {n r s p:ℕ} {c:Hue}
@[simp] lemma pin_mem (x:Fin n):x ∈ pin n c ↔ c≠none ∧ x.val+1=n:= by simp [pin]
lemma pin_single (h:c≠none) (v:0<n):pin n c={⟨n-1,by omega⟩}:= by
  ext x
  rw [pin_mem,mem_singleton,Fin.ext_iff]
  simp only [h,ne_eq,not_false_eq_true,true_and]
  omega
lemma pin_card (u:present c ≤ n):(pin n c).card=present c:= by
  rcases c with _|a
  · simp [pin,present]
  change 1 ≤ n at u
  rw [pin_single (by simp) u,card_singleton,present]
lemma room_card (u:present c ≤ n):(room n c).card = n - present c:= by
  rw [room,card_sdiff_of_subset (subset_univ _),pin_card u,card_univ,Fintype.card_fin]
abbrev Tone (n:ℕ) (c:Hue) (r:ℕ):= Pick (room n c) (2*r+hot c)
def redSet (c:Hue) (S:Finset (Fin n)):= S ∪ (if c=some true then pin n c else ∅)
def blueSet (c:Hue) (S:Finset (Fin n)):= univ \ redSet c S
lemma red_card (u:present c ≤ n) (S:Tone n c r) :
    (redSet c S.val).card=2*(r+hot c):= by
  have h:Disjoint S.val (pin n c):=
    disjoint_left.mpr fun _ hx => (mem_sdiff.mp (Pick.sub S hx)).2
  by_cases e:c=some true
  · subst c
    rw [redSet,ite_eq_left rfl,card_union_of_disjoint h,Pick.size,pin_card u]
    simp only [hot,present,ite_true]
    omega
  rw [redSet,ite_eq_right e,union_empty,Pick.size,hot,ite_eq_right e]
  omega
def eligible (c:Hue) (f:Fin n→Fin n):= (openings f).filter fun i => f i ∉ pin n c
lemma eligible_card (u:present c ≤ n) (S:Tone n c r) (f:On (redSet c S.val)) :
    (eligible c f.val).card=r:= by
  have a:= On.opening_size f (red_card u S)
  by_cases t:c=some true
  · subst c
    let y:Fin n:= ⟨n-1,by change 1≤n at u;omega⟩
    have w:pin n (some true)={y}:= pin_single (by simp) u
    have z:y∈redSet (some true) S.val:= by simp [redSet,w]
    have l:f.val y≠y:= (On.active f).mp z
    have b:f.val y∈openings f.val:= by
      rw [opens,f.property.1.inv]
      have e:y.val=n-1:= rfl
      omega
    have g:eligible (some true) f.val=(openings f.val).erase (f.val y):= by
      ext i
      have h:f.val i=y ↔ i=f.val y:= by
        rw [← f.property.1.inv.injective.eq_iff (a:=f.val i) (b:=y),f.property.1.inv]
      simp [eligible,w,h,and_comm]
    rw [g,card_erase_of_mem b,a]
    rfl
  have j:eligible c f.val = openings f.val:= by
    apply filter_true_of_mem
    intro i hi
    have z:= (On.active f).mpr (opens.mp hi).ne'
    have w:= On.partner f z
    have b:f.val i ∈ S.val:= (mem_union.mp w).elim id (by simp [t])
    exact (mem_sdiff.mp (Pick.sub S b)).2
  rw [j,a,hot,ite_eq_right t,Nat.add_zero]
abbrev Deck (n:ℕ) (c:Hue) (r s:ℕ):= Σ S:Tone n c r,
  (Σ f:On (redSet c S.val), Pick (eligible c f.val) s) × On (blueSet c S.val)
local instance finD {α:Type} [Finite α] {β:α→Type} [h:∀ a, Finite (β a)] :
    Finite (Σ a, β a):= finSigma h
instance finiteDeck (n c r s):Finite (Deck n c r s):= by unfold Deck; infer_instance
def entry (c:Hue) (p s r:ℕ):=
  (2*(p+s)+present c).choose (2*(r+s)+hot c) *
  (catalan (r+s+hot c) * (r+s).choose s * catalan (p-r+cool c))
theorem deck_count (h:n=2*(p+s+present c)) (v:r≤p) :
    Nat.card (Deck n c (r+s) s) = entry c p s r:= by
  have u:present c ≤ n:= by omega
  have b (S:Tone n c (r+s)):(blueSet c S.val).card=2*(p-r+cool c):= by
    rw [blueSet,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,red_card u S]
    have:= both c
    omega
  refine (sigma_const (N:=catalan (r+s+hot c) * (r+s).choose s * catalan (p-r+cool c))
    (β:=fun S:Tone n c (r+s) =>
      (Σ f:On (redSet c S.val), Pick (eligible c f.val) s) × On (blueSet c S.val)) ?_).trans ?_
  · intro S
    have j (f:On (redSet c S.val)):Nat.card (Pick (eligible c f.val) s) = (r+s).choose s:= by
      rw [pick_card,eligible_card u S f]
    rw [Nat.card_prod,On.card _ (b S),sigma_const (β:=fun f:On (redSet c S.val) =>
      Pick (eligible c f.val) s) j,On.card _ (red_card u S)]
  rw [Tone,pick_card,room_card u,entry,show n-present c=2*(p+s)+present c by omega]
end
section
variable {k:ℕ} {c:Hue}
abbrev Pos (d:Diagram N) (k:ℕ):= Fin (d.chunk k).card
def loc (i:d.Pos k):= On.enum (d.chunk k) i
lemma monotone_at (k):StrictMono (d.loc (k:=k)):= On.strict _
@[simp] lemma loc_tag (i:d.Pos k):d.tag (d.loc i)=k:= (d.chunk_mem _ _).mp (On.mem _ _)
lemma peer_mem (i:d.Pos k):d.across (d.loc i)∈d.chunk k:= by simp
def peer (i:d.Pos k):d.Pos k:= (On.onto _ (d.peer_mem i)).choose
@[simp] lemma loc_peer (i:d.Pos k):d.loc (d.peer i) = d.across (d.loc i):=
  (On.onto _ (d.peer_mem i)).choose_spec
@[simp] lemma peer_peer (i:d.Pos k):d.peer (d.peer i)=i:=
  (d.monotone_at k).injective (by rw [loc_peer,loc_peer,across_across])
def color (i:d.Pos k):= d.edge (d.loc i)
@[simp] lemma peer_color (i:d.Pos k):d.color (d.peer i)=d.color i:=
  by rw [color,color,loc_peer,edge_across]
variable {d}
lemma Front.pin (h:d.Front k c) (i:d.Pos k) :
    i∈Diagram.pin (d.chunk k).card c ↔ d.endSite (d.loc i):= by
  rw [pin_mem]
  constructor
  · rintro ⟨u,v⟩
    obtain ⟨x,w,z,_⟩:= h.last u
    obtain ⟨j,rfl⟩:= On.onto _ ((d.chunk_mem x k).mpr w)
    change d.endSite (d.loc j) at z
    have m:i≤j:= (d.monotone_at k).le_iff_le.mp (z.mono (by simp))
    have uj:j.val < (d.chunk k).card:= j.isLt
    have ij:i=j:= le_antisymm m (Fin.le_def.mpr (by omega))
    rwa [ij]
  intro u
  have t:= h.empty (d.loc_tag i) u
  refine ⟨t,?_⟩
  by_contra w
  let j:d.Pos k:= ⟨i.val+1,by omega⟩
  exact ((d.monotone_at k) (show i<j from Nat.lt_succ_self i.val)).not_ge (u.mono (by simp))
lemma Front.ends_in (h:d.Front k c) (i:d.Pos k)
    (u:i∈Diagram.pin (d.chunk k).card c):c=some (d.color i):=
  h.color (d.loc_tag i) ((h.pin i).mp u)
variable (d)
def reds (k:ℕ):= univ.filter fun i:d.Pos k => d.color i=true
def leavesAt (k:ℕ):= univ.filter fun i:d.Pos k => d.loc i∈d.singles
@[simp] lemma reds_mem (i:d.Pos k):i∈d.reds k ↔ d.color i=true:= by simp [reds]
@[simp] lemma leaves_mem (i:d.Pos k):i∈d.leavesAt k ↔ d.loc i∈d.singles:= by simp [leavesAt]
lemma spread (p:Fin N→Prop) [DecidablePred p] (k) :
    (univ.filter fun i:d.Pos k => p (d.loc i)).card = ((d.chunk k).filter p).card:= by
  rw [← card_image_of_injective _ (d.monotone_at k).injective]
  congr 1
  ext x
  simp only [mem_image,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨i,a,rfl⟩
    exact ⟨On.mem _ _,a⟩
  rintro ⟨a,b⟩
  obtain ⟨i,rfl⟩:= On.onto _ a
  exact ⟨i,b,rfl⟩
lemma reds_card (k):(d.reds k).card = (d.colored k).card:= d.spread (fun x => d.edge x=true) k
lemma leaves_card (k):(d.leavesAt k).card = (d.leaves k).card:= by
  rw [leavesAt,d.spread (fun x => x∈d.singles) k]
  congr 1
  ext
  simp [leaves,and_comm]
end
section
variable {k s r:ℕ} {c:Hue}
lemma one_rep (i:d.Pos k):min i (d.peer i)∈d.leavesAt k ↔ d.slot (d.loc i)=d.loc i:= by
  have b:d.peer i≠i:= by
    intro e
    exact d.moved _ ((d.loc_peer i).symm.trans (congrArg d.loc e))
  rcases lt_or_gt_of_ne b with t|t
  · rw [min_eq_right t.le,leaves_mem,mem_single,loc_peer,eq_single_across,across_across]
    exact and_iff_left (by rw [← loc_peer];exact d.monotone_at k t)
  rw [min_eq_left t.le,leaves_mem,mem_single]
  exact and_iff_left (by rw [← loc_peer];exact d.monotone_at k t)
lemma band_on (U:Finset (d.Pos k)) (b:Bool)
    (ok:∀ i, i∈U ↔ d.color i=b) :
    ∃ f:On U, ∀ i, i∈U→f.val i=d.peer i:= by
  let f:= fun i => if i∈U then d.peer i else i
  have onU (i) (h:i∈U):f i=d.peer i:= ite_eq_left h
  have offU (i) (h:i∉U):f i=i:= ite_eq_right h
  have inv:Function.Involutive f:= by
    intro i
    by_cases h:i∈U
    · rw [onU _ h,onU _ ((ok _).mpr (by rw [peer_color];exact (ok i).mp h)),peer_peer]
    rw [offU _ h,offU _ h]
  refine ⟨⟨f,⟨inv,?_⟩,?_⟩,onU⟩
  · intro i j v w z
    by_cases hi:i∈U
    · by_cases hj:j∈U
      · rw [onU _ hi] at v
        rw [onU _ hj] at z
        exact d.uncross (x:=d.loc i) (y:=d.loc j) (by simp)
          (((ok i).mp hi).trans ((ok j).mp hj).symm)
          (by rw [← loc_peer];exact d.monotone_at _ v)
          (d.monotone_at _ w) (by rw [← loc_peer];exact d.monotone_at _ z)
      rw [offU _ hj] at z
      exact w.not_gt z
    rw [offU _ hi] at v
    exact v.not_gt w
  intro i
  refine ⟨?_,offU _⟩
  intro e h
  rw [onU _ h] at e
  exact d.moved _ ((d.loc_peer i).symm.trans (congrArg d.loc e))
variable {d}
lemma Front.subset (h:d.Front k c)
    (er:(d.warm k).card=r) (es:(d.leaves k).card=s) :
    ∃ S:Tone (d.chunk k).card c (r+s), redSet c S.val=d.reds k:= by
  let U:= d.reds k \ Diagram.pin (d.chunk k).card c
  have sep:U⊆room (d.chunk k).card c:= fun _ hu => mem_sdiff.mpr
    ⟨mem_univ _,(mem_sdiff.mp hu).2⟩
  have eq:redSet c U=d.reds k:= by
    ext i
    by_cases t:i∈Diagram.pin (d.chunk k).card c
    · rw [redSet,mem_union,mem_sdiff,d.reds_mem]
      have l:c=some true ↔ d.color i=true:= by rw [h.ends_in i t,Option.some.injEq]
      simp only [t,not_true_eq_false,and_false,false_or]
      split
      · exact iff_of_true t (l.mp (by assumption))
      exact iff_of_false (notMem_empty _) (mt l.mpr (by assumption))
    rw [redSet,mem_union,mem_sdiff]
    split <;> simp only [t,notMem_empty,not_false_eq_true,and_true,or_false]
  have z:(d.reds k).card=2*(r+s+hot c):= by rw [reds_card,h.sizes.2,er,es]
  have p:present c≤(d.chunk k).card:= by rw [h.sizes.1];omega
  have v:U.card=2*(r+s)+hot c:= by
    rw [← eq,redSet] at z
    by_cases a:c=some true
    · have j:Disjoint U (Diagram.pin (d.chunk k).card c):=
        disjoint_left.mpr fun _ hu => (mem_sdiff.mp hu).2
      rw [ite_eq_left a,card_union_of_disjoint j,pin_card p,a] at z
      rw [a]
      simp only [present,hot,ite_true] at z ⊢
      omega
    rw [ite_eq_right a,union_empty,hot,ite_eq_right a] at z
    rw [hot,ite_eq_right a]
    omega
  exact ⟨⟨U,mem_powersetCard.mpr ⟨sep,v⟩⟩,eq⟩
lemma Front.chosen (h:d.Front k c) (U:Finset (d.Pos k)) (f:On U)
    (hit:∀ i, d.color i=true→f.val i=d.peer i) :
    d.leavesAt k ⊆ eligible c f.val:= by
  intro i hi
  obtain ⟨u,v⟩:= (d.mem_single _).mp ((d.leaves_mem i).mp hi)
  have a:d.start (d.loc i):= u.ge
  have b:d.color i=true:= by rw [Diagram.color,edge,ite_eq_left a,d.single_red u]
  rw [eligible,mem_filter,opens,hit i b,h.pin,loc_peer]
  exact ⟨(d.monotone_at _).lt_iff_lt.mp (by rwa [loc_peer]),((front_token _).mp a).2⟩
end
section
variable {n r s k p:ℕ} {c:Hue}
def point (c:Hue) (R L:Finset (Fin n)) (f g:Fin n→Fin n) (i:Fin n):Sign:=
  let b:= decide (i∈R)
  let j:= if i∈R then f i else g i
  let t:= decide (i∉pin n c ∧ j∉pin n c)
  ⟨if t then b else !b,t,decide (min i j∈L),decide (i<j)⟩
def showDeck (D:Deck n c r s):Report:=
  write (point c (redSet c D.1.val) D.2.1.2.val D.2.1.1.val D.2.2.val)
variable {d}
lemma Front.show_point (h:d.Front k c)
    (f g:d.Pos k→d.Pos k)
    (hf:∀ i, i∈d.reds k→f i=d.peer i)
    (hg:∀ i, i∉d.reds k→g i=d.peer i) (i) :
    point c (d.reds k) (d.leavesAt k) f g i=d.tick (d.loc i):= by
  have t:(if i∈d.reds k then f i else g i)=d.peer i:= by
    split
    · exact hf _ (by assumption)
    exact hg _ (by assumption)
  have a:decide (i∈d.reds k)=d.color i:= by simp
  have b:(i∉Diagram.pin (d.chunk k).card c ∧
      d.peer i∉Diagram.pin (d.chunk k).card c) ↔ d.start (d.loc i):= by
    rw [h.pin,h.pin,loc_peer,← front_token]
  have l:(i<d.peer i) ↔ d.loc i<d.across (d.loc i):= by
    rw [← loc_peer,(d.monotone_at _).lt_iff_lt]
  simp only [point,t,a,b,one_rep,l,tick,decide_eq_true_eq,Diagram.color,edge]
  by_cases z:d.start (d.loc i) <;> simp [z]
theorem Front.encode (h:d.Front k c)
    (ep:(d.raised k).card=p) (er:(d.warm k).card=r) (es:(d.leaves k).card=s) :
    ∃ D:Deck (2*(p+s+present c)) c (r+s) s, d.record k=showDeck D:= by
  have tn:(d.chunk k).card = 2*(p+s+present c):= by rw [h.sizes.1,ep,es]
  rw [← tn]
  obtain ⟨S,e⟩:= h.subset er es
  obtain ⟨f,u⟩:= d.band_on (redSet c S.val) true (fun i => by rw [e,d.reds_mem])
  obtain ⟨g,v⟩:= d.band_on (blueSet c S.val) false (fun i => by simp [blueSet,e])
  have uf (i) (z:i∈d.reds k):f.val i=d.peer i:= u i (by rwa [e])
  have vg (i) (z:i∉d.reds k):g.val i=d.peer i:= v i (by rw [blueSet,e];simp only [mem_sdiff,mem_univ,true_and,z,not_false_eq_true])
  have w:= h.chosen _ f (fun i t => uf i ((d.reds_mem i).mpr t))
  let L:Pick (eligible c f.val) s:=
    ⟨d.leavesAt k,mem_powersetCard.mpr ⟨w,(d.leaves_card k).trans es⟩⟩
  refine ⟨⟨S,⟨⟨f,L⟩,g⟩⟩,?_⟩
  apply congrArg (@write (d.chunk k).card)
  funext i
  change d.tick (d.loc i)=point c (redSet c S.val) (d.leavesAt k) f.val g.val i
  exact (congrArg (fun R => point c R (d.leavesAt k) f.val g.val i) e).trans
    (h.show_point _ _ uf vg i) |>.symm
end
section
section
variable {α β γ:Type}
lemma cases_sum (A:Finset α) (S:Finset β) (g:α→β) (w:β→ℕ)
    (h:∀ x∈A, g x∈S)
    (f:∀ i∈S, ∀ B ⊆ A, (∀ x∈B, g x=i)→B.card ≤ w i) :
    A.card ≤ ∑ i∈S, w i:= by
  classical
  have t:= sum_fiberwise_of_maps_to (s:=A) (t:=S) (g:=g) h (fun _ => (1:ℕ))
  simp only [sum_const,smul_eq_mul,mul_one] at t
  rw [← t]
  exact sum_le_sum fun i hi => f i hi _ (filter_subset _ _) fun _ u => (mem_filter.mp u).2
lemma cases_code (A:Finset α) [Finite β] (g:α→γ) (read:β→γ) (w:ℕ)
    (h:∀ x∈A, ∃ y, g x=read y)
    (f:∀ B ⊆ A, (∀ x∈B, ∀ y∈B, g x=g y)→B.card ≤ w) :
    A.card ≤ Nat.card β * w:= by
  classical
  let:= Fintype.ofFinite β
  refine le_trans (cases_sum A (univ.image read) g (fun _ => w) ?_ ?_) ?_
  · intro x hx
    obtain ⟨y,hy⟩:= h x hx
    exact mem_image.mpr ⟨y,mem_univ _,hy.symm⟩
  · intro i _ B sub t
    exact f B sub fun x hx y hy => (t x hx).trans (t y hy).symm
  rw [sum_const,smul_eq_mul,Nat.card_eq_fintype_card]
  exact Nat.mul_le_mul_right _ (card_image_le.trans (le_of_eq (card_univ:#(@univ β _)=_)))
end
variable {k p s:ℕ} {c:Hue}
end
section
def pendingAt (k:ℕ) (D:Finset (Fin N)):= (D.filter fun x => k ≤ d.tag x).card
def unraised (k:ℕ):= d.pendingAt k d.first
def unused (k:ℕ):= d.pendingAt k d.singles
lemma pending_split (k:ℕ) (D:Finset (Fin N)) :
    d.pendingAt k D = d.pendingAt (k+1) D + (D.filter fun x => d.tag x=k).card:= by
  let S:= D.filter fun x => k≤d.tag x
  have w:= card_filter_add_card_filter_not (s:=S) (fun x => k+1≤d.tag x)
  have a:S.filter (fun x => k+1≤d.tag x) = D.filter (fun x => k+1≤d.tag x):= by
    ext
    simp only [S,mem_filter]
    exact ⟨fun z => ⟨z.1.1,z.2⟩,fun z => ⟨⟨z.1,by omega⟩,z.2⟩⟩
  have b:S.filter (fun x => ¬k+1≤d.tag x) = D.filter (fun x => d.tag x=k):= by
    ext
    simp only [S,mem_filter]
    exact ⟨fun z => ⟨z.1.1,by omega⟩,fun z => ⟨⟨z.1,by omega⟩,by omega⟩⟩
  rw [a,b] at w
  exact w.symm
lemma raises (k):d.unraised k = d.unraised (k+1)+(d.raised k).card:= d.pending_split k _
lemma uses (k):d.unused k = d.unused (k+1)+(d.leaves k).card:= d.pending_split k _
lemma after_last (D:Finset (Fin N)):d.pendingAt (d.first.card+1) D = 0:= by
  apply card_eq_zero.mpr
  exact eq_empty_iff_forall_notMem.mpr fun x h => (d.tagged x).not_gt (mem_filter.mp h).2
variable {k n s l:ℕ}
structure Remaining (d:Diagram N) (k l n s:ℕ):Prop where
  groups:d.first.card+1=k+l
  full:d.unraised k=n
  single:d.unused k=s
variable {d}
lemma Remaining.start (u:d.first.card=n) (v:d.singles.card=s) :
    d.Remaining 0 (n+1) n s:= by
  constructor
  · omega
  · simp [unraised,pendingAt,u]
  simp [unused,pendingAt,v]
lemma Remaining.move (u:d.Remaining k (l+1) n s) {p t:ℕ}
    (v:(d.raised k).card=p) (w:(d.leaves k).card=t) :
    d.Remaining (k+1) l (n-p) (s-t):= by
  obtain ⟨e,g,a⟩:= u
  rw [raises,v] at g
  rw [uses,w] at a
  constructor <;> omega
end
end Gaps.Patches.Diagram
end
end
