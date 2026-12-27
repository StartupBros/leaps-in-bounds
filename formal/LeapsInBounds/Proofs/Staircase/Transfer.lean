module
public import LeapsInBounds.Proofs.Staircase.Incidence
/-! Track a lower bound on outstanding flags. Use the full distribution of adjacent blue pairs. -/
set_option maxHeartbeats 2100000
@[expose] public section
noncomputable section
namespace Gaps.Patches.Diagram
open Finset
variable {N:ℕ} (d:Diagram N) {a b x y:Fin N}
section
namespace Twin
def bead (b:Bool):Sign:= ⟨false,true,false,b⟩
def signal (w:Report) (j:ℕ):Prop:=
  w j=some (bead true) ∧ w (j+1)=some (bead false)
instance (w j):Decidable (signal w j):= by unfold signal;infer_instance
end Twin
open Twin
def address (x):= ((d.chunk (d.tag x)).filter fun y => y<x).card
def flagged (x):= d.red x=true ∨ signal (d.record (d.tag x)) (d.address x)
instance (x):Decidable (d.flagged x):= by unfold flagged;infer_instance
lemma after_slot (hx:x∈d.first) (u:(d.slot x).val=x.val+1)
    (v:y.val=x.val+2):d.tag y=d.tag x ∧ d.address y=d.address x+1:= by
  have a:d.active y=d.active x:= by
    ext i
    rw [pending,pending]
    constructor
    · rintro ⟨hi,h⟩
      have r:= d.slot_slot x
      have e:i ≠ d.slot x:= fun j => by rw [j,r] at h;omega
      have g:i ≠ x:= fun j => by rw [j] at h;omega
      constructor <;> omega
    intro h
    have l:= (d.active_inside (x:=x) (a:=i) ((d.mem_first _).mp hx).1.le
      ((d.pending _ _).mpr h)).2
    have e:d.slot i ≠ d.slot x:= fun j => h.1.ne
      (by simpa only [slot_slot] using congrArg d.slot j)
    constructor <;> omega
  have eq:d.tag y=d.tag x:= by rw [tag,tag,a]
  have ne:d.tag (d.slot x) ≠ d.tag x:= by
    rw [d.closes ((d.mem_first _).mp hx).1,label,d.starts_key hx]
    exact (d.under ((d.mem_first _).mp hx).1).ne' ∘ (fun t => by rwa [label,d.starts_key hx])
  have c:(d.chunk (d.tag x)).filter (fun z => z<y)=
      insert x ((d.chunk (d.tag x)).filter fun z => z<x):= by
    ext z
    simp only [mem_filter,chunk_mem,mem_insert]
    constructor
    · rintro ⟨h,g⟩
      have r:z ≠ d.slot x:= fun t => ne (by rwa [← t])
      exact or_iff_not_imp_left.mpr fun _ => ⟨h,by omega⟩
    rintro (rfl|⟨t,b⟩)
    · exact ⟨rfl,by omega⟩
    exact ⟨t,by omega⟩
  refine ⟨eq,?_⟩
  rw [address,address,eq,c,card_insert_of_notMem (by simp)]
lemma actual_signal (h:x∈d.first) (g:signal (d.record (d.tag x)) (d.address x))
    (u:(d.slot x).val=x.val+1):(d.across x).val=x.val+2:= by
  have b:d.red x=false:= by
    have i:= g.1
    rw [address,d.read_record] at i
    exact congrArg Sign.tone (Option.some.inj i)
  have k:= (d.mem_first _).mp h
  have m:= d.order _ k.1.le
  have z:d.slot x < d.across x:= by omega
  by_contra j
  let y:Fin N:= ⟨x.val+2,by omega⟩
  have yy:y.val=x.val+2:= rfl
  obtain ⟨e,r⟩:= d.after_slot h u yy
  have i:= g.2
  rw [← r,← e,address,d.read_record] at i
  have t:= Option.some.inj i
  have w:d.red y=false:= congrArg Sign.tone t
  have l:¬y<d.across y:= of_decide_eq_false (congrArg Sign.left t)
  have f:d.f y ≤ y:= le_of_not_gt (fun a => l ((d.bridge_dir y).mp (by rw [bridge,w];exact a)))
  have p:d.f (d.slot x)=d.across x:= by
    have s:= d.bridge_slot x
    rw [bridge,red_slot,b] at s
    exact s
  have o:= (within d.h.mat (x:=d.slot x) (y:=y) (by omega) (by rw [p];omega)).1
  have v:d.f y≠y:= fun a => Bool.false_ne_true (w.symm.trans
    (d.single_red ((d.single y).mpr a)))
  omega
variable {d} {k:ℕ} {e:Diagram N}
lemma Before.promised (g:Before d e k) (h:x∈d.first) (n:d.number x=k) :
    d.flagged x ↔ e.flagged x:= by
  have small (y:Fin N) (v:y.val < x.val+1):d.tag y<k:= by
    rw [← n];exact d.not_started h (by omega)
  have p:= g.equal small
  have u:d.tag x=e.tag x:= p.at_tag (by omega)
  have a:(d.chunk (d.tag x)).filter (fun y => y<x) =
      (e.chunk (e.tag x)).filter (fun y => y<x):= by
    ext y
    rw [mem_filter,mem_filter,chunk_mem,chunk_mem,u]
    by_cases v:y<x
    · rw [p.at_tag (x:=y) (by omega)]
    simp [v]
  rw [flagged,flagged,address,address,a,g _ (small x (by omega)),u,(g.first h n).2.2]
end
def waiting (k:ℕ) (S:Levels N):= S.filter fun x => d.tag x<k ∧ k≤d.number x
def inLine (k:ℕ):= (d.waiting k d.first).card
lemma charged (h:x∈d.first):d.tag x<d.number x:= by
  have z:= d.under ((d.mem_first _).mp h).1
  rwa [label,d.starts_key h] at z
lemma separate (S:Levels N) (u:S ⊆ d.first) (k:ℕ) :
    d.written k S+(d.waiting k S).card + d.pendingAt k S=S.card:= by
  have a:= card_filter_add_card_filter_not (s:=S) fun x => k≤d.tag x
  have b:= card_filter_add_card_filter_not (s:=S.filter fun x => ¬k≤d.tag x) fun x => d.number x<k
  have c:(S.filter fun x => ¬k≤d.tag x).filter (fun x => d.number x<k) =
      S.filter (fun x => d.number x<k):= by
    ext i
    simp only [mem_filter]
    constructor
    · exact fun j => ⟨j.1.1,j.2⟩
    exact fun j => ⟨⟨j.1,((d.charged (u j.1)).trans j.2).not_ge⟩,j.2⟩
  have e:(S.filter fun x => ¬k≤d.tag x).filter (fun x => ¬d.number x<k) = d.waiting k S:= by
    ext
    simp [waiting,and_assoc]
  rw [c,e] at b
  rw [written,pendingAt,b,add_comm,a]
lemma first_in (S:Levels N) (u:S⊆d.first) :
    (d.waiting 1 S).card=(S.filter fun i => d.tag i=0).card:= by
  congr 1
  ext i
  simp only [waiting,mem_filter]
  constructor
  · exact fun h => ⟨h.1, Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h.2.1)⟩
  exact fun h => ⟨h.1,by rw [h.2];exact Nat.zero_lt_one,d.number_pos (u h.1)⟩
lemma balance (S:Levels N) (u:S ⊆ d.first) (t:x∈d.first) :
    (d.waiting (d.number x+1) S).card + (if x∈S then 1 else 0) =
    (d.waiting (d.number x) S).card + (S.filter fun i => d.tag i=d.number x).card:= by
  have a:= d.separate S u (d.number x+1)
  have b:= d.separate S u (d.number x)
  rw [d.written_step S u t] at a
  rw [d.pending_split] at b
  omega
lemma line_one:d.inLine 1=(d.raised 0).card:=
  d.first_in _ (Subset.refl _)
lemma next_here (u:x∈d.first):x∈d.waiting (d.number x) d.first:=
  mem_filter.mpr ⟨u,d.charged u,le_rfl⟩
lemma change_all (u:x∈d.first) :
    d.inLine (d.number x+1)+1 = d.inLine (d.number x)+(d.raised (d.number x)).card:= by
  simpa only [inLine,raised,ite_eq_left u] using d.balance _ (Subset.refl _) u
section
open Twin
def prospects (k):= (d.raised k).filter d.flagged
namespace Twin
def notes (p t:ℕ) (c:Hue) (w:Report):=
  (range (2*(p+t)+present c-1)).filter (signal w)
def count (p t:ℕ) (c:Hue) (w:Report):= (notes p t c w).card
end Twin
variable {k p t r:ℕ} {c:Hue}
lemma warm_flags (k):d.warm k ⊆ d.prospects k:=
  fun _ hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,Or.inl (mem_filter.mp hi).2⟩
lemma find_position (i) (u:i < (d.chunk k).card):∃ x,
    d.tag x=k ∧ d.address x=i ∧ d.record k i=some (d.tick x):= by
  let z:d.Pos k:= ⟨i,u⟩
  have a:= d.loc_tag z
  have h:d.address (d.loc z)=i:= by
    rw [address,a]
    exact prior _ z
  refine ⟨_,a,h,?_⟩
  have j:d.record (d.tag (d.loc z)) (d.address (d.loc z))=some (d.tick (d.loc z)):=
    d.read_record _
  rwa [a,h] at j
lemma signal_inj (i:ℕ) (h:i∈notes p t c (d.record k))
    (w:(d.chunk k).card=2*(p+t+present c)) :
    i∈(d.prospects k \ d.warm k).image d.address:= by
  obtain ⟨l,e⟩:= mem_filter.mp h
  rw [mem_range] at l
  obtain ⟨x,r,s,g⟩:= d.find_position i (k:=k) (by omega)
  have a:= Option.some.inj (g.symm.trans e.1)
  have v:d.red x=false:= congrArg Sign.tone a
  have n:x∈d.first:= by rw [d.marked,a];exact ⟨rfl,rfl,rfl⟩
  refine mem_image.mpr ⟨x,mem_sdiff.mpr ⟨?_,?_⟩,s⟩
  · refine mem_filter.mpr ⟨mem_filter.mpr ⟨n,r⟩, Or.inr ?_⟩
    rwa [r,s]
  intro m
  exact Bool.false_ne_true (v.symm.trans (mem_filter.mp m).2)
variable {d}
lemma Front.flags (f:d.Front k c)
    (ep:(d.raised k).card=p) (et:(d.leaves k).card=t) (er:(d.warm k).card=r) :
    r+count p t c (d.record k) ≤ (d.prospects k).card ∧ (d.prospects k).card ≤ p:= by
  have u:notes p t c (d.record k) ⊆ (d.prospects k \ d.warm k).image d.address:= fun i hi =>
    d.signal_inj i hi (by rw [f.sizes.1,ep,et])
  have a:= (card_le_card u).trans card_image_le
  rw [card_sdiff_of_subset (d.warm_flags _),er] at a
  have b:= (card_le_card (d.warm_flags k))
  rw [er] at b
  refine ⟨?_,(card_le_card (filter_subset _ _)).trans_eq ep⟩
  unfold count
  omega
end
end Gaps.Patches.Diagram
namespace Gaps.Patches.Diagram.Twin
open Finset
variable {N:ℕ} (d:Diagram N) {a b x y:Fin N}
section
variable {p t r:ℕ} {c:Hue}
lemma cool_size (len:N=2*(p+t+present c)) (l:r≤p) (z:Deck N c (r+t) t) :
    (eligible c z.2.2.val).card ≤ p-r:= by
  have u:present c≤N:= by omega
  have b:(blueSet c z.1.val).card=2*(p-r+cool c):= by
    rw [blueSet,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,red_card u z.1]
    have:= both c
    omega
  let f:= z.2.2
  have v:(openings f.val).card=p-r+cool c:= On.opening_size f b
  by_cases m:c=cold
  swap
  · have q:cool c=0:= ite_eq_right m
    rw [q] at v
    exact (card_le_card (filter_subset _ _)).trans_eq v
  subst c
  let y:Fin N:= ⟨N-1,by change 1≤N at u;omega⟩
  have y1:y.val+1=N:= by dsimp only [y];change 1≤N at u;omega
  have a:y ∈ pin N cold:= (pin_mem _).mpr ⟨by simp [cold],y1⟩
  have e:y ∈ blueSet cold z.1.val:= by
    have h:y ∉ z.1.val:= fun w => (mem_sdiff.mp (Pick.sub z.1 w)).2 a
    simp [blueSet,redSet,h,cold]
  have j:f.val y≠y:= (On.active f).mp e
  have k:f.val y∈openings f.val:= by rw [opens,f.property.1.inv];omega
  have s:eligible cold f.val ⊆ (openings f.val).erase (f.val y):= by
    intro i hi
    obtain ⟨hi,hf⟩:= mem_filter.mp hi
    exact mem_erase.mpr ⟨fun eq => hf (by rw [eq,f.property.1.inv];exact a),hi⟩
  refine (card_le_card s).trans ?_
  rw [card_erase_of_mem k,v,show cool cold=1 by rfl]
  omega
lemma caught (z:Deck N c r t) (x:Fin N)
    (h:showDeck z x.val=some (bead true)):x∈eligible c z.2.2.val:= by
  rw [showDeck,write,dite_eq_left x.isLt] at h
  have e:point c (redSet c z.1.val) z.2.1.2.val z.2.1.1.val z.2.2.val x=bead true:=
    Option.some.inj h
  let j:= if x∈redSet c z.1.val then z.2.1.1.val x else z.2.2.val x
  have a:decide (x∉pin N c ∧ j∉pin N c)=true:= congrArg Sign.token e
  have b:(if decide (x∉pin N c ∧ j∉pin N c) then decide (x∈redSet c z.1.val)
      else !decide (x∈redSet c z.1.val))=false:= congrArg Sign.tone e
  rw [a,ite_eq_left rfl] at b
  have g:= of_decide_eq_false b
  have w:x<j:= of_decide_eq_true (congrArg Sign.left e)
  have q:j=z.2.2.val x:= ite_eq_right g
  rw [eligible,mem_filter,opens,← q]
  exact ⟨w,(of_decide_eq_true a).2⟩
lemma quota (len:N=2*(p+t+present c)) (l:r≤p) (z:Deck N c (r+t) t) :
    count p t c (showDeck z)≤p-r:= by
  have a:notes p t c (showDeck z) ⊆ (eligible c z.2.2.val).image Fin.val:= by
    intro i hi
    obtain ⟨k,g⟩:= mem_filter.mp hi
    rw [mem_range] at k
    exact mem_image.mpr ⟨⟨i,by omega⟩,caught z _ g.1,rfl⟩
  exact (card_le_card a).trans (card_image_le.trans (cool_size len l z))
lemma tick_signal (len:N=2*(p+t+present c)) (z:Deck N c (r+t) t)
    (x:Fin N) (u:x∈ticks z):signal (showDeck z) x.val:= by
  obtain ⟨a,e⟩:= (mem_filter.mp u).2
  have m:= step_eq (x:=x) (by omega)
  have b:x∈blueSet c z.1.val:= (On.active z.2.2).mpr (by rw [e];omega)
  have j:step x∈blueSet c z.1.val:= e ▸ On.partner z.2.2 b
  have g:ends (ticks z) ⊆ room N c:=
    room_span len (a:=0) (by rw [show 2*(p+t)+present c-0=N-present c by omega];exact tick_free z) (by omega)
  have px:= (mem_sdiff.mp b).2
  have py:= (mem_sdiff.mp j).2
  have vx:= (mem_sdiff.mp (g (mem_union_left _ u))).2
  have vy:= (mem_sdiff.mp (g (mem_union_right _ (mem_image_of_mem step u)))).2
  have l:x<step x:= by omega
  have q:x∉z.2.1.2.val:= fun h => px ((On.active z.2.1.1).mpr
    (opens.mp (mem_filter.mp (Pick.sub z.2.1.2 h)).1).ne')
  have w:z.2.2.val (step x)=x:= (congrArg z.2.2.val e.symm).trans (z.2.2.property.1.inv x)
  rw [signal,← m,showDeck,write,dite_eq_left x.isLt,write,dite_eq_left (step x).isLt]
  simp [point,bead,px,py,e,w,vx,vy,l,l.not_gt,min_eq_left l.le,min_eq_right l.le,q]
lemma tick_bound (len:N=2*(p+t+present c)) (z:Deck N c (r+t) t) :
    (ticks z).card ≤ count p t c (showDeck z):= by
  have a:(ticks z).image Fin.val ⊆ notes p t c (showDeck z):= by
    intro i hi
    obtain ⟨x,h,rfl⟩:= mem_image.mp hi
    have:= (mem_filter.mp h).2.1
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),tick_signal len z x h⟩
  exact (card_image_of_injOn (s:=ticks z) Fin.val_injective.injOn).symm.trans_le (card_le_card a)
end
end Gaps.Patches.Diagram.Twin
namespace Gaps.Patches.Diagram
open Finset
variable {N:ℕ} (d:Diagram N) {a b x y:Fin N}
variable {p t r n s b e l z w m k:ℕ} {c:Hue}
variable {α:Type}
def Reads (d:α → Diagram N) (A:Finset α) (k:ℕ):=
  ∀ x∈A, ∀ y∈A, Before (d x) (d y) k
end Gaps.Patches.Diagram
namespace Gaps.Patches.Diagram.Twin
open Finset
variable {N:ℕ} (d:Diagram N) {a b x y:Fin N}
section
variable {D d₁ p t r m n s z w k:ℕ} {c:Hue} {f:ℕ → ℕ}
abbrev Pool (c:Hue) (p t r:ℕ):= Deck (2*(p+t+present c)) c (r+t) t
lemma q_ticks (l:r≤p) (z:Pool c p t r):(ticks z).card≤p-r:=
  (tick_bound (p:=p) rfl z).trans (quota rfl l z)
end
end Gaps.Patches.Diagram.Twin
namespace Gaps.Patches.Diagram
open Finset
variable {N:ℕ} (d:Diagram N) {a b x y:Fin N}
section
open Twin
def chosen:= d.first.filter d.flagged
def awarded:= d.chosen.filter fun x => startsClosed (d.record (d.number x))
def line (k:ℕ):= (d.waiting k d.chosen).card
def past (k:ℕ):= d.written k d.awarded
lemma chosen_first:d.chosen ⊆ d.first:= filter_subset _ _
lemma awarded_first:d.awarded ⊆ d.first:= (filter_subset _ _).trans d.chosen_first
theorem ready2:d.Ready d.awarded:= by
  intro x hx
  obtain ⟨a,b⟩:= mem_filter.mp hx
  obtain ⟨s,w⟩:= mem_filter.mp a
  have u:= d.forced_short s b
  exact ⟨s,u,w.imp_right (fun f => d.actual_signal s f u)⟩
lemma waiting_flags (k) :
    d.waiting k d.chosen=(d.waiting k d.first).filter d.flagged:= by
  ext
  simp [waiting,chosen,and_left_comm,and_assoc,and_comm]
lemma new_flags (k):d.chosen.filter (fun i => d.tag i=k)=d.prospects k:= by
  ext
  simp [chosen,prospects,raised,and_assoc,and_comm,and_left_comm]
lemma start_flags:d.line 1=(d.prospects 0).card:=
  (d.first_in d.chosen d.chosen_first).trans (congrArg card (d.new_flags _))
lemma line_le (k):d.line k ≤ d.inLine k:= by
  rw [line,d.waiting_flags]
  exact card_le_card (filter_subset _ _)
def request (x):= if d.flagged x then 1 else 0
lemma delta (u:x∈d.first) :
    d.line (d.number x+1)+ d.request x=d.line (d.number x)+(d.prospects (d.number x)).card:= by
  have b:= d.balance d.chosen d.chosen_first u
  rw [d.new_flags] at b
  simpa only [line,request,chosen,mem_filter,u,true_and] using b
lemma access (u:x∈d.first) :
    d.request x ≤ d.line (d.number x) ∧ d.line (d.number x)+1 ≤ d.inLine (d.number x)+d.request x:= by
  have l:= d.line_le (d.number x)
  rw [request]
  by_cases h:d.flagged x
  · rw [ite_eq_left h]
    refine ⟨card_pos.mpr ⟨x,?_⟩,by omega⟩
    rw [d.waiting_flags]
    exact mem_filter.mpr ⟨d.next_here u,h⟩
  rw [ite_eq_right h,add_zero]
  refine ⟨Nat.zero_le _,?_⟩
  rw [line,d.waiting_flags]
  refine card_lt_card ⟨filter_subset _ _,fun t => h ?_⟩
  exact (mem_filter.mp (t (d.next_here u))).2
end
end Gaps.Patches.Diagram
