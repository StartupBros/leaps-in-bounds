module

public import LeapsInBounds.Statements.CoveringCode
public import Mathlib.Algebra.BigOperators.Fin
public meta import Lean.Elab.Term
public import Std
public meta import Lean.Elab.Command
public import Lean.Elab.Term

/-! A kernel-checked lower bound for the ternary covering number K₃(6,2). -/

@[expose] public section

-- Geometry
/-! A smallest parallel layer of a hypothetical fifteen-word cover has at most five centers. This file encodes the geometry, proves invariance under coordinate and alphabet permutations, and gives two obstructions to completion. The first counts separated points outside the fixed balls. The second compares the total weight of uncovered targets to the maximum weight each remaining center can cover. -/

section

set_option maxRecDepth 12000
set_option maxHeartbeats 0
set_option Elab.async false

namespace LeapsInBounds.Proofs.K362Lower16

abbrev Symbol := Fin 3
structure Word5 where
  a : Symbol
  b : Symbol
  c : Symbol
  d : Symbol
  e : Symbol
deriving Repr, DecidableEq, Inhabited

abbrev Word6 := Word5 × Symbol
def delta (x y : Symbol) : Nat := if x = y then 0 else 1

def dist5 (x y : Word5) : Nat :=
  delta x.a y.a + delta x.b y.b + delta x.c y.c + delta x.d y.d + delta x.e y.e

def dist6 (x y : Word6) : Nat := dist5 x.1 y.1 + delta x.2 y.2

def Covers (C : List Word6) : Prop :=
  ∀ w : Word6, ∃ u ∈ C, dist6 u w ≤ 2

def decode (n : Nat) : Word5 :=
  let digit := fun k => (⟨n / k % 3, Nat.mod_lt _ (by decide)⟩ : Symbol)
  ⟨digit 81, digit 27, digit 9, digit 3, digit 1⟩

abbrev Point := Fin 243
abbrev Center := Point × Symbol

def encode (w : Word5) : Point :=
  ⟨(((w.a.val * 3 + w.b.val) * 3 + w.c.val) * 3 + w.d.val) * 3 + w.e.val,
    by have := w.a.isLt; have := w.b.isLt; have := w.c.isLt
       have := w.d.isLt; have := w.e.isLt; omega⟩

theorem decode_encode (w : Word5) : decode (encode w).val = w := by
  have h : ∀ a b c d e : Symbol, decode (encode ⟨a,b,c,d,e⟩).val = ⟨a,b,c,d,e⟩ := by decide
  exact h w.a w.b w.c w.d w.e

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem encode_decode : ∀ x : Point, encode (decode x.val) = x := by decide

def distance (p q : Point) : Nat := dist5 (decode p.val) (decode q.val)

theorem distance_spec (p q : Point) : distance p q = dist5 (decode p.val) (decode q.val) := rfl

def hit (u v : Center) : Bool := decide (distance u.1 v.1 + delta u.2 v.2 ≤ 2)

def asCenter (w : Word6) : Center := (encode w.1,w.2)
def asWord (u : Center) : Word6 := (decode u.1.val,u.2)

theorem hit_spec (u v : Center) : hit u v = true ↔ dist6 (asWord u) (asWord v) ≤ 2 := by
  exact decide_eq_true_iff

theorem asWord_center (w : Word6) : asWord (asCenter w) = w := by
  simp [asWord,asCenter,decode_encode]

def Covered (C : List Center) : Prop := ∀ t : Center, ∃ c ∈ C, hit c t = true

theorem encoded_covered {C : List Word6} (h : Covers C) : Covered (C.map asCenter) := by
  intro t
  obtain ⟨u,hu,d⟩ := h (asWord t)
  exact ⟨asCenter u,List.mem_map.mpr ⟨u,hu,rfl⟩, hit_spec _ _ |>.mpr (by simpa [asWord_center] using d)⟩

def outside : List Center := (List.finRange 243).flatMap fun i => [(i,1),(i,2)]

theorem outside_mem {c : Center} (h : c.2 ≠ 0) : c ∈ outside := by
  obtain ⟨p,z⟩ := c
  have hz : z = 1 ∨ z = 2 := by
    change z ≠ 0 at h
    have := z.isLt
    have hn : z.val ≠ 0 := fun eq => h (Fin.ext eq)
    rcases (show z.val = 1 ∨ z.val = 2 by omega) with v | v
    · exact Or.inl (Fin.ext v)
    · exact Or.inr (Fin.ext v)
  apply List.mem_flatMap.mpr
  refine ⟨p,List.mem_ofFn.mpr ⟨p,rfl⟩,?_⟩
  rcases hz with rfl | rfl <;> simp

/-- Remaining centers all belong to either of the two other parallel slices. -/
def Completion (fixed : List Center) (budget : Nat) : Prop :=
  ∃ B : List Center, B.length ≤ budget ∧ (∀ c ∈ B, c.2 ≠ 0) ∧ Covered (fixed ++ B)

def baseSlice (A : List Point) : List Center := A.map fun p => (p,0)
def Possible (A : List Point) : Prop := Completion (baseSlice A) (15 - A.length)

def layer (C : List Center) (z : Symbol) := C.filter fun c => c.2 == z

private theorem counts (C : List Center) :
    (layer C 0).length + (layer C 1).length + (layer C 2).length = C.length := by
  have trit : ∀ x : Symbol, x=0 ∨ x=1 ∨ x=2 := by decide
  induction C with
  | nil => rfl
  | cons u C ih =>
    rcases trit u.2 with h | h | h <;> simp [layer,h] at ih ⊢ <;> omega

private def exchange (z x : Symbol) : Symbol := if x=z then 0 else if x=0 then z else x

private theorem exchange_twice : ∀ z x, exchange z (exchange z x) = x := by decide
private theorem exchange_delta : ∀ z x y, delta (exchange z x) (exchange z y) = delta x y := by decide
private theorem exchange_zero : ∀ z x, exchange z x = 0 ↔ x = z := by decide

private theorem length_split (C : List Center) :
    (layer C 0).length + (C.filter (fun u => u.2 != 0)).length = C.length := by
  induction C with
  | nil => rfl
  | cons u C ih => by_cases h : u.2 = 0 <;> simp [layer,h] at ih ⊢ <;> omega

theorem small_slice {C : List Center} (mass : C.length ≤ 15) (cover : Covered C) :
    ∃ A : List Point, A.length ≤ 5 ∧ Possible A := by
  have count := counts C
  have small : ∃ z : Symbol, (layer C z).length ≤ 5 := by
    by_cases h : (layer C 0).length ≤ 5
    · exact ⟨0,h⟩
    by_cases k : (layer C 1).length ≤ 5
    · exact ⟨1,k⟩
    exact ⟨2,by omega⟩
  obtain ⟨z,hz⟩ := small
  let f (c : Center) : Center := (c.1,exchange z c.2)
  let D := C.map f
  have cov : Covered D := by
    intro t
    obtain ⟨v,hv,h⟩ := cover (f t)
    refine ⟨f v,List.mem_map_of_mem hv,?_⟩
    have keep : hit (f v) (f (f t)) = hit v (f t) := by simp [f,hit,exchange_delta]
    simpa [f,exchange_twice] using keep.trans h
  have sz : (layer D 0).length = (layer C z).length := by
    have test : (fun u : Center => (f u).2 == 0) = (fun u : Center => u.2 == z) := by
      funext u
      by_cases eq : u.2 = z
      · simp [f,eq,exchange]
      · have ne : exchange z u.2 ≠ 0 := fun h => eq ((exchange_zero _ _).mp h)
        exact (beq_false_of_ne ne).trans (beq_false_of_ne eq).symm
    simp only [D,layer,List.filter_map,List.length_map,Function.comp_def,test]
  let A := (layer D 0).map Prod.fst
  let B := D.filter fun c => c.2 != 0
  have alen : A.length = (layer D 0).length := List.length_map _
  have sumlen := length_split D
  have dlen : D.length = C.length := List.length_map _
  refine ⟨A,by omega,B,?_,?_,?_⟩
  · change (D.filter _).length ≤ 15 - A.length
    omega
  · intro c hc
    simpa using (List.mem_filter.mp hc).2
  · intro t
    obtain ⟨u,hu,h⟩ := cov t
    refine ⟨u,?_,h⟩
    by_cases zero : u.2 = 0
    · apply List.mem_append_left
      have inLayer : u ∈ layer D 0 := List.mem_filter.mpr ⟨hu,by simp [zero]⟩
      obtain ⟨p,s⟩ := u
      change s = 0 at zero
      subst s
      exact List.mem_map.mpr ⟨p,List.mem_map_of_mem inLayer,rfl⟩
    · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hu,by simp [zero]⟩)

structure Isometry (f : Word5 → Word5) : Prop where
  distance : ∀ x y, dist5 (f x) (f y) = dist5 x y
  onto : ∀ y, ∃ x, f x = y

theorem Isometry.id : Isometry id := ⟨fun _ _ => rfl,fun y => ⟨y,rfl⟩⟩
theorem Isometry.comp {f g} (hf : Isometry f) (hg : Isometry g) :
    Isometry (g ∘ f) where
  distance x y := (hg.distance (f x) (f y)).trans (hf.distance x y)
  onto y := by
    obtain ⟨z,rfl⟩ := hg.onto y
    obtain ⟨x,rfl⟩ := hf.onto z
    exact ⟨x,rfl⟩

def pointMap (f : Word5 → Word5) (p : Point) : Point := encode (f (decode p.val))

def Related (xs ys : List Point) : Prop :=
  ∃ f, Isometry f ∧ (xs.map (pointMap f)).Perm ys

theorem Related.refl (xs : List Point) : Related xs xs := by
  refine ⟨id,Isometry.id,?_⟩
  have h : pointMap id = id := funext fun i => encode_decode i
  rw [h,List.map_id]

theorem Related.trans {xs ys zs} (h : Related xs ys) (k : Related ys zs) : Related xs zs := by
  obtain ⟨f,hf,p⟩ := h
  obtain ⟨g,hg,q⟩ := k
  refine ⟨g ∘ f,hf.comp hg,?_⟩
  have eq : pointMap (g ∘ f) = (pointMap g) ∘ (pointMap f) := by
    funext x
    simp [pointMap, Function.comp_apply, decode_encode]
  rw [eq, ← List.map_map]
  exact (p.map (pointMap g)).trans q

theorem Related.cons {xs ys} (h : Related xs ys) (x : Point) :
    ∃ z : Point, Related (x::xs) (z::ys) := by
  obtain ⟨f,hf,p⟩ := h
  exact ⟨pointMap f x, f, hf,List.Perm.cons _ p⟩

theorem Related.possible {xs ys} (rel : Related xs ys) (h : Possible xs) : Possible ys := by
  obtain ⟨f,iso,p⟩ := rel
  obtain ⟨B,len,nonzero,cov⟩ := h
  let rename (c : Center) : Center := (pointMap f c.1,c.2)
  have same (u v : Center) : hit (rename u) (rename v) = hit u v := by
    apply congrArg (fun n : Nat => decide (n + delta u.2 v.2 ≤ 2))
    simp [rename, pointMap, distance_spec, decode_encode, iso.distance]
  have surj (t : Center) : ∃ v, rename v = t := by
    obtain ⟨w,hw⟩ := iso.onto (decode t.1.val)
    exact ⟨(encode w,t.2),by simp [rename,pointMap,decode_encode,hw,encode_decode]⟩
  have perm : ((baseSlice xs).map rename).Perm (baseSlice ys) := by
    simpa [baseSlice,rename,List.map_map,Function.comp_def] using p.map (fun i => (i,(0 : Symbol)))
  refine ⟨B.map rename,?_,?_,?_⟩
  · have plen := p.length_eq
    simp only [List.length_map] at plen ⊢
    omega
  · intro c hc
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hc
    exact nonzero u hu
  · intro t
    obtain ⟨v,rfl⟩ := surj t
    obtain ⟨c,hc,hits⟩ := cov v
    refine ⟨rename c,?_,(same c v).trans hits⟩
    rcases List.mem_append.mp hc with first | second
    · exact List.mem_append_left _ (perm.mem_iff.mp (List.mem_map_of_mem first))
    · exact List.mem_append_right _ (List.mem_map_of_mem second)

def swapAxis (k : Nat) (w : Word5) : Word5 :=
  match k with
  | 0 => ⟨w.b,w.a,w.c,w.d,w.e⟩
  | 1 => ⟨w.a,w.c,w.b,w.d,w.e⟩
  | 2 => ⟨w.a,w.b,w.d,w.c,w.e⟩
  | _ => ⟨w.a,w.b,w.c,w.e,w.d⟩

private theorem swapIso (k : Nat) : Isometry (swapAxis k) := by
  cases k with
  | zero =>
    exact ⟨fun x y => by simp only [swapAxis,dist5]; omega,fun y => ⟨swapAxis 0 y,rfl⟩⟩
  | succ j => cases j with
    | zero =>
      exact ⟨fun x y => by simp only [swapAxis,dist5]; omega,fun y => ⟨swapAxis 1 y,rfl⟩⟩
    | succ i => cases i with
      | zero =>
        exact ⟨fun x y => by simp only [swapAxis,dist5]; omega,fun y => ⟨swapAxis 2 y,rfl⟩⟩
      | succ _ =>
        exact ⟨fun x y => by simp only [swapAxis,dist5]; omega,fun y => ⟨swapAxis 3 y,rfl⟩⟩

def axes : List Nat → Word5 → Word5
  | [],w => w
  | j::js,w => axes js (swapAxis j w)

theorem axesIso (js : List Nat) : Isometry (axes js) := by
  induction js with
  | nil => exact Isometry.id
  | cons j js ih => exact (swapIso j).comp ih

-- Each script rearranges the five coordinates by adjacent transpositions.
def axisScripts : Array (List Nat) := #[
  [],[3],[2],[2,3],[3,2],[3,2,3],[1],[1,3],
  [1,2],[1,2,3],[1,3,2],[1,3,2,3],[2,1],[2,1,3],[2,1,2],[2,1,2,3],
  [2,1,3,2],[2,1,3,2,3],[3,2,1],[3,2,1,3],[3,2,1,2],[3,2,1,2,3],[3,2,1,3,2],[3,2,1,3,2,3],
  [0],[0,3],[0,2],[0,2,3],[0,3,2],[0,3,2,3],[0,1],[0,1,3],
  [0,1,2],[0,1,2,3],[0,1,3,2],[0,1,3,2,3],[0,2,1],[0,2,1,3],[0,2,1,2],[0,2,1,2,3],
  [0,2,1,3,2],[0,2,1,3,2,3],[0,3,2,1],[0,3,2,1,3],[0,3,2,1,2],[0,3,2,1,2,3],[0,3,2,1,3,2],[0,3,2,1,3,2,3],
  [1,0],[1,0,3],[1,0,2],[1,0,2,3],[1,0,3,2],[1,0,3,2,3],[1,0,1],[1,0,1,3],
  [1,0,1,2],[1,0,1,2,3],[1,0,1,3,2],[1,0,1,3,2,3],[1,0,2,1],[1,0,2,1,3],[1,0,2,1,2],[1,0,2,1,2,3],
  [1,0,2,1,3,2],[1,0,2,1,3,2,3],[1,0,3,2,1],[1,0,3,2,1,3],[1,0,3,2,1,2],[1,0,3,2,1,2,3],[1,0,3,2,1,3,2],[1,0,3,2,1,3,2,3],
  [2,1,0],[2,1,0,3],[2,1,0,2],[2,1,0,2,3],[2,1,0,3,2],[2,1,0,3,2,3],[2,1,0,1],[2,1,0,1,3],
  [2,1,0,1,2],[2,1,0,1,2,3],[2,1,0,1,3,2],[2,1,0,1,3,2,3],[2,1,0,2,1],[2,1,0,2,1,3],[2,1,0,2,1,2],[2,1,0,2,1,2,3],
  [2,1,0,2,1,3,2],[2,1,0,2,1,3,2,3],[2,1,0,3,2,1],[2,1,0,3,2,1,3],[2,1,0,3,2,1,2],[2,1,0,3,2,1,2,3],[2,1,0,3,2,1,3,2],[2,1,0,3,2,1,3,2,3],
  [3,2,1,0],[3,2,1,0,3],[3,2,1,0,2],[3,2,1,0,2,3],[3,2,1,0,3,2],[3,2,1,0,3,2,3],[3,2,1,0,1],[3,2,1,0,1,3],
  [3,2,1,0,1,2],[3,2,1,0,1,2,3],[3,2,1,0,1,3,2],[3,2,1,0,1,3,2,3],[3,2,1,0,2,1],[3,2,1,0,2,1,3],[3,2,1,0,2,1,2],[3,2,1,0,2,1,2,3],
  [3,2,1,0,2,1,3,2],[3,2,1,0,2,1,3,2,3],[3,2,1,0,3,2,1],[3,2,1,0,3,2,1,3],[3,2,1,0,3,2,1,2],[3,2,1,0,3,2,1,2,3],[3,2,1,0,3,2,1,3,2],[3,2,1,0,3,2,1,3,2,3]]

def alphabet (k : Fin 6) (v : Symbol) : Symbol :=
  match k.val with
  | 0 => v
  | 1 => if v=0 then 0 else if v=1 then 2 else 1
  | 2 => if v=0 then 1 else if v=1 then 0 else 2
  | 3 => if v=0 then 1 else if v=1 then 2 else 0
  | 4 => if v=0 then 2 else if v=1 then 0 else 1
  | _ => if v=0 then 2 else if v=1 then 1 else 0

private def inverse (k : Fin 6) : Fin 6 := if k=3 then 4 else if k=4 then 3 else k

private theorem alphabet_right : ∀ k v, alphabet k (alphabet (inverse k) v) = v := by decide
private theorem alphabet_delta : ∀ k x y, delta (alphabet k x) (alphabet k y) = delta x y := by decide

def letters (n : Nat) (w : Word5) : Word5 :=
  let i := fun k => (⟨n/k%6, Nat.mod_lt _ (by decide)⟩ : Fin 6)
  ⟨alphabet (i 1) w.a,alphabet (i 6) w.b,alphabet (i 36) w.c,
   alphabet (i 216) w.d,alphabet (i 1296) w.e⟩

theorem lettersIso (n : Nat) : Isometry (letters n) where
  distance x y := by simp [dist5,letters,alphabet_delta]
  onto w := by
    let f := fun k => alphabet (inverse (⟨n/k%6,Nat.mod_lt _ (by decide)⟩ : Fin 6))
    exact ⟨⟨f 1 w.a,f 6 w.b,f 36 w.c,f 216 w.d,f 1296 w.e⟩,by simp [letters,f,alphabet_right]⟩

def action (n : Nat) : Word5 → Word5 :=
  axes (axisScripts[n%120]?.getD []) ∘ letters (n/120)

theorem actionIso (n : Nat) : Isometry (action n) := (lettersIso _).comp (axesIso _)

def total (xs : List α) (f : α → Nat) : Nat := (xs.map f).sum

theorem total_add (xs : List α) (f g : α → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [total,List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem total_zero (xs : List α) : total xs (fun _ => 0) = 0 := by
  induction xs <;> simp_all [total]

theorem total_swap (xs : List α) (ys : List β) (f : α → β → Nat) :
    total xs (fun x => total ys (f x)) = total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil => exact (total_zero ys).symm
  | cons x xs ih =>
    change total ys (f x) + total xs _ = total ys (fun y => f x y + total xs _)
    rw [ih, total_add]

theorem total_mono {xs : List α} {f g : α → Nat} (h : ∀ x ∈ xs, f x ≤ g x) :
    total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    exact Nat.add_le_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem term_le_total {xs : List α} {x : α} (hx : x ∈ xs) (f : α → Nat) :
    f x ≤ total xs f := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    change f x ≤ f y + total ys f
    rcases List.mem_cons.mp hx with rfl | h
    · omega
    · have := ih h; omega

theorem total_cap {xs : List α} {f : α → Nat} {d : Nat} (h : ∀ x ∈ xs, f x ≤ d) :
    total xs f ≤ xs.length * d := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have hx := h x (by simp)
    have hy := ih (fun y hy => h y (by simp [hy]))
    change f x + total xs f ≤ (xs.length+1)*d
    rw [Nat.add_mul,Nat.one_mul]
    omega

abbrev Charge := Center × Nat

def earned (c : Center) (r : Charge) : Nat := if hit c r.1 then r.2 else 0

theorem cover_weight {C : List Center} (cover : Covered C) (rows : List Charge) :
    total rows Prod.snd ≤ total C (fun c => total rows (earned c)) := by
  rw [total_swap]
  apply total_mono
  intro r _
  obtain ⟨c,hc,h⟩ := cover r.1
  simpa only [earned,h,ite_true] using term_le_total hc (fun u => earned u r)
   
theorem total_append (xs ys : List α) (f : α → Nat) :
    total (xs++ys) f = total xs f + total ys f := by simp [total]

theorem distance_comm (x y : Point) : distance x y = distance y x := by
  have h : ∀ a b : Symbol, delta a b = delta b a := by decide
  simp only [distance,dist5]
  rw [h (decode x.val).a (decode y.val).a, h (decode x.val).b (decode y.val).b,
    h (decode x.val).c (decode y.val).c, h (decode x.val).d (decode y.val).d,
    h (decode x.val).e (decode y.val).e]

end LeapsInBounds.Proofs.K362Lower16
end

-- Shapes
/-! Certificates for classifying the possible layers by successive addition of one center. A positive witness for an augmentation consists of a child index and an isometry whose image agrees with that child up to row permutation. The code does not assume any classification is complete. -/

section

set_option maxRecDepth 12000
set_option maxHeartbeats 0
set_option Elab.async false

namespace LeapsInBounds.Proofs.K362Lower16

def pointList : Nat → Nat → List Point
  | 0, _ => []
  | n+1, v => ⟨(v % 256) % 243, Nat.mod_lt _ (by decide)⟩ :: pointList n (v / 256)

structure Shapes where
  width : Nat
  count : Nat
  entries : Nat

def Shapes.get (s : Shapes) (i : Nat) : List Point :=
  pointList s.width ((s.entries >>> (32*i)) % 4294967296)

def tagAt (row : Nat) (z : Point) : Nat := (row >>> (32*z.val)) % 4294967296

def jump (xs : List Point) (s : Shapes) (row : Nat) (z : Point) : Bool :=
  let v := tagAt row z
  decide (((z::xs).map (pointMap (action (v/s.count)))).Perm (s.get (v%s.count)))

def Leads (s t : Shapes) : Prop := ∀ i, i < s.count → ∀ z : Point,
  ∃ j, j < t.count ∧ Related (z::s.get i) (t.get j)

def Represents (k : Nat) (s : Shapes) : Prop :=
  ∀ A : List Point, A.length = k → ∃ i, i < s.count ∧ Related A (s.get i)

theorem jump_sound {xs s row} (pos : 0 < s.count) (ok : ∀ z, jump xs s row z = true)
    (z : Point) : ∃ j, j < s.count ∧ Related (z::xs) (s.get j) :=
  ⟨_,Nat.mod_lt _ pos,_,actionIso _,of_decide_eq_true (ok z)⟩

theorem represents_step {k s t} (base : Represents k s) (step : Leads s t) :
    Represents (k+1) t := by
  intro A len
  cases A with
  | nil => simp at len
  | cons x tail =>
    obtain ⟨i,hi,rel⟩ := base tail (by simpa using len)
    obtain ⟨z,hz⟩ := rel.cons x
    obtain ⟨j,hj,out⟩ := step i hi z
    exact ⟨j,hj,hz.trans out⟩

def Closed (s : Shapes) := ∀ i, i < s.count → ¬ Possible (s.get i)

theorem no_slice {k s A} (rep : Represents k s) (cl : Closed s) (sz : A.length = k) : ¬ Possible A := by
  obtain ⟨i,hi,rel⟩ := rep A sz
  exact fun poss => cl i hi (rel.possible poss)

/-- Each 32-bit entry stores up to four base-three point indices, one byte per point. -/
def s0 : Shapes := ⟨0,1,0x0⟩
def s1 : Shapes := ⟨1,1,0x0⟩
def s2 : Shapes := ⟨2,6,0x79000000280000000d00000004000000010000000000⟩
def s3 : Shapes := ⟨3,41,0xf2790000a12800006b28000062280000860d0000740d0000710d00006e0d00006d0d00007d0400007704000076040000750400007a010000780100007900000050280000350d0000230d0000200d00002c0400002604000025040000240400002901000027010000280000001a0d0000110400000b0400000a0400000e0100000c0100000d000000080400000501000003010000040000000201000001000000000000⟩
def s4 : Shapes := ⟨4,570,0xeb622800f2740d00ef740d00ec740d00f2710d00f0710d00f16e0d00f06e0d00f26d0d00f27d0400f2770400f1770400f0770400f2760400f2750400f27a0100f2780100f27900009a6228009d592800a05628009f562800a1552800a0532800a1522800a1512800845f2800865e28009e740d00a1710d009f710d00a16e0d00a06e0d009f6e0d00a16d0d00a16c0d0098710d0096710d0098700d0092710d00976e0d00966e0d00986d0d00966d0d00a17d0400a1770400a07704009f770400a1760400a17504009e7704009e7604009c7604009e750400a17a0100a1780100a0780100a179000084710d00856e0d00866d0d00866c0d007b710d007d700d007c6e0d007d6d0d007b6d0d007d6c0d007a6d0d00786d0d0086770400857704008477040086760400867504008377040083760400817604008375040082750400867a01008678010085780100867900007c7704007d7604007d7504007a760400787604007a750400797504007d7a01007d7801007c7801007d7900007a780100797801007a7900007979000056502800555028005250280051502800a1350d008f350d008c350d0089350d0088350d0087350d009e230d009d230d009a230d0099230d009f200d00a12c04009b2c04009a2c0400992c0400a1260400a02604009f260400a1250400a1240400a12901009f290100a1270100a128000086350d0074350d0071350d006e350d006d350d006c350d0086230d0083230d0082230d0080230d007f230d007e230d0086200d0084200d00861d0d00851d0d00841d0d00861c0d00861b0d007a230d0079230d0076230d0075230d007c200d007b200d007d1f0d0075200d00862c0400802c04007f2c04007e2c0400862604008526040084260400862504008624040083260400822604008126040083250400812504008324040086290100842901008627010085270100862800007d2c0400772c0400762c0400752c04007d2604007c2604007b2604007d2504007d2404007a26040079260400782604007a250400782504007a240400792404007d2901007b2901007d2701007c2701007d2800007a290100782901007a270100792701007a280000792800006b350d006b230d0068230d0065230d006b200d0069200d006b1d0d006a1d0d00691d0d006b1c0d006b1b0d0062230d0062200d0060200d00621f0d005c200d00621d0d00611d0d00601d0d00621c0d00601c0d00621b0d005f1d0d005f1c0d005d1c0d005f1b0d005e1b0d0058200d00591f0d006b2c04006b2604006a260400692604006b2504006b2404006826040068250400662504006824040067240400652604006525040064250400652404006b2901006b2701006a270100692701006b280000622c040062260400612604006026040062250400622404005f2604005f2504005d2504005f2404005e2404005c2604005c2504005b2504005c2404005b24040062290100622701006127010060270100622800005f2901005f2701005e2701005d2701005f2800005e280000711a0d006d1a0d006c1a0d0086110400801104007f1104007e110400850b0400840b0400860a0400860e0100840e0100860c0100860d00007d1104007711040076110400751104007d0b04007c0b04007b0b04007d0a04007d090400790b0400780b04007a0a0400780a04007d0e01007b0e01007d0c01007c0c01007d0d00007a0e0100780e01007a0c0100790c01007a0d0000790d0000741104006e1104006d1104006c110400740b0400730b0400720b0400740a040074090400710b0400700b04006f0b0400710a04006f0a040071090400700904006d0b04006c0b04006e0a04006d0a04006c0a0400740e0100720e0100740c0100730c0100720c0100740d0000710e01006f0e0100710c0100700c01006f0c0100710d0000700d00006e0e01006e0c01006d0c01006c0c01006e0d00006d0d000076080400750804007d0501007b0501007d0301007d0400007a050100780501007a030100790301007a040000790400007705010075050100770301007603010075030100770400007604000075040000780201007a0100007901000078010000790000004d230d004e200d00502c0400502604004f2604004e260400502504005024040050290100502701005028000033200d00341d0d00351c0d00351b0d002a200d002c1f0d00352604003426040033260400352504003524040032260400322504003025040032240400352901003527010034270100352800002b2604002c2504002c240400292504002725040029240400282404002c2901002c2701002b2701002c28000029270100282701002928000028280000201a0d001c1a0d001b1a0d00351104002f1104002e1104002d110400340b0400330b0400350a0400350e0100330e0100350c0100350d00002c1104002611040025110400241104002c0b04002b0b04002a0b04002c0a04002c090400280b0400270b0400290a0400270a04002c0e01002a0e01002c0c01002b0c01002c0d0000290e0100270e0100290c0100280c0100290d0000280d000023110400230b0400220b0400210b0400230a040023090400200b0400200a04001e0a0400200904001f0904001d0a04001c0a0400230e0100230c0100220c0100210c0100230d0000200e0100200c01001f0c01001e0c0100200d00001f0d000025080400240804002c0501002a0501002c0301002c04000029050100270501002903010028030100290400002804000026050100240501002603010025030100240301002604000025040000240400002702010029010000280100002701000028000000190b0400180b04001a0a04001a0e01001a0c01001a0d0000100b0400110a0400110904000e0a04000c0a0400110e0100110c0100100c0100110d00000e0c01000d0c01000e0d00000d0d00000a08040009080400110501000f05010011030100110400000e0501000c0501000e0301000d0301000e0400000d0400000b0501000b0301000a030100090301000b0400000a0400000c0201000e0100000d0100000c0100000d00000008050100080301000804000005030100040301000504000004040000030201000501000004010000030100000400000002010000010100000100000000000000⟩

theorem base : Represents 0 s0 := by
  intro A len
  obtain rfl : A = [] := List.length_eq_zero_iff.mp len
  exact ⟨0,by decide,Related.refl []⟩

def UpTo (P : Nat → Prop) (n : Nat) := ∀ i, i < n → P i

theorem upZero {P} : UpTo P 0 := by intro i h; omega

theorem upOne {P n} (prev : UpTo P n) (last : P n) : UpTo P (n+1) := by
  intro i hi
  by_cases e : i = n
  · exact e ▸ last
  · exact prev i (by omega)

theorem upBlock {P off n} (prev : UpTo P off) (block : ∀ j : Fin n, P (off+j.val)) :
    UpTo P (off+n) := by
  intro i hi
  by_cases h : i < off
  · exact prev i h
  · let j : Fin n := ⟨i-off,by omega⟩
    have eq : off+j.val = i := by dsimp [j]; omega
    exact eq ▸ block j

def AtStep (s t : Shapes) (i : Nat) := ∀ z : Point,
  ∃ j, j < t.count ∧ Related (z::s.get i) (t.get j)


end LeapsInBounds.Proofs.K362Lower16
end

-- Moves
/-! For every representative of size below four and each of the 243 choices for the new point, a table entry specifies a child and an isometry. There are 1, 1, 6 and 41 parents on the four successive levels. In each row the least significant 32-bit field belongs to point zero. A tag v specifies child v mod N and isometry v / N, where N is the size of the next level. -/

section

set_option maxRecDepth 12000
set_option maxHeartbeats 0
set_option Elab.async false

namespace LeapsInBounds.Proofs.K362Lower16

/-- Six bits per character. The kernel checks every decoded isometry and child index. -/
elab "jumpData% " s:str : term => do
  let alphabet := "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toList
  let mut packed := 0
  for c in s.getString.toList do packed := (packed <<< 6) + alphabet.idxOf c
  return Lean.mkNatLit packed

theorem advance0_0 : AtStep s0 s1 0 :=
  jump_sound (row := (jumpData% "iKuAAGKzgAAWw4AAgleAAFxfgAAQb4AAda+AAE+3gAADx4AAh52AAGGlgAAVtYAAgUmAAFtRgAAPYYAAdKGAAE6pgAACuYAAhYGAAF+JgAATmYAAfy2AAFk1gAANRYAAcoWAAEyNgAAAnYAAiH6AAGKGgAAWloAAgiqAAFwygAAQQoAAdYKAAE+KgAADmoAAh3CAAGF4gAAViIAAgRyAAFskgAAPNIAAdHSAAE58gAACjIAAhVSAAF9cgAATbIAAfwCAAFkIgAANGIAAcliAAExggAAAcIAAiCSAAGIsgAAWPIAAgdCAAFvYgAAP6IAAdSiAAE8wgAADQIAAhxaAAGEegAAVLoAAgMKAAFrKgAAO2oAAdBqAAE4igAACMoAAhPqAAF8CgAATEoAAfqaAAFiugAAMvoAAcf6AAEwGgAAAFoAAiKQAAGKsAAAWvAAAglAAAFxYAAAQaAAAdagAAE+wAAADwAAAh5YAAGGeAAAVrgAAgUIAAFtKAAAPWgAAdJoAAE6iAAACsgAAhXoAAF+CAAATkgAAfyYAAFkuAAANPgAAcn4AAEyGAAAAlgAAiHcAAGJ/AAAWjwAAgiMAAFwrAAAQOwAAdXsAAE+DAAADkwAAh2kAAGFxAAAVgQAAgRUAAFsdAAAPLQAAdG0AAE51AAAChQAAhU0AAF9VAAATZQAAfvkAAFkBAAANEQAAclEAAExZAAAAaQAAiB0AAGIlAAAWNQAAgckAAFvRAAAP4QAAdSEAAE8pAAADOQAAhw8AAGEXAAAVJwAAgLsAAFrDAAAO0wAAdBMAAE4bAAACKwAAhPMAAF77AAATCwAAfp8AAFinAAAMtwAAcfcAAEv/AAAADwAAiJUAAGKdAAAWrQAAgkEAAFxJAAAQWQAAdZkAAE+hAAADsQAAh4cAAGGPAAAVnwAAgTMAAFs7AAAPSwAAdIsAAE6TAAACowAAhWsAAF9zAAATgwAAfxcAAFkfAAANLwAAcm8AAEx3AAAAhwAAiGgAAGJwAAAWgAAAghQAAFwcAAAQLAAAdWwAAE90AAADhAAAh1oAAGFiAAAVcgAAgQYAAFsOAAAPHgAAdF4AAE5mAAACdgAAhT4AAF9GAAATVgAAfuoAAFjyAAANAgAAckIAAExKAAAAWgAAiA4AAGIWAAAWJgAAgboAAFvCAAAP0gAAdRIAAE8aAAADKgAAhwAAAGEIAAAVGAAAgKwAAFq0AAAOxAAAdAQAAE4MAAACHAAAhOQAAF7sAAAS/AAAfpAAAFiYAAAMqAAAcegAAEvwAAAAAA")) (by decide) (by decide +kernel)

theorem advance1_0 : AtStep s1 s2 0 :=
  jump_sound (row := (jumpData% "BEVdQAC2HUAAtq0AA619QAAePUAAHs0AA63pAAAeqQAAHsPABCwNQACczUAAnV0AA5QtQAAE7UAABX0AA5SZAAAFWQAABXPABCxVAACdFQAAnS/AA5R1AAAFNQAABU/AA5SGwAAFRsAABUyABEElQACx5UAAsnUAA6lFQAAaBUAAGpUAA6mxAAAacQAAGovABCfVQACYlUAAmSUAA4/1QAAAtUAAAUUAA5BhAAABIQAAATvABCgdAACY3QAAmPfAA5A9AAAA/QAAARfAA5BOwAABDsAAARSABEFJAACyCQAAsiPAA6lpAAAaKQAAGkPAA6l6wAAaOsAAGkCABCf5AACYuQAAmNPAA5AZAAAA2QAAAPPAA5AqwAAA6sAAAPCABCgBwACYwcAAmMeAA5AhwAAA4cAAAOeAA5AkgAAA5IAAAOXABESpQAC1aUAAtfkAA6zJQAAdiUAAHhkAA601AAAd9QAAHg/ABCtZQACcGUAAnKkAA5N5QAAEOUAABMkAA5PlAAAEpQAABL/ABCuhAACcYQAAnHvAA5PBAAAEgQAABJvAA5PSwAAEksAABJiABEBxQACxMUAAscEAA6iRQAAZUUAAGeEAA6j9AAAZvQAAGdfABCchQACX4UAAmHEAA49BQAAAAUAAAJEAA4+tAAAAbQAAAIfABCdpAACYKQAAmEPAA4+JAAAASQAAAGPAA4+awAAAWsAAAGCABECVAACxVQAAsW/AA6i1AAAZdQAAGY/AA6jGwAAZhsAAGYyABCdFAACYBQAAmB/AA49lAAAAJQAAAD/AA492wAAANsAAADyABCdNwACYDcAAmBOAA49twAAALcAAADOAA49wgAAAMIAAADHABESpAAC1aQAAtYPAA6zJAAAdiQAAHaPAA6zawAAdmsAAHaCABCtZAACcGQAAnDPAA5N5AAAEOQAABFPAA5OKwAAESsAABFCABCthwACcIcAAnCeAA5OBwAAEQcAABEeAA5OEgAAERIAABEXABEBxAACxMQAAsUvAA6iRAAAZUQAAGWvAA6iiwAAZYsAAGWiABCchAACX4QAAl/vAA49BAAAAAQAAABvAA49SwAAAEsAAABiABCcpwACX6cAAl++AA49JwAAACcAAAA+AA49MgAAADIAAAA3ABEBwwACxMMAAsTaAA6iQwAAZUMAAGVaAA6iTgAAZU4AAGVTABCcgwACX4MAAl+aAA49AwAAAAMAAAAaAA49DgAAAA4AAAATABCcggACX4IAAl+HAA49AgAAAAIAAAAHAA49AQAAAAEAAAAA")) (by decide) (by decide +kernel)

theorem advance2_0 : AtStep s2 s3 0 :=
  jump_sound (row := (jumpData% "HS9QQATccEAE4EWAGSGAQADOoEAA0nWAGSRfgADRf4AA0jZAHIJYQAQveEAEM02AGHSIQAAhqEAAJX2AGHdngAAkh4AAJT5AHIRBgAQxYYAEMhhAGHZxgAAjkYAAJEhAGHbqwAAkCsAAJDLAHRJ8QAS/nEAEw3GAGQSsQACxzEAAtaGAGQeLgAC0q4AAtWJAHGWEQAQSpEAEFnmAGFe0QAAE1EAACKmAGFqTgAAHs4AACGpAHGdtgAQUjYAEFURAGFmdgAAGvYAAB3RAGFoWwAAHNsAAB17AHRNvgATAj4AEwUZAGQWfgACyv4AAs3ZAGQYYwACzOMAAs2DAHGZ3gAQTl4AEFE5AGFingAAFx4AABn5AGFkgwAAGQMAABmjAHGazQAQT00AEE/tAGFjjQAAGA0AABitAGFj2wAAGFsAABiCAHSqCQATXokAE23eAGRyyQADJ0kAAzaeAGR+RgADMsYAAzWhAHH2KQAQqqkAELn+AGG+6QAAc2kAAIK+AGHKZgAAfuYAAIHBAHH9zgAQsk4AELUpAGHGjgAAew4AAH3pAGHIcwAAfPMAAH2TAHQ2uQAS6zkAEvqOAGP/eQACs/kAAsNOAGQK9gACv3YAAsJRAHGC2QAQN1kAEEauAGFLmQAAABkAAA9uAGFXFgAAC5YAAA5xAHGKfgAQPv4AEEHZAGFTPgAAB74AAAqZAGFVIwAACaMAAApDAHQ6hgAS7wYAEvHhAGQDRgACt8YAArqhAGQFKwACuasAArpLAHGGpgAQOyYAED4BAGFPZgAAA+YAAAbBAGFRSwAABcsAAAZrAHGHlQAQPBUAEDy1AGFQVQAABNUAAAV1AGFQowAABSMAAAVKAHSp/gATXn4AE2FZAGRyvgADJz4AAyoZAGR0owADKSMAAynDAHH2HgAQqp4AEK15AGG+3gAAc14AAHY5AGHAwwAAdUMAAHXjAHH3DQAQq40AEKwtAGG/zQAAdE0AAHTtAGHAGwAAdJsAAHTCAHQ2rgAS6y4AEu4JAGP/bgACs+4AArbJAGQBUwACtdMAArZzAHGCzgAQN04AEDopAGFLjgAAAA4AAALpAGFNcwAAAfMAAAKTAHGDvQAQOD0AEDjdAGFMfQAAAP0AAAGdAGFMywAAAUsAAAFyAHQ2pwAS6ycAEuvHAGP/ZwACs+cAArSHAGP/tQACtDUAArRcAHGCxwAQN0cAEDfnAGFLhwAAAAcAAACnAGFL1QAAAFUAAAB8AHGCwwAQN0MAEDdqAGFLgwAAAAMAAAAqAGFLgQAAAAEAAAAA")) (by decide) (by decide +kernel)

theorem advance2_1 : AtStep s2 s3 1 :=
  jump_sound (row := (jumpData% "BNxwwDWCMIAE3HCAAM6gwDF0YIAAzqCAANGAADF3P8AA0X/ABC94wDTVOIAEL3iAACGowDDHaIAAIaiAACSIADDKR8AAJIfABDFiADTXIcAEMWHAACOSADDJUcAAI5HAACQLQDDJywAAJAsABL+cwDVlXIAEv5yAALHMwDFXjIAAscyAALSsADFaa8AAtKvABBKkwDS4ZIAEEqSAAATUwDCqlIAABNSAAAe0ADCtc8AAB7PABBSOADS6TcAEFI3AAAa+ADCsfcAABr3AAAc3QDCs9wAABzcABMCQADVmT8AEwI/AALLAADFYf8AAsr/AALM5QDFY+QAAszkABBOYADS5V8AEE5fAAAXIADCrh8AABcfAAAZBQDCsAQAABkEABBPTwDS5k4AEE9OAAAYDwDCrw4AABgOAAAYXQDCr1wAABhcABNeiwDV9YoAE16KAAMnSwDFvkoAAydKAAMyyADFyccAAzLHABCqqwDTQaoAEKqqAABzawDDCmoAAHNqAAB+6ADDFecAAH7nABCyUADTSU8AELJPAAB7EADDEg8AAHsPAAB89QDDE/QAAHz0ABLrOwDVgjoAEus6AAKz+wDFSvoAArP6AAK/eADFVncAAr93ABA3WwDSzloAEDdaAAAAGwDClxoAAAAaAAALmADCopcAAAuXABA/AADS1f8AED7/AAAHwADCnr8AAAe/AAAJpQDCoKQAAAmkABLvCADVhgcAEu8HAAK3yADFTscAArfHAAK5rQDFUKwAArmsABA7KADS0icAEDsnAAAD6ADCmucAAAPnAAAFzQDCnMwAAAXMABA8FwDS0xYAEDwWAAAE1wDCm9YAAATWAAAFJQDCnCQAAAUkABNegADV9X8AE15/AAMnQADFvj8AAyc/AAMpJQDFwCQAAykkABCqoADTQZ8AEKqfAABzYADDCl8AAHNfAAB1RQDDDEQAAHVEABCrjwDTQo4AEKuOAAB0TwDDC04AAHROAAB0nQDDC5wAAHScABLrMADVgi8AEusvAAKz8ADFSu8AArPvAAK11QDFTNQAArXUABA3UADSzk8AEDdPAAAAEADClw8AAAAPAAAB9QDCmPQAAAH0ABA4PwDSzz4AEDg+AAAA/wDCl/4AAAD+AAABTQDCmEwAAAFMABLrKQDVgigAEusoAAKz6QDFSugAArPoAAK0NwDFSzYAArQ2ABA3SQDSzkgAEDdIAAAACQDClwgAAAAIAAAAVwDCl1YAAABWABA3RQDSzkQAEDdEAAAABQDClwQAAAAEAAAAAgDClwEAAAAB")) (by decide) (by decide +kernel)

theorem advance2_2 : AtStep s2 s3 2 :=
  jump_sound (row := (jumpData% "M6hwDmQC8AAzqvAOZABgDmQAQAAzquAAM6hgADOoUAAzqEAACGpwDjjE8AAIbPAOOMJgDjjCQAAIbOAACGpgAAhqUAAIakAACOTADjk/QAAI50AOOTywDjk8kAAI5zAACOSwAAjkoAAI5JAALHNwDlzN8AAsdfAOXMtgDlzLQAAsdeAALHNgACxzUAAsc0AAATVwDjGP8AABN/AOMY1gDjGNQAABN+AAATVgAAE1UAABNUAAAa/ADjIKQAABskAOMgewDjIHkAABsjAAAa+wAAGvoAABr5AALLBADl0KwAAsssAOXQgwDl0IEAAssrAALLAwACywIAAssBAAAXJADjHMwAABdMAOMcowDjHKEAABdLAAAXIwAAFyIAABchAAAYEgDjHboAABg6AOMdkQDjHgkAABg5AAAYEQAAGBAAABiJAAMnTwDmLPcAAyd3AOYszgDmLMwAAyd2AAMnTgADJ00AAydMAABzbwDjeRcAAHOXAON47gDjeOwAAHOWAABzbgAAc20AAHNsAAB7FADjgLwAAHs8AOOAkwDjgJEAAHs7AAB7EwAAexIAAHsRAAKz/wDluacAArQnAOW5fgDluXwAArQmAAKz/gACs/0AArP8AAAAHwDjBccAAABHAOMFngDjBZwAAABGAAAAHgAAAB0AAAAcAAAHxADjDWwAAAfsAOMNQwDjDUEAAAfrAAAHwwAAB8IAAAfBAAK3zADlvXQAArf0AOW9SwDlvUkAArfzAAK3ywACt8oAArfJAAAD7ADjCZQAAAQUAOMJawDjCWkAAAQTAAAD6wAAA+oAAAPpAAAE2gDjCoIAAAUCAOMKWQDjCtEAAAUBAAAE2QAABNgAAAVRAAMnRADmLOwAAydsAOYswwDmLMEAAydrAAMnQwADJ0IAAydBAABzZADjeQwAAHOMAON44wDjeOEAAHOLAABzYwAAc2IAAHNhAAB0UgDjefoAAHR6AON50QDjekkAAHR5AAB0UQAAdFAAAHTJAAKz9ADluZwAArQcAOW5cwDluXEAArQbAAKz8wACs/IAArPxAAAAFADjBbwAAAA8AOMFkwDjBZEAAAA7AAAAEwAAABIAAAARAAABAgDjBqoAAAEqAOMGgQDjBvkAAAEpAAABAQAAAQAAAAF5AAKz7ADluZQAArQUAOW5awDlueMAArQTAAKz6wACs+oAArRjAAAADADjBbQAAAA0AOMFiwDjBgMAAAAzAAAACwAAAAoAAACDAAAABgEDdC4AEDduAaWchQDjBYMAIG6tAGFLhQDClwQAAAAD")) (by decide) (by decide +kernel)

theorem advance2_3 : AtStep s2 s3 3 :=
  jump_sound (row := (jumpData% "CGrADo9I8AAIdPAOj0PQDo9GQAAId3AACG/QAAhyUAAIckAOjz6wDo9BIAAIdOAOjz6QDo/iQA6PPoAACG/ADo9BEAAIcjAACGqwAAhtMAAIbSAACGqgDo9GMAAIbRAACGqQAAhqgAAJDkAAATXADogT8AABP/AOiA7QDogRQAABQnAAATrQAAE9UAABPUAOiAmwDogMIAABP+AOiAmQDoitQA6ICYAAATrADogMEAABPTAAATWwAAE4MAABOCAAATWgDogRMAABOBAAATWQAAE1gAAB2UAAAXJwDohQoAABfKAOiEuADt7rMAABfyAAAXeAAAF6AAAs2TAOiEZgEI9H0AABfJAascqwDohdAA6IWqAAAXdwDohfwAABmyAAAXJgAAF04AEE/9AAAXJQDohvIAABi8AGFj6wAAGGoAABiQAABzdADo4VcAAHQXAOjhBQDo4SwAAHQ/AABzxQAAc+0AAHPsAOjgswDo4NoAAHQWAOjgsQDo6uwA6OCwAABzxADo4NkAAHPrAABzcwAAc5sAAHOaAABzcgDo4SsAAHOZAABzcQAAc3AAAH2sAAAAJADobgcAAADHAOhttQDobdwAAADvAAAAdQAAAJ0AAACcAOhtYwDobYoAAADGAOhtYQDod5wA6G1gAAAAdADobYkAAACbAAAAIwAAAEsAAABKAAAAIgDobdsAAABJAAAAIQAAACAAAApcAAAD7wDocdIAAASSAOhxgADt23sAAAS6AAAEQAAABGgAArpbAOhxLgEI4UUAAASRAasJcwDocpgA6HJyAAAEPwDocsQAAAZ6AAAD7gAABBYAEDzFAAAD7QDoc7oAAAWEAGFQswAABTIAAAVYAABzZwDo4UoAAHQKAOjg+ADuSvMAAHQyAABzuAAAc+AAAynTAOjgpgEJUL0AAHQJAat46wDo4hAA6OHqAABztwDo4jwAAHXyAABzZgAAc44AEKw9AABzZQDo4zIAAHT8AGHAKwAAdKoAAHTQAAAAFwDobfoAAAC6AOhtqADt16MAAADiAAAAaAAAAJAAAraDAOhtVgEI3W0AAAC5AasFmwDobsAA6G6aAAAAZwDobuwAAAKiAAAAFgAAAD4AEDjtAAAAFQDob+IAAAGsAGFM2wAAAVoAAAGAAAAADQEORDAAEuvQAbBsXgDt1YQAKIr4AGP/vgDKsyYAArRkActyzAEI2/IANg4vAasESQDobUcAJdZIASlKnQDH/vEABWhDAHGCzADzPPQAEDdyAURRCwDjBgMAIG6xAGFLiQDClwgAAAAH")) (by decide) (by decide +kernel)

theorem advance2_4 : AtStep s2 s3 4 :=
  jump_sound (row := (jumpData% "TXwDpaiAAABZAAOlpKgDvxAUAABbjAAAVSgAAFe0AA0j1AOloNAEKxu0AABaRAazudwDqWBYA6lefAAAVmwDqWJUAAJU9AAAUVAAAFPcAEMh9AAAUpQDqXG0AAJFlAGHbxwAAkG8AAJDmAOlnPgEPRDUAABY/AbFrvwDu1V4A7tTnAAAVSQDu1d0AAtWkAcxxiQEJ2ygBCdqxAawDVgDpbHsA6WxVAawDCADpbKcABpcNAAAUUwEJ3HQAEFUsAawD/gDpbZ0AIZn1AGFodgDDwX8AAB2VAAATXgAAFAEAEwU1AAATrwDu3WQAAs4dAGQYfwACzScAAs2eAAATXQEJ4EwAEFFUAawH1gDpcXUAJhc9AGFkngDIPscAABm9AHGa6QAQT5EAEFAIAGFjqADjRJEAABjHAGFj9gAAGHUAABibAAAAJwDpVugAAAMIAOlV8gDvsM0AAAOrAAACEgAAArUAAzW9AOlU/AEKs7UAAANZAazbPwDqRN4A6kRnAAACYwDqRV0AAIIFAAABHAAAAb8AELVFAAABbQDqSTUAAH4tAGHIjwAAfTcAAH2uAOlUBgEPMP0AAAMHAbFYhwDuwiYA7sGvAAACEQDuwqUAAsJsAcxeUQEJx/ABCcd5AavwHgDpWUMA6VkdAavv0ADpWW8ABoPVAAABGwEJyTwAEEH0AavwxgDpWmUAIYa9AGFVPgDDrkcAAApdAAAAJgAAAMkAEvH9AAAAdwDuyiwAArrlAGQFRwACue8AArpmAAAAJQEJzRQAED4cAav0ngDpXj0AJgQFAGFRZgDIK48AAAaFAHGHsQAQPFkAEDzQAGFQcADjMVkAAAWPAGFQvgAABT0AAAVjAAAAGAEQE7kAE2FpAbI7QwDvpOQAKeesAGR0swDMDzYAAynUAc1BDQEKqq4AN2q6AazS3ADqPAEAKBhUASqmhADKQSYABsR8AHH3HQD0mGAAEKw+AUWsTgDlSNwAIcpGAGHALADD8nQAAHTRAdHBNwEPKtgAOar4AbFTBgDuvCsALtkOASzmwgDRAeAACQTjAcxZdAEJwpkAV2LcAavq8ADpU+4AJrzvAezH8wDI5ZgABlEBAVVv7AEUkpcAMY4NAgfPBQDj7KoAIVbLASTKewDDfvkAAOggAHQ2twD7WRoAEuvYAUxtCADwi4MAKIsAAGP/xgDKsy4AArRrAVnwFgEZFK0ANg43AgxRGwDobsAAJdb1ASlKpQDH/yMABWhKAHGC1ADzPPwAEDd5AURREwDjBZEAIG64AGFLkADClw8AAAAO")) (by decide) (by decide +kernel)

theorem advance2_5 : AtStep s2 s3 5 :=
  jump_sound (row := (jumpData% "KAEQbScAE4EvAbKRzwDv/a4AKjAgAGSRlwDMVMgAA0j2Ac2UtwELAJYAN7KKAa0oIADqkb8AKIFLASrrcgDKqsEABwqJAHIRHwD02xAAEMh+AUXuWgDltVkAIg1xAGHbyADENPsAAJDnAdIR/wEPfd4AOfIkAbGlaADvDwcALz8jAS0rDADRaJkACUrHAcyrMgEKFNEAV8hNAaw8/wDppiQAJyJfAe0tOwDJSzEABpcOAVWxVAEU+ScAMdEPAgg08QDkUucAIZn2ASUM2QDDwYAAASrPAHRN1wD7mOgAEwU2AUysMgDw99cAKMtJAGQYgADK8tMAAs2fAVounAEZfh8ANk5XAgy56QDo198AJhc+ASmKIQDIPsgABagXAHGa6gDze/0AEFAJAUSP6wDjRJIAIK3hAGFj9wDC1g8AABicAdLOVwEQOjYAOlFGAbJhwADvy18AMFuTAS2KLgDShQkACaqNAc1nigEK0SkAWOS9Aaz5VwDqYnwAKD7PAe5JqwDKZ6EABvbUAVYQdgEWFZcAMjDVAglRYQDlb1cAIfm8ASVsnwDEIUYAAYq+AdHntAEPUVMAX6V3AbF5gQDu4qYALv+JAfUKZQDRKFsACTc7Acx/7wEJ6RQAV4lXAawRawDpemkAJuNqAezubgDJDBMABnTsAjia8wEUuRIAMb2DAgf1gADkEyUAIXv+AST5TQDDpNAAARdsAVzOTgEhWBUAOO6tAhST3wDwsf4AKLeUASwqdwDK3x4ACEiWAj0dCQEZOygANjrLAgx3lgDolTsAJf4UASl2lQDIJuYABZS0AVSzoQDzaEgAMNHAAUR8XwDjLpwAIJp+ASQOLgDCwqwAACvTAHSqFwD8tVgAE2F2AU3IogDy1/0AKee5AGR0wADMD0MAAynfAVtLDAEbXkUAN2rHAg6aDwDquC4AJzOuASqmkQDJWzgABsSHAHH3KgD0mG0AEKxJAUWsWwDkYQIAIcpRAGHANwDD8n8AAHTcAV2KpgEiHB0AOasFAhVX5wDxdgYAKXPsASzmzwDLm3YACQTuAj3hEQEZ/zAANvcjAg07ngDpWUMAJsIcASoy7QDI6u4ABlEMAVVv+QD0JKAAMY4YAUU4twDj8qQAIVbWASTKhgDDfwQAAOgrAHQ2xAD7WScAEuvjAUxtFQDrIbwAKIsLAGP/0QDKszkAArR2AVnwIwD4pMoANg5CAUm44QDod5wAJdcAASlKsADH/y4ABWhVAHGC3wDzPQcAEDeEAURRHgDjBZwAIG7DAGFLmwDClxoAAAAZ")) (by decide) (by decide +kernel)

theorem advance3_0 : AtStep s3 s4 0 :=
  jump_sound (row := (jumpData% "Blb1TgEOUk4BDyeKBXWEzgAs4c4ALbcKBXYkmgAtgZoALamEBjFijgDov44A6ZTKBU/yDgAHTw4ACCRKBVCR2gAH7toACBbEBjHM6gDpKeoA6VHUBVBcagAHuWoAB+FUBVB2+AAH0/gAB9zUBlCyLgEIDy4BCORqBW9BrgAmnq4AJ3PqBW/hegAnPnoAJ2ZkBisfbgDifG4A41GqBUmu7gABC+4AAeEqBUpOugABq7oAAdOkBiuJygDi5soA4w60BUoZSgABdkoAAZ40BUoz2AABkNgAAZm0BlDnGgEIRBoBCGwEBW92mgAm05oAJvuEBW+RKAAm7igAJvcEBitUWgDisVoA4tlEBUnj2gABQNoAAWjEBUn+aAABW2gAAWREBithjADivowA4sdoBUnxDAABTgwAAVboBUn1dAABUnQAAVSrBlXqHgENRx4BDhxaBXR5ngAr1p4ALKvaBXUZagAsdmoALJ5UBjBXXgDntF4A6ImaBU7m3gAGQ94ABxkaBU+GqgAG46oABwuUBjDBugDoHroA6EakBU9ROgAGrjoABtYkBU9ryAAGyMgABtGkBk+m/gEHA/4BB9k6BW42fgAlk34AJmi6BW7WSgAmM0oAJls0BioUPgDhcT4A4kZ6BUijvgAAAL4AANX6BUlDigAAoIoAAMh0Bip+mgDh25oA4gOEBUkOGgAAaxoAAJMEBUkoqAAAhagAAI6EBk/b6gEHOOoBB2DUBW5ragAlyGoAJfBUBW6F+AAl4vgAJevUBipJKgDhpioA4c4UBUjYqgAANaoAAF2UBUjzOAAAUDgAAFkUBipWXADhs1wA4bw4BUjl3AAAQtwAAEu4BUjqRAAAR0QAAEl7BlXpmgENRpoBDW6EBXR5GgAr1hoAK/4EBXSTqAAr8KgAK/mEBjBW2gDns9oA59vEBU7mWgAGQ1oABmtEBU8A6AAGXegABmbEBjBkDADnwQwA58noBU7zjAAGUIwABlloBU739AAGVPQABlcrBk+megEHA3oBBytkBW41+gAlkvoAJbrkBW5QiAAlrYgAJbZkBioTugDhcLoA4ZikBUijOgAAADoAACgkBUi9yAAAGsgAACOkBiog7ADhfewA4YbIBUiwbAAADWwAABZIBUi01AAAEdQAABQLBk+mUAEHA1ABBwwsBW410AAlktAAJZusBW46OAAllzgAJZlvBioTkADhcJAA4XlsBUijEAAAABAAAAjsBUineAAABHgAAAavBioThADhcIQA4XK7BUijBAAAAAQAAAI7BUijAQAAAAEAAAAA")) (by decide) (by decide +kernel)

theorem advance3_1 : AtStep s3 s4 1 :=
  jump_sound (row := (jumpData% "Q5SUQEOUlABDlJPACzh0QAs4dAALOHPAC2BnQAtgZwALYGbAOi/kQDov5AA6L+PAAdPEQAHTxAAB08PAAfu3QAH7twAB+7bAOkp7QDpKewA6SnrAAe5bQAHuWwAB7lrAAfT+wAH0/oAB9P5AQgPMQEIDzABCA8vACaesQAmnrAAJp6vACc+fQAnPnwAJz57AOJ8cQDifHAA4nxvAAEL8QABC/AAAQvvAAGrvQABq7wAAau7AOLmzQDi5swA4ubLAAF2TQABdkwAAXZLAAGQ2wABkNoAAZDZAQhEHQEIRBwBCEQbACbTnQAm05wAJtObACbuKwAm7ioAJu4pAOKxXQDisVwA4rFbAAFA3QABQNwAAUDbAAFbawABW2oAAVtpAOK+jwDivo4A4r6NAAFODwABTg4AAU4NAAFSdwABUnYAAVJ1AQ1HIQENRyABDUcfACvWoQAr1qAAK9afACx2bQAsdmwALHZrAOe0YQDntGAA57RfAAZD4QAGQ+AABkPfAAbjrQAG46wABuOrAOgevQDoHrwA6B67AAauPQAGrjwABq47AAbIywAGyMoABsjJAQcEAQEHBAABBwP/ACWTgQAlk4AAJZN/ACYzTQAmM0wAJjNLAOFxQQDhcUAA4XE/AAAAwQAAAMAAAAC/AACgjQAAoIwAAKCLAOHbnQDh25wA4dubAABrHQAAaxwAAGsbAACFqwAAhaoAAIWpAQc47QEHOOwBBzjrACXIbQAlyGwAJchrACXi+wAl4voAJeL5AOGmLQDhpiwA4aYrAAA1rQAANawAADWrAABQOwAAUDoAAFA5AOGzXwDhs14A4bNdAABC3wAAQt4AAELdAABHRwAAR0YAAEdFAQ1GnQENRpwBDUabACvWHQAr1hwAK9YbACvwqwAr8KoAK/CpAOez3QDns9wA57PbAAZDXQAGQ1wABkNbAAZd6wAGXeoABl3pAOfBDwDnwQ4A58ENAAZQjwAGUI4ABlCNAAZU9wAGVPYABlT1AQcDfQEHA3wBBwN7ACWS/QAlkvwAJZL7ACWtiwAlrYoAJa2JAOFwvQDhcLwA4XC7AAAAPQAAADwAAAA7AAAaywAAGsoAABrJAOF97wDhfe4A4X3tAAANbwAADW4AAA1tAAAR1wAAEdYAABHVAQcDUwEHA1IBBwNRACWS0wAlktIAJZLRACWXOwAllzoAJZc5AOFwkwDhcJIA4XCRAAAAEwAAABIAAAARAAAEewAABHoAAAR5AOFwhwDhcIYA4XCFAAAABwAAAAYAAAAFAAAAAwAAAAIAAAAB")) (by decide) (by decide +kernel)

theorem advance3_2 : AtStep s3 s4 2 :=
  jump_sound (row := (jumpData% "EOg7UgufmFIBDlJSEAbK0gq+J9IALOHSEAdqngq+x54ALYGeEMKokgt6BZIA6L+SD+E4EgqYlRIAB08SD+HX3gqZNN4AB+7eEMMS7gt6b+4A6SnuD+GibgqY/24AB7luD+G8/AqZGfwAB9P8EOH4MguZVTIBCA8yEACHsgq35LIAJp6yEAEnfgq4hH4AJz5+ELxlcgtzwnIA4nxyD9r08gqSUfIAAQvyD9uUvgqS8b4AAau+ELzPzgt0LM4A4ubOD9tfTgqSvE4AAXZOD9t53AqS1twAAZDcEOItHguZih4BCEQeEAC8ngq4GZ4AJtOeEADXLAq4NCwAJu4sELyaXgtz914A4rFeD9sp3gqSht4AAUDeD9tEbAqSoWwAAVtsELynkAt0BJAA4r6QD9s3EAqSlBAAAU4QD9s7eAqSmHgAAVJ4EOcwIguejSIBDUciEAW/ogq9HKIAK9aiEAZfbgq9vG4ALHZuEMGdYgt4+mIA57RiD+As4gqXieIABkPiD+DMrgqYKa4ABuOuEMIHvgt5ZL4A6B6+D+CXPgqX9D4ABq4+D+CxzAqYDswABsjMEODtAguYSgIBBwQCD/98ggq22YIAJZOCEAAcTgq3eU4AJjNOELtaQgtyt0IA4XFCD9npwgqRRsIAAADCD9qJjgqR5o4AAKCOELvEngtzIZ4A4dueD9pUHgqRsR4AAGseD9purAqRy6wAAIWsEOEh7guYfu4BBzjuD/+xbgq3Dm4AJchuD//L/Aq3KPwAJeL8ELuPLgty7C4A4aYuD9oergqRe64AADWuD9o5PAqRljwAAFA8ELucYAty+WAA4bNgD9or4AqRiOAAAELgD9owSAqRjUgAAEdIEOcvnguejJ4BDUaeEAW/Hgq9HB4AK9YeEAXZrAq9NqwAK/CsEMGc3gt4+d4A57PeD+AsXgqXiV4ABkNeD+BG7AqXo+wABl3sEMGqEAt5BxAA58EQD+A5kAqXlpAABlCQD+A9+AqXmvgABlT4EODsfguYSX4BBwN+D/97/gq22P4AJZL+D/+WjAq284wAJa2MELtZvgtytr4A4XC+D9npPgqRRj4AAAA+D9oDzAqRYMwAABrMELtm8Atyw/AA4X3wD9n2cAqRU3AAAA1wD9n62AqRV9gAABHYEODsVAuYSVQBBwNUD/971Aq22NQAJZLUD/+APAq23TwAJZc8ELtZlAtytpQA4XCUD9npFAqRRhQAAAAUD9ntfAqRSnwAAAR8ELtZiAtytogA4XCID9npCAqRRggAAAAID9npAwqRRgMAAAAD")) (by decide) (by decide +kernel)

theorem advance3_3 : AtStep s3 s4 3 :=
  jump_sound (row := (jumpData% "Czh4QAs5BYALOQPACzh3AAs4dsALOQOACzh1QAs4dQALOHTAAdPIQAHUVYAB1FPAAdPHAAHTxsAB1FOAAdPFQAHTxQAB08TAAe5fQAHu7IAB7urAAe5eAAHuXcAB7uqAAe5cQAHuXAAB7lvACaewQAmoPYAJqDvACaevAAmnrsAJqDuACaetQAmnrQAJp6zAAEMAQABDjYAAQ4vAAEL/AABC/sAAQ4uAAEL9QABC/QAAQvzAAF2XQABeJIAAXiLAAF2WAABdlcAAXiKAAF2UQABdlAAAXZPACbTrQAm1eIAJtXbACbTqAAm06cAJtXaACbToQAm06AAJtOfAAFA7QABQyIAAUMbAAFA6AABQOcAAUMaAAFA4QABQOAAAUDfAAFOHQABUFIAAVBMAAFOGAABThcAAVBLAAFOEgABThEAAVS7ACvWsQAr2OYAK9jfACvWrAAr1qsAK9jeACvWpQAr1qQAK9ajAAZD8QAGRiYABkYfAAZD7AAGQ+sABkYeAAZD5QAGQ+QABkPjAAauTQAGsIIABrB7AAauSAAGrkcABrB6AAauQQAGrkAABq4/ACWTkQAllcYAJZW/ACWTjAAlk4sAJZW+ACWThQAlk4QAJZODAAAA0QAAAwYAAAL/AAAAzAAAAMsAAAL+AAAAxQAAAMQAAADDAABrLQAAbWIAAG1bAABrKAAAaycAAG1aAABrIQAAayAAAGsfACXIfQAlyrIAJcqrACXIeAAlyHcAJcqqACXIcQAlyHAAJchvAAA1vQAAN/IAADfrAAA1uAAANbcAADfqAAA1sQAANbAAADWvAABC7QAARSIAAEUcAABC6AAAQucAAEUbAABC4gAAQuEAAEmLACvWLQAr2GIAK9hbACvWKAAr1icAK9haACvWIQAr1iAAK9YfAAZDbQAGRaIABkWbAAZDaAAGQ2cABkWaAAZDYQAGQ2AABkNfAAZQnQAGUtIABlLMAAZQmAAGUJcABlLLAAZQkgAGUJEABlc7ACWTDQAllUIAJZU7ACWTCAAlkwcAJZU6ACWTAQAlkwAAJZL/AAAATQAAAoIAAAJ7AAAASAAAAEcAAAJ6AAAAQQAAAEAAAAA/AAANfQAAD7IAAA+sAAANeAAADXcAAA+rAAANcgAADXEAABQbACWS4QAllRYAJZUQACWS3AAlktsAJZUPACWS1gAlktUAJZl/AAAAIQAAAlYAAAJQAAAAHAAAABsAAAJPAAAAFgAAABUAAAa/AAAADQAAAkQA4XLBAAAACgAAAAkAAAJABUijBwAAAAYAAAAE")) (by decide) (by decide +kernel)

theorem advance3_4 : AtStep s3 s4 4 :=
  jump_sound (row := (jumpData% "Czh4gAs5BgALOQSACzh3gAs4d0ALOQRACzh2AAs4dcALOHWAAdPIgAHUVgAB1FSAAdPHgAHTx0AB1FRAAdPGAAHTxcAB08WAAe5fgAHu7QAB7uuAAe5egAHuXkAB7utAAe5dAAHuXMAB7lyACaewgAmoPgAJqDyACaevgAmnr0AJqDxACaeuAAmnrcAJp62AAEMAgABDjgAAQ4yAAEL/gABC/0AAQ4xAAEL+AABC/cAAQv2AAF2XgABeJQAAXiOAAF2WgABdlkAAXiNAAF2VAABdlMAAXZSACbTrgAm1eQAJtXeACbTqgAm06kAJtXdACbTpAAm06MAJtOiAAFA7gABQyQAAUMeAAFA6gABQOkAAUMdAAFA5AABQOMAAUDiAAFOHgABUFQAAVBPAAFOGgABThkAAVBOAAFOFQABThQAAU4TACvWsgAr2OgAK9jiACvWrgAr1q0AK9jhACvWqAAr1qcAK9amAAZD8gAGRigABkYiAAZD7gAGQ+0ABkYhAAZD6AAGQ+cABkPmAAauTgAGsIQABrB+AAauSgAGrkkABrB9AAauRAAGrkMABq5CACWTkgAllcgAJZXCACWTjgAlk40AJZXBACWTiAAlk4cAJZOGAAAA0gAAAwgAAAMCAAAAzgAAAM0AAAMBAAAAyAAAAMcAAADGAABrLgAAbWQAAG1eAABrKgAAaykAAG1dAABrJAAAayMAAGsiACXIfgAlyrQAJcquACXIegAlyHkAJcqtACXIdAAlyHMAJchyAAA1vgAAN/QAADfuAAA1ugAANbkAADftAAA1tAAANbMAADWyAABC7gAARSQAAEUfAABC6gAAQukAAEUeAABC5QAAQuQAAELjACvWLgAr2GQAK9heACvWKgAr1ikAK9hdACvWJAAr1iMAK9YiAAZDbgAGRaQABkWeAAZDagAGQ2kABkWdAAZDZAAGQ2MABkNiAAZQngAGUtQABlLPAAZQmgAGUJkABlLOAAZQlQAGUJQABlCTACWTDgAllUQAJZU+ACWTCgAlkwkAJZU9ACWTBAAlkwMAJZMCAAAATgAAAoQAAAJ+AAAASgAAAEkAAAJ9AAAARAAAAEMAAABCAAANfgAAD7QAAA+vAAANegAADXkAAA+uAAANdQAADXQAAA1zACWS4gAllRgAJZUTACWS3gAlkt0AJZUSACWS2QAlktgAJZLXAAAAIgAAAlgAAAJTAAAAHgAAAB0AAAJSAAAAGQAAABgAAAAXAAAADgAAAkYAAAJCAAAADAAAAAsBwuNAAAAACAqRRgYAAAAF")) (by decide) (by decide +kernel)

theorem advance3_5 : AtStep s3 s4 5 :=
  jump_sound (row := (jumpData% "Czh5Aq+J+MALOHjACzh4Aq+J98ALOHfACzh2gq+J9kALOHZAAdPJAqYlSMAB08jAAdPIAqYlR8AB08fAAdPGgqYlRkAB08ZAAe5gAqY/38AB7l/AAe5fAqY/3sAB7l7AAe5dgqY/3UAB7l1ACaexAq35MMAJp7DACaewAq35L8AJp6/ACaeugq35LkAJp65AAEMBAqSUgMAAQwDAAEMAAqSUf8AAQv/AAEL+gqSUfkAAQv5AAF2YAqSvF8AAXZfAAF2XAqSvFsAAXZbAAF2VgqSvFUAAXZVACbTsAq4Ga8AJtOvACbTrAq4GasAJtOrACbTpgq4GaUAJtOlAAFA8AqShu8AAUDvAAFA7AqShusAAUDrAAFA5gqShuUAAUDlAAFOIAqSlB8AAU4fAAFOHAqSlBsAAU4bAAFOFgqSmIkAAVKJACvWtAq9HLMAK9azACvWsAq9HK8AK9avACvWqgq9HKkAK9apAAZD9AqXifMABkPzAAZD8AqXie8ABkPvAAZD6gqXiekABkPpAAauUAqX9E8ABq5PAAauTAqX9EsABq5LAAauRgqX9EUABq5FACWTlAq22ZMAJZOTACWTkAq22Y8AJZOPACWTigq22YkAJZOJAAAA1AqRRtMAAADTAAAA0AqRRs8AAADPAAAAygqRRskAAADJAABrMAqRsS8AAGsvAABrLAqRsSsAAGsrAABrJgqRsSUAAGslACXIgAq3Dn8AJch/ACXIfAq3DnsAJch7ACXIdgq3DnUAJch1AAA1wAqRe78AADW/AAA1vAqRe7sAADW7AAA1tgqRe7UAADW1AABC8AqRiO8AAELvAABC7AqRiOsAAELrAABC5gqRjVkAAEdZACvWMAq9HC8AK9YvACvWLAq9HCsAK9YrACvWJgq9HCUAK9YlAAZDcAqXiW8ABkNvAAZDbAqXiWsABkNrAAZDZgqXiWUABkNlAAZQoAqXlp8ABlCfAAZQnAqXlpsABlCbAAZQlgqXmwkABlUJACWTEAq22Q8AJZMPACWTDAq22QsAJZMLACWTBgq22QUAJZMFAAAAUAqRRk8AAABPAAAATAqRRksAAABLAAAARgqRRkUAAABFAAANgAqRU38AAA1/AAANfAqRU3sAAA17AAANdgqRV+kAABHpACWS5Aq22OMAJZLjACWS4Aq22N8AJZLfACWS2gq23U0AJZdNAAAAJAqRRiMAAAAjAAAAIAqRRh8AAAAfAAAAGgqRSo0AAASNAAAADwtyto4A4XCOEZzKCgqRRgwAAAAMD9npCAqRRgcAAAAH")) (by decide) (by decide +kernel)

theorem advance3_6 : AtStep s3 s4 6 :=
  jump_sound (row := (jumpData% "EqscZRjVMiAGVvegGNUv5gyBCOUALOQgBlb1ZgAs4eYALOHlEoWJpRivn2AGMWTgGK+dJgxbdiUAB1FgBjFipgAHTyYAB08lEoX0ARiwCbwGMc88GLAHggxb4IEAB7u8BjHNAgAHuYIAB7mBEqTZRRjO7wAGULSAGM7sxgx6xcUAJqEABlCyRgAmnsYAJp7FEn9GhRipXEAGKyHAGKlaBgxVMwUAAQ5ABisfhgABDAYAAQwFEn+w4RipxpwGK4wcGKnEYgxVnWEAAXicBiuJ4gABdmIAAXZhEqUOMRjPI+wGUOlsGM8hsgx6+rEAJtXsBlDnMgAm07IAJtOxEn97cRipkSwGK1asGKmO8gxVZ/EAAUMsBitUcgABQPIAAUDxEn+IoRipnlwGK2PcGKmcIgxVdSEAAVBcBithogABTiIAAU4hEqoRNRjUJvAGVexwGNQktgx//bUAK9jwBlXqNgAr1rYAK9a1EoR+dRiulDAGMFmwGK6R9gxaavUABkYwBjBXdgAGQ/YABkP1EoTo0Riu/owGMMQMGK78Ugxa1VEABrCMBjDB0gAGrlIABq5REqPOFRjN49AGT6lQGM3hlgx5upUAJZXQBk+nFgAlk5YAJZOVEn47VRioURAGKhaQGKhO1gxUJ9UAAAMQBioUVgAAANYAAADVEn6lsRiou2wGKoDsGKi5MgxUkjEAAG1sBip+sgAAazIAAGsxEqQDARjOGLwGT948GM4Wggx574EAJcq8Bk/cAgAlyIIAJciBEn5wQRiohfwGKkt8GKiDwgxUXMEAADf8BipJQgAANcIAADXBEn59cRiokywGKlisGKiQ8gxUafEAAEUsBipWcgAAQvIAAELxEqoQsRjUJmwGVevsGNQkMgx//TEAK9hsBlXpsgAr1jIAK9YxEoR98Riuk6wGMFksGK6RcgxaanEABkWsBjBW8gAGQ3IABkNxEoSLIRiuoNwGMGZcGK6eogxad6EABlLcBjBkIgAGUKIABlChEqPNkRjN40wGT6jMGM3hEgx5uhEAJZVMBk+mkgAlkxIAJZMREn460RioUIwGKhYMGKhOUgxUJ1EAAAKMBioT0gAAAFIAAABREn5IARioXbwGKiM8GKhbggxUNIEAAA+8BiohAgAADYIAAA2BEqPNZRjN4yAGT6igGM3g5gx5ueUAJZUgBk+mZgAlkuYAJZLlEn46pRioUGAGKhXgGKhOJgxUJyUAAAJgBioTpgAAACYAAAAlEn46jRmJwMgH7PbIHfDxDgxUJw0BwuNIELtZjgqRRg4AAAAN")) (by decide) (by decide +kernel)

theorem advance3_7 : AtStep s3 s4 7 :=
  jump_sound (row := (jumpData% "dPZwAHWD0AB1gcAAdTyQAHVf4AB1pQAAdTqAAHVdwAB1XWAAdPVQAHUYoAB1gWAAdPUAAHT08AB1gVAAdTogAHU6EAB1XVAAdPNAAHUWgAB1FiAAdPLgAHTy0AB1FhAAdPKAAHTycAB92TAAEMRwABFR0AART8AAEQqQABEt4AARcwAAEQiAABErwAARK2AAEMNQABDmoAART2AAEMMAABDC8AART1AAEQggABEIEAARK1AAEMFAABDkgAAQ5CAAEMDgABDA0AAQ5BAAEMCAABDAcAAZpzAAFBIwABSfkAAUnhAAFFhQABR7oAAUwWAAFFbQABR6IAJvdBAAFBEQABQ0YAAUncAAFBDAABQQsAAUnbAAFFaAABRWcAAWSAAAFA+QABQy4A4selAAFA9AABQPMAAVckBUn1sQABUrAAAVTlAAZENwAGTQ0ABkzsAAZImQAGSs4ABk8gAAZIeAAGSqwABkqmAAZEJQAGRloABkzmAAZEIAAGRB8ABkzlAAZIcgAGSHEABkqlAAZEBAAGRjgABkYyAAZD/gAGQ/0ABkYxAAZD+AAGQ/cABtJjAAABFwAACe0AAAnMAAAFeQAAB64AAAwAAAAFWAAAB4wAAAeGAAABBQAAAzoAAAnGAAABAAAAAP8AAAnFAAAFUgAABVEAAAeFAAAA5AAAAxgAAAMSAAAA3gAAAN0AAAMRAAAA2AAAANcAAI9DAAA18wAAPskAAD6xAAA6VQAAPIoAAEDmAAA6PQAAPHIAJewRAAA14QAAOBYAAD6sAAA13AAANdsAAD6rAAA6OAAAOjcAAFlQAAA1yQAAN/4A4bx1AAA1xAAANcMAAEv0BUjqgQAAR4AAAEm1AAZDowAGTHkABkxhAAZIBQAGSjoABk6WAAZH7QAGSiIAK/nBAAZDkQAGRcYABkxcAAZDjAAGQ4sABkxbAAZH6AAGR+cABmcAAAZDeQAGRa4A58olAAZDdAAGQ3MABlmkBU74MQAGVTAABldlAAAAgwAACVkAAAlBAAAE5QAABxoAAAt2AAAEzQAABwIAJbahAAAAcQAAAqYAAAk8AAAAbAAAAGsAAAk7AAAEyAAABMcAACPgAAAAWQAAAo4A4YcFAAAAVAAAAFMAABaEBUi1EQAAEhAAABRFAAAANAAACRMBBwxJAAAEnwAABtYAJZ3+BW46VQAlmYoAJZmBAAAAKwAAAmIA4XmEAAAAKAAAACcAAAkDBUinkAAABI8AAAbABioToQDhctYA4XLNBUijHAAAABsAAAJMBUijEwAAABIAAAAQ")) (by decide) (by decide +kernel)

theorem advance3_8 : AtStep s3 s4 8 :=
  jump_sound (row := (jumpData% "dPaAAHWEYAB1guAAdTywAHU8oAB1piAAdTqwAHU6oAB1OpAAdPVwAHT1YAB1goAAdPUgAHT1EAB1gnAAdTpQAHU6QAB1OjAAdPNwAHTzYAB081AAdPMQAHTzAAB08vAAdPKwAHTyoAB08pAAEMSAABFSYAARUOAAEQqwABEKoAARdCAAEQiwABEIoAARCJAAEMNwABDDYAARUIAAEMMgABDDEAARUHAAEQhQABEIQAARCDAAEMFwABDBYAAQwVAAEMEQABDBAAAQwPAAEMCwABDAoAAQwJAAFBJAABSgIAAUntAAFFhwABRYYAAUwjAAFFcAABRW8AAUVuAAFBEwABQRIAAUnpAAFBDgABQQ0AAUnoAAFFawABRWoAAUVpAAFA/AABQPsAAUD6AAFA9wABQPYAAUD1AAFStQqSmLMAAVKyAAZEOAAGTRYABkz+AAZImwAGSJoABk8yAAZIewAGSHoABkh5AAZEJwAGRCYABkz4AAZEIgAGRCEABkz3AAZIdQAGSHQABkhzAAZEBwAGRAYABkQFAAZEAQAGRAAABkP/AAZD+wAGQ/oABkP5AAABGAAACfYAAAneAAAFewAABXoAAAwSAAAFWwAABVoAAAVZAAABBwAAAQYAAAnYAAABAgAAAQEAAAnXAAAFVQAABVQAAAVTAAAA5wAAAOYAAADlAAAA4QAAAOAAAADfAAAA2wAAANoAAADZAAA19AAAPtIAAD69AAA6VwAAOlYAAEDzAAA6QAAAOj8AADo+AAA14wAANeIAAD65AAA13gAANd0AAD64AAA6OwAAOjoAADo5AAA1zAAANcsAADXKAAA1xwAANcYAADXFAABHhQqRjYMAAEeCAAZDpAAGTIIABkxtAAZIBwAGSAYABk6jAAZH8AAGR+8ABkfuAAZDkwAGQ5IABkxpAAZDjgAGQ40ABkxoAAZH6wAGR+oABkfpAAZDfAAGQ3sABkN6AAZDdwAGQ3YABkN1AAZVNQqXmzMABlUyAAAAhAAACWIAAAlNAAAE5wAABOYAAAuDAAAE0AAABM8AAATOAAAAcwAAAHIAAAlJAAAAbgAAAG0AAAlIAAAEywAABMoAAATJAAAAXAAAAFsAAABaAAAAVwAAAFYAAABVAAASFQqRWBMAABISAAAANQAACRkAAAkNAAAEoQAABKACWTdCACWXVwq234wAJZmHAAAALQAAACwD0PCIAAAAKgAAACkCDg+DAAAEkwqRSpEAAAbGAOFwowtyuNgA4XLTAAAAHwqRRh0AAAJSAAAAFAqRRhIAAAAR")) (by decide) (by decide +kernel)

theorem advance3_9 : AtStep s3 s4 9 :=
  jump_sound (row := (jumpData% "dPagqYlWkAB09pAAdTzQqYmcwAB1PMAAdTrQqYmawAB1OsAAdPWQqYlVgAB09YAAdPVAqYlVMAB09TAAdTpwqYmaYAB1OmAAdPOQqYlTgAB084AAdPMwqYlTIAB08yAAdPLAqZGsMAB9TDAAEMSgqSUkkAAQxJAAEQrQqSVqwAARCsAAEQjQqSVowAARCMAAEMOQqSUjgAAQw4AAEMNAqSUjMAAQwzAAEQhwqSVoYAARCGAAEMGQqSUhgAAQwYAAEMEwqSUhIAAQwSAAEMDAqS16MAAZGjAAFBJgqShyUAAUElAAFFiQqSi4gAAUWIAAFFcQq4NHQAJu50AAFBFQqShxQAAUEUAAFBEAqShw8AAUEPAAFFbAqSoa8AAVuvAAFA/Qt0BNgA4r7YAAFA+AqSlFMAAU5TAAFStgqSmLQAAVK0AAZEOgqXijkABkQ5AAZInQqXjpwABkicAAZIfQqXjnwABkh8AAZEKQqXiigABkQoAAZEJAqXiiMABkQjAAZIdwqXjnYABkh2AAZECQqXiggABkQIAAZEAwqXigIABkQCAAZD/AqYD5MABsmTAAABGgqRRxkAAAEZAAAFfQqRS3wAAAV8AAAFXQqRS1wAAAVcAAABCQqRRwgAAAEIAAABBAqRRwMAAAEDAAAFVwqRS1YAAAVWAAAA6QqRRugAAADoAAAA4wqRRuIAAADiAAAA3AqRzHMAAIZzAAA19gqRe/UAADX1AAA6WQqRgFgAADpYAAA6QQq3KUQAJeNEAAA15QqRe+QAADXkAAA14AqRe98AADXfAAA6PAqRln8AAFB/AAA1zQty+agA4bOoAAA1yAqRiSMAAEMjAABHhgqRjYQAAEeEAAZDpgqXiaUABkOlAAZICQqXjggABkgIAAZH8Qq9NvQAK/D0AAZDlQqXiZQABkOUAAZDkAqXiY8ABkOPAAZH7AqXpC8ABl4vAAZDfQt5B1gA58FYAAZDeAqXltMABlDTAAZVNgqXmzQABlU0AAAAhgqRRoUAAACFAAAE6QqRSugAAAToAAAE0Qq289QAJa3UAAAAdQqRRnQAAAB0AAAAcAqRRm8AAABvAAAEzAqRYQ8AABsPAAAAXQtyxDgA4X44AAAAWAqRU7MAAA2zAAASFgqRWBQAABIUAAAANguYSXUBBwN1AAAEogq23WEAJZdhACWXWAq23VYAJZdWAAAALgtytq0A4XCtEefvqAqRRioAAAAqAAAElAqRSpIAAASSAOFwpAtytqIA4XCiAAAAIAqRRh4AAAAeD9npFAqRRhMAAAAT")) (by decide) (by decide +kernel)

theorem advance3_10 : AtStep s3 s4 10 :=
  jump_sound (row := (jumpData% "dPawxbfy8MW39HAAdT0wrjxeQK48GJAAdTuwrjwWoK48FwAAdPXwxbfyoMW3iVAAdPWwxbfykAB09aAAdTtgrjwWgAB1O1AAdPRwxbeHYMW3h8AAdPQgxbeHQAB09BAAdPPAAHTzsAB086AAEMSwxVPA8MVTwnAAEQswrdgsQK3X5pAAEQmwrdfkoK3X5QAAEMPwxVPAoMVTV1AAEMOwxVPAkAAQw6AAEQlgrdfkgAARCVAAEMJwxVNVYMVTVcAAEMIgxVNVQAAQwhAAEMHAABDBsAAQwaAAFBJwxVcO4MVXEDAAFFjwrdt6UK3bNFAAFFegrdsy0K3bMxAAFBGwxVcOsMVWpRAAFBFwxVcOoAAUEWAAFFdwrd0k8AAUV2AAFBBgxVajkMVWo9AAFBAwxVgHMAAUECAAFA/wABQP4AAVT/AAZEOwxac/8MWnQXAAZIowriurQK4rZZAAZIiwritjoK4rZAAAZELwxac/oMWm1lAAZEKwxac/kABkQqAAZIhgritjgABkiFAAZEFwxabUYMWm1MAAZEEgxabUQABkQRAAZEDAAGRAsABkQKAAABGwxUMN8MVDD3AAAFgwrcd5QK3HM5AAAFawrccxoK3HMgAAABDwxUMNoMVCpFAAABCwxUMNkAAAEKAAAFZgrccxgAAAVlAAAA9wxUKiYMVCosAAAA8gxUKiQAAADxAAAA7AAAAOsAAADqAAA19wxUZb4MVGXTAAA6XwrcrHUK3KgVAAA6Sgrcp/0K3KgBAAA16wxUZbsMVF8hAAA15wxUZboAADXmAAA6Rwrcxx8AADpGAAA11gxUXwkMVF8NAAA10wxUdUMAADXSAAA1zwAANc4AAEnPAAZDpwxac24MWnODAAZIDwriuiUK4rXFAAZH+grita0K4rWxAAZDmwxac2sMWmzRAAZDlwxac2oABkOWAAZH9wri1M8ABkf2AAZDhgxabLkMWmy9AAZDgwxagvMABkOCAAZDfwAGQ34ABld/AAAAhwxUME4MVDBjAAAE7wrcdwUK3HKlAAAE2grcco0K3HKRAAAAewxUMEsMVCmxAAAAdwxUMEoAAAB2AAAE1wrcka8AAATWAAAAZgxUKZkMVCmdAAAAYwxUP9MAAABiAAAAXwAAAF4AABRfAAAANwxUMA4MVDAaAAAEpgx5xQEK3HJeAAAEmgsnl8gAJZmNAAAAMgu95QcMVClqAAAAMAyfV78AAAAvFW22EwrcckMASyxLAAAAJg4XClQA4XLZFuVtHwxUKU8BwuNXBUijGgqRRhcAAAAV")) (by decide) (by decide +kernel)

theorem advance3_11 : AtStep s3 s4 11 :=
  jump_sound (row := (jumpData% "BU/24QAHT20AB09sBU/21QVP9tYFT/bUBU/2vQVP9r4FT/a8AAdPYgAHT2EAB09gBU/20QAHT10AB09cBU/2uAVP9rkFT/a3AAdPSgAHT0kAB09IAAdPRQAHT0QAB09DBU/2sgAHTz4AB089BUmzwQABDE0AAQxMBUmztQVJs7YFSbO0BUmznQVJs54FSbOcAAEMQgABDEEAAQxABUmzsQABDD0AAQw8BUmzmAVJs5kFSbOXAAEMKgABDCkAAQwoAAEMJQABDCQAAQwjBUmzkgABDB4AAQwdBUnonQABQSkAAUEoBUnokQVJ6JIFSeiQBUnofAVJ6H0FSeh7AAFBHgABQR0AAUEcBUnojQABQRkAAUEYECZqOQVJ6HgQJmo7AAFBCQABQQgAAUEHAAFBBAxVdV0MVXVfBUn+twABTlsAAVUEBU7rsQAGRD0ABkQ8BU7rpQVO66YFTuukBU7rjQVO644FTuuMAAZEMgAGRDEABkQwBU7roQAGRC0ABkQsBU7riAVO64kFTuuHAAZEGgAGRBkABkQYAAZEFQAGRBQABkQTBU7rggAGRA4ABkQNBUiokQAAAR0AAAEcBUiohQVIqIYFSKiEBUiobQVIqG4FSKhsAAABEgAAAREAAAEQBUiogQAAAQ0AAAEMBUioaAVIqGkFSKhnAAAA+gAAAPkAAAD4AAAA9QAAAPQAAADzBUioYgAAAO4AAADtBUjdbQAANfkAADX4BUjdYQVI3WIFSN1gBUjdTAVI3U0FSN1LAAA17gAANe0AADXsBUjdXQAANekAADXoECVfCQVI3UgQJV8LAAA12QAANdgAADXXAAA11AxUai0MVGovBUjzhwAAQysAAEnUBU7rHQAGQ6kABkOoBU7rEQVO6xIFTusQBU7q/AVO6v0FTur7AAZDngAGQ50ABkOcBU7rDQAGQ5kABkOYECtsuQVO6vgQK2y7AAZDiQAGQ4gABkOHAAZDhAxad90MWnffBU8BNwAGUNsABleEBUin/QAAAIkAAACIBUin8QVIp/IFSKfwBUin3AVIp90FSKfbAAAAfgAAAH0AAAB8BUin7QAAAHkAAAB4ECUpmQVIp9gQJSmbAAAAaQAAAGgAAABnAAAAZAxUNL0MVDS/BUi+FwAADbsAABRkBUinrQAAADkAAAA4BUinpwx5wJsMeb5mEHA60gAll1oFbjyREQaBZwAAADMRBn8yECUQ5gxULdoMVCcwECUTEBVtthMFk80SBioTpg4XCl4A4XLdHC4QHwxUJxwBwuEeD9ntjQqRRhkAAAAW")) (by decide) (by decide +kernel)

theorem advance3_12 : AtStep s3 s4 12 :=
  jump_sound (row := (jumpData% "dPcQxbeKoAB1GqDFt2cAxbdm4AB1GpAAdPcAAHT28AB09uAAdPZgxbeJ8AB1GfDFt2ZQxbdmMAB1GeAAdPZQAHT2QAB09jAAdPTgxbeIcAB1GHDFt2TQxbdksAB1GGAAdPTQAHT0wAB09LAAEMUQxVNYoAAQ6KDFUzUAxVM04AAQ6JAAEMUAABDE8AAQxOAAEMRgxVNX8AAQ5/DFUzRQxVM0MAAQ5+AAEMRQABDEQAAQxDAAEMLgxVNWcAAQ5nDFUzLQxVMysAAQ5mAAEMLQABDCwAAQwrAAFBLQxVamYAAUNmDFVoLAxVaCoAAUNlAAFBLAABQSsAAUEqAAFBIgxValsAAUNbDFVoIQxVaB8AAUNaAAFBIQABQSAAAUEfAAFBCgxVd58AAVCfDFV1ZQxVdWEAAVCcAAFOZQABTmIAAU5hAAZEQQxabXoABkZ6DFprQAxaaz4ABkZ5AAZEQAAGRD8ABkQ+AAZENgxabW8ABkZvDFprNQxaazMABkZuAAZENQAGRDQABkQzAAZEHgxabVcABkZXDFprHQxaaxsABkZWAAZEHQAGRBwABkQbAAABIQxUKloAAANaDFQoIAxUKB4AAANZAAABIAAAAR8AAAEeAAABFgxUKk8AAANPDFQoFQxUKBMAAANOAAABFQAAARQAAAETAAAA/gxUKjcAAAM3DFQn/QxUJ/sAAAM2AAAA/QAAAPwAAAD7AAA1/QxUXzYAADg2DFRc/AxUXPoAADg1AAA1/AAANfsAADX6AAA18gxUXysAADgrDFRc8QxUXO8AADgqAAA18QAANfAAADXvAAA12gxUbG8AAEVvDFRqNQxUajEAAEVsAABDNQAAQzIAAEMxAAZDrQxabOYABkXmDFpqrAxaaqoABkXlAAZDrAAGQ6sABkOqAAZDogxabNsABkXbDFpqoQxaap8ABkXaAAZDoQAGQ6AABkOfAAZDigxaeh8ABlMfDFp35Qxad+EABlMcAAZQ5QAGUOIABlDhAAAAjQxUKcYAAALGDFQnjAxUJ4oAAALFAAAAjAAAAIsAAACKAAAAggxUKbsAAAK7DFQngQxUJ38AAAK6AAAAgQAAAIAAAAB/AAAAagxUNv8AAA//DFQ0xQxUNMEAAA/8AAANxQAADcIAAA3BExSMZA48o+EBBwxhFwsEbQx5wKMAJZUxBW46bQAlkvcAJZmjEslgKxnU5C0IOBotHjwY5wxUJzEAAAJsEQaBZwAAADIAAAAxEn46pQ74et0CpFPdHC4QIwxUJyEBwuNcD9npIwqRRiIAAAAh")) (by decide) (by decide +kernel)

theorem advance3_13 : AtStep s3 s4 13 :=
  jump_sound (row := (jumpData% "EvZCMh+VjrMS9kIzH5WQ7RlF7yEAB1qWEvZEbQAHViIGVvxhH5WVYRlF6q0AB1hcGUXocwymm/IMppvzAAdT6Aymni0AB1YhEvZI4QAHUa4GVvftAAdPdAymoqEAB1GtBlb1swAHT3MAB09yEu//Eh+PS5MS7/8TH49NzRk/rAEAARd2EvABTQABEwIGULlBH49SQRk/p40AARU8GT+lUwygWNIMoFjTAAEQyAygWw0AARMBEvAFwQABDo4GULTNAAEMVAygX4EAAQ6NBlCykwABDFMAAQxSEvAz7h+PgG8S8DPvH4+CqRk/4N0AAUxSEvA2KQABR94GUO4dH4+HHRk/3GkAAUoYGT/aLwygja4MoI2vAAFFpAygj+kAAUfdEvA6nQABQ2oGUOmpAAFBMAyglF0AAUNpBlDnbwABQS8AAUEuEvU3Ah+Ug4MS9TcDH5SFvRlE4/EABk9mEvU5PQAGSvIGVfExH5SKMRlE330ABk0sGUTdQwylkMIMpZDDAAZIuAylkv0ABkrxEvU9sQAGRn4GVey9AAZERAyll3EABkZ9BlXqgwAGREMABkRCEu7z4h+OQGMS7vPjH45CnRk+oNEAAAxGEu72HQAAB9IGT64RH45HERk+nF0AAAoMGT6aIwyfTaIMn02jAAAFmAyfT90AAAfREu76kQAAA14GT6mdAAABJAyfVFEAAANdBk+nYwAAASMAAAEiEu8ovh+OdT8S7yi/H453eRk+1a0AAEEiEu8q+QAAPK4GT+LtH4577Rk+0TkAAD7oGT7O/wyfgn4Mn4J/AAA6dAyfhLkAADytEu8vbQAAODoGT955AAA2AAyfiS0AADg5Bk/cPwAANf8AADX+EvU2bh+Ugu8S9TZvH5SFKRlE410ABk7SEvU4qQAGSl4GVfCdH5SJnRlE3ukABkyYGUTcrwylkC4MpZAvAAZIJAylkmkABkpdEvU9HQAGReoGVewpAAZDsAyllt0ABkXpBlXp7wAGQ68ABkOuEu7zTh+OP88S7vNPH45CCRk+oD0AAAuyEu71iQAABz4GT619H45GfRk+m8kAAAl4GT6ZjwyfTQ4Mn00PAAAFBAyfT0kAAAc9Eu75/QAAAsoGT6kJAAAAkAyfU70AAALJBk+mzwAAAI8AAACOEu7y9BpFnHUIXaz1HqzRLxlkMqMCM6SaESwULwsCBSYGmtKjH2izYxogC+8C74AgHoc8NQyfTLQCDga1ECUTLArcbe8ASyxjEqPUIw01mfIIEomvEZzKOAxULeMBwuNvEODsdQqRRjUAAAA0")) (by decide) (by decide +kernel)

theorem advance3_14 : AtStep s3 s4 14 :=
  jump_sound (row := (jumpData% "EM6wABNNAAATSEAAEndAABMEcAAT1XAAEnKAABL/sALapYAAEaGAABIusAATjjAAEedwABIKwAATsYAAErhwABLbwACBnMAAEZzAABIp8A6VKoAAEeKwABIGAAB+RcBVB3zAAH1wAAB92VAAEMvAABFY8AATRvAAERGwABE1AAATakAAEnEwABKUgAJ2cyAAEMpwABDtwAATRqAAEMogABDKEAATRpAAEnDgABJw0AAdRxAAEZtwABG+wA4w+CAAEZsgABGbEAAZ8BBUo0pgABkaUAAZp0AAEMcAABFUMBCGzYAAEQzwABEwQAJv6MBW+R/AAm8TAAJvfFAAEMWwABDpAA4toSAAEMVgABDFUAAWmRBUn/NgABXDUAAWUEBitiYADiwZQA4sgpBUnx2gABTtkAAVeoBUn2NQABUzQAAVVpAAABuwAAKaAAAClUAAAcRAAAJRcAADInAAAb+AAAJMsALJ8oAAAO6AAAF7sAAC2zAAATRwAAFXwAAC/oAAAgVwAAIowABw6cAAAOnAAAF28A6Ed4AAAS+wAAFTAABtksBU9snAAGy9AABtJlAAABjAAACl8AACk/AAAF6wAACCAAACt0AAAb4wAAHhgAJlwCAAABdwAAA6wAACk6AAABcgAAAXEAACk5AAAb3gAAG90AAMlBAAAOhwAAELwA4gRSAAAOggAADoEAAJPRBUkpdgAAhnUAAI9EAAABQAAAChMBB2GoAAAFnwAAB9QAJfNcBW6GzAAl5gAAJeyVAAABKwAAA2AA4c7iAAABJgAAASUAAF5hBUj0BgAAUQUAAFnUBipXMADhtmQA4bz5BUjmqgAAQ6kAAEx4BUjrBQAASAQAAEo5AAAAswAAKLQBDW73AAAbWAAAJDUALAdNBXSUGwAr+fEAK/nNAAAN/AAAFtkA5+CZAAASZQAAFJwABnJOBU8FvQAGZPIABmlCBjBkfwDnylUA58oxBU74YQAGV5YABlvmBU74PQAGV3IABldnAAAAoAAACX0BByvFAAAFCQAAB0AAJb16BW5Q6QAlsB4AJbaoAAAAlQAAAswA4ZkAAAAAkgAAAJEAACh/BUi+JAAAGyMAACPnBiohTQDhgIIA4YcMBUiwyAAADccAABaLBUi1GAAAEhcAABRGBk+mwwEHDJkBBwx1BW46pQAlmdoAJZ4qBW46gQAlmbYAJZmrBioT8QDhcyYA4XmwBUijbAAAAGsAAAkvBUinvAAABLsAAAbqBioTzQDhcwIA4XL3BUijSAAAAEcAAAJ2BUijPQAAADwAAAA6")) (by decide) (by decide +kernel)

theorem advance3_15 : AtStep s3 s4 15 :=
  jump_sound (row := (jumpData% "EM7AABNOwAATSqAAEndgABJ3UAAT2HAAEnKwABJyoAAScpAAEaGgABGhkAATkTAAEeeQABHngAATtJAAErigABK4kAASuIAAEZzwABGc4AARnNAAEeLgABHi0AAR4sAAfU0AqZGs4AB9TNAAEMvgABDL0AATSfAAERHQABERwAATbVAAEnFgABJxUAAScUAAEMqQABDKgAATSbAAEMpAABDKMAATSaAAEnEQABJxAAAScPAAEZugABGbkAARm4AAEZtQABGbQAARmzAAGRqgqS16gAAZGnAAEMcwABDHIAAQxxAAEQ0gABENEAARDQACbvAAq4NP4AJu79AAEMXgABDF0AAQxcAAEMWQABDFgAAQxXAAFcOgqSojgAAVw3AOK/ZAt0BWIA4r9hAAFO3gqSlNwAAU7bAAFTOQqSmTcAAVM2AAABvAAAKbwAACl6AAAcRgAAHEUAADJXAAAb+wAAG/oAABv5AAAO6gAADukAAC3jAAATSQAAE0gAADAZAAAgWgAAIFkAACBYAAAOnwAADp4AAA6dAAAS/gAAEv0AABL8AAbJoAqYD54ABsmdAAABjgAAAY0AAClvAAAF7QAABewAACulAAAb5gAAG+UAABvkAAABeQAAAXgAAClrAAABdAAAAXMAAClqAAAb4QAAG+AAABvfAAAOigAADokAAA6IAAAOhQAADoQAAA6DAACGegqRzHgAAIZ3AAABQwAAAUIAAAFBAAAFogAABaEAAAWgACXj0Aq3Kc4AJePNAAABLgAAAS0AAAEsAAABKQAAASgAAAEnAABRCgqRlwgAAFEHAOG0NAty+jIA4bQxAABDrgqRiawAAEOrAABICQqRjgcAAEgGAAAAtAAAKMMAACiiAAAbWgAAG1kCcmn+ACvxHQq9P/oAK/nlAAAN/gAADf0D6iEKAAASZwAAEmYCJ0IyAAZiwAqXqL4ABmlbAOfBgQt5EF4A58pJAAZVZAqXm2IABlv/AAZVPwqXnXQABlduAAAAogAAAKEEKLvWAAAFCwAABQoCZdz+ACWt7Aq28+oAJbbBAAAAlwAAAJYD3ZZEAAAAlAAAAJMCGrU/AAAbJwqRYSUAACQAAOF+UAtyxE4A4YclAAANywqRU8kAABakAAASGwqRWBkAABRNAQcDxQuYUqIBBwyNACWXqAq23aYAJZ5DACWXgwq237gAJZmyAOFw9AtytvIA4XnJAAAAbwqRRm0AAAlIAAAEvwqRSr0AAAbxAOFwzwtyuQQA4XL+AAAASwqRRkkAAAJ9AAAAPgqRRjwAAAA7")) (by decide) (by decide +kernel)

theorem advance3_16 : AtStep s3 s4 16 :=
  jump_sound (row := (jumpData% "EM7gqSUu0AAQztAAEneAqSbXcAASd3AAEnLAq+yKMALYKjAAEaHAqSYBsAARobAAEeewqSZHoAAR56AAEriwqZOkIAB/RCAAEZ0At6cPMA6SrzAAEeLwqZBNIAB77SAAfU0QqZGs8AB9TPAAEMwAqSUr8AAQy/AAERHwqSVx4AAREeAAEnFwq4hW4AJz9uAAEMqwqSUqoAAQyqAAEMpgqSUqUAAQylAAEnEgqS8qkAAaypAAEZuwt0Lb4A4ue+AAEZtgqSvTkAAXc5AAGRqwqS16kAAZGpAAEMdAuZiyMBCEUjAAEQ0wq4HwIAJtkCACbvAQq4NP8AJu7/AAEMXwtz+E4A4rJOAAEMWgqSh8kAAUHJAAFcOwqSojkAAVw5AOK/ZQt0BWMA4r9jAAFO3wqSlN0AAU7dAAFTOgqSmTgAAVM4AAABvgqRR70AAAG9AAAcSAqRYkcAABxHAAAb/Aq9vXMALHdzAAAO7AqRVOsAAA7rAAATSwqRWUoAABNKAAAgWwqYLxIABukSAAAOoAt5ZcMA6B/DAAAS/wqX+aIABrOiAAbJoQqYD58ABsmfAAABkAqRR48AAAGPAAAF7wqRS+4AAAXuAAAb5wq3ej4AJjQ+AAABewqRR3oAAAF6AAABdgqRR3UAAAF1AAAb4gqR53kAAKF5AAAOiwtzIo4A4dyOAAAOhgqRsgkAAGwJAACGewqRzHkAAIZ5AAABRAuYf/MBBznzAAAFowq3E9IAJc3SACXj0Qq3Kc8AJePPAAABLwty7R4A4aceAAABKgqRfJkAADaZAABRCwqRlwkAAFEJAOG0NQty+jMA4bQzAABDrwqRia0AAEOtAABICgqRjggAAEgIAAAAtQuejRQBDUcUAAAbWwq9NzoAK/E6ACvxHgq9NxwAK/EcAAAN/wt5B54A58GeAAASaAqXm4cABlWHAAZiwQqXqL8ABmK/AOfBggt5B4AA58GAAAZVZQqXm2MABlVjAAZVQAqXmz4ABlU+AAAAowuYSeIBBwPiAAAFDAq23csAJZfLACWt7Qq28+sAJa3rAAAAmAtytxcA4XEXEfR2UgqRRpQAAACUAAAbKAqRYSYAABsmAOF+UQtyxE8A4X5PAAANzAqRU8oAAA3KAAASHAqRWBoAABIaAQcDxguYScQBBwPEACWXqQq23acAJZenACWXhAq23YIAJZeCAOFw9QtytvMA4XDzAAAAcAqRRm4AAABuAAAEwAqRSr4AAAS+AOFw0Atyts4A4XDOAAAATAqRRkoAAABKD9npPgqRRj0AAAA9")) (by decide) (by decide +kernel)

theorem advance3_17 : AtStep s3 s4 17 :=
  jump_sound (row := (jumpData% "EM7wABPcMAAT16AAEwZwABMFMAAT1mAAEwHgABMAoAAdSPAAEaIwABHFcAAT+wAAEaHQABMocAAT+cAAEyVAABMkAAWYKCAAEZ2gABHBAAARwLAAEZ1gABGdUAAT+XAAEZ0QABMjsAAda7AAEMxwABDvsAAT12AAEMwQABME0AAT1iAAEwGgABMAYAWYBIAAEMswABDucAAT11AAEMrQABDKwAAT1hAAEwGQABMAUAWYBDAAEZxgABG/wAARv3AAEZwgABGcEAARv2AAEZvQABGbwAAda4AAEMfgABDrQAAQ6vAAEMegABDHkAAT1dAAEMdQABMAEAAdSBAAEMagABDqAAAQ6bAAEMZgABDGUAAQ6aAAEMYQABDGAAAdR+AAFO9wxVeCoAAVEjDFV18AxVdesAAVEgAAFO6QABTuYAAVWDAAABvwAAMpMAADJKAAAlNwAAJSMAADI2AAAk7gAAJNoAAMlfAAAO8wAAEScAADSAAAAO7QAAJ1cAADRsAAAnJAAAJxAAWHdSAAAOqgAAEOAAABDbAAAOpgAADqUAADRnAAAOoQAAJwsAAMuLAAABlwAAA8sAADJGAAABkQAAJR0AADIyAAAk6gAAJNYAWHUYAAABgwAAA7cAADJFAAABfQAAAXwAADIxAAAk6QAAJNUAWHUTAAAOlgAAEMwAABDHAAAOkgAADpEAABDGAAAOjQAADowAAMuIAAABTgAAA4QAAAN/AAABSgAAAUkAADItAAABRQAAJNEAAMlRAAABOgAAA3AAAANrAAABNgAAATUAAANqAAABMQAAATAAAMlOAABDxwxUbPoAAEXzDFRqwAxUarsAAEXwAABDuQAAQ7YAAEpTAAAAtgAAMaQA4aIGAAAkSAAAJD0AADF7BUjHKgAAJB8AACPxAAAOBAAAEDoBRdHAAAAOAAAAJnQAV99vBaz25ABX0hMAZFgmAAZRBg4dYeIA58pLFuvCbgxafpgB1cNBBU74VwqkI80ABmk/AAAAqAAAAt4BhGyMAAAApAAAJDoAV901BeuRsABXz9kAovUsAAAAnQAAAtQBOUTCAAAAmgAAAJkAV9RBBaBp5gBXxuUAV8+nAAAN2wxUNw8CsQSrDFQ01QxUO3cAABamD+aOzwAAEjIADKxdACWTSg48pCYBBwyPFwsEsgx5wNwCM6TFBW46mwsCBVEAJbalAAAAfwxUKbMC7593DFQneQxULhsAAAlKECUpmwAABNYAS0ljAAAAUQ4XCoYA4XL/FuVtTAxUJ0cBwuN9BUijRQqRRkMAAAA/")) (by decide) (by decide +kernel)

theorem advance3_18 : AtStep s3 s4 18 :=
  jump_sound (row := (jumpData% "EM8AxVW6sMVVvtAAEnkQrqL04K6iIxAAEnTwrqIeQK6iHyAAEaJAxVYBUMVUNZAAEaHwxVYBQAARoeAAEruQr3VbAAASu4AAEZ2wxVQw0MVUMSAAEZ2AxcEl0AARnXAAEZ0wABGdIAB94BAAEMyAxVW6EMVTX9AAEMwwxVW6AAAQzCAAEnRQs18HwAASdEAAEMtAxVW50MVTXpAAEMrwxVW5wAAQyuAAEnQQrqzSkAASdAAAEZxwxVQvkMVUL+AAEZxAxVoHoAARnDAAEZvwABGb4AAXdAAAEMfwxVNbEMVTW2AAEMfAx7LI0AAQx7AAEMdwABDHYAJvgxAAEMawxVNZ0MVTWiAAEMaAxVawoAAQxnAAEMYwABDGIAAUHQAAFO+AxVeCQAAVEpDFV17wxVgP0AAVEnAAFO6gABTucAAVWJAAABwAxUUHsMVFC9AAAcYQrpJB4K6RcBAAAcHwrpFrQK6RbCAAAO9AxUVOUMVDgpAAAO7wxUVOQAAA7uAAAgiQr2SoAAACCIAAAOqwxUN90MVDfiAAAOqAxbBy0AAA6nAAAOowAADqIABtLRAAABmAxUUHEMVCrNAAABkwxUUHAAAAGSAAAcFQs05UwAABwUAAABhAxUUG0MVCq5AAABfwxUUGwAAAF+AAAcEQrpwfkAABwQAAAOlwxUN8kMVDfOAAAOlAxUlUoAAA6TAAAOjwAADo4AAGwQAAABTwxUKoEMVCqGAAABTAx6IV0AAAFLAAABRwAAAUYAJe0BAAABOwxUKm0MVCpyAAABOAxUX9oAAAE3AAABMwAAATIAADagAABDyAxUbPQAAEX5DFRqvwxUdc0AAEX3AABDugAAQ7cAAEpZAAAAtwxUT6MMVE/EAAAbaAyALlsK6RYNAAAbRwtAwYoAK/n/AAAOBQvXF8MMVDc8AAAOAgyySY8AAA4BFYbf5wr1njIAXhUzAAZRBw4dYc0A58pgFuvCbAxagvUB1cNVBU74WQqkI8kABleBAAAAqQwVso8MVCngAAAApgzRlvUAAAClFcV6sws0OzgAfWKZAAAAngvKisMMVCnWAAAAnAyr+0EAAACbFXpS5wrpFbMAV8blAAAN3A4XHqgAABAODFQ01AxUP9QAABAMBUi1NAqd8DUAABRgACWTSw48pBEBBwykFwsEsAx5xTkCM6TZBW46nQsCBU0AJZnFAAAAgA4XEUwAAAKyDFQneAxUMngAAAKwBUin2Arcka8AAAcEAAAAUg4XCoAA4XMFFuVtSwxUKXoBwuODBUijRgqRRkIAAABA")) (by decide) (by decide +kernel)

theorem advance3_19 : AtStep s3 s4 19 :=
  jump_sound (row := (jumpData% "EM8wABDPIAAQzxBUnKkwVJypQFScqSBUnKUQVJylIFScpQAAEaJwABGiYAARolAAEaIgABGiEAARogBUnOuwVJzrwFSc66AAEZ3gABGd0AARncAAEZ2Qxb4XoMW+F8AAEZ1AAHuncAB7p1AAEMywABDMoAAQzJAAEMxgABDMUAAQzEBUnKRwVJykgFScpGAAEMtwABDLYAAQy1AAEMsgABDLEAAQywEDNBlwVJykIQM0GZAAEZygABGckAARnIAAEZxQxVnkYMVZ5IAAEZwAABd0MAAXdBAAEMggABDIEAAQyAAAEMfQx6+6oMevusAAEMeAAm1KcAJtSlAAEMbgABDG0AAQxsAAEMaQxVaNYMVWjYAAEMZAABQdMAAUHRAAFO+QxVeC8AAVEuDFV18QxVdewMVXXuBUn2XgABTugAAVWPAAABwwAAAcIAAAHBBUi/YwVIv2QFSL9iBUi/IQVIvyIFSL8gAAAO9wAADvYAAA71AAAO8gAADvEAAA7wBUjDiwVIw4wFSMOKAAAOrgAADq0AAA6sAAAOqQxa1koMWtZMAAAOpAAGr0cABq9FAAABmwAAAZoAAAGZAAABlgAAAZUAAAGUBUi/FwVIvxgFSL8WAAABhwAAAYYAAAGFAAABggAAAYEAAAGAEDI2ZwVIvxIQMjZpAAAOmgAADpkAAA6YAAAOlQxUkxYMVJMYAAAOkAAAbBMAAGwRAAABUgAAAVEAAAFQAAABTQx58HoMefB8AAABSAAlyXcAJcl1AAABPgAAAT0AAAE8AAABOQxUXaYMVF2oAAABNAAANqMAADahAABDyQxUbP8AAEX+DFRqwQxUarwMVGq+BUjrLgAAQ7gAAEpfAAAAugAAALkAAAC4BUi+aQyAISgMgBhIEIlkrQAr8ScFdJ0KAAAOCAAADgcAAA4GAAAOAwxaeCAMWngiED482xWNIwcFszoEAAZRCAxaej8ABlM+FuvCbQxafp0MWnxrBU74WAAGVVYABleGAAAArAAAAKsAAACqAAAApwx5umQMebpmEHzXpxXrDXMGESRwERMIEQAAAJ8REwXeEDGXkAxUJ5oMVCecEDGv5BV6UucFoGnmAAAN3QxUNxMAABASFuV/SQxUO3wMVDTTD+aOzQAAEjMAABRlACWTTAx5vIMAJZWCFwsEsQx5wOEMeb6vBW46nAAll5oAJZnKAAAAgQxUKbcAAAK2FuVx7QxULiAMVCd3ECUpmQAABNcAAAcJBioT0g4XCooA4XMJHC4QSwxUJ0gBwuFKD9npRQqRRkQAAABB")) (by decide) (by decide +kernel)

theorem advance3_20 : AtStep s3 s4 20 :=
  jump_sound (row := (jumpData% "EM9wxVNjAAAQ8wDFUz9gxVM/QAAQ8vAAEM9gABDPUAAQz0AAEaKwxVQ2QAARxkDFVBKgxVQSgAARxjAAEaKgABGikAARooAAEZ3wxb47wAB7y8DFvhggxb4X4AB7y5AAe6ggAHun8AB7p+AAEMzwxVNggAAQ8IDFUzzgxVM8wAAQ8HAAEMzgABDM0AAQzMAAEMuwxVNfQAAQ70DFUzugxVM7gAAQ7zAAEMugABDLkAAQy4AAEZywxVoIgAAXmIDFWeTgxVnkoAAXmFAAF3TgABd0sAAXdKAAEMgwx6/ewAJtbsDHr7sgx6+64AJtbpACbUsgAm1K8AJtSuAAEMbwxVaxgAAUQYDFVo3gxVaNoAAUQVAAFB3gABQdsAAUHaAAFO+gxVeDAAAVEwDFV19gxVdfIAAVEtAAFO9gABTvMAAU7yAAABxwxUKwAAAAQADFQoxgxUKMQAAAP/AAABxgAAAcUAAAHEAAAO+wxUODQAABE0DFQ1+gxUNfgAABEzAAAO+gAADvkAAA74AAAOrwxa2IwABrGMDFrWUgxa1k4ABrGJAAavUgAGr08ABq9OAAABnwxUKtgAAAPYDFQongxUKJwAAAPXAAABngAAAZ0AAAGcAAABiwxUKsQAAAPEDFQoigxUKIgAAAPDAAABigAAAYkAAAGIAAAOmwxUlVgAAG5YDFSTHgxUkxoAAG5VAABsHgAAbBsAAGwaAAABUwx58rwAJcu8DHnwggx58H4AJcu5ACXJggAlyX8AJcl+AAABPwxUX+gAADjoDFRdrgxUXaoAADjlAAA2rgAANqsAADaqAABDygxUbQAAAEYADFRqxgxUasIAAEX9AABDxgAAQ8MAAEPCAAAAuwx//9QAK9jUDH/9mgx//ZYAK9jRACvWmgAr1pcAK9aWEuKBLQxaemIABlNiDFp4KAxaeCQABlNfAAZRKAAGUSUABlEkAAZRCQ4dYe0A58ptFuvCeQxafq4ABlM9BU74eQAGUQMABleuEyETEQx5vKYAJZWmDHm6bAx5umgAJZWjACWTbAAlk2kAJZNoEtXm1RnhatcIRKDXHkifkQxUJ50AAALYERMIEQAAAJ4AAACdAAAN3gxUNxQAABAUDFQ02gxUNNYAABARAAAN2gAADdcAAA3WACWTTQ48pDEBBwyxFwsEvQx5wPIAJZWBBW46vQAlk0cAJZnyAAAAggxUKbgAAAK4DFQnfgxUJ3oAAAK1AAAAfgAAAHsAAAB6En460Q74ewkCpFQJHC4QTwxUJ00BwuOID9npTwqRRk4AAABN")) (by decide) (by decide +kernel)

theorem advance3_21 : AtStep s3 s4 21 :=
  jump_sound (row := (jumpData% "EapvCAygXewAAQz4HDvCBxcxudMXMbnUHDvCSRcxuhUXMboWEapu7QVJvToFSb05FzJGERcyRgwcO8IAEapu4hw7wj8Rqm7jEapuqwVJvPgFSbz3EbdxeBw7wfERqm6VBUohIRGqbqQFSiEcAAEM3gygXdEAAQzdHDxFWBcxucsXMbnMFzG6CwygXcYMoF3HBUm9LwABDNMAAQzSHDxFVhcyRgoXMbnJEapu4AygXcQAAQzQEarJ6AVJvPAFSbzvEaro4hw8Yh8RquavEarJ5gVJvO0FSiEaAAEMnAygXY8AAQybFzG5vQzr14gMoF15DKBdiAABSLEAAUisAAEMlAygkLgAAQyTFzJRAwygr7IMoK1/AAEMkQygkLYAAUiqBUm84QABDIUA4sisEarrNgygsgYAAVgqBUosEwABU6MAAVXWEalj2AyfUrwAAAHIHDq21xcwrqMXMK6kHDq3GRcwruUXMK7mEaljvQVIsgoFSLIJFzE64RcxOtwcOrbQEaljshw6tw8RqWOzEaljewVIscgFSLHHEbZmSBw6tsERqWNlBUkV8RGpY3QFSRXsAAABrgyfUqEAAAGtHDs6KBcwrpsXMK6cFzCu2wyfUpYMn1KXBUix/wAAAaMAAAGiHDs6JhcxOtoXMK6ZEaljsAyfUpQAAAGgEam+uAVIscAFSLG/Eandshw7Vu8Rqdt/Eam+tgVIsb0FSRXqAAABbAyfUl8AAAFrFzCujQzqzFgMn1JJDJ9SWAAAPYEAAD18AAABZAyfhYgAAAFjFzFF0wyfpIIMn6JPAAABYQyfhYYAAD16BUixsQAAAVUA4b18EangBgyfptYAAEz6BUkg4wAASHMAAEqmEalizAyfUbAAAAC8HGzVpheCH0wXMK3IBXSa+AAr84QAK/oqGPnLXA5oh44FSLEOHIwgwxc293oMpa9MBUi3uArvTgQAXhVgE3jQigVIsOwGMG1wEbXq5xcE3m8HKugTD+zG5wAGVXAFTvqeE5HNkgyfUaYAAACyHGBGZhdiyO8Rzv44EFczSAAAB1wFxgXGHyoWzhnhgSoAAACuHIXZJBc9OpgCGqxkEalZzQyfY2kAACRFE2xBSh39hRwJvGvTEaliZBbyEsMHGBxnD+Z/SAqd3ogFVT28AAAAkA6tXq4BBwy0HOoLGwzqeQsCfsXXBW46tAsCBWsAJZniGPN0AA5iMC4Eslq3HHlQjwyfUUgCDgtLECUTbArcbiwASyygEn5Kfw01miMA4XMXEZzeZAxULggBwuOUD9n2swqRRlcAAABU")) (by decide) (by decide +kernel)

theorem advance3_22 : AtStep s3 s4 22 :=
  jump_sound (row := (jumpData% "Bist1wABDzYGKzAQAAEM/AABDPsAAQ80Bist1gABDPoAAQz5BistvgYrLb8GKy/2Bisv+QYrLcAGKy/3BistvAYrLb0GKy27Eow+5wYrLXoGK5YdBisvtAYrLXsGKy+zBiuRqQYrLXkGK5GmAAEM5AABDx0AAQ8bAAEM4wABDOIAAQ8aAAEM4QABDOAAAQzfBistsgABDxEGKy/rAAEM1wABDNYAAQ8PBistsQABDNUAAQzUEow4KxKMODASjDgtEow6agYrLXESjDpuEow6ZxKMODQSjDgyAAEMnwABDtgAAQ7XAAEMngyglTcAAU0tAAEMnQABSLkAAUi2AAEMlQygkLoMoJC+DKCOgAygjnsMoI59DKCOhAygkLcMoI6CBiuK5ADiwgsGK6EbBUnyUQABQfQAAVgrBiucpwABU7cAAVXrBioipwAABAYGKiTgAAABzAAAAcsAAAQEBioipgAAAcoAAAHJBioijgYqIo8GKiTGBiokyQYqIpAGKiTHBioijAYqIo0GKiKLEosztwYqIkoGKortBiokhAYqIksGKiSDBiqGeQYqIkkGKoZ2AAABtAAAA+0AAAPrAAABswAAAbIAAAPqAAABsQAAAbAAAAGvBioiggAAA+EGKiS7AAABpwAAAaYAAAPfBioigQAAAaUAAAGkEoss+xKLLQASiyz9EosvOgYqIkESiy8+EosvNxKLLQQSiy0CAAABbwAAA6gAAAOnAAABbgyfigcAAEH9AAABbQAAPYkAAD2GAAABZQyfhYoMn4WODJ+DUAyfg0sMn4NNDJ+DVAyfhYcMn4NSBip/tADhttsGKpXrBUjnIQAANsQAAEz7BiqRdwAASIcAAEq7Er0AVAAAAvcGT796AAAAvQzw2XoABk7+Bk+7BgAGSooAK/o4EorVew5oh48GKiywFzboGwylpEwMpaIZBiooPAylpo0AXgOaEpdbkBfmQbYH/9bnE38TqgxnBPkFTvzvEM43cwDnxfsGMGsvErBa0B1Bnp8SsFidFHM+EwyfU98AAAvUErBdEQAAB2AGp1leEorIDxnhgSgSisXaHkivNAyfYSsMn172EorKTgyfY2oMn00tEorOjRfTcZAH+YiPE2xBShi04hsI2vtSEMfvyRYQkJgGNqeWEu75/Q+0Ye4BBwyzHOn0+gzqeTQCM6TrBW46vwsCBXcAJZnzHx2Hfw9DoK4Eslq2HHk19AyfTPECDgbzGrZU/Arcbi0ASyX6En5IQQ01miEH7QRyEZzKZwxUJ2UBwuOWELtnOAqRRlwAAABZ")) (by decide) (by decide +kernel)

theorem advance3_23 : AtStep s3 s4 23 :=
  jump_sound (row := (jumpData% "ENAgygYmkAARXpDKBd9QygYC0AARgiAAERdQABE64AAROtDKBZgQygW7kAARXoDKBZfwygWX0MoFl+AAERdAygW7gAAROsAAENAQABDzoAAQ85AAENAAygYCwAAQ84AAEM/wABDP4AAQz9AAEM6gygYlEAARXRDKBd3QygYBUAARgKAAERXQABE5YAAROVDKBZaQygW6EAARXQDKBZZwygWWUMoFlmAAERXAygW6AAAROUAAEM6QABDyIAAQ8hAAEM6AygYBQAAQ8gAAEM5wABDOYAAQzlAAEMoAygl3cAAUr3DKCTAwyglTgAAU0uAAFGgwABSLoAAUi4DKCOjwygkMQAAUr0DKCOigygjoYMoI6HAAFGgAygkMEAAUi1AAFCDwABREYAAUREAAFCDAyglTUAAURBAAFCCgABQgcAAUIGAAAB0gyfVzkAAAq5DJ9SxQyfVP0AAAzyAAAGRQAACH4AAAh9DJ9OUQyfUIkAAAq4DJ9OTwyfTk0Mn05OAAAGRAyfUIgAAAh8AAAB0QAABAoAAAQJAAAB0AyfVPwAAAQIAAABzwAAAc4AAAHNAAABugyfVyEAAAqhDJ9SrQyfVOUAAAzaAAAGLQAACGYAAAhlDJ9OOQyfUHEAAAqgDJ9ONwyfTjUMn042AAAGLAyfUHAAAAhkAAABuQAAA/IAAAPxAAABuAyfVOQAAAPwAAABtwAAAbYAAAG1AAABcAyfjEcAAD/HDJ+H0wyfiggAAEH+AAA7UwAAPYoAAD2IDJ+DXwyfhZQAAD/EDJ+DWgyfg1YMn4NXAAA7UAyfhZEAAD2FAAA23wAAORYAADkUAAA23AyfigUAADkRAAA22gAANtcAADbWEwgT/xplAKQIfREkHsw3mAzw2XkCRpRYEUt6mAsU6/wAK/o5H4gitA5oh50DAm2kFzboKQylpF4MpaInEDf3yAylppsABmd3EsNDdA1Id+AA58qdEa+l7Ayls/cABlobBU74qQAGVacABlfeEvt5oBpSIyIIajOiHrlX3BlwsqgJS6ZkETia3BaBO6oGp1KoH3U6EBoslNwIj80YHpPL0AyfTS8Mn00wEV42jAyfT2oAAAdeErBa0Bf4+54IHxKcE5HNkgyfU94AAALqEO18EAAAALAAAACvEu7zTg+0X7IDFRMyHOnyvg0QC/MCM6TqEEqmPgsCBXYAcL9zHx2Hig9DoL8C74BwHHk2BQyfTQMCDgcEECUTfArcbj4ASyyyEn47Cg01mkICpFQ/EZzKiAxULjIBwuO+D9nphQqRRoQAAACD")) (by decide) (by decide +kernel)

theorem advance3_24 : AtStep s3 s4 24 :=
  jump_sound (row := (jumpData% "EwLJIx+um+QTAskkH66eHhlY1iUTAstgEwLLXhMCySYGVxoFH66ikhlYyMkTAs/UGVjEVRlYxo4MrPPQEwLUSAys+EQAATLgEwLP0hMCzZoGVwypEwLSDgytBaAAASWEBlcINQABIRAGVwpuH66v7hlYu20TAt0wGVi2+RlYuTIMrOZ0EwLhpAys6ugAATCmGViyhRlYtL4MrOIAGViyhAys38MMrN/EDKzfxgys4f4AATClEwLvAAys6K4AASNKDKzkOgys5nIAASNJAAEe1gABHtUAASEOEwLdLhMC2vYGVv9NEwLfagytA2YAARgoBlb62QABE7QGVv0SEwLsxgys9goAARXuDKzxlgys884AARXtAAERegABEXkAAROyBlb2ZQABD0AGVvieAAENBgABDQUAAQ8+Blb2ZAABDQQAAQ0DEwG98x+tkLQTAb30H62S7hlXyvUTAcAwEwHALhMBvfYGVg7VH62XYhlXvZkTAcSkGVe5JRlXu14Mq+igEwHJGAyr7RQAACewEwHEohMBwmoGVgF5EwHG3gyr+nAAABpUBlX9BQAAFeAGVf8+H62kvhlXsD0TAdIAGVeryRlXrgIMq9tEEwHWdAyr37gAACV2GVenVRlXqY4Mq9bQGVenVAyr1JMMq9SUDKvUlgyr1s4AACV1EwHj0Ayr3X4AABgaDKvZCgyr20IAABgZAAATpgAAE6UAABXeEwHR/hMBz8YGVfQdEwHUOgyr+DYAAAz4BlXvqQAACIQGVfHiEwHhlgyr6toAAAq+DKvmZgyr6J4AAAq9AAAGSgAABkkAAAiCBlXrNQAABBAGVe1uAAAB1gAAAdUAAAQOBlXrNAAAAdQAAAHTEwG80xpk7JQIcHbUHswhThmDn7YJUemSET7eDhaHftgGrbl2H4gDgho/cBoIlhBGHqaeJhld/V4CLWriEWR5ugr71FYAXhVyEraeAhf/PswIJWeaE5gQwAxznTIB1cOWEPPIJgqkJCIGYoReH6dgfhpesl4Ids4CHsXgahl9P6ICi0xmEUU3dgtZtdoAfWLYH4G5tho5GO4EvuEyHqBJNAyr03MCGo10GsLbeAro9K4AV9AWEr0AUg8FCGACsO68HDqbbAxgtKIBz346D+aByAqd3sYADJr+EvVKnhg962gIY/l+E9a9XA0QKRgCM6UaETJaCgsCBaYGoRZCExrs+A9DtPwC74CgHHlICAyfYT4CDhAeECUTrArccKoASyziEqoRFg01mnIIGM1OEZzKuAxUJ7YBwuPuEOcwFAqRRrQAAACz")) (by decide) (by decide +kernel)

theorem advance3_25 : AtStep s3 s4 25 :=
  jump_sound (row := (jumpData% "CKAAA18ABDykLAACiUAAAykoALeBwBXYmGwAtqwAALaqLAABs4AAAlNoA6bDUAACHfgAAkFsACEknBVCt5AAIE7cACCChBjHOawDpU1AA6VLbBVB4dAAH3kcAB+sxBVB3/wAH3dUAB92hAAA3cAAAX2oBCPMYAABSDgAAWusAJ4trBW/wKAAnVfsAJ2vNAABEsgAATY8A42S3AABJGwAAS1IAAfZsBUphxwABwPwAAdtCBiuYeADi/ksA4xQdBUosVwABi4wAAaXSBUo5QQABmHYAAZy2BlDomwEIbYABCG0LBW+SpAAm+HcAJwVhBW+SLwAm+AUAJvfRBitjCADiyNsA4t6tBUn25wABVhwAAXBiBUoD0QABYwYAAWdGBitikwDiyGkA4sg1BUn2dQABVaoAAVnqBUn2QQABVXYAAVVrAAACAAAAKfoBDh2sAAAcngAAJXsALLX/BXUavAAsgI8ALJ9JAAAPQgAAGB8A6I9LAAATqwAAFeIAByEABU+MWwAG65AABw6+BjDDDADoKN8A6EeZBU9W6wAGtiAABtlOBU9svQAGy/IABtJsAAAB5gAACsMBB9p3AAAGTwAACIYAJmwsBW7XhwAmNrwAJlwkAAAB2wAABBIA4keyAAAB2AAAAdcAANcxBUlEwgAAocEAAMljBip/1wDh3wwA4gR0BUkPUgAAbFEAAJPzBUkpmAAAhpcAAI9LBk/dPAEHQw8BB2HJBW5xGwAl0FAAJfN+BW6G7QAl5iIAJeycBipKZwDhqZwA4c8EBUjZ4gAANuEAAF6DBUj0KAAAUScAAFnbBipXUQDhtoYA4b0ABUjmzAAAQ8sAAEx/BUjrDAAASAsAAEo6BlXrGwENcAABDW+LBXSVJAAr+vcALAfhBXSUrwAr+oUAK/pRBjBliADny1sA5+EtBU75ZwAGWJwABnLiBU8GUQAGZYYABmnGBjBlEwDnyukA58q1BU749QAGWCoABlxqBU74wQAGV/YABlfrBk+nzAEHDZ8BByxZBW47qwAlmuAAJb4OBW5RfQAlsLIAJbcsBioU9wDhdCwA4ZmUBUikcgAAAXEAACkTBUi+uAAAG7cAACRrBioh4QDhgRYA4YeQBUixXAAADlsAABcPBUi1nAAAEpsAABTKBk+nVwEHDS0BBwz5BW47OQAlmm4AJZ6uBW47BQAlmjoAJZovBioUhQDhc7oA4Xo0BUikAAAAAP8AAAmzBUioQAAABT8AAAduBioUUQDhc4YA4XN7BUijzAAAAMsAAAL6BUijwQAAAMAAAAC+")) (by decide) (by decide +kernel)

theorem advance3_26 : AtStep s3 s4 26 :=
  jump_sound (row := (jumpData% "CKQAA1+AAANeTAACiUgAAolECd2TOAC2DHQq+8RwALaraAABs4gAAbOED7xLyAACHgAAAh38CLDqrAAgK5wqZUOUACCD3AOkrbQt6mWwA6VMqAAfVdwqZG3UAB+uHAAfVAQqZI94AB93GAAA3cgAAN3EELaTWAABSEAAAUg8CasyPACdNKwq4kykAJ2wjAABEtAAARLMD4oObAABJHQAASRwCH6TAAAG+ygqTBMgAAduZAOL1ewt0O3kA4xRzAAGJWgqSz1gAAaYpAAGWRAqS3EIAAZzaAQhFnQuZs5wBCG1aACbvpwq4NaUAJwW3ACbvMQq4Pg4AJvf2AOLACwt0BgkA4t8DAAFT6gqSmegAAXC5AAFg1AqSptIAAWdqAOK/lQt0DnIA4shaAAFTeAqSmXYAAVoOAAFTQwqSm3gAAVVyAAACAgAAAgEEOAdaAAAcoAAAHJ8CdS8TACx3vwq9vb0ALJ+fAAAPRAAAD0MD7OYfAAATrQAAE6wCKgdEAAbpXgqYL1wABw8VAOggDwt5Zg0A6EfvAAaz7gqX+ewABtmlAAbJwAqYD74ABtKQAAAB6AAAAecEK4DrAAAGUQAABlACaKIQACY0igq3eogAJlx7AAAB3QAAAdwD4FtWAAAB2gAAAdkCHXpRAAChxQqR58MAAMm6AOHc2gtzItgA4gTLAABsVQqRslMAAJRKAACGmwqRzJkAAI9vAQc6PwuYgD0BB2IfACXOHgq3FBwAJfPVACXj8Aq3Ke4AJezAAOGnagty7WgA4c9bAAA25QqRfOMAAF7aAABRKwqRlykAAFn/AOG0VAty+lIA4b0kAABDzwqRic0AAEyjAABIDwqRjg0AAEpBAQ1IHQuethwBDW/aACvyJwq9OCUALAg3ACvxsQq9QI4AK/p2AOfCiwt5CIkA5+GDAAZWagqXnGgABnM5AAZjVAqXqVIABmnqAOfCFQt5EPIA58raAAZV+AqXm/YABlyOAAZVwwqXnfgABlfyAQcEzwuYSs0BByyvACWYrgq23qwAJb5lACWugAq29H4AJbdQAOFx+gtyt/gA4ZnrAAABdQqRR3MAAClqAAAbuwqRYbkAACSPAOF+5AtyxOIA4Ye0AAAOXwqRVF0AABczAAASnwqRWJ0AABTRAQcEWQuYUzYBBw0eACWYPAq23joAJZ7SACWYBwq24DwAJZo2AOFxiAtyt4YA4XpYAAABAwqRRwEAAAnXAAAFQwqRS0EAAAd1AOFxUwtyuYgA4XOCAAAAzwqRRs0AAAMBAAAAwgqRRsAAAAC/")) (by decide) (by decide +kernel)

theorem advance3_27 : AtStep s3 s4 27 :=
  jump_sound (row := (jumpData% "CKgufmbkBDlO5AACiUwq+yWIALYNiAC2DHgq+yRwALYMcAABs4wt6cbIA6SuyAACHgQqZG9AAB9XQAAgK6AqZUOYACArmAOkrbgt6cWwA6StsAAfVeAqZG3YAB9V2AAfVAgqZGwAAB9UAAAA3cwuZi+IBCEXiAABSEQq4NgAAJvAAACdNLAq4kyoAJ00qAABEtQt0BmQA4sBkAABJHgqSmk0AAVRNAAG+ywqTBMkAAb7JAOL1fAt0O3oA4vV6AAGJWwqSz1kAAYlZAAGWRQqS3EMAAZZDAQhFnguZi5wBCEWcACbvqAq4NaYAJu+mACbvMgq4NTAAJu8wAOLADAt0BgoA4sAKAAFT6wqSmekAAVPpAAFg1QqSptMAAWDTAOK/lgt0BZQA4r+UAAFTeQqSmXcAAVN3AAFTRAqSmUIAAVNCAAACAwuejmIBDUhiAAAcoQq9OIAAK/KAACx3wAq9vb4ALHe+AAAPRQt5COQA58LkAAATrgqXnM0ABlbNAAbpXwqYL10ABuldAOggEAt5Zg4A6CAOAAaz7wqX+e0ABrPtAAbJwQqYD78ABsm/AAAB6QuYSygBBwUoAAAGUgq23xEAJZkRACY0iwq3eokAJjSJAAAB3gtyuF0A4XJdEfaN+AqRR9oAAAHaAAChxgqR58QAAKHEAOHc2wtzItkA4dzZAABsVgqRslQAAGxUAACGnAqRzJoAAIaaAQc6QAuYgD4BBzo+ACXOHwq3FB0AJc4dACXj8Qq3Ke8AJePvAOGnawty7WkA4adpAAA25gqRfOQAADbkAABRLAqRlyoAAFEqAOG0VQty+lMA4bRTAABD0AqRic4AAEPOAABIEAqRjg4AAEgOAQ1IHguejhwBDUgcACvyKAq9OCYAK/ImACvxsgq9N7AAK/GwAOfCjAt5CIoA58KKAAZWawqXnGkABlZpAAZjVQqXqVMABmNTAOfCFgt5CBQA58IUAAZV+QqXm/cABlX3AAZVxAqXm8IABlXCAQcE0AuYSs4BBwTOACWYrwq23q0AJZitACWugQq29H8AJa5/AOFx+wtyt/kA4XH5AAABdgqRR3QAAAF0AAAbvAqRYboAABu6AOF+5QtyxOMA4X7jAAAOYAqRVF4AAA5eAAASoAqRWJ4AABKeAQcEWguYSlgBBwRYACWYPQq23jsAJZg7ACWYCAq23gYAJZgGAOFxiQtyt4cA4XGHAAABBAqRRwIAAAECAAAFRAqRS0IAAAVCAOFxVAtyt1IA4XFSAAAA0AqRRs4AAADOD9npwgqRRsEAAADB")) (by decide) (by decide +kernel)

theorem advance3_28 : AtStep s3 s4 28 :=
  jump_sound (row := (jumpData% "CKwAA/+oA4nAhAADKegAAymAAAP+JBUltMQAAyhkAAMmGAABs6AAAbx4BSspUAABs5AAA00IAWsqCBbHHZABalRIAaTEiAAe69A4e6vAA6VMsFu1ClAxcBVMB2WkuBVB4UAqnwNIACCCXAAA3eAAAOa4BiVw4AAA3dAAAzs4AWsYOBfBZSABakJ4Ap8vuAABEuwAARvEBPjRRAABEtwAARLYAXMPMBaUxYQBcjlwAXKiWAAGFCAxVrjsA4xR2DFWsAQxVxGcAAaP0BUo5mgABlpgAEHxKACbVJA4+BSABCG1cFwxcxAx7H4MCNyKeBW+SgAsFekIAJ2vDAAFPmAxVeMsA4t8GDFV2kQxVjvcAAW6EBUoEKgABYSgATxcWAAFPGg4YX/YA4shcFubAggxVfKwBxlFwBUn2aAqUsfwAAVWFAAACCAAABD4Bk768AAACBAAAyloAWsGaBfq7zABajCoAsjdaAAAPSwAAEYEBSJbVAAAPRwAAD0YAZyZQBa+T5QBm8OAAZxQCAAavnAxa2M8A6EfyDFrWlQxa+h0ABtdwBU9tFgAGyhQAFbIAAAAB7wAABCUBhzGhAAAB6wAAAeoApcEcBe4usQCli6wApbEIAAAB4wAABBoBPAnUAAAB4AAAAd8AWplTBaMG5ABaY+MAWouDAABsaAxUlZsCs9/xDFSTYQxUk1wAAJRMD+lCAQAAhvAAD27bACXJzAx58v8BB2IiDHnwxQx6FE0AJfGgBW6HRgAl5EQAc5xsAAA2+AxUYCsC8nHVDFRd8QxUXewAAF7cECfT5QAAUYAATgmnAABD3wxUbRMA4b0nDFRq2QxUcXsAAEylBUjrMwAASDEAAEpUACvXpA5DB6ABDW/cFxFfRAyAIgMCRpT+BXSVAAsU7KIALJ8/AAZSGAxae0sA5+GGDFp5EQxakXcABnEEBU8GqgAGY6gAXrpyAAZRmg4dYnYA58rcFuvDAgxafywB1cPQBU746AqkJFwABlgFACWUXAx5vY8BByyyDHm7VQx53t0AJbwwBW5R1gAlrtQAfgfYAAABiAxUKrsC/NRZDFQogQxUKHwAAClsEDI2aQAAHBAAWHUTAAAObwxUN6MA4Ye3DFQ1aQxUPAsAABc1BUi1wwAAEsEAABTkACWT3g48pLoBBw0gFwsFRgx5wXACM6VUBW47LAsCBeAAJZpJAAABEwxUKkcA4XpbDFQoDQxULq8AAAnZBUioZwAABWUAAAeIAAAA1Q4XCwoA4XODFuVt0AxUJ8sBwuQBBUijyQqRRscAAADD")) (by decide) (by decide +kernel)

theorem advance3_29 : AtStep s3 s4 29 :=
  jump_sound (row := (jumpData% "CLAxU/pQMVP7hAACicQyCB5kK69KiAACiJAtFlBQALaspAABs6QvcEFkMVJYgAABs5gy2P9IAAGzlFYuwaQr6d0sAYeNiAAe69Q4e6q4A6VNuFu1CkgxcEmYB2WltBVB4UgqnwMQAB94KAAA3eQwaoj0MVGCwAAA3dgzViv4AADd1FcpCTQs5EhcAgS6OAABEvAvPelQMVG3zAABEuQyx9fwAAES4FX8aZArt7rwAXZmMAAGFCQ4Yq/gAAYc6DFWsAAxV0XwAAYc4BUo5nAqj1HYAAZ0gACbVJQ4+BN4BCG2eFwxcwgx7LJYCNyLdBW+SggsFejQAJvg6AAFPmQ4YdogAAVHKDFV2kAxVnAwAAVHIBUoELArieCoAAWewAAFPGw4YX94A4sh0FubAgAxVgP8BxlGJBUn2agqUsfYAAVWLAAACCQwlBMEMVCtAAAACBgzavnoAAAIFFdSk0QtDfYMAhmIKAAAPTAvZ3NgMVDiDAAAPSQzBkHAAAA9IFYl86Ar4WigAbTQAAAavnQ4d33QABrHODFrWlAxbBzIABrHMBU9tGAqzd9IABtLWAAAB8AwYd6QMVCsnAAAB7Q0fetwAAAHsFcgXtAs29y4Ayx5sAAAB5AvNT9UMVCscAAAB4gyuwFMAAAHhFXzv5Qrr0akAWmPjAABsaQ4XnE4AAG6aDFSTYAxUxBEAAG6YBUkp8gqgrCsAAI+1ACXJzQ48+aQAJcv+DHnwxAx6IWIAJcv8BW6HSAtQA7gAJe0GAAA2+Q4XZt4AADkqDFRd8AxUjqEAADkoBUj0ggrfTaUAAFpFAABD4A4XVKkAAEYSDFRq2AxUdc4AAEYQBUjrNQqTpsQAAEpaACvXpQ5DB14BDXAeFxFfQgyALxYCRpU9BXSVAgsU7JQAK/q6AAZSGQ4deQgABlRKDFp5EAxanowABlRIBU8GrAr8jaAABmowAAZRmw4dYl4A58r0FuvDAAxag38B1cPpBU746gqkJFYABlgLACWUXQ48xDQAJZaODHm7VAx56/IAJZaMBW5R2AtaeAwAJbeWAAABiQ4XMW4AAAO6DFQogAxUWTEAAAO4BUi/EgrpwfkAACTVAAAOcA4XHzkAABCiDFQ1aAxUQF4AABCgBUi1xQqd4TQAABTqACWT3w48pKIBBw04FwsFRAx5xcMCM6VtBW47LgsCBdoAJZpPAAABFA4XEd0AAANGDFQoDAxUMwIAAANEBUioaQrccxgAAAeOAAAA1g4XCwQA4XOJFuVtzwxUKf4BwuQHBUijygqRRsYAAADE")) (by decide) (by decide +kernel)

theorem advance3_30 : AtStep s3 s4 30 :=
  jump_sound (row := (jumpData% "CLwAAAi4AAAItBUlFcgyB0ooMgaqBEI43dgAtgzQFdk5BAABs7AAAbOsAAGzqAABs5wxb4jQMW+I2EEMNTxWS/rkFuRW0AAe69gxb5CwAB70rFu1CkwxcBWcMW/yRBVB4UQAH1U8AB94eAAA3fAAAN3sAADd6AAA3dwx6/GQMevxmEIGfMxXw4D0GFvc4AABEvwAARL4AAES9AABEugxVducMVXbpEDZ3VRWAJZQFpjyRAAGFCgxVrkAAAYc/DFWsAgxVq/0MVav/BUo5mwABlpkAAZ00ACbVJgx6/lwAJtdbFwxcwwx7H5cMexbBBW+SgQAm738AJvhOAAFPmgxVeNAAAVHPDFV2kgxVdo0MVXaPBUoEKwABYSkAAWfEAAFPHAxVeFMAAVFSFubAgQxVfLEMVXp/BUn2aQABU2cAAVWRAAACDAAAAgsAAAIKAAACBwx//uQMf/7mEIwBtxYAerEGJpGsAAAPTwAAD04AAA9NAAAPSgxaeWcMWnlpEEDZ2RWPwAgFtdcFAAavngxa2NQABrHTDFrWlgxa1pEMWtaTBU9tFwAGyhUABtLqAAAB8wAAAfIAAAHxAAAB7gx5u6sMebutEH90pRXtqnQGE8FxERUftwAAAeURFR2EEDOvNgxUKOAMVCjiEDRM4hV87+UFowbkAABsagxUlaAAAG6fDFSTYgxUk10MVJNfD+lB/wAAhvEAAI/JACXJzgx58wQAJcwDDHnwxgx58MEMefDDBW6HRwAl5EUAJe0aAAA2+gxUYDAAADkvDFRd8gxUXe0MVF3vECfT4wAAUYEAAFpZAABD4QxUbRcAAEYWFuW1TQxUcYAMVGrXBUjrNAAASDIAAEpgACvXpgyAANwAK9nbFxFfQwyAIhcMgBlBBXSVAQAr8f8AK/rOAAZSGgxae1AABlRPDFp5EgxaeQ0MWnkPBU8GqwAGY6kABmpEAAZRnAxaetMABlPSFuvDAQxafzEMWnz/BU746QAGVecABlgRACWUXgx5vZQAJZaTDHm7Vgx5u1EMebtTBW5R1wAlrtUAJbeqAAABigxUKsAAAAO/DFQoggxUKH0MVCh/EDI2ZwAAHBEAACTpAAAOcQxUN6cAABCmFuV/3QxUPBAMVDVnBUi1xAAAEsIAABTwACWT4Ax5vRcAJZYWFwsFRQx5wXUMeb9DBW47LQAlmCsAJZpVAAABFQxUKksAAANKFuVygQxULrQMVCgLBUioaAAABWYAAAeUBioUVg4XCw4A4XONHC4QzwxUJ8wBwuHOD9npyQqRRsgAAADF")) (by decide) (by decide +kernel)

theorem advance3_31 : AtStep s3 s4 31 :=
  jump_sound (row := (jumpData% "CMAyBDHkALOV5DIEKPwyBCjsALOV2ACzjPwAs4zwALOM7AABs7Qxb5HYAB712DFviPAxb4jgAB71zAAe7PAAHuzkAB7s4AAe69wxb5C0AB70tDFvh8wxb4e8AB70qAAe68wAHuvAAB7rvAAA3fQx6/qYAJtemDHr8bAx6/GgAJtejACbVbAAm1WkAJtVoEtpeYwxVeSkAAVIpDFV27wxVdusAAVImAAFP7wABT+wAAU/rAAGFCwxVrkEAAYdBDFWsBwxVrAMAAYc+AAGFBwABhQQAAYUDACbVJwx6/l0AJtddDHr8Iwx6/B8AJtdaACbVIwAm1SAAJtUfAAFPmwxVeNEAAVHRDFV2lwxVdpMAAVHOAAFPlwABT5QAAU+TAAFPHQ4YYAEA4siBFubAjQxVfMIAAVFRBUn2jQABTxcAAVXCAAACDQyAASYAK9omDH/+7Ax//ugAK9ojACvX7AAr1+kAK9foEuSY0wxae6kABlSpDFp5bwxaeWsABlSmAAZSbwAGUmwABlJrAAavnwxa2NUABrHVDFrWmwxa1pcABrHSAAavmwAGr5gABq+XEyMqtwx5ve0AJZbtDHm7swx5u68AJZbqACWUswAllLAAJZSvEtf+exnjgn0IRrh9Hkq3NwxUKOMAAAQeERUftwAAAeQAAAHjAABsawxUlaEAAG6hDFSTZwxUk2MAAG6eAABsZwAAbGQAAGxjACXJzwx58wUAJcwFDHnwywx58McAJcwCACXJywAlycgAJcnHAAA2+wxUYDEAADkxDFRd9wxUXfMAADkuAAA29wAANvQAADbzAABD4gxUbRgAAEYYDFRq3gxUatoAAEYVAABD3gAAQ9sAAEPaACvXpwyAAN0AK9ndDH/+owx//p8AK9naACvXowAr16AAK9efAAZSGwxae1EABlRRDFp5FwxaeRMABlROAAZSFwAGUhQABlITAAZRnQ4dYoEA58sBFuvDDQxaf0IABlPRBU75DQAGUZcABlhCACWUXwx5vZUAJZaVDHm7Wwx5u1cAJZaSACWUWwAllFgAJZRXAAABiwxUKsEAAAPBDFQohwxUKIMAAAO+AAABhwAAAYQAAAGDAAAOcgxUN6gAABCoDFQ1bgxUNWoAABClAAAObgAADmsAAA5qACWT4Q48pMUBBw1FFwsFUQx5wYYAJZYVBW47UQAlk9sAJZqGAAABFgxUKkwAAANMDFQoEgxUKA4AAANJAAABEgAAAQ8AAAEOEn47VQ74e40CpFSNHC4Q0wxUJ9EBwuQMD9np0wqRRtIAAADR")) (by decide) (by decide +kernel)

theorem advance3_32 : AtStep s3 s4 32 :=
  jump_sound (row := (jumpData% "CMQygJBUMoCRjAAC9Hwzyv9sKoKijACZPlgrU5LsALbQLAACHrw5qbf8KoHMzAACHlQynlbgKoHMaAAC8vgqvUfEAAMWUAOH35guQjQsA6VxbAACHTgqvHIEAAJAkAACGuwqvDr4AB93jAAA3hwup58EMn4zrAAA78w0gsH8AADvyFVmHywrIXBAAgTDFAAA3fw9UPGMAADd+AACMBAyv8WsAAIwDCqCl+wqiyUsAAMfKFhUwGwuEBGACtJSVCqBwiwqik9sAAJJaFTPMWwqiip0AEDmXAAFCbg6uvSMBCG2jF30XQwzr5NoCNyLfBW+ShQsFejUAJvg8GPTFZw5jm+YC8vwrFzHmdQygvQsCEXMJECiGEArf8nUATqOSBiti6Q05BhkA4sigEaA0NAxXsmkBxlG2BUo5OQqU9MQAAZhYAAACFwu0SkUMn1d7AAAGgw0l4/sAAAaCFWPqTwrSx3wAhmRBAAACDw9Zb98AAAIOAACHkAy1JyEAAIePCqChhwqtNLcAAMWQFh+SnwuOb8wCucgRCqBsFwqs/0cAAJAgFT43xwqs+EMAFW9NAAAB/QunvSgMn1diAAAGbAzUVVsAAAZrFVddNQrGPu0Af/jpAAAB+A2QMOEAAAH3AAAB9Qyu4/wAAAH0FTHKcAqgrCwKoIRuFhMFhQuB5z0Cs1y5FTGVAAqgdrwKoE7+FTGvOwqgcf0ADyM5AAA3Jg6tsekAAD/8DJ+KQwzq2aUAAEIyEE1msAsE3jcAc4ZsDJ+Fzw5ikLEAAD/4FzDbQAyfsdoMn5U+BUj0iQrfbNoAAFpHEoDKgA04QgcCpuo8BUjnLQxXLM4AAEzrD9yKYQqT678AAqOGAAZE7g6zv6MBDXAjF4IZwwzw51oCRpU/BXSVBQsU7JUAK/q8GPnH5w5onmYDAm6LFzbo9Qylv4sCIOVpEDf4cArvZNUAXhXyBjBlaQ1IeHkA58sgEa+mlAxnJMkB1cQWBU9stQqkmCAABsvUAAABtg6tfHkAAAqMDJ9U0wzqpDUAAAzCEFfJNAsPUosAfejwDJ9QXw5iW0EAAAqIFzCl0AyffGoMn1/OBUi/GQrpz14AACTXEostBA1CtlsCsUzABUixvQxhj1IAABd7D+b1zQqeXdkADQ7yAAABIw6tXOYBBw07F3u/wwzqfgUCM6VvBW47MQsCBdwAJZpQGPN2zw5iN0sC74D1FzCTgwyfVkUCDgeBECUT6QrcdUcASy0OBioUfQ01mqgA4XOcEZzK9QxUMwEBwuQaBUij3AqRRtkAAADX")) (by decide) (by decide +kernel)

theorem advance3_33 : AtStep s3 s4 33 :=
  jump_sound (row := (jumpData% "BUkqywAAAjMAAAIyBUlgIQVJYCIFSWAgEA7eGwVu8pcFbvt5BUkqsQVJKrIFSSqwBUkqlgynKz8MpyJlD+lLQgVJX78FSWifEMqGawYqmucGKqPJD+kV0gVJKk8FSTMvD/ex4QAH1QsFUIDuAAA3igAAN4kAADeIBUlkjQAAO/UAADv0EBDpKRqiKs0QEOTIBUkvHQAAN4EAADeABUkvBQyg6lUMoOO0D+tWZA/pRsMP6Uj5EMyReRtd0x0QzI0YD+sg9A/pEVMP6ROJD+spTxU014sFWu6IAAFCbwygl9MAAUtRF30XRQzr19sM69FABW/2tQAm8b0AJvhQGPTFaQ5jhf8OY39kFzHmdgygoqMMoKB0BUpj7Qrf5UMATqOmBiufBQDiwiEA4si0BUoufQxXk2cBxlHKD92XzwABljgFSjteAAACGgAAAhkAAAIYBUlgGQAABoUAAAaEEBtLrRqsjVEQG0dMBUkqqQAAAhEAAAIQBUkqkQymIAsMphcwD/W46A/pQk8P6USFENbz/RtoNaEQ1u+cD/WDeA/pDN8P6Q8VD/WUuxVEeucFapHkEO+TtwAAAf4Q74rdEA4lbQAABm0QDh7MEA68YxqgADYQDro0EMoA8wAAAfkQyfgYD+iQcgyf3OoMn051D+kpohp6bXEP6SdvEMpksxtbqIYQymKED+j0Mhp6OAEP6PH/D+kMOBUxrzsFV8Y6AAA3JwyfjIoAAEAHDJ+ICwzqzKYMn4pBEE1o4wAl5oUFvCmADJ+Dlw5iesoMn4XNFzDbQQyfl3IMn5U/ECfWIgre2hIAAFpbEoDMswDhtukH741QEZ9cMgxWiDYAAEz/D9yKXAqT518FS0aMAAZE7wylmlMABk3RF4IZxQzw2lsM8NPABXUhSQAr9D0AK/rQGPnH6Q5oiH8OaIHkFzbo9gylpSMMpaL0BU+OgQrvV6MAXhYGBjDJmQDnxKEA58s0BU9ZEQxnBccB1cQqD+07KwAGybQFT27aAAABtwyfVxoAAAqXDJ9SmwzqlzYMn1TREFfLZwAlsRUFxowEDJ9OJw5iRVoMn1BdFzCl0QyfYgIMn1/PEDI4pgrpFIIAACTrEosvNwDhgXkH+e/UEam+tgxgwqYAABePD+b1yAqeUssFVbH4Bk+nYw6tXQkBBw1GHOn1gwzqebcCfsaABW47MAsCBecAJZpWHx2KTw5iMMMEsltMHHk2gwyfTYACDgeCECUT5wrccOQASy0UBioUfA01mrMA4XOiEZzK8wxUJ/ABwuQgD9pvcwqRRtsAAADY")) (by decide) (by decide +kernel)

theorem advance3_34 : AtStep s3 s4 34 :=
  jump_sound (row := (jumpData% "CNQyfUygAAAI0HHGvHReD0IMXMTSmFzE09QAthb4ALauMBUkQBQ5qENwFSRAEHI/mEhc4plwMp1eOEavuVwry9F8AYePPE32B7QVJD7YGMfaTEbqTExcKue8HMJt/D/BkIgAH1Z4FUIFsAAA3jAyfiH8AADeLHGUQLBdonfER08XSDJ+IeQABSWIAAUleAAA3hQygkWoAADeEHIuuFBdBAg8CHnGrAAA3ggygkWgAAUlcE3Di/B4CJKIJwhjBEa4KdRb37iQHHc+0D+wsJAqhe7sFWN0fAAFCcAygmgwAAUtSF30XAAzr15IM69D+BW+SyAAm8f8AJviZGPTDLA5jhf0OY39jFzHziQygr7QMoK2HECiGTgrf3JEATqPtBitlJADiwiIA4si2EaKT8gxXpSEBxlHFBUn2rQABU6sAAVXYAAACHAyfUw8AAAIbHG9ysBd4OGUR3ihWDJ9TCQAGS+IABkveAAACFQylk+oAAAIUHJtIiBdGN8UCI6UnAAACEgylk+gABkvcE3tFgB4MhyYJ0bM1Ebh14RcHkYAHLXMQD/vGmAqmrzcFXhLVE5PlOQyfUvMAAAH/HGLjZBdlZfAR0Zs5EFlK7wAACKkFyACGHywudRnjhNIAAAH7HIh2Ihc/0O0HZefwEatxdAyfULEAAAilE262NB3/+gkJvuDAEavtXhb0xdEHGqdhD+j0MhUxlQAFV6v9AAA3KAyfjsIAAEAIHOy1ZgzqzF0M6sXGBW6HjQAAPcAAJe1kGPO38Q5iesgMn4XMHHv/NgyfpIMMn6JUECd7HAyfmcYAAFqiEoDMtgDhtuoA4b2BEZ9pXhboP5kHDiEpD9x9RgAASHgAAEqnAAZE8AylnIwABk3SF4IZgAzw2hIM8NN+BXSVSAAr9H8AK/sZGPnFrA5oiH0OaIHjFzb2CQylsjQMpbAHEDf4rgrvTvEAXhZNBjBnpADnxKIA58s2EbypaAxnF4EB1cQlBU75LQAGVisABlhYAAABuAyfWVIAAAqYHPcX6gzqlu0M6pBWBW5SHQAACFAAJbf0GPOCgQ5iRVgMn1BcHIZhugyfbxMMn2zkEDG1jAyfZFYAACUyEosvOgDhgXoA4YgREandshbys+0HGJV9D+bfygAAEwgAABU3AAABJA6tX0IBBw1IHOn1awzqeZcCfsZoBW47SAsCBf8AJZp2GPN0lA5iMMIEsltLHHk61gyfUdICDgvVECUUAArcbsAASy00En49tw01mrQA4XOjEZzK7QxULpMBwuQfD9np4gqRRuEAAADe")) (by decide) (by decide +kernel)

theorem advance3_35 : AtStep s3 s4 35 :=
  jump_sound (row := (jumpData% "COAAABHEAAARwAAACNwymo7EAB1umAAACNgAHVzIAB1cwBiqAhg5qEN0OaesPFzhogQynK1gMpyJ/FzhN1QynL9sMpwfTEpwEBxfr9WEIA30XE4TQPQAHuwUFUIYSENHUuwDpRjYGMfIUErTdlgAAOccStNkyAAA3jQyglecAAU3dErTmjgABSWkAAUlmEo9K0Q5j0ikMoJFvFzIpzQyg6m4MoI8vDKCPNQygkWkMoI8zEo9t+hfZHDgH/zM1E3HuLBi6jNEI4Kg/EM2cqRYWO0sGPFJGAAFCcQygl9QBCG2+DKCTYAzr2AMAAU2KBW+S4gABSRYAJvjBGPTDLg5jhf4EtcbxFzHmigygorgMoKCIGrm+/QygpPwATpIzEoHcYw05Bi8A4si1EaA0OwxXk3EAAVgzBUn2wQABU78AAVXtEr8YBgAABFcSvxOiAAACHQylmGcABlBdEr8g/gAGS+kABkvmEpmFQQ5pBaUMpZPvFzddSQymICQMpZGvDKWRtQylk+kMpZGzEpnQfhfotqwIDs2pE4GIoBjKJ0UI8EKzEN03HRYl1b8GS+y6ErJydh1DtkYSsnBEFHVVugyfVSwAAA0hErJ0uAAACK0GqXELEozftRnjhv8SjN2BHkq98wyfTnYMn054Eozh9QyfULIMn056Eo1DdxfV5noH+/15E262NBi3VwgI3XA/EMpksxYTBYUGORyDAAA3KQyfjIsAAEAJDJ+IFwyfikkAAEI/AAA7lQAAPcsAAD3IGPO38g5ieskOYnQpFzDbVQyfl4cMn5VTFzDW7wyfmccMn4OREoDKdw04J3oH741OEZ9cNAAARC4AAE0AEL3t2gAASIwAAEq8AAZE8QylmlQBDXA+DKWV4Azw2oMABlAKBXSVYgAGS5YAK/tBGPnFrg5oiH4ExTlRFzbpCgylpTgMpaMIGskxXQylp3wAXgSTEpF21w1IeI8A58s1Ea+mmwxnBdEABlqzBU75QQAGVj8ABlhtAAABuQyfVxsAAAqZDJ9SpwyfVNkAAAzPAAAGJQAACFsAAAhYGPOCgg5iRVkOYj65FzCl5QyfYhcMn1/jFzChfwyfZFcMn04hEoss+w1Cif4H+e/SEam+uAAADr4AABeQEMhQXgAAExwAABVMEu76kQ+0YoIBBw1HHOn1jgzqecgCM6V/BW47UwsCBgsAJZqHHx2IEw9DoUIEsltKHHk2iAyfTYUCDgeHGrZVkArcbsEASyaOEn47ew01mrICpFSiEZzK+AxUJ/YBwuQhD9np6AqRRucAAADk")) (by decide) (by decide +kernel)

theorem advance3_36 : AtStep s3 s4 36 :=
  jump_sound (row := (jumpData% "Ewy8sAympfAAB1lwDKahfAzyiucAB1unAAdU/AAHVzMALaunDKadCA5qEPcAB1ltFzhomwynK3sMpp0BAAdU+QymnzsAB1cvAAdQiAAHUr8A6VP3AAdQhQymo68AB1K7BVB5GwAHUIEAB977Ev/xPRpXpfYIb7Z2Hr7c6gyglegAAU3eET4f6gABSWoAAUloH3rIBgygkXQAAUukDKCPOgygjzYMoI83AAFHMAygkXEAAUllErXoxgABRPYAAUT0AAFCvAygleUAAUTxAAFCugABQrcAAUK2AAFCcg6uvX8BCG2/F30VIwzr2AICNyMEBW+S4wsFeqgAJvjCGPTDRw5jhiYC8vxQFzHmsgygouYMoKCwECiGdAygpSQAAWYABitjRw05BowA4skmEaA0mAygsoAAAVikBUn3MgABVDAAAVZmEworrRpnGFYIfyjWHs5PSgylmGgABlBeEU2SSgAGS+oABkvoH4o6Zgylk/QABk4kDKWRugylkbYMpZG3AAZJsAylk/EABkvlEsVbJgAGR3YABkd0AAZFPAylmGUABkdxAAZFOgAGRTcABkU2Ev2RRhpUOsgIbEtIHrtvghlyyk8JTb4LETqyghaDU1EGqWpPH3dRthourIMIkeS/HpXjdwyfTnwMn059EWBOMwyfULcAAAirErJydhf7E0UIISpDE5PlOQyfVSsAAAQ3EO+TtwAAAf0AAAH8AAA3KgyfjIwAAEAMDJ+IGAyfikoAAEJAAAA7mAAAPcwAAD3KDJ+DpAyfhdYAAEAGDJ+DnAyfg5gMn4OZAAA7kgyfhdMAAD3HAAA3JAAAOVgAADlWAAA3HgyfikcAADlTAAA3HAAANxkAADcYAAZE8g6zv/8BDXA/F4IXowzw2oICRpVkBXSVYwsU7QgAK/tCGPnFxw5oiKYDAm6wFzbpMgylpWYMpaMwEDf41Aylp6QABmiABjBlxw1IeOwA58umEa+m+AyltQAABlskBU75sgAGVrAABljmAAABugyfVxwAAAqcDJ9SqAyfVNoAAAzQAAAGKAAACFwAAAhaDJ9ONAyfUGYAAAqWDJ9OLAyfTigMn04pAAAGIgyfUGMAAAhXAAABtAAAA+gAAAPmAAABrgyfVNcAAAPjAAABrAAAAakAAAGoEu7z4g+0YEYDFRPGHOnzUg0QDIcCM6V+EEqm0gsCBgoAcMAHHx2IHg9DoVMC74EEHHk2mQyfTZcCDgeYECUUEArcbtIASy1GEn47ng01mtYCpFTTEZzLHAxULsYBwuRSD9nqGQqRRxgAAAEX")) (by decide) (by decide +kernel)

theorem advance3_37 : AtStep s3 s4 37 :=
  jump_sound (row := (jumpData% "Ex/GqBkAaRMGKk1jGQBm2Q0FVoQAAARzBipLKQAAAjkALauqHyiJYBn38tgUlz72Hl8X/BkOG3YOfM7SHWWxUhdLQS4AbicGEpS4TwDpNL8GMf2NBVBiywxqopUAB+WZBjHwMQAH2D0AB97aH55EfxlMkL0GKk1RGUyDYQz4XooM+FftBipLFwz4ZUkAy+DFHy2vZRnlEMgEwoBqHkw+1BkBhWkOcD09GsaBXhc+prEAW03wBipfGRkBazYGK7pmGQFd2gxkLCAB0ySBBiutCgqhfCUAEDqQExkPUB2qUOYIYTaIFNv5QgzIW7YFb6J+ES+OLAEIYqIGUQxGEs3XfhnanCwIPZy8HkHTIBj5K8QJHxHLEQwGMBZUpNcGervUEoGnNQ05BDoH8GWYEaA7LgxXk8AFSfuBEL7GJADixI0GK2m5Ex0Eqh9xKYETHP4NH3E23Rl5M38AAARhEx0LaQAAAicG+vbFHyZTnRnqNugUlQtxHlFt3BkIxnkJLt1+HWN05RZkeXIGiowEEpNCIB8mA/oIAmt9HyYRVgAAFikABtpiENDDIQAGzQYGP4PGH50BhhpUmq0TFrrmHru/0RlzI3YM90y2ExbIQgz3WhIMq9uNHyyWuxnkA1UKCgiIHksxYRkCkJcD4AJkG6bW/BV80NgAWjwAEsucBRmYvOwH/ChcHf/iEAysLdUB0hlQEMqAAAqgcPQAAJCFExbZjR2oHWEIqyZYFNm81Rlmf/QJjJtiEXmPzBbCLm4G6EVpEsu6VxnXc8oIOnRaHj6ohBj2A1YJG+ciEQjblBZRfGgGd5NmEoCOixfJL1gH71glE2IBTAxWgdAHDeeoEL24sQt1FbQGLHTnEwHhlg7GkBIBDXJ+F5Tntg0DpiACRpVoBXSXogsU7QwAK/tGHz1JmBn0qvQE0cGLHlvZAAy4bk4CLWt8GtW5lwr71PAAaoqUEpEZoA1Iew4A58uBEa+pGgxnBhUB1cR4BU75jQqkJQQABli5H5rN5A6548UFL6NSF4hEUQz3AH0Ci01IGzObXgtZtrwAyGxZHyp5Whnh2IgEvu8SHkkIzgyr4UcCGptKGsLpWArpAoQAV7pWEorPwA8FCTwCsO+YHDqcSAxgtXsBz38VD+aCpAqd36EADJvXEu8wSA2mXE8IXe6kEg2KWwzE51gCM6W0ESxPMAsCBkAAJZqyEsmquxnVWQ0IOFmdHjyHGQyfYcsCDhCtEQa6KQrccTkASy1vEn5xKg01mvYH7S1YEZzLPAxUKDoBwuRoELuQHgqRRy4AAAEr")) (by decide) (by decide +kernel)

theorem advance3_38 : AtStep s3 s4 38 :=
  jump_sound (row := (jumpData% "Evn1iR2LNx0S+fEbFLzfeQ0FVoUALcHxEvn+dwAtjIEGV8XWE0VZaQ583JUA6Zs9F0s0OQy59N8Mue43BVCYTQy5+5MACBsiEvoz5wDpNNEGV5BmBVBi3Qy6MQMAB+WyBleDCgAH2FYAB979EvFUvBpVqlsS8VS/HrzPfwz4XosCjsG7EvFZMwtdNBcGUAOuH3if4w5wDK8Ewk2fFz5tOwytKWwMrSc5GsZFqwytK60AWxjhEvFmjw8IhGMGT/ZSHD4OhwytOQkB0uG9Bk/x3gqhVBkAD/NrEvNquBg9GPAIYy/tE9Xq5BkeiXkHf8PMETGZYQvm6PAGnkpcExoagBhiuRUIO6YAE/uT8QyiuV4HWjEQEQn9pAvBVjQGK3mFEqliPQ1elxQIFfiAEcXOCAx9JpgFb45pEORZDAEIV3UGUPynEvdiTB2IphsS92AZFLpFjxl5IaMJVBVfEvdkjRaJqGsGr8GhE0KXaxo1DL8ImET7HpxMmwyr6OwMq+jvEWa3Vwyr7WMAACf+Evdx6RgBcUcIJ4p9E5pMIwyr+r8AABqiEPX82QAAFi4GZJwrEvEfKxpUTLQS8Rz2HruDqBlzI3QEUI6YEvEhahXtZfQS8RiPH3duxBou89gFDF78HpYh5AysHjsMrBwGGxBdtgysIHoMrBefEvEuxhmYvO4S8SXrHf/iEgysLdYMrCT7EvEzRwysMlcMq9TeEvFAHBg54x8IX/oeE9Ky2RkbU6wJQWzjES5hWBZ3AikGnRknExbZjRhfemAIhZOXE/hMVBlA5oUJZwZnEVP9CxacmXMGwrKoEqYhTBfuwh0IFNkbE4eUERjQLj8I9kd0EONCjxYr3LoGUfO4EwHR/g/T1nEDKAOwHQlglQ0vfAACRpegEF2N1AsU70QAK/tFHzzseQ9jB+QDAnDsHJia8Ay4bsgCLWvtEDf7EAr71WEAXhZ8EpEZuA1IeygA58upEa+pNAxznj0B1cSgBU75tQqkJSwABljnH5rHNQ/A5wQFL6EXHPZ6EA0ckz0Ci01HGzOZIwtZtrsAyGxYHyoO3A9QKAkEvuITHIW9Twyr1EwCGo5OGsLcWQro9YgAV61XHt7pbw8FCUEEc7ykHDqcTQxgtXwBz21LGne26gqd1r8ADIfoEu8plg2mhpgIXexmEg27UgzE51YCM6WyESxM8gsCBj4GmwkhEsmdhg2AwKIC74E4Eefw6AyfTeYCDhC2ECUURArccUIASy1xEqQD/g01mwoIEsAtEZzLUAxUKE4BwuR9EOEi8wqRR0MAAAFA")) (by decide) (by decide +kernel)

theorem advance3_39 : AtStep s3 s4 39 :=
  jump_sound (row := (jumpData% "EwY0hBpqb3kIdfm5HtGmbRmHbjUJV260EURjLRaNAcAGsYf1H42RiRpDFoUIm55QHqo7qQy59N4CMQhkEWoQrAr/esAAYePwErwsCRgEypwIKQ4FE52leAx3a7AB2WoAEPdlqQqnwaQAB97+H60WmRpiMLUIfIQgHslV2Qz4Xq4CjsHUEUr2fAtdNDAAgS8cH4UmPQ5wDNIEwk24Fz5tXgytKZMMrSdcGsZFxAytK9AAW56TEsLnbA8IhHwCtJLsHD4OoAytOSwB0ySjD+odEAqhfEcAAZvcEvsAuRhDn0wIZ3fVE9x6KA0T9VwCNyNwETXPeQsFexQAJvkuEyDR2A9HWSwC8vy8HHzjUAytbpwCEY5zECiG4Arf5hcAAWZsEq19nQ05BvgA4smSEaA1BAxXlDsAAVkQBUn3ngABVJwAAVbTEwPUgBpnBEIIco6CHs44/BmFk8gJVAFEEUD1vBaJlooGr62IH4obMBpBdfwImCf4Hqis8BlgARYJhhgYEWaRbBa7sdIG1UcGEri1sBgBVn4IJ218E5oochjvT4YJCNvSEPXW8BY+cRgGZIgWH6l4LBpg0vgIeOW0HsgJ7Bl/XhIJpXUUEUdPKBbbDs4GtgTCH4P1CBo7SS4KYWAwHqKJCgyr1OAMq9ThG/43jAyr1xsAACXDEr8YBBnKkyoILc2eHjHTBgyr248AABhnEPw/+gAAE/MAABYrEvdiTBhAAxoIZhoYE9jVDhlsm2IJR4huETSDjBZ9HbQGozSyEx0Eqhoohn4Ii7gKHo/GWgyr6OsAAAsLEVoqZgAABpcAAAjPEqxMaBf05pAIGv2OE43BbAAAAiMAAARbEOlv6gAAAiEAAAIgEwG98w/Tz8EDJ/0BHQlZ5Q0vecQCRpVlEF2HJQsU7QkAg6cEHzzlyQ9jBagDAm6xHJiYtAy+secCLWvrEDf41Qr71V8AXhZ7EpETCQ1IeO0CtzLoEa+m+QxznjsB1cSfD+zF9AqkJSsAEt8nH5rHTQ/A5ywDIbndHPZ6OA0ck2sCi01vEFdEAQtZtuMAfWPhHyoPBA9QKDcEvuI7HIW9fQyr1HsCGo58GsLcgQro9bYAV9EfEorP5Q8FCWkCsO/FHDqcdQxgtaoBz39DD+aC0Qqd388ADJwGEu70jQ2mWnEDFRRsEg2IfQ0QKiECM6YjEEqneAsCBq8AcMCrEslhyQ9DtgUC74GpHHlJEQyfYkYCDhEnECUUtQrccbMASy3qEn48RA01m3sCpFV3EZzLwQxUKL8BwuT2D9nqvQqRR7wAAAG7")) (by decide) (by decide +kernel)

theorem advance3_40 : AtStep s3 s4 40 :=
  jump_sound (row := (jumpData% "EwTf2BpqJfkIc5nZHtFasxmItXsJVQyXEUIBExaKod0GsLjbH4085xpEl68ImTNLHqvOoxljsTsEQRxaEWecvxXd87YGi+6GErnBBxgCYdEIKHjPE5szxRjNoCYHR5bWEPbiQwuuu/oGZiHbH6yZ4xpj9KsIefEHHssrnxmCy2sEYDaKEUhaexX9DeYGq0BgH4cWuxo+m88FHAbuHqXJ2xldKRMCIBBXGyAFqAruecsAW56UEsAjVxmoZOAIIsZwHg+KBAxmQqcB0ySkEPEeFAqhfEgAEDq3EvhtoxhBDm0IZyVrE9ngYRlqMIAHhgCmETWO3wvtJcoGpIurEx4P/Rol2NAIQeCgHoz99AylF1cCEY50ERA4RArf5hgATqSHEq1Xuw1k0+4IHDnPEcwIqAxXlDwBxlKrEOqaWwqUszcGWVaTH7IHQxppYgsIdO6HHtCY/xmHzesEZTkKEUNX+xYCEGYGsHzEH4yEGxpDnk8FIQluHqrMWxliK5MCL4K3GyUIKAr97CsAYNIQErsg1xmtZ2AIKALUHhSMhAx1tQcB2FggEPZaeAqmr8QAFXBtH6wJKxpi4JMFQEuyHsoOnxmBbdcCjWQ7G0RKbAtbza8AgB92H4Xn6xo9RyMEwPkHHqR3aQyt60gCHKVJGsTzTQrrDIMAWcRLHu+joA8HIDUCs4NGHDyzQQxizHcB0YQ/D+kNagqf7bMADy1LEvn1hxpJ+fQIZmykHrEfGA0SQO0CNhGQETTESAsEaTQAcyndH2zvfA9FzNEC8e0WHHtf3QyheRMCEDDbECd3Ogremk8ATZcbEqxybA039RgCprXBEZ8lXgxWYysBxUU/D9xIzQqTpcsAAmIDEwMS8xhLs70Iccq7E+SFsRmETKQHkDsWEUA0Lwv3YDoGrsYbEyi1TRo/9PQITBsQHqcaGAy/LM0CIQDUERpytArvWHgAXhbnErf9Cw1vDl4IJnQ/EdZDGAxnBpwB1cULEPTUywqkJZcGY5EDEwmbHRpfDyQIa28kHsY0SA0c5j0CQEwAETnGyAsOo6QAfWRNH4IErA9QciEC/CeGHIYFLQysHmMCGtYrEDGxqgrpP58AV9GLErF07A1CL4gCsPAxEalfzgxhCHsBz3+vD+aDPQqd4DsADJxzEvbRuw2toEIIZQYjEhTU/AzE6CACM6aPETNmrwsCBxsGoiLnEtC3MA2AwWwC74IVEefxsgyf3SsCDhGTECUVIQrcch8ASy5XEqsduw01m+cIGdnzEZzMLQxUKSsBwuVjEOg8uQqRSCkAAAIo")) (by decide) (by decide +kernel)

theorem leads0 : Leads s0 s1 := by
  change UpTo (AtStep s0 s1) 1
  exact (upOne upZero advance0_0)

theorem leads1 : Leads s1 s2 := by
  change UpTo (AtStep s1 s2) 1
  exact (upOne upZero advance1_0)

theorem leads2 : Leads s2 s3 := by
  change UpTo (AtStep s2 s3) 6
  exact (upOne (upOne (upOne (upOne (upOne (upOne upZero advance2_0) advance2_1) advance2_2) advance2_3) advance2_4) advance2_5)

theorem leads3 : Leads s3 s4 := by
  change UpTo (AtStep s3 s4) 41
  exact (upOne (upOne (upOne (upOne (upOne (upOne (upOne (upOne (upOne (upOne (upOne (upOne (upOne (upOne (upOne (upOne (upOne (upOne (upOne (upOne (upOne (upOne (upOne (upOne (upOne (upOne (upOne (upOne (upOne (upOne (upOne (upOne (upOne (upOne (upOne (upOne (upOne (upOne (upOne (upOne (upOne upZero advance3_0) advance3_1) advance3_2) advance3_3) advance3_4) advance3_5) advance3_6) advance3_7) advance3_8) advance3_9) advance3_10) advance3_11) advance3_12) advance3_13) advance3_14) advance3_15) advance3_16) advance3_17) advance3_18) advance3_19) advance3_20) advance3_21) advance3_22) advance3_23) advance3_24) advance3_25) advance3_26) advance3_27) advance3_28) advance3_29) advance3_30) advance3_31) advance3_32) advance3_33) advance3_34) advance3_35) advance3_36) advance3_37) advance3_38) advance3_39) advance3_40)

end LeapsInBounds.Proofs.K362Lower16
end

-- Bits
/-! Bit planes count how much weight each of the 243 possible centers in one layer can cover. All bit masks are proved correct at each word. -/

section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace LeapsInBounds.Proofs.K362Lower16

abbrev Planes := List Nat

def universeMask : Nat := 2^243-1

theorem universe_on : ∀ p : Point, universeMask.testBit p.val = true := by decide +kernel

def digitMask (j : Nat) (s : Symbol) : Nat :=
  match j, s.val with
  | 0,0 => 0x1ffffffffffffffffffff
  | 0,1 => 0x3fffffffffffffffffffe00000000000000000000
  | 0,2 => 0x7fffffffffffffffffffc0000000000000000000000000000000000000000
  | 1,0 => 0x1ffffffc0000000000000ffffffe00000000000007ffffff
  | 1,1 => 0xffffffe00000000000007ffffff00000000000003ffffff8000000
  | 1,2 => 0x7ffffff00000000000003ffffff80000000000001ffffffc0000000000000
  | 2,0 => 0x1ff00003fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff
  | 2,1 => 0x3fe00007fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00
  | 2,2 => 0x7fc0000ff80001ff00003fe00007fc0000ff80001ff00003fe00007fc0000
  | 3,0 => 0x1c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e07
  | 3,1 => 0xe070381c0e070381c0e070381c0e070381c0e070381c0e070381c0e07038
  | 3,2 => 0x70381c0e070381c0e070381c0e070381c0e070381c0e070381c0e070381c0
  | 4,0 => 0x1249249249249249249249249249249249249249249249249249249249249
  | 4,1 => 0x2492492492492492492492492492492492492492492492492492492492492
  | 4,2 => 0x4924924924924924924924924924924924924924924924924924924924924
  | _,_ => 0

private theorem match0 : ∀ (s : Symbol) (p : Point), (digitMask 0 s).testBit p.val = decide ((decode p.val).a = s) := by decide +kernel
private theorem match1 : ∀ (s : Symbol) (p : Point), (digitMask 1 s).testBit p.val = decide ((decode p.val).b = s) := by decide +kernel
private theorem match2 : ∀ (s : Symbol) (p : Point), (digitMask 2 s).testBit p.val = decide ((decode p.val).c = s) := by decide +kernel
private theorem match3 : ∀ (s : Symbol) (p : Point), (digitMask 3 s).testBit p.val = decide ((decode p.val).d = s) := by decide +kernel
private theorem match4 : ∀ (s : Symbol) (p : Point), (digitMask 4 s).testBit p.val = decide ((decode p.val).e = s) := by decide +kernel

def ballPair (t : Point) : Nat × Nat :=
  let w := decode t.val
  let a := digitMask 0 w.a
  let b := digitMask 1 w.b
  let c := digitMask 2 w.c
  let d := digitMask 3 w.d
  let e := digitMask 4 w.e
  let ab := a &&& b
  let either := a ||| b
  let three := c &&& d &&& e
  let two := (c &&& d) ||| ((c ||| d) &&& e)
  let one := c ||| d ||| e
  ((ab &&& two) ||| (either &&& three), (ab &&& one) ||| (either &&& two) ||| three)

private theorem matchCount : ∀ a b c d e : Bool,
    let ab := a && b
    let either := a || b
    let three := c && d && e
    let two := (c && d) || ((c || d) && e)
    let one := c || d || e
    let miss := (!a).toNat + (!b).toNat + (!c).toNat + (!d).toNat + (!e).toNat
    (((ab && two) || (either && three)) = true ↔ miss ≤ 1) ∧
    (((ab && one) || (either && two) || three) = true ↔ miss ≤ 2) := by decide

private theorem deltaBit : ∀ x y : Symbol, (!decide (x=y)).toNat = delta x y := by decide

private theorem bool_dec (b : Bool) (P : Prop) [Decidable P] : b = decide P ↔ (b=true ↔ P) := by
  cases b <;> by_cases h : P <;> simp [h]

theorem ballPair_spec (t p : Point) :
    (ballPair t).1.testBit p.val = decide (distance p t ≤ 1) ∧
    (ballPair t).2.testBit p.val = decide (distance p t ≤ 2) := by
  simp only [ballPair, Nat.testBit_and, Nat.testBit_or, match0, match1, match2, match3, match4, bool_dec]
  simpa only [distance, dist5, deltaBit] using matchCount
    (decide ((decode p.val).a = (decode t.val).a)) (decide ((decode p.val).b = (decode t.val).b))
    (decide ((decode p.val).c = (decode t.val).c)) (decide ((decode p.val).d = (decode t.val).d))
    (decide ((decode p.val).e = (decode t.val).e))

/-- The elaborator supplies only a natural numeral. The kernel verifies all entries below. -/
elab "ballBlock% " r:num lo:num : term => do
  let mut acc := 0
  for i in [0:27] do
    let t := lo.getNat+i
    for p in [0:243] do
      let mut d := 0
      for j in [0:5] do
        if p/(3^j)%3 != t/(3^j)%3 then d := d+1
      if d ≤ r.getNat then
        acc := acc ||| (1 <<< (243*i+p))
  return Lean.mkNatLit acc

def block (big : Bool) (i : Nat) : Nat :=
  match big, i with
  | false,0 => ballBlock% 1 0
  | false,1 => ballBlock% 1 27
  | false,2 => ballBlock% 1 54
  | false,3 => ballBlock% 1 81
  | false,4 => ballBlock% 1 108
  | false,5 => ballBlock% 1 135
  | false,6 => ballBlock% 1 162
  | false,7 => ballBlock% 1 189
  | false,8 => ballBlock% 1 216
  | true,0 => ballBlock% 2 0
  | true,1 => ballBlock% 2 27
  | true,2 => ballBlock% 2 54
  | true,3 => ballBlock% 2 81
  | true,4 => ballBlock% 2 108
  | true,5 => ballBlock% 2 135
  | true,6 => ballBlock% 2 162
  | true,7 => ballBlock% 2 189
  | true,8 => ballBlock% 2 216
  | _,_ => 0

def ball (big : Bool) (p : Point) : Nat :=
  (block big (p.val/27) >>> (243*(p.val%27))) % (2^243)

private theorem ball_near : ∀ p, ball false p = (ballPair p).1 := by decide +kernel
private theorem ball_wide : ∀ p, ball true p = (ballPair p).2 := by decide +kernel

def hitMask (z : Symbol) (r : Center) : Nat := ball (decide (z = r.2)) r.1

theorem hitMask_spec (z : Symbol) (r : Center) (p : Point) :
    (hitMask z r).testBit p.val = hit (p,z) r := by
  obtain ⟨h1,h2⟩ := ballPair_spec r.1 p
  by_cases eq : z = r.2
  · simpa only [hitMask, eq, decide_true, ball_wide, hit, delta, ite_true, Nat.add_zero] using h2
  · have hd : (distance p r.1 + 1 ≤ 2) ↔ (distance p r.1 ≤ 1) := by omega
    simpa only [hitMask, decide_eq_false eq, ball_near, hit, delta, ite_eq_right eq, hd] using h1

def value : Planes → Nat → Nat
  | [],_ => 0
  | b::bs,i => (b.testBit i).toNat + 2*value bs i

def addMask (m : Nat) : Planes → Planes
  | [] => if m=0 then [] else [m]
  | b::bs => if m=0 then b::bs else (b ^^^ m) :: addMask (b &&& m) bs

theorem value_addMask (m : Nat) (bs : Planes) (i : Nat) :
    value (addMask m bs) i = value bs i + (m.testBit i).toNat := by
  induction bs generalizing m with
  | nil => by_cases h : m = 0 <;> simp [addMask, value,h]
  | cons b bs ih =>
    by_cases h : m = 0
    · simp [addMask,h]
    · simp only [addMask, ite_eq_right h, value, ih, Nat.testBit_xor, Nat.testBit_and]
      cases b.testBit i <;> cases m.testBit i <;> simp <;> omega

def put : Nat → Nat → Planes → Planes
  | 0,m,bs => addMask m bs
  | e+1,m,[] => 0 :: put e m []
  | e+1,m,b::bs => b :: put e m bs

theorem value_put (e m : Nat) (bs : Planes) (i : Nat) :
    value (put e m bs) i = value bs i + (if m.testBit i then 2^e else 0) := by
  induction e generalizing bs with
  | zero => rw [put,value_addMask]; cases m.testBit i <;> simp
  | succ e ih =>
    cases bs <;> cases h : m.testBit i <;>
      simp [put, value, ih, h, Nat.pow_succ, Nat.mul_add] <;> omega

/-- The bits at position i indicate respectively value(i) < n and value(i) = n. -/
def comparePlanes : Planes → Nat → Nat × Nat
  | [],n => if n=0 then (0,universeMask) else (universeMask,0)
  | b::bs,n =>
    let (l,e) := comparePlanes bs (n/2)
    let off := universeMask ^^^ b
    if n%2=0 then (l,e &&& off) else (l ||| (e &&& off), e &&& b)

theorem compare_spec (bs : Planes) (n : Nat) (p : Point) :
    ((comparePlanes bs n).1.testBit p.val = true ↔ value bs p.val < n) ∧
    ((comparePlanes bs n).2.testBit p.val = true ↔ value bs p.val = n) := by
  induction bs generalizing n with
  | nil =>
    by_cases h : n=0 <;> simp [comparePlanes, h, value, universe_on] <;> omega
  | cons b bs ih =>
    obtain ⟨lt,eq⟩ := ih (n/2)
    cases cr : comparePlanes bs (n/2) with
    | mk l e =>
      simp only [cr] at lt eq
      cases hl : l.testBit p.val <;> cases he : e.testBit p.val <;>
        cases hb : b.testBit p.val <;> by_cases parity : n%2 = 0 <;>
        simp [comparePlanes, cr, parity, Nat.testBit_and, Nat.testBit_or,
          Nat.testBit_xor, universe_on, hl, he, hb, value] at lt eq ⊢ <;> omega


end LeapsInBounds.Proofs.K362Lower16
end

-- Weights
/-! A weighted target can be counted at most once toward the demand and several times on the covering side. The positive margin left by ten outside centers bounds the allowed contribution of a fifth center in the chosen layer. -/

section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace LeapsInBounds.Proofs.K362Lower16

/-- A 16-bit ticket carries a point, a layer, and an exponent. Its weight is a power of two. -/
def ticket (n : Nat) : Charge :=
  ((⟨(n%256)%243, Nat.mod_lt _ (by decide)⟩,
    ⟨((n/256)%4)%3, Nat.mod_lt _ (by decide)⟩),2^(n/1024))

def readTickets : Nat → Nat → List Nat
  | 0,_ => []
  | n+1,v => v%65536 :: readTickets n (v/65536)

def tickets (v : Nat) : List Nat := readTickets (v.log2 / 16) v
abbrev Paper := Nat × Nat

def tally (z : Symbol) : List Nat → Planes
  | [] => []
  | n::ns => put (n/1024) (hitMask z (ticket n).1) (tally z ns)

theorem tally_spec (p : Point) (z : Symbol) (xs : List Nat) :
    value (tally z xs) p.val = total (xs.map ticket) (earned (p,z)) := by
  induction xs with
  | nil => rfl
  | cons n ns ih =>
    simp only [tally, value_put, hitMask_spec, ih, List.map_cons, total, List.sum_cons, earned]
    change _ + (if hit (p,z) (ticket n).1 then 2^(n/1024) else 0) =
      (if hit (p,z) (ticket n).1 then 2^(n/1024) else 0) + _
    omega

structure Loads where
  zero : Planes
  one : Planes
  two : Planes

def loadTables (xs : List Nat) : Loads := ⟨tally 0 xs,tally 1 xs,tally 2 xs⟩

def Loads.atCenter (c : Loads) (u : Center) : Nat :=
  let v := if u.2 = 0 then c.zero else if u.2 = 1 then c.one else c.two
  value v u.1.val

theorem loads_spec (xs : List Nat) (u : Center) :
    (loadTables xs).atCenter u = total (xs.map ticket) (earned u) := by
  obtain ⟨p,z⟩ := u
  have three : ∀ z : Symbol, z=0 ∨ z=1 ∨ z=2 := by decide
  rcases three z with rfl | rfl | rfl <;> exact tally_spec _ _ _

def capacity (c : Loads) (d : Nat) : Bool :=
  (comparePlanes c.one (d+1)).1 == universeMask &&
  (comparePlanes c.two (d+1)).1 == universeMask

theorem capacity_spec {c : Loads} {d} (hc : capacity c d = true) (u : Center) (outside : u.2 ≠ 0) :
    c.atCenter u ≤ d := by
  obtain ⟨p,z⟩ := u
  obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp hc
  have trit : ∀ z : Symbol, z≠0 → z=1 ∨ z=2 := by decide
  rcases trit z outside with rfl | rfl
  · have lt := (compare_spec c.one (d+1) p).1.mp (by rw [eq_of_beq h1]; exact universe_on p)
    change value c.one p.val ≤ d
    omega
  · have lt := (compare_spec c.two (d+1) p).1.mp (by rw [eq_of_beq h2]; exact universe_on p)
    change value c.two p.val ≤ d
    omega

def margin (F : List Center) (s d : Nat) (xs : List Nat) (c : Loads) : Nat :=
  if capacity c d then total (xs.map ticket) Prod.snd - total F c.atCenter - s*d else 0

theorem margin_le (F E : List Center) {s d : Nat} (xs : List Nat)
    (h : Completion (E++F) s) :
    margin F s d xs (loadTables xs) ≤ total E (loadTables xs).atCenter := by
  let c := loadTables xs
  change margin F s d xs c ≤ total E c.atCenter
  unfold margin
  split
  · rename_i cap
    obtain ⟨B,len,nonz,cov⟩ := h
    have le := cover_weight cov (xs.map ticket)
    have cost : (fun u => total (xs.map ticket) (earned u)) = c.atCenter :=
      funext fun u => (loads_spec xs u).symm
    rw [cost, total_append, total_append] at le
    have bound := total_cap (xs:=B) (d:=d) (fun u hu => capacity_spec cap u (nonz u hu))
    have bud := Nat.mul_le_mul_right d len
    omega
  · exact Nat.zero_le _

def exactTest (F : List Center) (s : Nat) (v : Paper) : Bool :=
  let xs := tickets v.2
  decide (0 < margin F s v.1 xs (loadTables xs))

theorem exact_sound {F s v} (h : exactTest F s v = true) : ¬ Completion F s := by
  intro poss
  have pos := of_decide_eq_true h
  have h0 := margin_le F [] (d:=v.1) (tickets v.2) (by simpa using poss : Completion ([]++F) s)
  change _ ≤ 0 at h0
  exact (Nat.not_lt_of_ge h0) pos

def fifthMask (F : List Center) (s : Nat) (v : Paper) : Nat :=
  let xs := tickets v.2
  let c := loadTables xs
  (comparePlanes c.zero (margin F s v.1 xs c)).1

theorem fifth_sound {F s v} (z : Point) (covered : (fifthMask F s v).testBit z.val = true) :
    ¬ Completion ((z,0)::F) s := by
  intro poss
  let xs := tickets v.2
  let c := loadTables xs
  have lt := (compare_spec c.zero (margin F s v.1 xs c) z).1.mp covered
  have he := margin_le F [(z,0)] (d:=v.1) xs poss
  change margin F s v.1 xs c ≤ c.atCenter (z,0) + 0 at he
  change value c.zero z.val < _ at lt
  change margin F s v.1 xs c ≤ value c.zero z.val + 0 at he
  omega

def familyMask (F : List Center) (s : Nat) : List Paper → Nat
  | [] => 0
  | v::vs => fifthMask F s v ||| familyMask F s vs

theorem family_sound {F s} (vs : List Paper) (z : Point)
    (h : (familyMask F s vs).testBit z.val = true) : ¬ Completion ((z,0)::F) s := by
  induction vs with
  | nil => simp [familyMask] at h
  | cons v vs ih =>
    rw [familyMask,Nat.testBit_or,Bool.or_eq_true] at h
    exact h.elim (fifth_sound z) ih


end LeapsInBounds.Proofs.K362Lower16
end

-- Rank
section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace LeapsInBounds.Proofs.K362Lower16

def pairCost (x y : Point) := 7 ^ distance x y

def hist : List Point → Nat
  | [] => 0
  | x::xs => total xs (pairCost x) + hist xs

theorem total_perm {A B : List Point} (h : A.Perm B) (f : Point → Nat) : total A f = total B f := by
  induction h with
  | nil => rfl
  | cons x _ ih => change f x + _ = f x + _; exact congrArg (f x + ·) ih
  | swap x y xs => simp [total,Nat.add_left_comm]
  | trans _ _ ih jh => exact ih.trans jh

theorem hist_perm {A B : List Point} (h : A.Perm B) : hist A = hist B := by
  induction h with
  | nil => rfl
  | cons x hp ih => simp only [hist, total_perm hp, ih]
  | swap x y xs =>
    simp only [hist, total, List.map_cons, List.sum_cons]
    have sym : pairCost x y = pairCost y x := congrArg (fun n : Nat => 7^n) (distance_comm x y)
    omega
  | trans _ _ h1 h2 => exact h1.trans h2

theorem hist_map {f} (iso : Isometry f) (A : List Point) : hist (A.map (pointMap f)) = hist A := by
  have eq (x y : Point) : pairCost (pointMap f x) (pointMap f y) = pairCost x y := by
    simp [pairCost,pointMap,distance_spec,decode_encode,iso.distance]
  induction A with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,hist,ih,total,List.map_map,Function.comp_def,eq]

/-- An ordering of distance histograms. Any ordering would give a valid descent proof. -/
def priority (h : Nat) : Nat :=
  (if h < 12348 then (if h < 3186 then (if h < 834 then (if h < 246 then (if h < 126 then (if h < 36 then (if h < 24 then 0 else (if h < 30 then 1 else 2)) else (if h < 78 then 3 else (if h < 120 then 4 else 6))) else (if h < 168 then (if h < 150 then 70 else (if h < 162 then 5 else 7)) else (if h < 204 then (if h < 198 then 72 else 8) else (if h < 210 then 9 else 69)))) else (if h < 540 then (if h < 456 then (if h < 252 then 12 else (if h < 294 then 71 else 74)) else (if h < 462 then 10 else (if h < 504 then 76 else 73))) else (if h < 750 then (if h < 546 then 14 else (if h < 588 then 79 else 82)) else (if h < 792 then (if h < 756 then 13 else 104) else (if h < 798 then 15 else 86))))) else (if h < 1428 then (if h < 1128 then (if h < 1032 then (if h < 840 then 17 else (if h < 882 then 89 else 95)) else (if h < 1044 then 11 else (if h < 1092 then 16 else 145))) else (if h < 1374 then (if h < 1134 then 22 else (if h < 1176 then 111 else 140)) else (if h < 1386 then (if h < 1380 then 18 else 23) else (if h < 1422 then 186 else 25)))) else (if h < 2598 then (if h < 1722 then (if h < 1470 then 161 else (if h < 1716 then 146 else 29)) else (if h < 1764 then 192 else (if h < 2058 then 191 else 210))) else (if h < 2898 then (if h < 2646 then 19 else (if h < 2856 then 90 else 80)) else (if h < 3102 then (if h < 2940 then 87 else 85) else (if h < 3150 then 20 else 93)))))) else (if h < 6174 then (if h < 5166 then (if h < 3780 then (if h < 3486 then (if h < 3192 then 26 else (if h < 3234 then 98 else 107)) else (if h < 3528 then 130 else (if h < 3774 then 128 else 35))) else (if h < 4950 then (if h < 3822 then 168 else (if h < 4116 then 172 else 152)) else (if h < 4998 then (if h < 4956 then 27 else 78) else (if h < 5160 then 81 else 24)))) else (if h < 5502 then (if h < 5250 then (if h < 5208 then 133 else (if h < 5244 then 109 else 30)) else (if h < 5292 then 91 else (if h < 5496 then 105 else 31))) else (if h < 5586 then (if h < 5538 then 141 else (if h < 5544 then 36 else 123)) else (if h < 5838 then (if h < 5832 then 122 else 40) else (if h < 5880 then 156 else 151))))) else (if h < 8232 then (if h < 7350 then (if h < 7266 then (if h < 7206 then 175 else (if h < 7218 then 21 else 28)) else (if h < 7302 then 84 else (if h < 7308 then 37 else 101))) else (if h < 7644 then (if h < 7560 then 102 else (if h < 7602 then 100 else 121)) else (if h < 7896 then (if h < 7890 then 129 else 46) else (if h < 7938 then 160 else 155)))) else (if h < 9948 then (if h < 9618 then (if h < 9606 then 197 else (if h < 9612 then 38 else 41)) else (if h < 9660 then (if h < 9654 then 83 else 47) else (if h < 9702 then 110 else 103))) else (if h < 10290 then (if h < 9954 then 50 else (if h < 9996 then 142 else 187)) else (if h < 12012 then (if h < 12006 then 203 else 55) else (if h < 12054 then 135 else 182))))))) else (if h < 36114 then (if h < 22296 then (if h < 19950 then (if h < 17934 then (if h < 17598 then (if h < 14406 then 199 else (if h < 17592 then 153 else 32)) else (if h < 17640 then 88 else (if h < 17892 then 116 else 138))) else (if h < 18522 then (if h < 18180 then 124 else (if h < 18228 then 42 else 177)) else (if h < 19656 then (if h < 19614 then 206 else 96) else (if h < 19698 then 94 else 99)))) else (if h < 21672 then (if h < 20286 then (if h < 19992 then 131 else (if h < 20244 then 120 else 154)) else (if h < 20580 then 164 else (if h < 21624 then 184 else 33))) else (if h < 21756 then (if h < 21708 then 112 else (if h < 21714 then 43 else 113)) else (if h < 22008 then (if h < 21966 then 114 else 143) else (if h < 22050 then 125 else 134))))) else (if h < 28812 then (if h < 24360 then (if h < 22638 then (if h < 22302 then 51 else (if h < 22344 then 165 else 166)) else (if h < 24066 then 196 else (if h < 24108 then 118 else 136))) else (if h < 26412 then (if h < 24402 then 162 else (if h < 24696 then 171 else 194)) else (if h < 26460 then (if h < 26418 then 59 else 157) else (if h < 26754 then 179 else 209)))) else (if h < 34644 then (if h < 34104 then (if h < 34056 then 198 else (if h < 34062 then 44 else 77)) else (if h < 34356 then (if h < 34350 then 75 else 48) else (if h < 34398 then 119 else 148))) else (if h < 34986 then (if h < 34650 then 52 else (if h < 34692 then 185 else 188)) else (if h < 36036 then (if h < 36030 then 202 else 39) else (if h < 36078 then 139 else 92)))))) else (if h < 50568 then (if h < 38514 then (if h < 36708 then (if h < 36414 then (if h < 36120 then 49 else (if h < 36162 then 108 else 137)) else (if h < 36456 then 132 else (if h < 36702 then 144 else 56))) else (if h < 38424 then (if h < 36750 then 169 else (if h < 37044 then 163 else 195)) else (if h < 38466 then (if h < 38430 then 53 else 117) else (if h < 38472 then 57 else 127)))) else (if h < 40824 then (if h < 38808 then (if h < 38760 then 150 else (if h < 38766 then 60 else 176)) else (if h < 39102 then 178 else (if h < 40818 then 200 else 63))) else (if h < 50424 then (if h < 40866 then 170 else (if h < 41160 then 201 else 205)) else (if h < 50484 then (if h < 50436 then 34 else 45) else (if h < 50520 then 115 else 54))))) else (if h < 55230 then (if h < 52836 then (if h < 51108 then (if h < 50820 then 174 else (if h < 50862 then 167 else 147)) else (if h < 51156 then 61 else (if h < 51450 then 180 else 208))) else (if h < 53172 then (if h < 52878 then 97 else (if h < 52920 then 126 else 159)) else (if h < 53508 then (if h < 53214 then 183 else 181) else (if h < 55224 then 193 else 65)))) else (if h < 67326 then (if h < 67236 then (if h < 55272 then 173 else (if h < 67230 then 189 else 58)) else (if h < 67278 then (if h < 67242 then 62 else 106) else (if h < 67284 then 64 else 158))) else (if h < 67620 then (if h < 67572 then 207 else (if h < 67578 then 66 else 190)) else (if h < 69636 then (if h < 69630 then 204 else 67) else (if h < 84036 then 149 else 68))))))))

def rank (A : List Point) := priority (hist A)

theorem Related.rank_eq {A B} (h : Related A B) : rank A = rank B := by
  obtain ⟨f,iso,perm⟩ := h
  exact congrArg priority ((hist_map iso A).symm.trans (hist_perm perm))

def swaps (z : Point) : List Point → List (Point × List Point)
  | [] => []
  | x::xs => (x,z::xs) :: ((swaps z xs).map fun t => (t.1,x::t.2))

theorem swaps_perm {z x : Point} {A B} (h : (x,B) ∈ swaps z A) : (z::A).Perm (x::B) := by
  induction A generalizing B with
  | nil => simp [swaps] at h
  | cons a as ih =>
    rcases List.mem_cons.mp h with h | h
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact List.Perm.swap .. 
    · obtain ⟨⟨b,bs⟩,hm,e⟩ := List.mem_map.mp h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact (List.Perm.swap ..).trans ((List.Perm.cons a (ih hm)).trans (List.Perm.swap ..))

def better (z : Point) (A : List Point) : Bool :=
  (swaps z A).any fun t => decide (rank t.2 < rank A)

theorem better_sound {z A} (h : better z A = true) (poss : Possible (z::A)) :
    ∃ (B : List Point) (b : Point), B.length = A.length ∧ rank B < rank A ∧ Possible (b::B) := by
  obtain ⟨⟨b,B⟩,hm,lt⟩ := List.any_eq_true.mp h
  have hp := swaps_perm hm
  have rel : Related (z::A) (b::B) := by
    obtain ⟨f,iso,perm⟩ := Related.refl (z::A)
    exact ⟨f,iso,perm.trans hp⟩
  exact ⟨B,b,by simpa using hp.length_eq.symm,of_decide_eq_true lt,rel.possible poss⟩

def Easier (A : List Point) := ∃ (B : List Point) (b : Point),
  B.length = A.length ∧ rank B < rank A ∧ Possible (b::B)

def Descent (i : Nat) := ∀ z : Point, Possible (z::s4.get i) → Easier (s4.get i)

def gate (A : List Point) (mask : Nat) (exc : Point → Bool) : Bool :=
  (mask == universeMask) || (List.finRange 243).all fun z => mask.testBit z.val || exc z || better z A

theorem gate_sound {A mask exc} (ok : gate A mask exc = true) (z : Point) :
    mask.testBit z.val = true ∨ exc z = true ∨ better z A = true := by
  rcases Bool.or_eq_true_iff.mp ok with h | h
  · exact Or.inl (by rw [eq_of_beq h]; exact universe_on z)
  · have c := List.all_eq_true.mp h z (List.mem_finRange z)
    simpa only [Bool.or_eq_true,or_assoc] using c

theorem row_sound (i : Nat) (mask : Nat) (ws : List Paper) (exc : Point → Bool)
    (hx : ∀ z, exc z = true → ¬Possible (z::s4.get i))
    (hm : familyMask (baseSlice (s4.get i)) 10 ws = mask)
    (hg : gate (s4.get i) mask exc = true) : Descent i := by
  intro z possible
  rcases gate_sound hg z with covered | ex | better
  · have len : (s4.get i).length = 4 := by simp [Shapes.get,s4,pointList]
    exact False.elim (family_sound ws z (hm.symm ▸ covered) (by simpa [Possible,baseSlice,len] using possible))
  · exact False.elim (hx z ex possible)
  · exact better_sound better possible

theorem no_five (rep : Represents 4 s4) (rows : UpTo Descent 570) (xs : List Point)
    (h : xs.length=5) : ¬ Possible xs := by
  have aux (n : Nat) : ∀ (A : List Point) (z : Point), rank A = n → A.length=4 → ¬ Possible (z::A) := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro A z hn len poss
      obtain ⟨i,hi,rel⟩ := rep A len
      obtain ⟨w,hw⟩ := rel.cons z
      obtain ⟨B,b,bl,lt,hb⟩ := rows i hi w (hw.possible poss)
      rw [← rel.rank_eq,hn] at lt
      have sz : (s4.get i).length = 4 := by simp [Shapes.get,s4,pointList]
      exact ih (rank B) lt B b rfl (bl.trans sz) hb
  cases xs with
  | nil => simp at h
  | cons z as => exact aux _ as z rfl (by simpa using h)


end LeapsInBounds.Proofs.K362Lower16
end

-- Codec
section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace LeapsInBounds.Proofs.K362Lower16

open Lean Elab Term

/-- Decode a base-64 string of Elias gamma codes at elaboration time. Only the
    resulting pairs of natural number literals occur in the proof terms. -/
private meta def numbers (s : String) : Array Nat := Id.run do
  let alphabet := "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toList
  let mut bits : Array Bool := #[]
  for c in s.toList do
    let v := alphabet.idxOf c
    for k in [:6] do bits := bits.push (v.testBit (5-k))
  let mut pos := 0
  let mut out := #[]
  while pos < bits.size do
    let mut n := 0
    while pos < bits.size && !bits[pos]! do
      n := n+1
      pos := pos+1
    if pos == bits.size then break
    pos := pos+1
    let mut v := 1
    for _ in [:n] do
      v := 2*v + bits[pos]!.toNat
      pos := pos+1
    out := out.push v
  return out

private meta def packOne (sym : Bool) (ws : Array Nat) (start : Nat) : Paper × Nat := Id.run do
  let cap := ws[start]! - 1
  let rows := ws[start+1]! - 1
  let mut idx := start+2
  let mut next := 0
  let mut data := 1
  for _ in [:rows] do
    let t := next + ws[idx]! - 1
    next := t+1
    let w := ws[idx+1]!
    idx := idx+2
    let p := if sym then t%243 else t/3
    let levels := if sym then (if t<243 then [0] else [1,2]) else [t%3]
    for z in levels do
      for e in [:w.log2+1] do
        if w.testBit e then data := (data <<< 16) + p + 256*z + 1024*e
  return ((cap,data),idx)

elab "papers% " mode:num data:str : term => do
  let ws := numbers data.getString
  let mut idx := 1
  let mut papers : Array Paper := #[]
  for _ in [:ws[0]!-1] do
    let (p,j) := packOne (mode.getNat == 1) ws idx
    papers := papers.push p
    idx := j
  return toExpr papers.toList


end LeapsInBounds.Proofs.K362Lower16
end

-- Rows
section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace LeapsInBounds.Proofs.K362Lower16

open Lean
macro "weightRow " name:ident sh:ident i:num data:str : command =>
  `(theorem $name : ¬Possible (Shapes.get $sh $i) :=
      exact_sound (v := ((papers% 0 $data).head!)) (by decide +kernel))

macro "extendRow " name:ident i:num mask:term:max data:str : command =>
  `(theorem $name : Descent $i :=
      row_sound $i $mask (papers% 1 $data) (fun _ => false)
        (by intro z h; contradiction) (by decide +kernel) (by decide +kernel))

/-- Compose consecutive kernel-checked rows into a proof of a contiguous interval. -/
macro "span% " prev:ident stem:ident start:num len:num : term => do
  let mut p : TSyntax `term := prev
  for i in [start.getNat:start.getNat+len.getNat] do
    let name := mkIdent (stem.getId.appendAfter (toString i))
    let n := Syntax.mkNumLit (toString i)
    p ← `(upOne (n := $n) $p $name)
  return p


end LeapsInBounds.Proofs.K362Lower16
end

-- Exact0B0
section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace LeapsInBounds.Proofs.K362Lower16

weightRow e0r0 s0 0 "QwB6bu7u7u7u7u7u7u7u7u7u7u7u7u7u7u7u7u7u7u7u7u7u7u7u7u7u7u7u7u7u7u7u7u7u7u7u7u7u7u7u7u7u7u7u7u7u7u7u7u7u7u7u7u7u7u7u7u7u7u7u7u7u7u7u7u7u7u7u7u7u7u7u7u7u7u7u7u7u7u7u7u"

theorem exact0b0 (prev : UpTo (fun i => ¬Possible (s0.get i)) 0) :
    UpTo (fun i => ¬Possible (s0.get i)) 1 := span% prev e0r 0 1


end LeapsInBounds.Proofs.K362Lower16
end

-- Exact1B0
section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace LeapsInBounds.Proofs.K362Lower16

weightRow e1r0 s1 0 "QoDaCi5k4+5rhKa5k04mMTtGu7j7RrZru4SmQmFU5rmu0JQy07u0MTTiU5rjLhi7ibu7jI+ZO07uHk0ZCbTiZprQxDLtCUaPTmtNDIya7iYlibjLjLRrg"

theorem exact1b0 (prev : UpTo (fun i => ¬Possible (s1.get i)) 0) :
    UpTo (fun i => ¬Possible (s1.get i)) 1 := span% prev e1r 0 1


end LeapsInBounds.Proofs.K362Lower16
end

-- Exact2B0
section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace LeapsInBounds.Proofs.K362Lower16

weightRow e2r0 s2 0 "QgC2Ci5rj7muEprmu4mMu4+Pua0a7uEpomFYm5ruJj7u7jLuJuaPh64m7uPj5rua4euaMuJmmuMjLuJhWJu4yMmuMiUMh6a4"
weightRow e2r1 s2 1 "RgJwGGJibua4y7muFYmJu5rjLua4ViYm7muMjLj7mua4J4Vua5rhW7gniYm4m4y7muPua4VjLghua5rhi4Vg"
weightRow e2r2 s2 2 "QgDODSG4bmu5ruJu5ruHprua7ibua7h6a7mu4m7mu4m7mu5poyFbmibua7hK5ppoyCGa7mu4m7mu4m7mu4SuaaaMjLua7mmjIVua"
weightRow e2r3 s2 3 "QoCaBnTiUMQ+5k7QbTQlBJGTbjIVRk0FUMTiUZiU5oyaZGQm2PhKaaaZGRkaZDLtBiJiYyZmTYmaMTYlGu0ZDISQmJRk0aJQ+JQ9O0"
weightRow e2r4 s2 4 "SHgTIegWoeh6Bggqh6CeDyGIYgXYIY"
weightRow e2r5 s2 5 "RQI4K5oSibhKa4mMjJpoYjJruMjLiYYmjIyaa7hiMgkhKaaaa4mGJoyaEriZpomPmmjJoyaaErj5om4yEpppoy"

theorem exact2b0 (prev : UpTo (fun i => ¬Possible (s2.get i)) 0) :
    UpTo (fun i => ¬Possible (s2.get i)) 6 := span% prev e2r 0 6


end LeapsInBounds.Proofs.K362Lower16
end

-- Tree
section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace LeapsInBounds.Proofs.K362Lower16

def Branches (F : List Center) (s : Nat) : List Center → Prop
  | [] => True
  | c::cs => (¬ Completion (c::F) (s-1)) ∧ Branches F s cs

theorem branch_elim {F s cs c} (h : Branches F s cs) (mem : c ∈ cs) : ¬ Completion (c::F) (s-1) := by
  induction cs with
  | nil => contradiction
  | cons a as ih =>
    obtain rfl | h' := List.mem_cons.mp mem
    · exact h.1
    · exact ih h.2 h'

theorem split_sound {F : List Center} {s : Nat} (t : Center) (cs : List Center)
    (far : F.all (fun c => !hit c t) = true)
    (all : (outside.filter (fun c => hit c t)).all (fun c => cs.contains c) = true)
    (branches : Branches F s cs) : ¬Completion F s := by
  rintro ⟨B,size,out,cover⟩
  obtain ⟨c,hc,hits⟩ := cover t
  rcases List.mem_append.mp hc with hf | hb
  · have := List.all_eq_true.mp far c hf
    simp [hits] at this
  · have mem : c ∈ outside.filter (fun u => hit u t) :=
      List.mem_filter.mpr ⟨outside_mem (out c hb),hits⟩
    apply branch_elim branches (List.contains_iff_mem.mp (List.all_eq_true.mp all c mem))
    refine ⟨B.erase c,?_,fun u hu => out u (List.erase_subset hu),?_⟩
    · rw [List.length_erase_of_mem hb]; omega
    · intro w
      obtain ⟨v,hv,hw⟩ := cover w
      refine ⟨v,?_,hw⟩
      rcases List.mem_append.mp hv with hF | hB
      · exact List.mem_append_left _ (List.mem_cons_of_mem _ hF)
      · by_cases same : v = c
        · subst v; exact List.mem_append_left _ (by simp)
        · exact List.mem_append_right _ ((List.mem_erase_of_ne same).mpr hB)

theorem special_by_map (A R : List Point) (n : Nat) (no : ¬ Possible R)
    (h : (A.map (pointMap (action n))).Perm R) : ¬Possible A :=
  fun p => no (Related.possible ⟨_,actionIso n,h⟩ p)

macro "tip " id:ident F:term:max s:num data:str : command =>
  `(theorem $id : ¬Completion $F $s := exact_sound (v:=((papers% 0 $data).head!)) (by decide +kernel))


end LeapsInBounds.Proofs.K362Lower16
end

-- Tree3
section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace LeapsInBounds.Proofs.K362Lower16

def f3s0 : List Center := baseSlice (s3.get 13)
tip l3t0 ((28,1)::f3s0) 11 "QSAtAYUEiDCiLnR3QUiyE5yCvMIkYuCZUWZG4Tk5qWNIJIYjK2EpkZGQliWyGY9OZmjEMTTYQVi4xZVjJeeN41MhkZmYSbtmYxNiW7tGYYYm0ZGsjbg"
tip l3t1 ((28,2)::f3s0) 11 "QSAiAYTBJivKEkCcgyMEjGEOHCAi9GINVBBGZiMQyBKZGmK0PTbECZm0JRolCThznQQVWEOVUcoYK4koyEiGjGayiTiWPuZmKJhIo"
tip l3t2 ((109,1)::f3s0) 11 "QbA8BJF4yLdi+XQYpFZKR5NkVD5GE1QmlnISad4WSmR9LqEERE+dZChfkeVUkFEJmM2JKYhiNCUYrRjD7MYhmyNmmRjGKZmRmFlZVdllR4tOEkSECMgxGIMZkzMxiGuyOJIPRiOyGIYokjmZm220"
tip l3t3 ((109,2)::f3s0) 11 "QbA4hKXQKXQXRGqITdEkqmRHi9SGghQ6kjEiCi9C0GJEXkkkIRmpEkpUCtGTQlGIYrIJZiMpjjyNmMY5iBIrTKYhm2ELRiWdCkadF7b2LlQ5u0YhmYhkMtiSmTTO0JRm2MbuaZGK20YhkzNtg"
tip l3t4 ((163,1)::f3s0) 11 "QaAuAvVBEkgYjUMilQTkdCCyiyynmZOcgwoSgrVC1Z4wxop2uKI2yGZrbmZjGTbZmPYlmTRmZmHDJihUQ2GDBblVZ1QqGzNmOZttjJkys5iCZoSEGZkyCUMTsximECSA"
tip l3t5 ((163,2)::f3s0) 11 "QIwOQRVFhjQshiSB0lzESIVJ04XpBGyjKVCkWbQqmdEzE0aJY7QhIgckIIakVJEuc7KMZkZGKYSazMQZibMMbOxDYwzbFmKMEDEMKCohWbZG3KISKdOOK7RimZjGKZmbtmIYrI0yjCMzOZGEMSFUYQYhpmzA"
tip l3t6 ((189,1)::f3s0) 11 "QIwNQJIdhmcpVEhDnEnQmNaiVSTLK+LQybROZSkpnREiD9ppjU9RIriyJFQ9HO0yMo+JOYQazMWEmyhghmzMxmMGDCiRrtjpzGFC85EahBOuRlUoKimEGRimjDGEsQyMgkSxbTQYIMsolmIYrQ"
tip l3t7 ((189,2)::f3s0) 11 "QSAzhGH4MZiEiCkiGMIZi4RVLm0TrkQqGFThlkiXvknmul5J4iIMYjjEaaZGuJibIPYxGu4SI00aZtu0FUZkVBNCqIXluFkMRmZmZk4lmtNjCtGj25mZGtuMtO"
tip l3t8 ((190,1)::f3s0) 11 "QaA1hFmjIN0FFRESZKWaVc5+EZ0cQfkIKpE50EHY9K0iGlRVjJZqIWJhMrRhQlMgSKMMZMjbQkjbQlCbRimZk0JZiMjK0FGWkRUlI4zIMKLrlQ5CUYzYkpjiU4wok4yzsgyZjIkjMZmZiA"
tip l3t9 ((190,2)::f3s0) 11 "QIwNoSQSi4TglMIkEBAlqVFynkpYuyypUcww4ySRIlGylhEjIfIScjjkjkW7ylQuSKMytmIY7IzGOEiGmEBIprIMRimOY4kgmZGEMo23RDliIQxBNHKZkJIFmJOZtCTGEjJhIkrsQEiGIYxijJisUzmKJRk"
tip l3t10 ((191,1)::f3s0) 11 "QaA2AQeHaRmL0MIe1R0SE7ldGjFk5VmpD1iEJnkIXZFSekbRoSQiSlR2ZuY4lshmYhppimbKPKzNuGGMIzMhkYhmGCmKfkKMIWdmiJY5MxiCUzDCibQwjTMyCUYzmRisjmKPKzmIJmY"
tip l3t11 ((191,2)::f3s0) 11 "QbAygYWYh+IjLVkKK0EVQhZeNjDjJHJYq0J6TklpDEMluIeUsq0XQ0okpmyMhpjGI7IPbbiWzsrQxtNmZpihJGIGCk3MeUSMOMRkGytGIJsowpkY49sjIPKPO0yGRkZGOZiSGg"
tip l3t12 ((193,1)::f3s0) 11 "QIwNwR0WNi4KIoUZjCFi5mhBjC4xmkOSJJkZJqQgqYSdphC52REvKR0WkVJD1IlhCzCRhis7YSKMOY7Q8SzMw8jiRJpiGRjibsosiW5JFU5JKjjkkijhg4whiMrIZD00YgkrMxAkxiD0Y5pjmIys4xMxm"
tip l3t13 ((193,2)::f3s0) 11 "QbA2BHQKdGhSGLcppyBKd2r0IdudESkuWVHQqbQtEQhZoSSakhC5XchOkEW4k5hLI5imIGCOYoyzsxkaMRkYrKJKZGTQpCyGEjETlopUNIGCjGZuyDCGmIZiWzMglNtiZm7jDiTswwpm4"
tip l3t14 ((196,1)::f3s0) 11 "QCCA7BELwyYNAjCB2FTCZhIgU2chRsKmuQeQTHCGQrIIKRJWhRmOBAKdRJCDilbmj7IcaQ7MVEGRpiCCsks5TSEPIhTWKBIwiw6EguxxmYIGGsUEhTBawgJbDDIJBAYMOFQywuwkYEBgSMKMo4wkSYpkihEEZRDQlSHMxMzEigswkFQuMCYkLswwFbFMOjBzHMNsKjBBgQmCJhpgmw0wcGRk"
tip l3t15 ((196,2)::f3s0) 11 "QCDA8BEsYUaGRowUCAKwyIKYUIOEDEOQJEIJKysUJTZEQ5hhRJwuKNFmKiRTMUqZBoTMiHIUIRxSGIjEECBp1OxMaYLkZDlILOMCIk7BGYWYEhg0ZGCAkErGsJjBRgwYLmDzGsJmGGFiRLBEYSYLmEjbGSOhxpmMKY3HEC5CkDJSFcqJGBAE7OEhbBAYOhI5giYW2w8MGsMMLCUJMyGGGCRgwwgwVDyMKMJg"
tip l3t16 ((199,1)::f3s0) 11 "QIwNQXVC+HeH2QlTjIdzkeZLiCUo2V0eK0IJISXFhZUlRVUQaEFnRZxBkFU0yMg8QJmZmxLEGIJTTIMOMZmxolDCOPEMrsULQjWRyFhIkkQdZBJkSFBLQkwSRhISMYzTMzjzsSPOPIYzsSYo8g"
tip l3t17 ((199,2)::f3s0) 11 "QbA0BiCmGFRUIISIlmyiEqKXIHJONcwUJR5kdbSidCchkSZJBNFIZk62acrIzNjLQmMIyOYowwwrTuZCTNDCjIyyMzMEURlyHZTFnIe6OZjoqMOZDCGOJtGYk5iiSMzY8QMIPK2aYglg"
tip l3t18 ((208,1)::f3s0) 11 "QCCA4hJFEjApFCyjRpRoZMVGxELCwoMPCJWMJZQgnYUZQsQbGGaGTiHMcYU6NKiBAYxAwqClGUpgqRkoYZmLElYgOESEBgOsNMPjCsLiQwMHsIsOBIJseJCBggyGC5gowsxpgmPOJEGDrDph4TZyTizzBAUcQYTDZwnEGEigsYxg6YEDIJFGCxjsWEgowQjAgwmxrCxjGZgmMDBgTsLMFQwg"
tip l3t19 ((208,2)::f3s0) 11 "QCDA0BE5wiMCIuMhsaYotEFx5UkLwsQIQiLCCBScTFljEQjFRQogSIjndsdY2Yg8hDlGCkhKCoqg6RkEEDRgqcsQyigmYKMLmmKwQsLDAqYSYo8INMaJGMNsKCQWGK0PBIEhZg4YOMEQoU3OcaZjAuFhZgiggQwkQLBAxwkMGCTCAkNGCJgsCoJsLmFGCDCQkJGDRgZMLMHJhY"
tip l3t20 ((217,1)::f3s0) 11 "QIgLYMIt0HXKWhBjkmqMFjEYh+XheOEDAgK1EGEBkspovrkKKWLm1MWE7bMZCU0YxphJjGKYgko8QxBimEGEhIQZjCCYbKRyAlONExIozM0ZmsQzmOEiGKMQbMZjCGCpiOyGRmymg"
tip l3t21 ((217,2)::f3s0) 11 "QaAtgj4OaVDu9DDku+dntWOiDGEDDjDDDGlhfiookgUVKZ2I6VChLI2yjIwhiGI7IFUEpimMyBVNOMEs4WPMKIWWNlkkIaGCmjDsoVI0ymKYgko9BKJMY5itCWYhkzA"
theorem n3s0 : ¬Completion f3s0 12 :=
  split_sound (190,0) [(28,1),(28,2),(109,1),(109,2),(163,1),(163,2),(189,1),(189,2),(190,1),(190,2),(191,1),(191,2),(193,1),(193,2),(196,1),(196,2),(199,1),(199,2),(208,1),(208,2),(217,1),(217,2)] (by decide +kernel) (by decide +kernel) ⟨l3t0,l3t1,l3t2,l3t3,l3t4,l3t5,l3t6,l3t7,l3t8,l3t9,l3t10,l3t11,l3t12,l3t13,l3t14,l3t15,l3t16,l3t17,l3t18,l3t19,l3t20,l3t21,True.intro⟩
theorem special3 : ¬Possible (s3.get 13) := n3s0

end LeapsInBounds.Proofs.K362Lower16
end

-- Exact3B0
section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace LeapsInBounds.Proofs.K362Lower16

weightRow e3r0 s3 0 "SHAT4J4G+C2CGBFgwgS4IYKoEWDCMg"
weightRow e3r1 s3 1 "RgfAc7ua4y4m4VhK7muMu5rhWJjLmuGLhi5rgnhW4ma4YuCeJhW4+5rj4m4IbghuaJuGLhW"
weightRow e3r2 s3 2 "RwMIHa7u7jLu7uCe7u7jLu7uCe7u7jLu7uMu7u7u4Vu4eu7u7u4Vu4Obu7uMu7u4y7u7u7hW7h67u7u7hW7g"
weightRow e3r3 s3 3 "RwJYNIbhua7mu4maa4IZruMibua7h6aaa4y7mu4m7jJoJ4Su5ruEo+DOa7mu4m7jIm7mu4Sj4emmuJgng"
weightRow e3r4 s3 4 "RgIoHOJu4yJu4J4m7jIm7gnmu7jJru4yJu4maFZoYibuJmhWaDOa7uMmu7jIm7iZoVmhiJu4maFZo"
weightRow e3r5 s3 5 "RQagc7uFbuMgku4Vu4yCe4yMuMibuPuDm7j7hi4PLjIy4yJu4y7hi4eu4yHrg"
weightRow e3r6 s3 6 "RgJIHC7mu4m7mu4JLua7ibua7gku5ruJu5ruJu5ruD+7mu4Fq7mu4m7mu4m7mu4P7ua7g"
weightRow e3r7 s3 7 "RgfgZ7iYyPuaaG7iYSmuPhWa4VjLiZom4YmmjI+EoyMmmjIShiCSa4+MuJmu5oyEomJmuaJj4mPu4"
weightRow e3r8 s3 8 "RgfgYYSj7j7u4VhKPuPuaFYSj7j7u4+Mu4SjLuG4y7hKMu4IYSj7j7mj4y7hKMu4bjLuEoy7g"
weightRow e3r9 s3 9 "QoCWBqhVtDLTQm0DBtDLTQm0G4VtD00a7QyZO0aZNOPtBWMmTtGmTTj7QVhuFbQ9NGu0MmTTmmTtD04IZk05pk7Q9OFY"
weightRow e3r10 s3 10 "SHAaoGOHoPIyDmFYKpoCBiYKoLY"
weightRow e3r11 s3 11 "RgI4HaJuPmmuDC4+aa4J4mMmmmuaaa7muJjLmhi4maaMuJuaC2MiYSmmuJua7muJj5poVua7muJj5po"
weightRow e3r12 s3 12 "QoCUAi7bYxg/ttjGD9u5m2MTtCZrmRrtOMmmjEZGmtOaa07QSibg8Zpm24lGRprTmmtO0aPmuZO0JmTRka7Th6"
theorem e3r13 : ¬Possible (s3.get 13) := special3
weightRow e3r14 s3 14 "SHATIEKBCg8jIMIEWB4gnhWCqDOCG"
weightRow e3r15 s3 15 "Rwfg0hKCSCRD7QShKPTiZkHolD0ZD7jIyaaMQYhK0Eru5pkJuJibh6GE7QSmu4yaaMQVuEo+Ju4m4VuaPg"
weightRow e3r16 s3 16 "RwJoE+BLuHoVuMu5kGISu5rj7ibibua5rj7mua4Yuaa7muPmgkhK7muPuJuJu5rmuPua5rhi5prua4+a"
weightRow e3r17 s3 17 "SHAJ2DCD+MgwgQoPJoOYKoSgqgkg"
weightRow e3r18 s3 18 "QgCMDSDaCeZNGQJ5k0ZDEa4IUJtDEJu5rj02MhW4maaJiYy7mmmiZkMQJ0JtDEJu5rj02MhW4maaJiYy7mmmiZkMQ"
weightRow e3r19 s3 19 "RgfgT4EKJuHoyJuPmiYIYy5pruJuJjLhWJmjISu4m5oyFZoLYy5pruJuJjLmj4maMhK7ibmjIVmg"
weightRow e3r20 s3 20 "QkCcAi5kDCaFbTmu4eRrua7ibua7ibTmu5kMQVjLQlO0a7jIlOJjIJ0a7mu4lO0aPu5k7mQxAhTiUZGu4yJTiYyMg"
weightRow e3r21 s3 21 "SCACag8mgwgngQoyCGPgV4KomCGD+DO"
weightRow e3r22 s3 22 "RQVgItGgzjEGEaFZoemu4ej0PmjIyPtCYyaCeFZoeRpomFUPQ+aMjIy4yMmghQ"
weightRow e3r23 s3 23 "QoCAAsiGQxjIwhmCFGYxDJkZO0a04m20JQxGmu0JiUEomMtCWPgtRm4lDJmZO0a0PTTmTmtD00aMYSmuPTmgkg"
weightRow e3r24 s3 24 "RQbgEAibmmQ+a4mFZriZoSuPmjEaaMj7mibhuJuaaPmuJhWa4maErj5oxGmjI+5om4"
weightRow e3r25 s3 25 "RQI4K5oSibhKa4mMjJpoYjJruMjLiYYmjIyaa7hiMgkhKaaaa4mGJoyaEriZpomPmmjJoyaaErj5om4yEpppoy"
weightRow e3r26 s3 26 "RAWArgkhKEo+EpoIY+aPuCGEo+Epo+PgkhWPmjIVuPgkj5o+4emjIVuPhK4Sj4IU"
weightRow e3r27 s3 27 "QgCkDSEomG4VtDLua4ViYm05ruJu4J4VuMu0a4YTghTj4+7Rru7j7muJh6JibTmuMu7hK7mua0Epru7hW7j7mgku4"
weightRow e3r28 s3 28 "RwIAE+C1GTmTuJgnu4lD7QmDOZCbtCUGJrgqjJrTiYVThKaJuG5ruJuJtCbjLtGuFYSjLjEaJhK4yEpo"
weightRow e3r29 s3 29 "QgHgHZGtD4ma0CROa7uZO4xAqRk49OJtOMRk0BOTu0Hka7g5u7Rk7jIxuJtAhiU0JibTjEZDECe"
weightRow e3r30 s3 30 "SHA0gQoVgXYFeGIGaPg5ghgYImCe"
weightRow e3r31 s3 31 "RgIQE+CGaFbibghibmu4maa7gkmhi4m4maC2MhWJu5oyFZrmh6a4m4+4m4+JuaMj5prmibiYYu7mg"
weightRow e3r32 s3 32 "SHAYYOYPJoOYFSD+DOCSCeBCjIMI"
weightRow e3r33 s3 33 "SCACFjIJ4J4EKGIFePhWBLghgkj4GCHo"
weightRow e3r34 s3 34 "QSAiAZyDDhIprIyiW2G7YVmmsjRjuHijChIwkrMJbYIU0EmZBJsgmPEiWyGj0ZiTgkMyCYSRiNshm00JQ8gkjZiCWMYlhJsrbYSTTKZmTIEm"
weightRow e3r35 s3 35 "SCAHOCeHoMIOY+BXhiFYEKDyJghgYLg"
weightRow e3r36 s3 36 "QgGgGGZjIYRmCdDGMmiYxhhh5jEZBu0PbQNk0HppkaMh6JQmMQxNCbuMuEo9GZoyEkZD0aMiY+7Q"
weightRow e3r37 s3 37 "SHARoJIGaDCBggwgRYMIKoSgzgqhW"
weightRow e3r38 s3 38 "QoHwGpgkQxhiaMQSRrQy0EmEmZgwYy05obTRoYQlNiZrRkZGTiUG0JjLibIPbhJGmQmyGjEaa0JZkJQ9CYYj07u"
weightRow e3r39 s3 39 "QgCGDRBJGQegkQxBhGQxDEMmQeuaMtibiZrhJuJuJmjImJhWa4+4P04mZGjLiYm4yZD00aEkJuMjJprmj7ibRrQ"

theorem exact3b0 (prev : UpTo (fun i => ¬Possible (s3.get i)) 0) :
    UpTo (fun i => ¬Possible (s3.get i)) 40 := span% prev e3r 0 40


end LeapsInBounds.Proofs.K362Lower16
end

-- Exact3B1
section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace LeapsInBounds.Proofs.K362Lower16

weightRow e3r40 s3 40 "SHARoLYKoSgfoKoEWDmCePg8gng5g"

theorem exact3b1 (prev : UpTo (fun i => ¬Possible (s3.get i)) 40) :
    UpTo (fun i => ¬Possible (s3.get i)) 41 := span% prev e3r 40 1


end LeapsInBounds.Proofs.K362Lower16
end

-- Exact4B0
section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace LeapsInBounds.Proofs.K362Lower16

weightRow e4r0 s4 0 "SGgxgtgQoJ4Vgwgqg8gRYCfghgng"
weightRow e4r1 s4 1 "SGgRoMIJ4OYE6C2CqCGBsgnghgco"
weightRow e4r2 s4 2 "SGg0gXYOYVg5gS4MISgISCGGIEK"
weightRow e4r3 s4 3 "SGgdoKoEWBXh6BFgzgRYVgRYMLg"
weightRow e4r4 s4 4 "RgegcLuMiZprghmu4yJmmuCGaaa4yaa4y7jJoJ4Su4yEo+Dm7mu4m7jImaa4Vj4emmuJgng"
weightRow e4r5 s4 5 "RgIoHOJu4yJu4J4m7jIm7gnmu7jJru4yJu4maFZoYibuJmhWaDOa7uMmu7jIm7iZoVmhiJu4maFZo"
weightRow e4r6 s4 6 "RgJIHO5ruMua7gnua7jLmu4J7mu4y5ruMibuaMj4yFYm7mjI+Mgwua7jLmu4yJu5oyPjIVibuaMj4y"
weightRow e4r7 s4 7 "RQagc7uFbuMgku4Vu4yCe4yMuMibuPuDm7j7hi4PLjIy4yJu4y7hi4eu4yHrg"
weightRow e4r8 s4 8 "SGgJqDyPgXYJ4VgqgbIOYyD+Ce"
weightRow e4r9 s4 9 "RgegcLuMiZprghmu4yJmmuCGaaa4yaa4y7jJoJ4Su4yEo+Dm7mu4m7jImaa4Vj4emmuJgng"
weightRow e4r10 s4 10 "RQbAcLuFbuDC7iYy7iYJ7jIy4yMu4mFbhi4+7iYVuBFuMjLjIy7iYMLj7uHrhi4"
weightRow e4r11 s4 11 "RQagfLj4m4M5oyJmgnibj4m4+JmiYmPghibuJmhWaDOJmjIm4+Ju5oyPjIVibibmhWJg"
weightRow e4r12 s4 12 "RQYgf5oVmgwuGLgnmmj5poVmuJjI+Mhia4mMj4yC2aaPmmhWaaaMj4yGJppoyPjI"
weightRow e4r13 s4 13 "RgJIHC7mu4m7mu4JLua7ibua7gku5ruJu5ruJu5ruD+7mu4Fq7mu4m7mu4m7mu4P7ua7g"
weightRow e4r14 s4 14 "RgJoHOa7uMmu7gnmu7jJru4J5ru4ya7uMmu7iZoVmhia7uJmhWaDOa7uMmu7jJru4maFZoYmu7iZoVmg"
weightRow e4r15 s4 15 "RgKoHa5rj7muCq5rj7muCq5rj7muMu5rmuMibuMiYm7mua4yJu4yJgnua4+5rjLua5rjIm7jImJu5rmuMibuMiY"
weightRow e4r16 s4 16 "SGgIuDCBIg5g5gkgY4yDmBFgwhW"
weightRow e4r17 s4 17 "SGgIKBCgng8g5gS4MIbg8hiCqDy"
weightRow e4r18 s4 18 "SGgYYPIJ4egV4ejIP4CNgtgRYIY"
weightRow e4r19 s4 19 "SGgJqCGCqBLgqmg/geI+CGCqDm"
weightRow e4r20 s4 20 "RQZgIWPiYOY+Jg2hK4mMjLuMuPuMhKMu4y4+4yDmEriYyMu4y4+4yEoy7jLj7jI"
weightRow e4r21 s4 21 "SGgI6BdgVImDyC2BjhiCSPgzgwg"
weightRow e4r22 s4 22 "SGgMeCqDyBCh6PgqgToYhWFYGm"
weightRow e4r23 s4 23 "RgJ4GqPua4+7uHo+5rj7u4MImJmuaMmu7ibuJibmhia7uJu4mJuaDyJiZrmjJru4m7iYm5oYmu7ibuJibmg"
weightRow e4r24 s4 24 "SGgfIIYCEgqg5g5gngSIYj4EiCe"
weightRow e4r25 s4 25 "RwIwGqPmuEruaCqa4Su5oKprhK7miZru5rhu7hia7ua4yPuDya4Su5oma7ua4bu4Ymu7muMj7g"
weightRow e4r26 s4 26 "SGgKCDOPg2gnhKCqDOAkIJ4E6Pg"
weightRow e4r27 s4 27 "SGgIWMgToNoP4PImCqDyCGDOBgg"
weightRow e4r28 s4 28 "SGgaoJ4P4yDaCqBFgqgKiDCMghg"
weightRow e4r29 s4 29 "SGgJqBOgV4yHoOYJ7gV4FeCGMg"
weightRow e4r30 s4 30 "SGgJ2DOPgY4KoP4KoFSBCuCqPg"
weightRow e4r31 s4 31 "RwI4HOPTiUaa4J49OJRprgnhJCYy0PuJu7ibjLjLhK4m7uJuMuMuCqEkPmtD7ibuMuMuMuEribuMuMuMu"
weightRow e4r32 s4 32 "SGgJqDmMgY4mBXj4GOFYYhWBLg"
weightRow e4r33 s4 33 "RgYAI5NDEBCTQxA/Qy0Mu4maJmu7gkmj4ma7uBaQxOMmj7mibuCSaPuaa7u"
weightRow e4r34 s4 34 "RQXAI6a7uBCmu7gQpru4yaaJj5oJ5pomPmgXZru4yMmmmmmgnmmiY+a"
weightRow e4r35 s4 35 "SGgeYVgVIGCHoEiGI+DmCGCeBpg"
weightRow e4r36 s4 36 "SGgeYVgVIFqCG4GCPgcoEKMgng"
weightRow e4r37 s4 37 "RwegItOJTQEJDE04EJNDEMibuJu7mmj4Su5ruJu7mmgWk0MQm7mu4m7uaaCG7mu4m7iZo"
weightRow e4r38 s4 38 "SGgJGBdgwh6HpoP4M4CNgnmgqg"
weightRow e4r39 s4 39 "SGgT4PIJ4egRYEKDOPgY4KoEWBag"

theorem exact4b0 (prev : UpTo (fun i => ¬Possible (s4.get i)) 0) :
    UpTo (fun i => ¬Possible (s4.get i)) 40 := span% prev e4r 0 40


end LeapsInBounds.Proofs.K362Lower16
end

-- Exact4B1
section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace LeapsInBounds.Proofs.K362Lower16

weightRow e4r40 s4 40 "SGgaoJ4F2DODCBjgnghgngwg/gqg"
weightRow e4r41 s4 41 "SGgJeCSB1h6FYF2CGDmCSBChWPg"
weightRow e4r42 s4 42 "RQXgJq7gS7uBLu4m4yaMjLuaaErjJoyMmjIFS7ibjJoyMmjISuMmjIyaMg"
weightRow e4r43 s4 43 "QgG4COTYxgQk2MYP2MTQy7uaa49GQJLu5pruaZGQFpjG0Mu7mmu5pkZGh67uaa49GQeg"
weightRow e4r44 s4 44 "SGgaoHuDCBdgtgRYSg5gwhWCqa"
weightRow e4r45 s4 45 "RgdgI6a7uBCmu7gQpru4y4m7uMuaa4euPuMuaPgTpru4y4m5o+aa4euJmuaJmiZo"
weightRow e4r46 s4 46 "QsCcAjpiGI4EK7IYgEW04koxO7tO7u7tCUZj4Sua07u7Tua5rjEBIsom0MTu7u7u7iU5rYeu05ru7TTmTiYVQ"
weightRow e4r47 s4 47 "RwJoCFhKaDmEpoegkjIy7mu5ppru5rmuErua7mmmu7mua4J4JIyMu5ruaaa7ua5rhK7mu5ppru5rmu"
weightRow e4r48 s4 48 "SGgaoHiBOhiBFhiMgY4LYYgV4J4"
weightRow e4r49 s4 49 "RASgI64yBCuMg/jLjJo+Jmmgnmj4maaBdjLjJo+Jmmgnmj4maa"
weightRow e4r50 s4 50 "RQZgI65ruBCua7gQrmu4maPj7mmh6aPuaMuEoEu5ruJmj7mjIVhKaPiZrmmg"
weightRow e4r51 s4 51 "SGgJqBOgwgqhKPgSIIYFSBLgkghg"
weightRow e4r52 s4 52 "QTBoBhIYowWMKDNmjEMKEhYP2MYbRm4xGIYQaEokpjjDNCSmZhISYVRiBtjCDEMGGQVTuPYyaZmjzMrQ+xoShUUJmY"
weightRow e4r53 s4 53 "QSBmBhKEjj4MEEjj2DAoIShISGCOJEGIHkyuZMjQ9tCUyGY9DzsokgKo84SKFbENCWYoxGmRjDyBJDxTMMRiDCttmQ"
weightRow e4r54 s4 54 "QgH4H9ND24PLj0D+4+0FZk7Rpk4VRoyPu7u5ru4SuPtAzTj7YYtO5rtOFZobua7u5rhK7j0"
weightRow e4r55 s4 55 "RgIIHaaFYNpoVg2muCeaa5rmmiZppomJmmua5pomaaaJgqmuCeaa5rmmiZppomJmmua5pomaaaJg"
weightRow e4r56 s4 56 "SGgIuDyBdg8gzhWDCBUhKCGBdu"
weightRow e4r57 s4 57 "QgH4GqMQmEkCqMiUEpoMImEpmErmmiYya7u4xDLTibQmJTjLuMQLUJQSmQSiUZCYya7uPQ+5pkJiU4y7jI"
weightRow e4r58 s4 58 "SGgJqDyBshiaDyDmD+FYYgzgzg"
weightRow e4r59 s4 59 "RgZg0hKBIQ+4M0Mmh6Jj0aEoyMmhKGISuFbuMQm4mJuHoYu0EppoyaaMQVuEoYu4mGLmg"
weightRow e4r60 s4 60 "Rgbg0hKJg/jJoJIyaJuCqMQxDImaMibiUHrjLjJpo+Pj7gzQyFbuMuJiUGJoSjJru4Vu5rg"
weightRow e4r61 s4 61 "RQYgT4Eu4ehW4y7mhiEoy4+4yJjLghuCG4y7mhiCSEoy4+4yJjLghuCG4y7mhi"
weightRow e4r62 s4 62 "QsCWAnU0DMjY9NAzTtu4xO7hVu00Jtj7tO0Ju49OZGtmmuMuaaDNNNGQxO7hW20ZGTj7TTQmaEm7u5m4m4ya5o"
weightRow e4r63 s4 63 "SGg0gaYEWDCCqEoM4KoVgS4EWByg"
weightRow e4r64 s4 64 "RwIANINoJ5rmQJ5rmjJrghQm0Mibibj7QyCGaaJiYy7mmmiZoyCdCbQyJuJuPtDIIZpomJjLuaaaJmjI"
weightRow e4r65 s4 65 "RgfgT4EKJuHoyJuPmiYIYy5pruJuJjLhWJmjISu4m5oyFZoLYy5pruJuJjLmj4maMhK7ibmjIVmg"
weightRow e4r66 s4 66 "SGgKCBFg8hiEoIYGCDyBCgngnghg"
weightRow e4r67 s4 67 "RwfAaoLU5kC1NGj5rQeiZkJuJmu0PmmuPYSmiYSmu7RkaFbgwiZomMmtO4yZCY9D7mj4yJThiaa5o"
weightRow e4r68 s4 68 "RARgJqDaGImC2JiZpoYiYyErh6aaJuBdiYmaaGImMhK4emmibg"
weightRow e4r69 s4 69 "RgcAJSJuCqJtDE4yCS4mPmmmibibhK5omHruaaaGLg5uJj5ppom4m4SuaJh67mmmhi4"
weightRow e4r70 s4 70 "RgdAJG5rgqua4+4M7jIm7mu4y4yFbmuHrua5rgngwuMibua4+4yFbmuHrua5rgng"
weightRow e4r71 s4 71 "SGg0gWoCEgnhWBgh6D+DCBFgqghg"
weightRow e4r72 s4 72 "RgfgT4PI+4emj7ibhKCS4y5ppruMuMu4SiYyEppruaMj4+C24y5ppruMuMmhKJjISmmu5oyPj4"
weightRow e4r73 s4 73 "RwbgakCSMmgkQyaEk4M07jJpk4VmmQYmu5poyZOaJu4yJmg8TuMQxBiZGYJIyMmu4yEolGu"
weightRow e4r74 s4 74 "QkCEAmk0DO4xjJkCRmmQVtO7iUZGQmFUa0aGJrTmu0a4+5kaC1mmQVtO7iUZGQmFUa0aGJrTmu0a4+5ka"
weightRow e4r75 s4 75 "RQZAJ24M7iYSgkmjImaaPmmmmhiPmjJpomPmj4M5ppomaaPmmmmhiPmjJpomPmj4"
weightRow e4r76 s4 76 "RgdAJq4M7jIy0CdO4yMua7iU7jIVua4Ibmu7uCdAtTuMjLmu4lO4yFbmuCG5ru7gnQ"
weightRow e4r77 s4 77 "SGgMGCeCSBghWHoEKDOMgtgqhi"
weightRow e4r78 s4 78 "RwIwCUg2hWa7uCea7uMmu7jJru4ma4+5oYmu7muaFZoM5ru4ya7uMmu7iZrj7mhia7ua5oVmg"
weightRow e4r79 s4 79 "RgaAI6ZAwmhuJuCS0MuJmmuMu4m5kGIIZprhKHrgqtDLiZprjLuJuZBiCGaa4Sh64"

theorem exact4b1 (prev : UpTo (fun i => ¬Possible (s4.get i)) 40) :
    UpTo (fun i => ¬Possible (s4.get i)) 80 := span% prev e4r 40 40


end LeapsInBounds.Proofs.K362Lower16
end

-- Exact4B2
section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace LeapsInBounds.Proofs.K362Lower16

weightRow e4r80 s4 80 "RwI4DiTRrgnTua4y7mmiZprmua4+4yEruMu4y7muFYJE4m4y7mmiUaa5rmuPuMhK7ibu4y7muFY"
weightRow e4r81 s4 81 "SGgJ2DCBIgnjIEKFYJ4FqCqFYMI"
weightRow e4r82 s4 82 "RgagJe4M7hhNAqTjI+a7jLjECGaEom5ruEoy7iYME4yPmu4y4xAhhiJua7mjIy7iY"
weightRow e4r83 s4 83 "RQaAIWJjJoJIyaJjIKoyaa7iY+MmmmghmibuJhiaEoMIyaa7iY+MmmmghmibuJhiaEo"
weightRow e4r84 s4 84 "SCACag8mgwgngQoyCGPgV4KomCGD+DO"
weightRow e4r85 s4 85 "SGgIWBphWCGDyCeCGCqDaCeHoGO"
weightRow e4r86 s4 86 "QgCIAhUJQxGgkQ9BW00FYmJj04lGuaGEa7QyPmRpoy5riYxO4lOJh6JiY9OJRrmhhGu0Mj5kaaMua4mMTuJTiY"
weightRow e4r87 s4 87 "QgHACabQJ49tCUMghiUPhK2ZBhOZDGMmTuG04m00MuMtGgqiUPhK2ZBhOZDGMmTuG04m00MuMtGg"
weightRow e4r88 s4 88 "QgHYH+4YTQM00Mu4xBtBVNDLTQyFU0MtND7h600a7tNBi4MEFU0MtNGu4VTQy00PTQetNDLuGLg"
weightRow e4r89 s4 89 "RQVgItGgzjEGEaFZoemu4ej0PmjIyPtCYyaCeFZoeRpomFUPQ+aMjIy4yMmghQ"
weightRow e4r90 s4 90 "SGgI6BIj4P4VhiPg8gMaCGPhW"
weightRow e4r91 s4 91 "RQZAc4biYLYSj7uaEomJj4SuaMuHpoyPhKJmuMj7gniYmPhK5oy4emjI+Eoma4yPu"
weightRow e4r92 s4 92 "SGgJSBXhiDyDOPg8gXYJ4VgSIMI"
weightRow e4r93 s4 93 "RwdAOJNGTQM04y7jEMtBVOMmuPuMiU7mua4+4yJgwTjLuMQy0FU4ya4+4yJTibmuPuMiY"
weightRow e4r94 s4 94 "RgfAdprmjJomDCaMiZobjJrmhK4SiZomaJmmmiY+aMmmj4yDOa4SmuGLmuaaJmmmiY+a4maaPjI"
weightRow e4r95 s4 95 "SGgNCGIMIYgngwhKBmgb4JIYgqg"
weightRow e4r96 s4 96 "RQXgIWJjIM5oyJu4ehKJmmibh6ZGghj7uaEoyJjIJ4SiZppoShKaZAniZom4yFYy"
weightRow e4r97 s4 97 "RQWgIKJj7g5Zpo+G4SmibuJjISjE4mFYSuMhVB6CSEpom7iYyEoxOJhWErjIVQeg"
weightRow e4r98 s4 98 "RwIgCOj7gtuaEprhuMmiYm4m4m4+7jIy4+4yMu4yaJmua4J4yaJibibibj7uMjLj7jIy7jJoma5rg"
weightRow e4r99 s4 99 "RgcAf0G7QKomaJj7QbjJrhKa7iY+4yZD5oYmj7mj4mJgnjJrhKa7iY+4yZD5oYmj7mj4mJg"
weightRow e4r100 s4 100 "RgcgJpODO0JmgqjIm4maaa5o+5oyFZoSu4ma4+EomCSMibiZpprmj7mjIVmhK7iZrj4SiY"
weightRow e4r101 s4 101 "RwdgItGQPEZCbua7gwmtGmmmgnRkZCZoyMu5ruJu4mJgRZrRpppoJ0ZGQmaMjLua7ibuJiY"
weightRow e4r102 s4 102 "SGgNCGIEiGIJ4MIHuMgtgwjIIY"
weightRow e4r103 s4 103 "SGgJeAioyHoIYM4EWG4J4LYOYJ4"
weightRow e4r104 s4 104 "SGgNCGIPI+CGMg5gZoIYP4IYSg"
weightRow e4r105 s4 105 "RwZgJFA2QlOJRoxAztD5kJmQYQ9BKaa4y5k7hKPmhKDC0PmTmmQYQy0EpprjLmTuEo+a"
weightRow e4r106 s4 106 "QgCABwhtA2RoYtmu0CpBW05rtCUaGEJu0ErTjLiU05ppprmg/QVtOa7QlGhhCbtBK7jLuZNOaaPmjI"
weightRow e4r107 s4 107 "RwfgakCSMQeTiYYuJu4buJjJka04VmRom0CG5ruMmmiY+4mMQeh6aaaa7iUaEkaEomJmiU7mhWa7mg"
weightRow e4r108 s4 108 "RgfgZ4JI+4buFYy7iYYmjIyaaaa4+4+4VjJoyJu4+4SuPuG5oyMmmmmuPuPuFYyaMiZo+4SuPu"
weightRow e4r109 s4 109 "RwdgI6MRoSiYmG0EoSiYmPuJmmuPQy7QYmRoyGLhW7iZrh5CYmPjJru49DLtBiZGjIYuFbuJmu"
weightRow e4r110 s4 110 "SGgLuBaghhiBFgwgzg5h6aBdhW"
weightRow e4r111 s4 111 "RwfAaoJI+0G4YQyZDIbhW4y7ibj07jE4VhK4y5riZppomJgqhW4y7ibj07jE4VhK4y5riZppomJg"
weightRow e4r112 s4 112 "QoCMAmk0HmFU4xGmYNk2PbQxiU7RrTtND7mu7uMiU5kaJu00PuBFTY9NDGJTTmTu00Pibu7QyJTmRom7TQ9O"
weightRow e4r113 s4 113 "SCACLgng5ghgnh6PgZoyDaCqGIM4+CG"
weightRow e4r114 s4 114 "RwcgYYLUJQbQmCSMRoShKEomaJQyaZGtAkuaEkMiYm4m7u4IYShKJmiUMmmRrQJLmhJDImJuJu7u"
weightRow e4r115 s4 115 "QgCEAlIeQLZru2FYlCUPQStOPTTiZriY+0aJhK5ru0MRoy04IYlCUPQStOPTTiZriY+0aJhK5ru0MRoy04"
weightRow e4r116 s4 116 "QgGgCUYEtGQm0G4YYy2PjEZGiU0FbhK4maZOZCbQ+EoIYYYy2PjEZGiU0FbhK4maZOZCbQ+Eo"
weightRow e4r117 s4 117 "QgCSAkbgTrmTQehVNDLuMiU7u7mua4+4+4y7u7mu7uHoJIVTQy7jIlO7u5rmuPuPuMu7u5ru7h6"
weightRow e4r118 s4 118 "QgCCBqQJEPuG2DNB6ErmQm5k4xDE0PQ9GQxGjEaa4maa7uaJuCeErmQm5k4xDE0PQ9GQxGjEaa4maa7uaJu"
weightRow e4r119 s4 119 "QkCCAmm4egkjE4KkJmQyZCZruJmThK0aZO0EkZGibRrjEMmQmCpCZkMmQma7iZk4StGmTtBJGRom0a4xDJkJg"

theorem exact4b2 (prev : UpTo (fun i => ¬Possible (s4.get i)) 80) :
    UpTo (fun i => ¬Possible (s4.get i)) 120 := span% prev e4r 80 40


end LeapsInBounds.Proofs.K362Lower16
end

-- Exact4B3
section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace LeapsInBounds.Proofs.K362Lower16

weightRow e4r120 s4 120 "RwbAJ1NhtAhQEW4+aaJjE0MhK7Q+PTuEoy4lDLmg2uPmmua4lNDISu0MhK04mJjE4mJmmg"
weightRow e4r121 s4 121 "QgCABqQMEZBuCFGRk7h5DIlOJRkaa5kZGmRkEo9Cbj7Qm5rjEZGgzQyJTiUZGmuZGRpkZBKPQm4+0Jua4xGRo"
weightRow e4r122 s4 122 "SGgIuBdg8jIJ4EKCGBFgng5gS4Ko"
weightRow e4r123 s4 123 "RwfAJGBOua04eQya4SmmibuaMjIVQm7iUaJmuaJu4SgnQya4Smu4m7mjIyFUJu0JRoma5om7hK"
weightRow e4r124 s4 124 "RgZgItDECSCGMRkHoyMQmZD4lOMhJOMhiaaa7muMh6CGMjEJmQ+JTjISTjIYmmmu5rjIeg"
weightRow e4r125 s4 125 "QoG4CRMBXiThtDEJYSmRiCUaa2a0PY9OG00aZGtCU4m2MgnQxCWEpkYglGmtmtD2PThtNGmRrQlOMYy"
weightRow e4r126 s4 126 "RwIgCLmg2hWaJTQeQyJuPmmua7mu5kMhWaa4maa7muJj5oLUMibj5prmu5ruZDIVmmuJmmu5riY+a"
weightRow e4r127 s4 127 "QkCAAl2ZA/mmTTgkRoVtNCbiU7QmaPThKMuJRkaa4mJTTRpoM0aFbTQm4lO0Jmj04SjLiUZGmuJiU00aa"
weightRow e4r128 s4 128 "QgGQCRRrYE5u0CqFbtDEPQxOEk49j4ljLmuaaZiYyDNhVGibjI9NhJNCZkZBJGRoSQmZGQy"
weightRow e4r129 s4 129 "QgHoCRjED+ZCU4JEZBW4lNOJRpolD5k5kMuPu0Ju4SmQxGgtRkFbiU04lGmiUPmTmQy4+7Qm7hKZDEa"
weightRow e4r130 s4 130 "RgcAItGQEu7muCeaGLmu4yJu5kMhWJu4m7hiJu4Sgtmhi5ruMibuZDIVj4maGIm7mjI"
weightRow e4r131 s4 131 "QoCAAsiGQxjIwhmCFGYxDJkZO0a04m20JQxGmu0JiUEomMtCWPgtRm4lDJmZO0a0PTTmTmtD00aMYSmuPTmgkg"
weightRow e4r132 s4 132 "QgG4CyYSY9BJB6JQmPQyZO4Sua0a4xuJTQIY+4SQ+0JhiJQmPQxGTuErmtGuMbiU0CGPuEkPtCY"
weightRow e4r133 s4 133 "Q4CIAu2GDjJignYVI0MTbYlNiU7tmKa00yuJiW5rhVGsolGIMiW0aCphUrQxNtiU2JRrZiGtOyuJiSOa4VRk25kZhUjmQ"
weightRow e4r134 s4 134 "QsCWA0G2PbYJ4VTQy00a4xO7tNGu7TRrmTRrhi7bTRrthVNAwhVNDLTRrjE7u00a7tNGuZNGuGLttNGu2FU0"
weightRow e4r135 s4 135 "QgCcB2QFFGuEoKoya5om5ruJu5ruaaaJmuJhK7mu5ppoma4mCeMmuaJua7ibua7mmmiZriYSu5ruaaaJmuJg"
weightRow e4r136 s4 136 "QgHYC7jIxiUMYJEMiU4lGRprmu0aZGQyJjEJj5olCYy4yDNDIlOJRkaa5rtGmRk4yaMQmEriYmMuMQ"
weightRow e4r137 s4 137 "QsCEB2QEUgyJIGGDBCbYlGZoliYlsglNibibRkJj004xGjE5pkaaaC1CbYlGZoliYlsglNibibRkJj004xGjE5pkaaa"
weightRow e4r138 s4 138 "QoHwDHghKZgkRkFbbiW4lNNCUPiU00EmJuZGRprTmibtDIM0ZBW24luJTTQlD4lNNBJibmRkaa05om7Qy"
weightRow e4r139 s4 139 "RgWgdkBRghTQJ5oYTjEFU0PQ9D5rjLj7uMj4yC2aGE4xBVND0PQ+a4y4+7jI+Mg"
weightRow e4r140 s4 140 "SGgdoHiBLj4EWCGPgY4J4IYEKHo"
weightRow e4r141 s4 141 "RwIIDBRkFUZAwmhi5ruJu5ruMibuaMh65omJu4yJu4JJoYua7ibua7jIm7mjIeuaJibuMibu"
weightRow e4r142 s4 142 "Q0FwCyKZDGGJoIWYwxDCDCmIHmMZkYhmEijCDJiBWEkzNhWFSGIMIMKMZiAwIaYhmFSNsoYZm4YbKaZA"
weightRow e4r143 s4 143 "RA2B/YM2BXjIegqhJDIyJhhBKGEaCSMQOY+EoxBWGIShiaJg"
weightRow e4r144 s4 144 "QCDA1hcIQgLFRQdLKCMbGiFQXDEMI85QxDBXYhUERUUHfBKQkhSywYh8bGpUh0cchDTHCQpUEwQHNMiSCgmPBAMCBgwPCbCowcYUwqJHM7EMExkYSwZsYYLmFmmDJmYYY7EDRkYNDBDTBEZGBMPnGRiJIKD48JiTMEJgYDBRhJimOZs4wNMOMphwwPDAgYNsKjwsYKsLA"
weightRow e4r145 s4 145 "SGgLKCqDyCeJgYI+DyDCDCBmj4"
weightRow e4r146 s4 146 "RwJgEy4EuHrhWMu4m4Sua5ruMua5rj7uMu4euMjLmuPuMu4yHrmua7jLmua4+7jLuHrjIy5rj7jLuMg"
weightRow e4r147 s4 147 "QoHoNEG4bYNkDaJhJBJBJDE7iWZCUMibtAhmiU2PtuJmtjLtGuZNB6EkMZomZCWFbtghRoltBJOa0JQxtCU0Jg"
weightRow e4r148 s4 148 "SGgT4CEgSIMIEWCGCqC2HoegV4J4"
weightRow e4r149 s4 149 "SGgRoClghgVIMI+DODODmDmCeFY"
weightRow e4r150 s4 150 "QgCABGQlAY0JQNkEomJmTtGibjIyZGRomFU4maPuMmTiZomJjEFYmJmTtGibjIyZO0PhW0Jmj7jJrQmaMmQy"
weightRow e4r151 s4 151 "RwdgN+ZuaHkJmRo+0MjJk7jEGLjE7jLTiZo+7mhiG0JmTuPtOJjJkaMQYj7uMtDJrjE7mhi"
weightRow e4r152 s4 152 "QgCmA37ua4ViYm7muPu7u4m7mua4Yua5rj7u7u7mua4MImJu5rj7u7uJu5rmuGLmua4+7u7u5rmuMQ"
weightRow e4r153 s4 153 "TDQNINoHKaPghmhiGJoPISjIYmg/mhiMjJoPJoYh6"
weightRow e4r154 s4 154 "RwegNxND00G0a7QmMmmiZruJh5DLuaMmmuPmmhW7ghRrtCYyMuMu4mHkMu0aMmmuPmmuEru"
weightRow e4r155 s4 155 "QgHwE9gIdhiCeJTTiU7mQSibtAhjJk4m00aMmmmtGua4MIlNOJRom0MiU7QIZprTjJkJTmmRrjLmu"
weightRow e4r156 s4 156 "SGgJqCGBag5gS4KoYgwgqiYPIEW"
weightRow e4r157 s4 157 "QgHoDctNCbYeYm0aaJRppom04mFWFYm0MRkaaJtCbThWCRmtNCYxGQm4m7ibhJhVCU04mZGRom4xOFY"
weightRow e4r158 s4 158 "RgeAN+5ruHom5ruMua4+5ruCGaZCY+a7mRpomDmJuaaMua7jLibghmmiYy5ruaaaJg"
weightRow e4r159 s4 159 "QkCeAkYKoJ0a5kG5kaZOaJua7QlDE2EoSuJu5prua7mQy7muaaJh6ZGmtGiU5ruJQxtBKEribuaa7mu5oxO5rmmiY"

theorem exact4b3 (prev : UpTo (fun i => ¬Possible (s4.get i)) 120) :
    UpTo (fun i => ¬Possible (s4.get i)) 160 := span% prev e4r 120 40


end LeapsInBounds.Proofs.K362Lower16
end

-- Exact4B4
section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace LeapsInBounds.Proofs.K362Lower16

weightRow e4r160 s4 160 "QgHwCyZkMQxDEaHoyaZGmQm0Ju4lO5ruaZDIm5kC2PmTj7hhDIxGuaJmmuJuJu5pkMibmQJIIY+5k"
weightRow e4r161 s4 161 "QgGwNGEmBsiYbQmJQJIlGRo+ZGQVTTmRk4VYIU4ShJOJmtB6Jj0Jj4lhVGRprQStGiYStCbmj5kJRk"
weightRow e4r162 s4 162 "QgF4CyYSY9BJh6JQma7Q9NDGMmTtDE4VYJIyGEMmQIYlCZrtD7QxjJk7QxOFWCSMhhDJk"
weightRow e4r163 s4 163 "RgegNC0PTh6JibuFZprjLua5rhKa5oeu5rmhi4JImJu4VmmuMu5rmuEprmh67muaGLg"
weightRow e4r164 s4 164 "Rwbg0gIeGE5o+4emRolD00MibTQmaPQJEJRom4yJTuaJgqmRolD00MibTQmaPQJEJRom4yJTiYm"
weightRow e4r165 s4 165 "SGgT4H6BXgzgqgwgngzhWBLgkgQo"
weightRow e4r166 s4 166 "QgHAC7QVRkFUCq0a7jLj0JTQyGEJhK0PjE00ZGQ9OJQJ4m5rtCU04m4xtjIYmuEriUaMjJk0Pj4"
weightRow e4r167 s4 167 "RAWALuGIYghmjLj7jImaPj5omFYmaEo+EpoJ5oy4+4yJmj4+aJhWJmhKPhKa"
weightRow e4r168 s4 168 "QgHYDNRolGYKmZO0JjLua7iU7mtBhGQma0EoSjIyPQyCFmTtCYy7mu4lO5rQYRkPtBKMmjIxD0MQ"
weightRow e4r169 s4 169 "RwegMea4SQKolNDEMibuMibuPiYlDEErua7jI+7uJgniU0MQyJu4yJu4+JiUMQSu5ruMj7u4m"
weightRow e4r170 s4 170 "QgF4DHjGJjCAqQ9GiW0MuZGj2MTQbhJGmtBtCZpomCSMTmQm2MQlmQ9ghQmGJriUMQ9Gj4"
weightRow e4r171 s4 171 "RAUALuMiYSmgqmj5po+aMuFZomPhKPhuMgzmj5po+aMuFZomPhKPhuMg"
weightRow e4r172 s4 172 "RgZgMeJtD0CqZDLj7ibiYy4SuJmQyEo+Jj4SmiYemQy4+4m4mMuEriZkMhKPiY+Epom"
weightRow e4r173 s4 173 "RQRgN9DECFBVDJpoSQVQKpkJmQVjJoyMghhVDEaaEkFYJJpomaMiYxGg"
weightRow e4r174 s4 174 "Q0FADcIyDyMgYIMQYQwrbiSBIglh5hJiShIjIJOaGCGh5MgmEjGMEkJhsrYeGBVNmKaJjyGQ"
weightRow e4r175 s4 175 "QgHICymQxDGMRkCGZOJQyMuJtOErRom05rTiZrQSmj4egqmuJjJkZO0a4VtGQlO5ruJRkGEMQ"
weightRow e4r176 s4 176 "RwdgNCEkCGa4mMmmu5po+a4maJRkZDIbQ+5oVj7hWa4mMmmu5po+a4maJRkZDIYtCZrmhWPu"
weightRow e4r177 s4 177 "QgG4DQRkMZkG0aMQyMRolGj5mMmmQm4+FbQm7TmhVBVBJmuJQyaZO4mFUZDEaPuJmQYibtB60Mg"
weightRow e4r178 s4 178 "SGgNyDmCqJghg/gzgkgngQoyCG"
weightRow e4r179 s4 179 "SGgEAgwgwgwhiGIP4yDCBCg8mg"
weightRow e4r180 s4 180 "QgHwBA4lD0ZD7u7hVO7iU0ErTjLj04xBW7RrmTgnQ9u5omaaPmThKPtOMu04y2Jua7ibuJZo"
weightRow e4r181 s4 181 "QgH4BA4libTQYibjLtD4StDLibj5k4y0Mua0a4ME7jIlGmTQ9Oa7TtBi7u4VibuaJuZOa5rg"
weightRow e4r182 s4 182 "SGgEMmg8gzgQoVgzgniYMILYJ4"
weightRow e4r183 s4 183 "RgcgJGDaBFQm4yJuMuPmu4VuJmmiYmMuJmmiZoyCdCbmuMjLj7jIVuJmmiYm4maaaaJmjI"
weightRow e4r184 s4 184 "RwfgEMmRprmmu0MuZGmuaPRkJQ+aJu0Mu0PmjEZAnmRprmmu0MuZGmuaPRkJQ+aJu0Mu0PmjEZA"
weightRow e4r185 s4 185 "RQTgJFA2QEtGmhKJtBhO4bmuJhJGiYIUJgzRpoSibQYTuG5riYSRomCFCY"
weightRow e4r186 s4 186 "SGgJGB7g8gqgToyD+GIJIPIYjI"
weightRow e4r187 s4 187 "SGgIuDyBFgQoGmCGDyGISghg/ghg"
weightRow e4r188 s4 188 "QRBoAQwgkoxDCNtGRiiRI8om7TOG2MtGQmMK20aZGEOPTEAkMFSGZm7EmmYYKJmKPMMEMgwjRkJFjGxIlmQ+"
weightRow e4r189 s4 189 "SHgIuBFgV4yHo+DyBFhuCeD+HoShW"
weightRow e4r190 s4 190 "RQI4K5oSibhKa4mMjJpoYjJruMjLiYYmjIyaa7hiMgkhKaaaa4mGJoyaEriZpomPmmjJoyaaErj5om4yEpppoy"
weightRow e4r191 s4 191 "SGgc4J4MIFqBagqgzgkgnh6Bggwg"
weightRow e4r192 s4 192 "SGgJ2CqGIJIegWoMIH6GIKoPIKo"
weightRow e4r193 s4 193 "RwIoNISiYMLjLua4eibuMibuCeFbjLua4YuCG4+Pu4y7hKa4mHomMua4ya4Su5rmuEom5oVmj7gqu4"
weightRow e4r194 s4 194 "QoGYCChK0yNAtTbTY+ZA8bY9NNuG22CFNghTQlmTYVTiUDZNCUMRmGG2aJhJNNNghRrYlNNDEEm"
weightRow e4r195 s4 195 "RgcgT4LZrmTuJgnu4mPuJgzmiZkJhia4Koya7iYVThKPh6a7iYy4m4y7iYVhKMuMmiYVh6a"
weightRow e4r196 s4 196 "SGgf4Ygtgqgwh6EoGCBpgV4eghg"
weightRow e4r197 s4 197 "SGgN+C2Mgb4SgRYJ4J4IYIYJIKo"
weightRow e4r198 s4 198 "QgHIHlNGQxDLgwTQ+ZO7QLU0ZDIlNBVNGQOYlDLh5GTtCYKkMuMmTRkMibQIUa7QmPmTTuJTuJhW"
weightRow e4r199 s4 199 "RgXAfLmQmZGgqmuGJk4ME5o+5kFbQLZoSRomPhtAqj5o+aJhK0aHrYIY+aa4lBi"

theorem exact4b4 (prev : UpTo (fun i => ¬Possible (s4.get i)) 160) :
    UpTo (fun i => ¬Possible (s4.get i)) 200 := span% prev e4r 160 40


end LeapsInBounds.Proofs.K362Lower16
end

-- Exact4B5
section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace LeapsInBounds.Proofs.K362Lower16

weightRow e4r200 s4 200 "RQXA0g2j5oVuaC25oyMuHo+aFbmhKaC2Hrmj4SuD+5oVu4SuaPhK4ejLmu"
weightRow e4r201 s4 201 "RgdgeYm4m7mgqu5o+7mgwiYy4maPQm4LUJibiZoSiZkEoJ7uJjLuMibuaaEomaPj7uEo+4Vg"
weightRow e4r202 s4 202 "SGgeYF2BCgeIYgzg8jILYJ4ej4"
weightRow e4r203 s4 203 "RQXAc4yaaaaCSaaaaJmgzjJppoyMjJoehiaaaMgtgnmmmj5pomaMmg/hKFYyMg"
weightRow e4r204 s4 204 "SGgapoFeGIEWBXgtgwgaYEKJgwg"
weightRow e4r205 s4 205 "Rwagc0MQ9DLuC1GTj7RoJ0MQ+JtO4mMgkghiZrQetGQM4m7hK0ZBW7tOG7mhiZGiU5oVmg"
weightRow e4r206 s4 206 "Rgcg0g2hWPmibgkmmuMibghhWPmiYYgkuEoyaJu7hKaJgzmibiYm4+aa5rhKaJhiJuJiYVjJo"
weightRow e4r207 s4 207 "RwaAc0PuJRpoMJruJu0aCpBKJjLTiY+0CGEoSQm5kFbQ+4MJk0MtNBtGRpkGECFOJiZolBW"
weightRow e4r208 s4 208 "RQXgf7jLuJuCS7jIm7jIMLjLuMhW4IbghuJmuGIP7mj5oyJu4y7g5uPg"
weightRow e4r209 s4 209 "SGgI6C2CeDCCeFYCTgToJIJ4Sgng"
weightRow e4r210 s4 210 "RQcAeYVibuCeJu4yJu4LYVibuEoKrmhiJu5rmhWaDOa7uMibuMmu7mh6aGIm7mh6a"
weightRow e4r211 s4 211 "RgXAc0aGEMuCS7QVj7gqhi4m4lGgtjISTQVhuEoJ7jE4m4maPibQSjLQKprQVmj0"
weightRow e4r212 s4 212 "RgcgdrhW7muCe7muMhKCe4Vu5rj7gquHrua5rgngtu5rjISibua5rgnhKPuEoy5rg"
weightRow e4r213 s4 213 "RgcAfJom7iYJ7uJj7jIMJomaJQYmgtjJruJhWMj4yCFOMhKa4y7iYVjJrmjJriYVuaaEpo"
weightRow e4r214 s4 214 "RgZgdprj0MgzmQm7mu4KprhiZD5rg8iUMghuMgwQyMu5ruFZkHrjISu5ruaMhKFY"
weightRow e4r215 s4 215 "SGgYYOYEKDmCqCqD+DOBLgQoyDC"
weightRow e4r216 s4 216 "SCACFjIJ4J4EKGIFePhWBLghgkj4GCHo"
weightRow e4r217 s4 217 "RgYgYYmJj4Su0CqPuPuaFYSj7iZpkDBuDaa0aPjLuCGCG4+5oSibiYyMtOG0MmQeg"
weightRow e4r218 s4 218 "SGgc4IYeg5gVIM4EuFYEiCeBdmg"
weightRow e4r219 s4 219 "RQXgIK4+5oViYmG5poObj7mgzhKJhKJua4yMuCeJiYbjLj7muaPj4IYyaMuPg"
weightRow e4r220 s4 220 "RQUgIKPibh6FbjLuDyFUa4Kk4M0JuJQYuDCFbjLuG0a5obuCG4+4Krg"
weightRow e4r221 s4 221 "SGgIuBgghgngtgcoNoKoYgzj4IY"
weightRow e4r222 s4 222 "RgbgZ4xBKJuJuHoJIlAhjISibibghuEpoSuGEJuFZolAkuG5ruaaGIm5omMiYSu7hKaaa4Sg"
weightRow e4r223 s4 223 "RwdAaomEomZO4YhKPtCZolB5CY+4+7gnYbQLU7jLuJRolOGISj7iZrmQbTuMtOJmibQ+a4xDJk"
weightRow e4r224 s4 224 "RwbgaomPuJiYbiUJj4SiWHomPTiUJgnQSiUaCdGmjE4m5prhhCYmPhK7tBhGmjLjEMuPuEriYYQ"
weightRow e4r225 s4 225 "RwbAc0PuJmiUHkGLj7QLUEomZGtAkj2G7hi0a4mPRruCeGLiZrQetGuJj0a7hW0JibQy4Yg"
weightRow e4r226 s4 226 "QgGoGqFUFUJThtBW0MtuaCFBVBVibghbQSRoViY9BKJmu0JuCGFbQy0Ju4mPRoyPuMQYbQxmmhi"
weightRow e4r227 s4 227 "QoCGB/TQxNtmuHkFU0Pua7QME0MbTRrghbYYuCpNGu7uPu7uMhtBVND7mu0FU0MtND00FUJTua5rtu0PQ"
weightRow e4r228 s4 228 "SGgT4JIEWBpgZoYhWBCgRYIYGC4"
weightRow e4r229 s4 229 "RwZAYUCG4SRkHolD7iYm4YQIU0JiZoJImEk0CFD04mPiUDND7iYxuMQVjEPibhWaJtOMiYma"
weightRow e4r230 s4 230 "QoHoGGEkEolGtNhiJiUPTiZkJIFUEoSQlGu2CRD0MiZkEk2FYlGRrua4eQSQ9NCUZGsgxNGj0JRkJiU0CFmI7QlDyA"
weightRow e4r231 s4 231 "RwcAc0PjEa7uFUCG0Pu7gnQ+MRru4JImPiYbTQ+4maJuPhhAhtD7TuPTQ+4+JuPj0MuHpk4"
weightRow e4r232 s4 232 "QgGgCCQy0MTQbhVuMu0aaDNDLQxNAhiYSQm4SRrYxOZND4mCqFW4y7RpolGtjE5rQ+DBghTQ"
weightRow e4r233 s4 233 "QoGoH9tDG7Rk4M7j00JtAwTYxttGtAqbY+4IW2PTsjhWBFTQ9NGmQxND020FY+Eoxthi5m2Mg"
weightRow e4r234 s4 234 "QgHoGpDEa0PTQmDNOZDJk5obQxGuPTiYMEJQSQemuJQ+Juaa4ME5kMmTmhJGuJQ+JuaJj0a7RkMmibRo"
weightRow e4r235 s4 235 "SGgJ2DOGIEiBUgqj4FSHoJIP4MI"
weightRow e4r236 s4 236 "SGgf4YgkgbIyDmBFgcoegQomCe"
weightRow e4r237 s4 237 "RQXAaoyJjJoy4bhW4+PhuMiYyaMgtjIYhWaJibhKMghhWMhK4SmiYmFYYuPmhKJiY"
weightRow e4r238 s4 238 "RwfAaoyJuPRprhuMiU4maaa4bjIxD0a7gwYmFZoya5rjI+ZD4eQVuJmmQmMmuJjImaaPjLQmJuJj4y"
weightRow e4r239 s4 239 "RgbgaoSmuaZDIMJom4m7h6EprmRppoJ4yJmjJolBKaaJhuDOZDLmu4YRpruGIYu4mMmh6"

theorem exact4b5 (prev : UpTo (fun i => ¬Possible (s4.get i)) 200) :
    UpTo (fun i => ¬Possible (s4.get i)) 240 := span% prev e4r 200 40


end LeapsInBounds.Proofs.K362Lower16
end

-- Exact4B6
section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace LeapsInBounds.Proofs.K362Lower16

weightRow e4r240 s4 240 "RwcgIK5rTjEHoSmibuZODm0a04yCSPiYSuJQ9OMTuaFYJ4SmibuZOMQ+4xO5kFYSuMmj0PQVg"
weightRow e4r241 s4 241 "QgHoGqErmhK0aCdGTj04m4ehK0aEk5oJEPQlND0JTj7TjE7uEkDOa0PibtCU4+00MTuJQSjEFbmhWJTQ"
weightRow e4r242 s4 242 "RwcgdkJmiU4mCGMmQmJuZGgqiZolOJuCGFZrhKJQ9OaZGjI9AnjJkErmRolD05pkaG0aMQVuMiZka"
weightRow e4r243 s4 243 "RgcAaoVuJjJrgnibiZpoJIVuJjJkCSFYmEprj7uMuMhKCGMibiZpo+4+aMuMhK4m4yJjI+Mg"
weightRow e4r244 s4 244 "SGgaoIYEWGIPI+C2DyAxoehKFY"
weightRow e4r245 s4 245 "RgZgdom4maMQejIm4maaaCpCbj4y4etBiHo+4Sj0aC2GImaaaJj04ShW4mMTjImMjImJg"
weightRow e4r246 s4 246 "RwbAfJkJuJTuDCa0ZGibgwRoy5rtAkmuPQxBKZBW0Mj4P5rRruaPRoYuJQbj4m4VYVmmmg"
weightRow e4r247 s4 247 "RwIAHaZND4m7gwuaJua7gqmTQ+Ju4IYyPQxBKZBKaaJmmmiYMLmibmu4lGQSmmiZoyJiUMuJmmibuMg"
weightRow e4r248 s4 248 "RwZgdkMQ+aZOG4yJjJpkDBDEPQxOCGMhJhi4mMQyMTjIJ4yJjEaZCZriYxDIxOMhK4+EmPhKa"
weightRow e4r249 s4 249 "QgHIHaJQxGmQlBuMQm4lGjE4J4lDEaZCUHkPjECFNGj0JjE4SmhuMibQmaMQxNGQy0JjI+aPjGJjE4xDLg"
weightRow e4r250 s4 250 "QgG4HaJTQmZGRoM4yaaZOCeJTQmaZmQIU4mPYemQViU4yPuDaMmQm7mmhWJTQSQYtNjIVtGQmaMg"
weightRow e4r251 s4 251 "SGgcIIYE6DmFYGaEoIYGmHoVgQo"
weightRow e4r252 s4 252 "QgHQHaGLRk4J5oVTibTgqQYTZruDC0G5kMmTmTmRolGjImCSZBVNDLQ+ZOZOZGiUaMiY+a49GiYSg"
weightRow e4r253 s4 253 "QgGYHBhuZmuCeG7ua04JEaFUaZuDCYoLUJtBJOaaPmuCeFU4m04+JthJNDI+aPY+0ZhuZA"
weightRow e4r254 s4 254 "RwagIuaa00CRGhVO5kBFtOZGghQxj4yEpoYibuaEk4JJkFZkJtCZoYibuMQmPu5k7jIy4"
weightRow e4r255 s4 255 "RQXgYZoYmmmmhuaMhKaaJuFZoyMjJppoyMgkh6aEoYhuEpriYyMmmmiZoSgzgnjI"
weightRow e4r256 s4 256 "SCAGeCeBIjIKoIYGCFY+BjhiFYVg5gRY"
weightRow e4r257 s4 257 "QgG4GFCYlBKFbQVhKPTQma2G0JiUCRO0GJkHpkMj7jJkEkMRoIYmJj7Y9OaMtDEaEoxGRoSTQxGQViUa"
weightRow e4r258 s4 258 "RwcgakGIxGmuFYSj00PtGh5BiMmmh6CRBKMu5olOPjJomGISj00PTRoy04ma4YiYmPTibmhu7iY"
weightRow e4r259 s4 259 "RwYgaoYjJom0G4VTQy04J4YjJoxiUPQJECRNOMTQ+aMmghhVNDLTQbTTjE0FUEoYTj0FYVu"
weightRow e4r260 s4 260 "QgCEBqhVNDE7QyG4VtDLTmmhtBW0MtNDIVuCG4+4y7RrmTj4m0DCFU4y7Rpom05rRrQYuaGG7Q+0FYSu4"
weightRow e4r261 s4 261 "SGgT4YgXYP4HiHoIYFqC2FYEuCq"
weightRow e4r262 s4 262 "RwaAakJQIbtBhAkiZprQeQlAhTuPtgzuaFYmJj0MTgnQShKJmu7Q+5omPjLQ+PmmTmTQlBi"
weightRow e4r263 s4 263 "RgcAYYLYm7hWJiY+MibuFYLYm7j4MJrhi5rmTiY+4J4mJj4yJu4+5rmTiY+7gnmuMhia"
weightRow e4r264 s4 264 "QoGoGpgnbibYM2Mu4lOG2CcjibYlCYKiiYVTtOaJTZmPQM4YQyaJbiW07miU2Zj0C0jRkaZD48jQ"
weightRow e4r265 s4 265 "QgGYCRtGTQM7jE7mu4EK5k2PTQKk0HkJtNGTRrh6CSFU0MbThVCU7mTRrg5TTQ+4Yu"
weightRow e4r266 s4 266 "Q4HoGqG4lCbtNAtIyGYwhm2CGG4lCbtNGK0PTYIW0PQVIyGiWPZiDCA5IyGYwhm2GCMholj2YgwgSO0Ju0MQm7Rk0a0"
weightRow e4r267 s4 267 "SGgaoGaGIEiGIFeBCg5jILYPIIY"
weightRow e4r268 s4 268 "QgGYCCQVRk0DBOPZrQOUFUZNGTQ9AnQJLRpoVTu5kDxOPmTQYu7mhVNOJQSTTjJoxNCYma"
weightRow e4r269 s4 269 "SGgf4yDCCeBXhKBmgwgYIEWaCe"
weightRow e4r270 s4 270 "QgGwCOTmtuHoSmYmaZu4P7bmuBCmthJOJtOJmTh6CSEmaMuaZjE0a4xmuCSMQxDJkJiUaa"
weightRow e4r271 s4 271 "QgCAB2QYTmtOHoya0PiU4LUGLmTtCWZAttCYSjE7mQxD0MmghjJk0PibuJtCbiUMQ+MRoy7jEaaa5om7jI"
weightRow e4r272 s4 272 "QoCABqQIZmaa2G4xDEJmmu04bYIZmMTRk0JgtZkEkZGmYlCbYyZCYJIxjEJmmRmJu0ZGQliU0MRomEriSDGMibmmRk"
weightRow e4r273 s4 273 "QgGIGpDEFWaaJQbQVYSibh6MQVRkPIJTmgnQetCYxD0MjECeFUEomMTibiUPQYu4SQxmjLQyZj0"
weightRow e4r274 s4 274 "RgYgdoVjLtB6MiU4maZARZprtCUZAtghibuJiY+EoLUJuJmmiYmJtOJiUPj4SQ+a4Yg"
weightRow e4r275 s4 275 "QgHACLtOa04JEaFUZGuBCtOa04VmtgqTmibtCUFbRkEomCSZBVO0MiU04mFbRkErj7TiUGEZB6"
weightRow e4r276 s4 276 "Q4GgHYgYKyDCg/btGbbgqIGCsgwo8hm2ZA2QljG24SM0JYxgSG7Rm24xiWZuEkzCWMYSI2yDGZDE00MYVY"
weightRow e4r277 s4 277 "SGgdoVgXYFeGIGaPg5ghgYImCe"
weightRow e4r278 s4 278 "SGgdoJ4EKDOCeBCgkgJCMgZrgng"
weightRow e4r279 s4 279 "RgYAZ0MhiZAnjEMmiYxBhB5DJkG7j04Nrh6aaaMh6JiYxDLibuPhKPRkaMhKaPmhWPmg"

theorem exact4b6 (prev : UpTo (fun i => ¬Possible (s4.get i)) 240) :
    UpTo (fun i => ¬Possible (s4.get i)) 280 := span% prev e4r 240 40


end LeapsInBounds.Proofs.K362Lower16
end

-- Tree4
section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace LeapsInBounds.Proofs.K362Lower16

def f4s0 : List Center := baseSlice (s4.get 292)
tip l4t0 ((36,1)::f4s0) 10 "QaAuAWk0nZyE2GI1HJZYquotlnlmUx4lJkVGhFYimRCBIosmF7qCYUEimFBIjYkQPiSCSCSCSjIko1aiS2NRZ4vIT0eHWMOYgxtuY4wjYlMztDCsg9mmmTIyO0zA"
tip l4t1 ((36,2)::f4s0) 10 "QaAvgXEySHKTYI2jFQRVKJkmnIKXIeLINjCSJ6m9C8QLyCInYiCgSEimIEjMh6IPIEkJTIYpmY4mOpNU4QkVmWSOlmp2FijDGY87bbKMIMK7jEyMjbtmRrTRokzTQ"
tip l4t2 ((117,1)::f4s0) 10 "QkHAFzQqMIK41GQJ5OCWF4jnjGMQZ4OkGG0JQ+MZmPiZpoW4fhnhyMhJu07j4+5ka00MiU2aJg"
tip l4t3 ((117,2)::f4s0) 10 "QbAqgV7raJR5JkjEmoghERcx4+KtpIoYZUCYlrtHQpISSfMEcwEJhg7GiTDzDCmIWNIZGZmFlpFKTQTQSZNJULhEwbtsrK2xBoSbbY8jTEGKPEiU7KyGg"
tip l4t4 ((171,1)::f4s0) 10 "QIwMgFx2IpEdFfMLVnlROaizD4iZoQW0kmMOMORHTRkLTdo8xakVmxYwhU2SYgqCM4VMYYEkxAlBtmOSViTsgmYrQ6adE4bkKYpFSY3EjxAwQYUJTM49BJsQ02MKJEMowjOJTTTO22"
tip l4t5 ((171,2)::f4s0) 10 "QaAtBGBFvolJWcgpKKdmjOFu4zYwSRGohbkmliYskicgowYIMlyn5YICsQEjmKEiNCYYIJIJYm20YhkzkhdBxCBBiFpUNIPMMmRYoUxASQidmmEtNGK2JiUPTFtu"
tip l4t6 ((189,1)::f4s0) 10 "QbAvhHgTXIdkVHECqMEindBG1hY4uLpmRYmI606cho1kVFmeXm5FiIIBDQSZhQVMJMCE4lMjM2ZGYmTjInRHi4g5FnIZCECgQEowpmYrISUxkJK2ayNNGMa2JmbEGQ"
tip l4t7 ((189,2)::f4s0) 10 "QSAkAX+eRUcoxDEYp1Q7rl5eIVBCMQIlSVHRHZ0K40hoLSthJGKErQYjCGjyNDGY4KjDEMMZjeCggkrtCZkJIJK4yyuJQlhKJEMg"
tip l4t8 ((198,1)::f4s0) 10 "QSArgVuplnYxiqIL5mF67pDNHjDDGSmGekLRNHYrQ2SoiCgwSKYgSK0GIkg6dGIaZiZOLW0WoWqfQj2N50PYISCSmIZDLbQxiZkZmTiU7mTI"
tip l4t9 ((198,2)::f4s0) 10 "QbAyg70HbJIubIMEjCHlmR3IPmRZSk6ubnlnKNkrjKWtlVUR0XUgxjERYhZYIzhIQYoSM2JQ9iTiTBI5kHUkF0MEn5EKdpUNMPQeI2ZNGmsomzOMTKZsrIZGbibMa2yA"
tip l4t10 ((199,1)::f4s0) 10 "QIwNAFksxSyGyDDlRYlYnOF64zEERJCEVFSIIijCI7q1QqR2pSC1IdOmSmc0oJRQVEGFBJsUJj2JTED7FNNszZiDeL0lI6LZYxjZxRJp4ZIEmJRhLZmYhisUJKysrmbTTIJRprMJEMhjg"
tip l4t11 ((199,2)::f4s0) 10 "QbAwgVrVJUli9HMRUPkIZjot7lueEZ7kKXYpYudChBZ0RUV2NRFdHJQJRIVKYwSbMI48wxD0ysrTTRmNjUuXUxIghFm2Ko42HSAhMJRmYzMJIzOyCbTMZtDGPIytA"
tip l4t12 ((200,1)::f4s0) 10 "QbApg74IMiVizTBNkmpjWeGOMOSIZ7opFylQUWnSWdE0c4xhKckq4IhLOEimEBJsokw8oxBK2PRjMopUECBg4iRmQ2IYIRIwhmMMJj22YhimRphRiGKZCSNA"
tip l4t13 ((200,2)::f4s0) 10 "QSAnAXNNHkeEWkMY147QQjEMYrnROFNLQpEVHQt4SR3glKyhIpihJNhhibhJtuZmIZNilQ6kGEMZkLikPYSIEkMmTQ9MoxsrQwom5pm7Y"
tip l4t14 ((201,1)::f4s0) 10 "QbAwAWVTSm8pZlMLiJSEoh2ErQswwgtiFkKLuaL0MzHj6KMRhBySOCIQ2EiGQSbMekPYkw3iitsgliWTiCU2a1kQUIfqPQ5j4wgSEMjI7mZiOJI2YhkZsjThJuJTM0zg"
tip l4t15 ((201,2)::f4s0) 10 "QaAzBGBF62VCDE0djEL0YhLJYU5dEIdUQhIgSfRJmWuEXSJI0LiIpXRZdHnmggKzhIQYwSbIJY+JhIjTtmZjCSkmdjljSBGpSEjFSVnQ8oxBUolGKYwxNMrIMKYjKJmmKJTTtA"
tip l4t16 ((204,1)::f4s0) 10 "QEMDaESB84JiEOyCSTEEyshCFRRQpEEEoWcxozEIjdl1R00mMZCOLMUxY81pSo0pxBTFoQWUk41kSEHEWWCAexwSHmHhIcxwkUPGCbKY4w7HMSYeYQYWxApCqkJECCoSiFOMTSECGFD2CYYExZhYkxTEHM7CAmYUYSYxhBjsYJOYjFM7FA"
tip l4t17 ((204,2)::f4s0) 10 "QEMDcEodOCgqU6dI0pzEJKZ0QplQgxHZilaciIP6kZsop4tcWIOISGHZ0LPKjWiSnGEOfEkmNLQxGFiBAJQkxoSEGGhIawkJFjziTMphww7KJCRhZisYNnSyoqMLLFBBsxDBFiRCEhsgoSOMY5hQ0SUayscJFmOysQMHGMMOYYxbEMS"
tip l4t18 ((207,1)::f4s0) 10 "QIwMYFkkieJlIaZWXVnlEFzjeIirblQTzknxJHJi4yjSFyFaIWdknZp0YSdbQIhDOEjBgSxokg8gkolEiyMQZjCjkJpFKVO85JminRWYpLmQgw84xmMWKKPMGBAwQYzIyiZhDjyMYYo"
tip l4t19 ((207,2)::f4s0) 10 "QbAtAV6VOKITRnIKJ2MmIS4TIVW4i4ROEKZaZLiHS7ucoWJIIlMYp+CUzQSQYFsQJQYM0ZDCtsxmCCIJdDGTRaR5RBKYJCjDGQxtDzDZUysowpomZGI2JOyGZiA"
tip l4t20 ((225,1)::f4s0) 10 "QIwMwFdq1SchaZHRlFCqkmaZiDePtMiSQvil2dFIY51rQuZSpSCzWcwpSSFRykogLRQVmEBISxQkg+MZkR0QrEtOYUaOmukJVWMKVHIMFGZFiEFyBIxIgjOJMYgSKxA9soSEmYwjMJEso"
tip l4t21 ((225,2)::f4s0) 10 "QaAuAWe4oQRUXzDChIQeEna24uIYYZkdhJ0lYhdFR5ZXQ1GR4JhLhJGOEkzhgwwxjDBDTbsg8gollvRYxKEFTj667giZkJbTbTs4wjYkolmIZBI4kwmyMjsrg"
theorem n4s0 : ¬Completion f4s0 11 :=
  split_sound (198,0) [(36,1),(36,2),(117,1),(117,2),(171,1),(171,2),(189,1),(189,2),(198,1),(198,2),(199,1),(199,2),(200,1),(200,2),(201,1),(201,2),(204,1),(204,2),(207,1),(207,2),(225,1),(225,2)] (by decide +kernel) (by decide +kernel) ⟨l4t0,l4t1,l4t2,l4t3,l4t4,l4t5,l4t6,l4t7,l4t8,l4t9,l4t10,l4t11,l4t12,l4t13,l4t14,l4t15,l4t16,l4t17,l4t18,l4t19,l4t20,l4t21,True.intro⟩
theorem special4 : ¬Possible (s4.get 292) := n4s0

end LeapsInBounds.Proofs.K362Lower16
end

-- Exact4B7
section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace LeapsInBounds.Proofs.K362Lower16

weightRow e4r280 s4 280 "QoG4GFBJDyBJh6JiYSiUa0aFWEkPYSIGGEmMgzQmymQ9DE0aCFCYlD7QmJTuMtiU0ZD7Qmyh5GhKJRkZDEZNA"
weightRow e4r281 s4 281 "SGgI6BChWCeBggzhiBgj4IYyAhI"
weightRow e4r282 s4 282 "SGgf4VgS4EWPgcoyBOgQoYgV4IY"
weightRow e4r283 s4 283 "QgCCB2muEoKoxGiUJtCbgqmtBKFWaEoyDC5k05ppoma0JQJ4xGiYm5rTjLmtOaaaJRriYVuZNCZpolGuJQ"
weightRow e4r284 s4 284 "QgHAGpDEMYlDEDlOJmRprhtDEMQlDEPbQIbgqu0MmQYQmZA8TiZpprRppppk4Vj0ErTibRoxNDJkEo"
weightRow e4r285 s4 285 "SGgJeDyDmCeC2DmCeBUjIeghgzg"
weightRow e4r286 s4 286 "RwcAcEaCFGQJEG7ua7gkmghRkFZrj04KrTmu4xDEFYM4VTTmu4m7mu4xDE4ShKaMhK4+aJmg"
weightRow e4r287 s4 287 "QoGgCRZm0Cdmhi5rTYEVGTYSY9hJNAqbQxDEa7bQVgqZoYbmTTjE0MYya27YYj02aZGQy4xDE"
weightRow e4r288 s4 288 "QgGoHBAhQlNgkmhVGmRoJJobQlND2JQVRrgkRpkZO49Gg/mQVRkaPQxO7uPTuEoSu4YjLmhJGQ"
weightRow e4r289 s4 289 "RwbgcJoVRkDaGIm7QJJoVRkFZoSg5uJtNDEJu5oyC2HolO4xOZO4yJtOaMhK7iY+a7uZDI"
weightRow e4r290 s4 290 "RARAYZoyHkCeMh6CGaGEMgQomPiYehKEppoYh6MgwmhKMjIVjLQbjI"
weightRow e4r291 s4 291 "QaAmgX3cpFQt3IMinZ40kgTZoxDDhI4fdyEdiySSjIpUeNJICgQZiShIrYSQkpjNj0ZNMhjmbIGyhI4w4yY4bQkhjOJQxsjMYxrQYMZGOYhimYlNGMZCRA"
theorem e4r292 : ¬Possible (s4.get 292) := special4
weightRow e4r293 s4 293 "SGgRoCQmgYISgzgqmgV4M4KoM4"
weightRow e4r294 s4 294 "RwZgTIegkjJkEpkMQxGmmRrh6DNNCbTQxGhKPTiY+0EoSQxCYbQxGQ+PTThKFbQYjEFbmThJBi"
weightRow e4r295 s4 295 "RwcA0hKJg/Q9OEkEo+0PmghgzTj27jE4SuPuPRpribhW4maGISQ+4+4Smu4yEprj4SiYmFUaMQ"
weightRow e4r296 s4 296 "RwYg0QSQJIM2FYmGIVRoEKMY9CYShKEruMtGmRkaGEaDOEkJuJj5k7QxOPmQIZpomEk4ma0"
weightRow e4r297 s4 297 "RwXgakDO0EmEo9BK7gVIxGRoxBhBJD4xOa0G4lAnQVTjLbiYSYmJTj5po+PmuJQSj7j4"
weightRow e4r298 s4 298 "SGgT4CEj4GmBFhKPgY4VhiFYEu"
weightRow e4r299 s4 299 "SGgaoGaMgkgYIMIyDmDCBvgqhW"
weightRow e4r300 s4 300 "QgGIEaJhtAkQJIISND004YQLUCFOZCUGIyJjI+5k0FYlNAnjyNBWMtCZrj00FYSTQ9NGTQyFU4"
weightRow e4r301 s4 301 "Q4HYEaJhtgzEBUgmGyCZmyGhVgwEBiYxjDyBVttGmj05mzCWZBggljIbQmJMEk4lj5jCbZmFWyD22PK4yZuJZma00Jmg"
weightRow e4r302 s4 302 "QoHgEZgkIDNNBKJQlDyDJrRoEVuFZk7YwoYQ+24xGbtua4YRpkHoYYVtCU4yZuZCU4VmY9D5rTmQ9O0a5o"
weightRow e4r303 s4 303 "QoHgCaTQeQVbYxNNmgSE0FU25rRrhi5om0MZrRpm0Jj04J0FW2FUMbQxu5pk22Pua4IU0ZNBKa5rjI"
weightRow e4r304 s4 304 "SGgJeDyDmBCgQoMIEuGIYgwgwgwg"
weightRow e4r305 s4 305 "QoHAGqDNtAtKa2ZO0MQEViU2JRkZNhVh5iZmMtO49GtGQyCdjGJbQlGmRoltNCUFWJjIm7jE2ZBWJuMY"
weightRow e4r306 s4 306 "SGg0gZoE6BLgnhWBUgb4+DOC2Pg"
weightRow e4r307 s4 307 "RwagT0G4J5rmhuMmQlDEBRiYYZo+JiYyJQmMTuEprmTg8Qm0PmmuMibhWJtGQ+JTQm4ViYya"
weightRow e4r308 s4 308 "QgHgE+BCQm0HoxCU4mMmuBCQm0JQxtBWPuMmiZprTuPQmZOMgkjEJTiZpolGmmtGj0JRk4yPtOG7j0Pg"
weightRow e4r309 s4 309 "QgHoNEDZAtRk4LUa5ppkZB5AkQxGmZka4J07mu4maZGQxDEJg8jEaa04lDLTiUGEZBKErua7uJibuJmQ"
weightRow e4r310 s4 310 "RQWAaoLZoNk5ppkBFj7ibtAzuMibjJoVuaDmPjLjJpo+FUMiZoSmmhK7j4"
weightRow e4r311 s4 311 "SGgT4EKD+BdgS4M4MILYP4PILY+"
weightRow e4r312 s4 312 "QgGIGqC1CYbjEJmYxgS0PY8jQyGEPmZo+4whmFZoyCdhW4lOMmibYyPiUJmmuG0MmmYmaaa"
weightRow e4r313 s4 313 "QgGoE9AQkJTgqQm2PmmuDxD7QlmY+FU0aMhVND20FZppkC1D24m4yaZDEJY9GiUMuPmhKMj5prg"
weightRow e4r314 s4 314 "QgHQGpgtmuG0EkZCU7mmgWruJhVhK2MTjLmmhJBK7QmCdGQVtOa7QlGRrhW5oVRkJtOJmmuJtO"
weightRow e4r315 s4 315 "QsHgGpgnZrmQbYSTQ+2a7g/RkGE2MQJ2PYyJTTmIMIPRkZCYKmFSuJtOMTRrtBVND4lNOJTTRrtGRkZCZoy"
weightRow e4r316 s4 316 "SGgT4HiAloeg5gng2j4IYJ4J4EK"
weightRow e4r317 s4 317 "QoHwE9gQkMIHoVQyZGtOBCI0FSDE0aMYVQmMmuJTZrQ9DEaZGghjJkPu0ZNDIxtO49GQlOJuaJtOMRm4ljLjI"
weightRow e4r318 s4 318 "QgGgCRQm0HkFU4mZGRoP5oVQxNuEkPtDISTiYlDGFUJQKkZhhOaaJQxhW5rmQYmTuMTuFZppo"
weightRow e4r319 s4 319 "QgHACRQNoVTTmu0D9B6Ju5mMYVQlO4lOJTQlCbQeTQJ4bu0ZNOMTRrtGTiUFUPQlO0a7mua4"

theorem exact4b7 (prev : UpTo (fun i => ¬Possible (s4.get i)) 280) :
    UpTo (fun i => ¬Possible (s4.get i)) 320 := span% prev e4r 280 40


end LeapsInBounds.Proofs.K362Lower16
end

-- Exact4B8
section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace LeapsInBounds.Proofs.K362Lower16

weightRow e4r320 s4 320 "RwagakCSMQYmjEEka4y4SQSRkDBDLuaG7mhiJtD7mmmjEG4mMuJtD0FUaaMQSj4lGiY+CGPu4"
weightRow e4r321 s4 321 "QoHoNGEiASI8rhKJQmPuJmuaFYYK4M7Rk5k4SRrQmFW4khk4SiU0CSJiWaJuJmuGE00MIEpm4ebiUJQSbRolNg"
weightRow e4r322 s4 322 "RwZg0hKCRAkQNo9uJmTuGISiYM0ZDEFU0PhWa0JuJtDImCFBKaZhKHpriUGLiZpolD0aFY+0Mg"
weightRow e4r323 s4 323 "QoHYGpgkY9BWJhgjYmZtgzQMJmZOJbhVghI7u7mmibtGuZNB5BJGTtOPbhtu7iU4SRoxNuMtibmYeY"
weightRow e4r324 s4 324 "RgXAJpNB5BW4xO4M00DBgnuaJuFbuPuGLgnQSQy4+4Vu5rQIU4IYma7uMjIm"
weightRow e4r325 s4 325 "SGgJeAgYMIMIMIMIJ5oPIEKDCMg"
weightRow e4r326 s4 326 "QgGINEG0BCZomC1ND7mmQKmJmgkj4ViUFZkJbQm2MQ+FbgqTibhVND00aZhW4+PQyPmQxj2MQ"
weightRow e4r327 s4 327 "QoHQNEDaCeZuZBuMiUaMZk0C1jGCpiWGEJQ9mtCWMZrTYSu49CYeQxGu2PiU4xuMQVYxjISTuJQlGQlDLQlCY"
weightRow e4r328 s4 328 "QgGwCRIJuHoVuFUa2Ccgm4JIxuFYlD7iUJZprRrtAkRoIYSRrQyJtCWMtGj0aJtAqu7Yy4xjE4"
weightRow e4r329 s4 329 "Rgcg0huG4LZoNrmmRpoeiYyCdO0MhWaMjIy7iY+5riYObuJhtGjJpoSiYm4maMibu4y7jLg"
weightRow e4r330 s4 330 "QgHINEDZAztBuEkPTtDLghQ9OCS02Pj0Eo9OJtND4maZOaEoIZk7iZpo9OJmQyEm4SYyMmQxjIlBK4m"
weightRow e4r331 s4 331 "QoHgE9BuC1NAtZk0GG2CFCWPTQJIm7uEk0PQ9iU0Ju5kMQSTj4J0PYlNj0Mua049GuJQxBK05k00aMiZoy4"
weightRow e4r332 s4 332 "RwYg0gXYmZhuEoStg/TgnTjGPQmJQVibThKaZDLuEoJ0MjI9ND5kaPmjJpoSjLRrQxBKJg"
weightRow e4r333 s4 333 "RwVAJFDGDNNjyAwQ9g2u0Mtj24btNDISjJoNiAqbQlGmThKEoYiYm00aMtDJka"
weightRow e4r334 s4 334 "RwbgakC2ZB6Eka0a7muCdmQMLuJhiaEkErTmu4yMhVAtu4mCdGiYVuJmtOa4SmmQSiZruMg"
weightRow e4r335 s4 335 "QgGgGpAnmTQIUMRk0aJua7gqQM0PQVTQlDEErTjEaZCZpkMYMG5pmJmQbRk4KkPQlDE7mjI9OJg"
weightRow e4r336 s4 336 "QgG4CRQxh6MQmEkaa0CFDGCpGQyPjImMj7TjJoVTiUZOCRGQya0ZOGEaa4VmbmjLQmaaaaZDI9DI"
weightRow e4r337 s4 337 "QgHQCRQmC2JtCZpk5kCdGgqYy5o9GQlD0PuJua7iYy0PQKpprRkJTmj4y7uPRkJuJjIlNjEEomaa"
weightRow e4r338 s4 338 "QgGgCath5DEJTj5k7gkZoMIxuEkJuZjISuJu0FZpmMQLYxD0ZhVDLYVRoyJuPtOJiYxOa4lA"
weightRow e4r339 s4 339 "QoHoCLRmDCZBhiW7QJEZgzQlNNGTmtD05rQVtGTTjEPRkMQMEJTbiWaFU2Ju2ZDEHk0Mu4+5pk5pkMu04"
weightRow e4r340 s4 340 "QgGYH+ZiYyaCSMmmtOJQEKZAtY9GmQ9GQlmQSj0ZDIyCpDEMTtGu0MQxjJoIZolGRruFUZGj4"
weightRow e4r341 s4 341 "SHgJ2DOPgWoP7gkhWBUgnjIIYEWCq"
weightRow e4r342 s4 342 "RwagIVBJGhtDISRk7mmh5AkjEHk4mGLiZolGRkMRoyEolB60Jhi7Qm4STj0ZCZpppobThi7iY"
weightRow e4r343 s4 343 "RwbgIVBJGhWZDIyaZDECFAkQ+FUMmQ+4y7mQ+0PtBWEoxBi0FYy04maPTiZk7iZomJmibuEprg"
weightRow e4r344 s4 344 "RQZgf5oyaG4mFZoyaCG4IbgkuPj5oyFZpoyEpoyaHriYSmuHomJj5poyJj7mibhKaMg"
weightRow e4r345 s4 345 "RQaAf5oya4YhKMmjJoIYJI+Eo+4VjJoyJmj7hKEppoYuFYy7j4yaJuaPhKJjJpoyEpoy"
weightRow e4r346 s4 346 "RgbAf4SjEG4YRppkaJhiCSPQSuaJuEpoyMjIma4VmmmjIYThWMTuPj5oyEruMuJjLuMu4"
weightRow e4r347 s4 347 "RwZgJdGQVmuJQxBiZA/RkHk5olGQYuJj5ru5obRoyGEaCS05rTh5GRkJj5poxGhua4+a"
weightRow e4r348 s4 348 "QgGoCFQya0GIShJibiUGIKrQlBVj0JQVmmiUPtCU5k0FYyJhVmtAhYSQ+JmtCZkZGRoJ0JuaaaPTg"
weightRow e4r349 s4 349 "Rwbgf4SmTRoSiYlDEEpoEWZBua4lAhRolDJprRkJhKaaJhWZAkTQm0EomaJuaZDJoYiYxGmj4maa"
weightRow e4r350 s4 350 "RwaAJFCU4bh6MmRrhKCq0JhW4lCUMQyPmuMQy5k4mMgqQlAhTj7j5kJTjImPQSj4mJmmu0Eo"
weightRow e4r351 s4 351 "RgYgf4SjEG4YRpppkG4LU4emQmPQyMjJprmiZomEoJEJiYYmiUFZrmuaaCGJmj5po+a"
weightRow e4r352 s4 352 "RwYAf0EoxBuGEEpka4PEZB5GTmTQJ4VtGiYmEruCRmQJE7iYSiUMmRkCG0MiZprTmhiMg"
weightRow e4r353 s4 353 "SGgNaaBjiYIYP4M4JIJ4E6CGPg"
weightRow e4r354 s4 354 "SGgf4PIIYFeGIEWCGBLgngzgXYeg"
weightRow e4r355 s4 355 "QoGYCLjyNgnQSKZtDJoPLYkg9BJiU2FYluFbTQm0aMQxgwTKCFjJk5o9CUa2PQ9hK07Q9OZDEFU0"
weightRow e4r356 s4 356 "Q4GQH8oeMCdDDjLOPK4PCGhWPIzGiYSKZNBhMjKZCSMoJE0CFgkIZGTIMYYtNsoYTQ8olOJRjGZmZGmjG"
weightRow e4r357 s4 357 "SGgJGDOCqD+DOBIgzhuDmDmMhi"
weightRow e4r358 s4 358 "Q4F4CFIEiGIFZowwxDyNGmOBmjyGIJTYlGM4SKMMyOJQwjYliUCEpmMQw4whmHiCSjEJQliWZhJBiG2aZA"
weightRow e4r359 s4 359 "QgHYH+ZDJk2GImJQyPua0BjmtCYmZGRkMQYu7TmmiUaZOJQeRmMjIxmQbmua5rmmmmQbj4mZCbhK"

theorem exact4b8 (prev : UpTo (fun i => ¬Possible (s4.get i)) 320) :
    UpTo (fun i => ¬Possible (s4.get i)) 360 := span% prev e4r 320 40


end LeapsInBounds.Proofs.K362Lower16
end

-- Exact4B9
section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace LeapsInBounds.Proofs.K362Lower16

weightRow e4r360 s4 360 "QgHwH9BJDEDNGQxGRrQSYSYObiZrmmmTmibj0a4xOJQyMRoeRk4mGE0HrRolOMmu4y4lDLmQm4yaaaa4"
weightRow e4r361 s4 361 "SGgJqDyaDmBUg/gzgkgngQoLY+"
weightRow e4r362 s4 362 "QoGgCaTKG4YRiDEZu4GC0ZNGuaYowjghTmYlNuJQy5rQeIZjCDEMRmHoSQ9tNOJTuPQxCYbiUJg"
weightRow e4r363 s4 363 "SHgJ2DOPg2gzghgRYKoJIMIP7gkhW"
weightRow e4r364 s4 364 "RwSAJpthuGEZmTYGlj05rmYbtBVjGEpkGGCRDIxDJmBCTTRmHk0JmtDI"
weightRow e4r365 s4 365 "SGgIuBFhiCGBmh6EoVgZoyC2AgY"
weightRow e4r366 s4 366 "Q4HICLZig/YxNswxhsoYYLSMg8rKEpoSTQmzthVGjLbuEihswYRmZj2MiWPQmY7uaZjCjE0227iW2ZGQmJmjG"
weightRow e4r367 s4 367 "Q4GwCLMYgMyjDDLYkjbYFohiBJDymMZCYVbtNmuMYltNmKJth4xijIyMIYoViY849mYyMQy05k7QlGQeTmQ"
weightRow e4r368 s4 368 "QbAyA1VCOIVJ2nYtUF1S4X4jhTi1Q0oxE5fKCJUIVB1UCUQJIzDyOYrIzGI2YzMEk07K07KZmTIY5imEMxkHOQQT2MilQTIFTCSOzNmM2ZmTIJQmyhuMI20YhmZDCGbTM2"
weightRow e4r369 s4 369 "SGgTIEKCSHoEWHoJIEKBLj4HiBUg"
weightRow e4r370 s4 370 "SGgRoJIHKCSAkIyDmBahKDOCqa"
weightRow e4r371 s4 371 "QoGYNISgkYMyAnQ+yCUZtBthJjEEolMgyMmh5GIG7mTtmQSQyZg8u22MTth5mh5GjGPTRkZmYVQlCY"
weightRow e4r372 s4 372 "QoCIDRBKCRAkj00EoSj20PbQJEFU4xtOa0GE4IU4+4xtOa07ThKa5rh6JQmZGtOJTZpoSZiDGGLTjI9O2a5mEomJQ+"
weightRow e4r373 s4 373 "QoH4E9gS20HkFU0MTTYyEmEkPTQ+7miWPuCFOPYSTTRprj07QxGhhBJGRm49GTQ9GmTTRkGE04eTTtCbTQyJQm"
weightRow e4r374 s4 374 "RARgT4Eu4ehW4y7g8uPuMhW4IbghuMu4egkhKPh6JjIJ4MLghg"
weightRow e4r375 s4 375 "SGgTIEKCSHoEKCeFYF2CGCeBggIS"
weightRow e4r376 s4 376 "RgUg0hJAkgkQShKEoSQ9AniUHka0PQMIJGa4maGEFYbj00JhW0Ek0Jh5OCSa0ZhKHo"
weightRow e4r377 s4 377 "RwZgRolA/Q9BWJQlD4SuG4YQYRruEoKk4IUa05rQbQJ4lCZka4+Jj5k7uJhhBK4+JiUErj7Q"
weightRow e4r378 s4 378 "SGgT4CEgQoeh6Bdghg/gwgRYIYKo"
weightRow e4r379 s4 379 "RwdgT4EtNB6FU0MTuHoVTQVibuPTQKk0a4VibuZNGuDlBK7muMibuMu5rmuGLh6Ju5rh67g"
weightRow e4r380 s4 380 "QoHoNGG4bYM24bhJiZm7ZruCeMRkaZGZkMQyZAkYxDEaZGYxDGMRkDAjtGuMQxGQlOyCbgnbmu0PRkZCbiU24"
weightRow e4r381 s4 381 "QgHQNINoM7QM7RkaaJQbRmPuMTiZpkPuDNOMTQy4VTjEZAnRkZCUaaaZD0ZCUaCG5kaMu5omJmRomEo"
weightRow e4r382 s4 382 "TDICgg2jIM4+Fbj4+BLuCeDmPhW4+PghjIeuJjI"
weightRow e4r383 s4 383 "SGgaoF2GIEWBXgtgwgVIVgQomDC"
weightRow e4r384 s4 384 "Q4GoE9ASyMgeQVIyiUZGOCooSIMQm0ZmMEmDZOJQlNmYYTsxkMgnYwzIZGI7QljEMK2YgejCu4wjsglCYwgYbg"
weightRow e4r385 s4 385 "QgHIE9AQom2HoyJtj0ZA5Rpk7RpoYRkHkEoxO0aaZB64M5kZCZruaaJmRka4eiYxCbuaaaJjEMQSg"
weightRow e4r386 s4 386 "RwagT4EKJtB6MiU4VYmG0ZD04xNBVD04Ibj49ND7uHpomHppolDLTj5polB6JiYStOaPiYbmg"
weightRow e4r387 s4 387 "SGgJeDyBFhiGIGCDCCeaDyBCgwg"
weightRow e4r388 s4 388 "QgHAE9ASLQIUEk4+4yCphVjE7j2C1DISbibQmMQeuCpuaZCbibuMTibYIZpk5om4m7mRpprmQxA"
weightRow e4r389 s4 389 "QoHQCRQxAqYxD5mZNhtmYxD7TQxOZjGDNND07QxOaJTjGZAzQwhk4m2JYxmmZrh5NBK0JTQliU4yZOJmTg"
weightRow e4r390 s4 390 "QgGwE+BCiYIYxCYyZGRk4bQxGY+7iUEkZAniYVu4lGuCFiYKmMTQ+PuZjE0aHkMTiZo9OJiU4m4VQ"
weightRow e4r391 s4 391 "QgHIE+BCQlNB6MQlNj5kCpGhi5rTiUaC2MhK7mtOJiUPmRpoIUZGmTuMuMiUMTQVj04Sibj5kPjIxA"
weightRow e4r392 s4 392 "QgHQCLmQMEaFUaa7QeYSRkJtNCYYRkC1OZCU7iUFU0aMQxAhRpkZO4lu4mMTuaZBKHk7ibtiY+JmQVg"
weightRow e4r393 s4 393 "RgXAJGDaFU4m7h5DEa4+Pj0a4No+4yCe5ruCeJtOMibuMiU7ghQxBWJu0ZDE"
weightRow e4r394 s4 394 "QgHoCLmQMJoYbmRoeYxCbiUaZCYxCU4LYlCUaaJj0JRkEoIUaMu4m7iYxGmu4+0PhK4lO5rmuErjJka"
weightRow e4r395 s4 395 "QkHwCLmQMEaFWZgwZmFbiU04lmYLYyFU5rtGjIVibuHomJtOMiU04yJu0ZDEPRru5oxCbtGu5k7iYy"
weightRow e4r396 s4 396 "RwZg0QSRoGaJhVDLiZkCSaJtCZk4SRkEkDyaZOMQlGmQm4bYlDE5omJQyPiU0JQSjEDCMmjIya"
weightRow e4r397 s4 397 "QoG4E+GyAkYJISjyNCZm24YQliZimQ9uCGEkDmZNCUZGmiUJQOUZGQxmTRo8jTjG0Erj4SRpm0JhJGTYmMg"
weightRow e4r398 s4 398 "RwbA0QSQHWGLiZkaGISmmQSQeQSQOU4m0aPu4mZAhiYmZO4VmtjJrtOJuFU4eua7mjI+4Sg"
weightRow e4r399 s4 399 "SGgT4CTg2gzgV4J4LYIYPIJ4IYKo"

theorem exact4b9 (prev : UpTo (fun i => ¬Possible (s4.get i)) 360) :
    UpTo (fun i => ¬Possible (s4.get i)) 400 := span% prev e4r 360 40


end LeapsInBounds.Proofs.K362Lower16
end

-- Exact4B10
section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace LeapsInBounds.Proofs.K362Lower16

weightRow e4r400 s4 400 "RwcALuGEMu5rhWEppk4+0GE49NA5ibiZruaMiYeQSQy4+a7j7mtGuGE0CS7u4m7Q+7g"
weightRow e4r401 s4 401 "RwaA0huG0DNAwQma7QyHolNhVD04lj4egnTiUaJmiUaEoKk0PmRomaZO4mFUJuFY+5oYhK5oy"
weightRow e4r402 s4 402 "Q4GYNEDZA2OCdmKyhhNGgkj7EGO0PjCDygQiCU0yGKMKEk4NrYyMiSttjCCbTYVbKPY9CZjGbj4+YjQlCU"
weightRow e4r403 s4 403 "QoGgE9BtgwYIYSIJYmyCYIUJK0JjGPQeYYYKk2JtGmmYmZNg5tmmiUaMbQm2MQYRkyAhIJu5kMmtGjE"
weightRow e4r404 s4 404 "Q4GICdMCoolOFTmTYLTttCSsg9CThK4YYJ2MmMyNCUJQxgzQwjQbbTKYgwzYVRitB5DGa20JiSDytCU0"
weightRow e4r405 s4 405 "QgGIE+BLQIYyJTYmZGYKkMTY9DEaFZkFYJ07YyJQxBKC2ZGmY9GQxCUZGTuPibRkCFCbiUCGJmg"
weightRow e4r406 s4 406 "QoHIE9AS02HkMYlND0JuHmYhkJjI+4lj02GGCpOEriYm7I4NkMIa0a7QlOJRih6ZOa0EomyOaMQ9GTj0"
weightRow e4r407 s4 407 "QoHgNGAmZrRkMRmCRNNibiUaFWZh5Atu5mZjEJu5iCYKka02JQxNOZO4lNNmtOErmYShWJtGmuMiUPtA"
weightRow e4r408 s4 408 "QgG4NEBdQNprmQm0aZAnTYxCUZBtAS7iU05pkaJmuJgwTjEJuJTtDE5rtD5rQVhJOJmmjEPQ+4"
weightRow e4r409 s4 409 "QoGwE9geEJTYmZmRrQbmQxiZk0GGMQYYME0aZGQmMTiWZAnmYy2ZGTtGj0Em2MtBtNhJOJiU4yMRo+"
weightRow e4r410 s4 410 "RwaAT0BCg2Qm0JmmiUG5maa5om0aFUZgSIxDIyJtGgtmjLQy7mj0MuaPRkJQeu4SjLhKa4"
weightRow e4r411 s4 411 "RwcAJGCqMibQ+a04JIy7iUZBWZBu0DC5kaZD5priYJ0aMRoy0a7iUPuPuZCYyFU4mJuMjJpo"
weightRow e4r412 s4 412 "RwZAMFGQVtOa7gktOJQYRk4SmhJgtu5ru5rjEFYJ2a7QmMRkFbtCYVQemiYejI+MRo"
weightRow e4r413 s4 413 "QgGgCRYMEHk0aZAnbjGPmTRoyZNARYy7ibbmuHobmtD0MiU0PiU7mYm2HrjE04xBKPjLmg"
weightRow e4r414 s4 414 "QoHACRQMJkFWMTbQeZkMTTj2JtD2JThIgLSGmQm49NuEoJyCU0a4whkaPY+0ZCbYIU4m7Q+5iD0aPTmg"
weightRow e4r415 s4 415 "RgdAIuaDCaGIm7gkuJu4maFUaEoyC24m7hW7mjIJ4mJu4yJu4yJu5oyPuJhWJu5omEppom"
weightRow e4r416 s4 416 "Q4GYCLQ9tAnIMIZGbYwoeMyghZiiYEtjDiUyiYYZiuZtCYIbiSjCGiStmRkJKPKHo9MpkaYpk4xjEZu4VQ"
weightRow e4r417 s4 417 "Q4CABPQPyDGCFCWMIPIMIGCGICRtNGI00DwjRmFU02ZNMhiNmQVmtB6ayiSjIxmmu04mMKJbZmFUaYpkJu2ZGuaZGRimjG"
weightRow e4r418 s4 418 "RgRgJ1g5Zk0CpNiUHkaPg5RkEpk4SjEMg8QYjLTuZB6FUCGMZrhWEk0"
weightRow e4r419 s4 419 "SHgJqDyaDCCeBOghj4FeCqJghg/gzg"
weightRow e4r420 s4 420 "SGgJGAlpoJIFeDOG4OYOYyGIIY"
weightRow e4r421 s4 421 "QoGICRQMyDEMQxNMgVRiBhGiUJbhIgP0PTRpiD0aJtj4bQJGZO4lNBIgeTj0ZGTQlNGQ+JIaMQma"
weightRow e4r422 s4 422 "SGgJGDOCqFYOYEWGICBmgzgSIM4"
weightRow e4r423 s4 423 "SHgIuBFhiCGCeBdhKFYGaMh6Pg8gRY"
weightRow e4r424 s4 424 "Q4GICymuJjCmKYpmZtOGzDIwgwxmHmEiGKDNMjbTQm7KHoJ22JIMZkaysxobOPIZiWyD00EjD0aEk"
weightRow e4r425 s4 425 "QgGQH9BJAhh5GQltAhRmMQyMZobYSYPIxOJmmQyMQemTiYSmTjEEpriZolmRoxBWaMmmjIyZGQ"
weightRow e4r426 s4 426 "Q4HoE9AaUGCGIZGIYglhJmbIJhKYjIJhggSIMKDAjTjCGbRpkMRkHmEmMZkMmIYo8jQmZMhmMTRolND0Yhpk2yGhK004mZA"
weightRow e4r427 s4 427 "RwcAf0EkCdBiaaaa5oSiUJjJolOG4SiZmDBO7mu7hWaCSa4mGLibhK0ZCbQyJtAniYlGj4Sua"
weightRow e4r428 s4 428 "RwcAf0EkCeGJkaaZO4VmjIxDJkG7Q+0aDaa7mmiYy4J0a4lDJpruJtD7Rom0GIM4yMuJmu4"
weightRow e4r429 s4 429 "Q4GoCLYEUpiGM00MthgrMJYYTiSjyhtNg5TKPK5oxBJMgIbiSjGZiUyGRmJKEkZCSjEMRmFUyNGIaZDEMRo9O"
weightRow e4r430 s4 430 "QSBuAuIyMMY5isQ4mHijBAwgwhiBU4YIyGEAzbIymKGCGmjDgksgk4wgxu5ittiSD7Y8gw5jiSBWyNCWZhIhpowjTtg"
weightRow e4r431 s4 431 "RwbAMSMj05rThWaMjIYmtD0HkZAnQm7iUZB5OaFZkMQxGmu4mMRkFU7RruCS7mu4JLmmg"
weightRow e4r432 s4 432 "Q4F4CRODNjEPI2ZGOGxAwgSjEZMgSYISgtbZmMQSK2FWG2YgxDEPYkjMEm2PIZuZmKCQhm0PQmEiGTuJQ"
weightRow e4r433 s4 433 "SGgJGDOCqFYOYOYJIIYGCaCSBXg"
weightRow e4r434 s4 434 "QoGIDEYxjEaZmQVKZDIxmiUMQJGZjIJ0ZDGFYxhhBJmYeRk2MTiSGQVmZmZDIxhJBK0aMtO4xGu"
weightRow e4r435 s4 435 "QoGgCLYOUMY9tCU4bjGEmZjyAkbQSYJE000a0aJYmJgqIZjISmTQxDJm4+JQm2a4+Mu4mGEa0PIMQ"
weightRow e4r436 s4 436 "RwbgItGQM4yMuJTtBVGQxDIyaFZk49ODa7jI+ZGRkCqaMQyPQm04ma49D0ZGjISTtCYIYma7u"
weightRow e4r437 s4 437 "QSBsAsiGIMKMMMOYoISmIyCSjEZmK02azAzRjhI4bO5okjTKJhJghZjjCDJkZNtmKyuErZiDxJkyjCCSBUjgkRrY+"
weightRow e4r438 s4 438 "Q4GwCyRijIxjDmKCFCSCUMZom2ZO2CoxiuC2aJK2Zj0MI0aG2ZjEEkZtiW049mbYlGYmYxiDChhOYglOG49g"
weightRow e4r439 s4 439 "Q4GgCyIEiDGMIYoJyh4hkaYrIC0gkrIPbKGyGTmtmmIMQKiGIMKEiGTIMI48rZk5myhJmTQlBKZOZCUCGaZtA"

theorem exact4b10 (prev : UpTo (fun i => ¬Possible (s4.get i)) 400) :
    UpTo (fun i => ¬Possible (s4.get i)) 440 := span% prev e4r 400 40


end LeapsInBounds.Proofs.K362Lower16
end

-- Exact4B11
section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace LeapsInBounds.Proofs.K362Lower16

weightRow e4r440 s4 440 "Q4CMBc65VQL1QIpFR0MjJp1QUVJUEyhJCWMbICFsgSIYgeICEglmRk0MTQeYlDJma0JZomPbmuaMIYgm0Em2EruZGRpkJmtNA"
weightRow e4r441 s4 441 "QoGoCyRmMjEMZiAzYxj0JTTQIW0ZhK4kgSmhVGmZmFUaFUEkMRka7mTTQlmTYVtGmRmHrbiWCG4yJg"
weightRow e4r442 s4 442 "QSB8AsjmQw4xjDmOCEpjDCjDDCmMFSGKyjyMpiAzQxhhGIZDIeZitCWMIZmIyNmI04lMjTTtuZNO0Zu2ZuayAkthspoy2yA"
weightRow e4r443 s4 443 "RgYg0hKZB6CRDEGEZDEMjJoIZoy0MgkQyCeJhuErg/jJpo+JibjJo+4YiY+MjLhW4m5rg"
weightRow e4r444 s4 444 "RwZA0QSgkYJI9BVBKPhJB6EppkEk4VmRkHpm4IU49OJg5hi7uMmmtDJkaMQYQShtNGuMTjJo"
weightRow e4r445 s4 445 "RwaAT0BOQeQYQyaHoStDLiZk4VTibu0EomJhVGhK5oOUEo+0MtCYyPThWJRk0G7uaa7tBW"
weightRow e4r446 s4 446 "QgGgCaTQM00PTQehK00a4JyOMiY+5olOGE2PTgQkJiU4maMTZrQ+JTiUPibuG5pk0a4YTg"
weightRow e4r447 s4 447 "QgHQNGDZgtRoMJkJZmDBO0a4yZBVO0JThWaPuEpoViYEi04mMu4lOJu4lBW5oya0ZCU05rhW07g"
weightRow e4r448 s4 448 "QgGwNEDZAtTQM00EkDNOaaJZkGLibQVTQlDEEmZBJDEBLTQm0JuJu4xNGmQIUaaJibibuaaZCZkMQ"
weightRow e4r449 s4 449 "SGgJGCqBdhiCSCGCSAgYMIJ4M4Ko"
weightRow e4r450 s4 450 "QoCCBPYEKJQIUMiUEmZgkRmaZOaJTRo9mmTmj0ZCUPhJNGjGPgRUaZNGRk00JjEaZNGQVtGuJTiZk00JibiU4m5kJg"
weightRow e4r451 s4 451 "QoHoCRQlMgKkJTYmYgMEaZtNCUZBVGmbThi5m4bRkEm0BLmjE005rYlOMQxNO4y5omMTmibYm4mMTmmjG"
weightRow e4r452 s4 452 "Q4HYCLIYoMCmICFmYemIZGbIGEZspk2yDGJRk2CRhVmTKEmaD9GmTM4krK5omazNGu0ZDCB620JmKayu4liUaEig"
weightRow e4r453 s4 453 "QoG4DiZk2CpNGTTQ9GTQ9NGTTRmMQeuEmZNBi4PJm2Phi7IZOPZkMQ9mtO0aMQm5m5rTZk4eg"
weightRow e4r454 s4 454 "SGgMGCqCGBUgwj4HWMh6DmCeFY"
weightRow e4r455 s4 455 "QgGICLZkDBGYE5CU7iUZhiJtNGYxgtZkBghK00MTmTuMYm7mQxD4ya4m4m00aaa4xDE"
weightRow e4r456 s4 456 "QoGYH+HiA5IYjICptiYSRmMY+EprtNjLiZkErZmHkDyMjGZGmRmZCY9tCbuEkZtD4m02MTTRk"
weightRow e4r457 s4 457 "QoFQCLIYgMyDCBghiBVmIMQxBhCZpkFW05k00C25oEtGYYmZrQxBVh5mQxjCDJmFWYgIUZg"
weightRow e4r458 s4 458 "Q4GgDEOMIEkYrIGJjDGEijCmTYSso8priW4VbhIhrYIUC2ZDEEkJK4maYoYQmYxpiGmmK4wjTshmPQwweQ"
weightRow e4r459 s4 459 "QoHACLZiAzYxj2MYYZkMjEaJQxmRmZhJD2ZmmjI9DEJhiC1GQyMjG7ZruCEg9mYyJmiW7ZruJmmmtOGE"
weightRow e4r460 s4 460 "SGgJGDOCqD+CSPgSIE6ByjIYghg"
weightRow e4r461 s4 461 "QoGoCyZiDIxjGYgIZkyCYxjG02ZBhiUJtNCU0JZrg5IDaa4ljJoVbYxmbTjJkMRiOCSMmRo9D7u4"
weightRow e4r462 s4 462 "Q4HICyKEijCBIgIWJQkgxGiU0JIyD0ZsglGQkhiGYwoM2PhK4eTYVZmZNMpmErTZm0ZtmmZpm2JhiPQSTtOJYlGI"
weightRow e4r463 s4 463 "QSBuAuBIYOMMY4J0GDGIZmmOyhIrRmymTjDGKYzZrQM0HmJhUpkzCWMjCtOJbKPKJIJKZCTGKZjChhso8jQxOZtCUa"
weightRow e4r464 s4 464 "Q4GQC4MMMMYxGKCcgxDJiCStDGJjziW2ZBKMOCq2CorQbTYmMIPTKYhmJI07IZDyNGMMYmFY+Mj2a7KEk"
weightRow e4r465 s4 465 "Q4GwDEMMKMZiAzYwg8wm22JIYrhVOYrspm5rgqhu2ayh4hmCdNGI0yDEa005pkJI0yGMMYSZkyD7ZmJg"
weightRow e4r466 s4 466 "QgGICyRkMQxDEZAhRkMQxDEZBhDEGEZGQxBKa4+5oPEZOJQxGmTtGu4lGTQ9NGQMJrj7mg"
weightRow e4r467 s4 467 "RwdgEemuPTmQVmuJQxDLuZNBVNGibTibQmaHk5rmmmTmibiU4m7jLTQSibQbtGmiZrhK5k"
weightRow e4r468 s4 468 "Q4HoBGCGTRkMRkyBIhk0ZMhkEk0ZCZiD0ZMglGQlGIYowgeiUJtDCDEa20yDE4y00EkYhkZmIaMZmYjQlO0YhpiNiY"
weightRow e4r469 s4 469 "QgHIBFYyZCUMQ+MmTIHppkZDEMQyaZGQlGQME7RruJtOa04lO0a7mhiaaZGQm05rTiZpkZGg"
weightRow e4r470 s4 470 "Q4G4BEij7YlDyNiSD02ZBgzI7tBWPK2Yhk0JiUMMC1tMglmmTK7mIMbsolmhsglNGRmJI225kPuZmYSI"
weightRow e4r471 s4 471 "RQI4K5oSibhKa4mMjJpoYjJruMjLiYYmjIyaa7hiMgkhKaaaa4mGJoyaEriZpomPmmjJoyaaErj5om4yEpppoy"
weightRow e4r472 s4 472 "TDIGqFYyaCGPhKFYIYYj7gbIyaCGCGFYSgnj7h6Bgg"
weightRow e4r473 s4 473 "TDIGGEoKoM5o+4bhKCdAb7ghuBFuPuCG4emh5BW"
weightRow e4r474 s4 474 "TDQNISg8jIyCqaGIKoKpoegkh6aCqCqGJoKoyMg8hKDNA"
weightRow e4r475 s4 475 "RwJQK0ZBKMhJGQJLua4VjJrtCbibu4yEkZAnuJuDyHribiYIbibhKMmuJuMu7mmmu4m5oeu5ruJmuaMuJu4eg"
weightRow e4r476 s4 476 "QgCCCuJhJCUEomJQIU7RoKk00ZDIyFYmJQIU7RomDaCFO0ZB5O0aaGImJmu5oyGJruaHrTRkZBJDJk05poSmmu"
weightRow e4r477 s4 477 "RwcgrQJISQLZrtAhiZrtOMmRrhVAzu7QP4emmtCYYQ+CSJmTu4xOMhK7uJhu4y4y7iZpoyEk"
weightRow e4r478 s4 478 "RARARomBCjIViYy5rgYLmuDy4IYya4EKJjIyCq5rmuBvRpo"
weightRow e4r479 s4 479 "QkCYAi000a00CS7mTTQm7mu4P07RrTQFpO5k7gku5ruCRNNGTTibua7ibTRrTQJLua7ibua7ibua7mjIy"

theorem exact4b11 (prev : UpTo (fun i => ¬Possible (s4.get i)) 440) :
    UpTo (fun i => ¬Possible (s4.get i)) 480 := span% prev e4r 440 40


end LeapsInBounds.Proofs.K362Lower16
end

-- Exact4B12
section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace LeapsInBounds.Proofs.K362Lower16

weightRow e4r480 s4 480 "RgdA0g2hiJu4m7ghu4m7iYmCSGIm7ibuGIP7uJu4IYmC27ibuJiY+7ibuCGJhWJj4mG7tA"
weightRow e4r481 s4 481 "Q4HYCXbbsoJCibTKJtshkZAQmJbbYF2JI5jB5mmRk2DBMjshiNCW04wom7bh5jG024lGKJI0aYhm2ZGua4"
weightRow e4r482 s4 482 "QkHANEDaFY+4lNNAktCUZGmmRkHoVQ9OJu0FYEVNCU7QemTuJQM7I5rQlGhhu2HmMIEiDEaZCU4mZD0"
weightRow e4r483 s4 483 "QgCABPg8ttDIemtNGuPuMQP07mTQEuErTQm4ShK7muCGa7mtOJQxOMu0JThKFbQm4m7mu4m4m7mQ"
weightRow e4r484 s4 484 "RQbAdoYua7gnua7jIm7gqhi5ruPgTrmu4IYyDC5ruMibuMua7ghjIVibuaMj4y"
weightRow e4r485 s4 485 "QoCCDSDZDEFWZGTRkCFGRk0ZiYm7h5DEFWZGTRkMgS0ZmTRkHribuCdGRk0ZmuJu4lGZk0ZB6Mu49D0ZDEPmRrTTQ"
weightRow e4r486 s4 486 "RQWgxuPuG5oyMjIJISjIYmQYmjIyMmgabjIIbgkhKaMuJhuJgnQmCSa7mmiY+Jg"
weightRow e4r487 s4 487 "RwSArQmEolAkYbYPJk2PbRoYYlgJZmYxNBVGQPJm0PTZoVTTRkZhhghgkYJG"
weightRow e4r488 s4 488 "RwYgrQmEobhKPQSQJ4VRom0aG4Sj2EkBsTtOJThVODCErmibmuFU7TiU4VTh5D4SmjJoxg"
weightRow e4r489 s4 489 "QgHINISg5bQ9NB5CYm7QVRprQM00PbQGlOZOZNBi0aCFCUJu0FUMuPTmtGTj4lNAhibmmmQxOPu4"
weightRow e4r490 s4 490 "Q4GwE9gtIYjQkoSQbZitNGZkJRjiWDMpiDIwpkBXK02JTIFUaMIMQIZm7KJbQkrbKFSGZmythWEkG4krjLjGMhJg"
weightRow e4r491 s4 491 "RwXgT4bQYQlBKCdNCbua00CpBhCUEoFpGiUaPQmJj4Kk0Ju5rTQVRolGj0JiY9DIxhiG4y"
weightRow e4r492 s4 492 "QoCUCDhNDeNR+Xh+5pOSPuG4m4xCYxNDeXjYSuaJn57k4vgSUJtOFU0PQ9B6JTjEJjLQ+JTtBVND0PQyJu5mMY9jG"
weightRow e4r493 s4 493 "RQUgT4bjEJQegniZrmTgtjEJQegXbQy4eg8iZrmu4bjLh6EribuEoxAhmg"
weightRow e4r494 s4 494 "SGg0gaYEKDmFYKoG+BpjIGa4J4"
weightRow e4r495 s4 495 "RQUg0gSEaJZoKoyJQ+JuDOZCZmBmtOaGImDma0G4y4maJThK4KpoViYeTu"
weightRow e4r496 s4 496 "QoGQNCgQka0EmDND4lOJTbQKkZOEmG4E5NGTthVNiUMQMI9CU0JbTjG0a00FW0JQxBK00MRmMYSQ"
weightRow e4r497 s4 497 "Q4FgNCBtBsgwQMQkwwgOU00JQlGIHkMIMQkwxAYCDIk48wmErICogVIMMMTIYgwhkC1BJmIJKMmTZmPMPQ"
weightRow e4r498 s4 498 "Rwag0huG0MiYSRoKkEk5k0MmhuMiYSRkFYEtGmuaMuaJg5jJk5k0MjEaa5o+aJj4SiZpkPhhGg"
weightRow e4r499 s4 499 "RwaA0gQkJTiWaCqaaZCYm5rgtQlOJRkG4Euaa04SiZoM5oxCYm5rjJprThKJmghQyJQ+GEJQ"
weightRow e4r500 s4 500 "SGgYYOYPJoOYKoCcgS4EKMghj4"
weightRow e4r501 s4 501 "Q4HAGpBUg9uMKFWaMhIxkYprTh4oVhIgwoGkokgVRkYpom0CQgw5kZGmK248gmYoYmKZGibQyyO02ZMjj0aMTY"
weightRow e4r502 s4 502 "SGgZ4MILYJ4Yg8ge4FqPgzgS4Ko"
weightRow e4r503 s4 503 "Q4GoGFiWJMHimmIFUZOJhJGtNGbThUokglh4ppjOBsQSIMKYo+FUEkEiGK2HkZCYSQwhkaMYwolMpmyGZpm49A"
weightRow e4r504 s4 504 "QkFQGEwNkyNB5CWMQxtD0FUDCZNMgGliUJhJjLQJCiUMjGZmhWJQliUEpoeTIPmjyCYxCY"
weightRow e4r505 s4 505 "QgGQCLmmTZoSRmMQxGmtD4P0aZtmgXbRkJQ9DLiYeRkMQxGmTj4+0ZCWPQyMQYQ+Mj0JtOMQ"
weightRow e4r506 s4 506 "Q4HAE9A8bbZiNNBVmQwoxj0JsjID9u2ZNsgPIIUMYm2YoVI7mRoVRiDGMKPIJbuMYxDCmYVmZrTQVKYjRmYgSI"
weightRow e4r507 s4 507 "RA8BnjEG7jEHobhKCFDIbTjIHVAhuCeG4yJjEDOCS5omPhKPg"
weightRow e4r508 s4 508 "RwcAYUZDEMQxGQIZriYSibmu4VRkMQxDEZAb4Smmu4mJgnhWaa4m7hK5om7mmj7hWaMjIyMmg"
weightRow e4r509 s4 509 "QoGoGFhJjGEmCGYjYmGGyCZoVYSYxhJg2QNpriUaJRmaMYJG2JhKYjY+PmtCZolmZoxBhjJmJjLmibtA"
weightRow e4r510 s4 510 "SGgf4YgkghgS4yBvj4EuBFhWBdg"
weightRow e4r511 s4 511 "QSBcBPQYFjChKaxQLSBVmKMFGQlhgowgSEGEMgM0DZhgQJQxhIgPDDEaYSZtGIGLMYSFWJhUS4luMIJIZmY+YS"
weightRow e4r512 s4 512 "RQWgxuC2JgnjECSMQ+aCGaMjIyaGIyCSHpoSgQrmjLhW4yMj4mGLj5oy4mJj5oSg"
weightRow e4r513 s4 513 "QSBsCsgmGzBKJiTDzjCmIYgYMJKJRiGIEjghKJiWEokolBKEhIJCBuG0BXTsrTIPOyCUPRiuJYSZiGmRiBJtsjMMbMYg8xk"
weightRow e4r514 s4 514 "QoHYK0JgtQmJQ9OFW2FYSmTttD22HmEkPYSIFWPgkICSEmBLY+7RolO7mhJmu5oSu07iU0PTYlDLRrTQmJg"
weightRow e4r515 s4 515 "RAUA0hKCSCe5rhWFbmuBOuPuCG4IbghuPuBChWCeMmj7j7gnjIJLmu"
weightRow e4r516 s4 516 "QoHgNIbQLWZOa00JRobRk02JuJY9OHoYtGY+2G02DOJY+HkD9OPtmuyCUMmQlNOPbZom2GLbQlDLu0CG4"
weightRow e4r517 s4 517 "SGgdoGCaBFgcomBsgqhWCeC2FY"
weightRow e4r518 s4 518 "QoHYE9AnRiOPTiU04biUMTtGIPuHoxiWaFbY9iYNobTIGIPIlOaJRk02MjE0aZNBJOPRkJQm04xGRpiD7j0"
weightRow e4r519 s4 519 "QgHANEG0G4yMiUZCbuG5kZCbuaPgtQljGPtD2JTg/Q+0BammQmJTj5oxCY9GtGQyErTj7ua49BJO"

theorem exact4b12 (prev : UpTo (fun i => ¬Possible (s4.get i)) 480) :
    UpTo (fun i => ¬Possible (s4.get i)) 520 := span% prev e4r 480 40


end LeapsInBounds.Proofs.K362Lower16
end

-- Exact4B13
section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace LeapsInBounds.Proofs.K362Lower16

weightRow e4r520 s4 520 "SGgJqCqBaj4LYEWBggng5hWGIKo"
weightRow e4r521 s4 521 "RARAfLmhKaCe4mMRoNomC2aAtImaPmu4yMuCGaG7muFYmJg"
weightRow e4r522 s4 522 "RgYA0gS0Mmmmh6aaaaMQLUMQyJQyFUMgthJDIYgSJom4maaJmmjLj5omGEa7mjEGIma"
weightRow e4r523 s4 523 "QoHYNIbhuFW4khpk0aG5iGRk0aJiWCQgxCUEkZBVCUC1BtGQVgS0aZmua4xmmjGa4y4khom4STuJZoyPuYjg"
weightRow e4r524 s4 524 "SGgaoIYEiPg/gtgS4CKg8ghhiMg"
weightRow e4r525 s4 525 "RwaAcJoYua04JLQm7iZoMJoVmQVmgttCYSRoSiU4EKZOJQ+aJbj0JtmQyFUJQ+25oeTRoxA"
weightRow e4r526 s4 526 "QoGoGFiYJ0JbYVmI2JQYttGmh5CShu0MYMGG0Jg/mbghtiYSmRkZGj0JRrQ9GbtGRomPbYmJYyPiYy"
weightRow e4r527 s4 527 "SGgc4EWDCG4PICNgSI+C2CqGIVg"
weightRow e4r528 s4 528 "Q4COC92H41UCghkaa7ThhNCWGLbIZGQbZ3YcQwhrQK+uH2d2KIC2JbQbZm4lBKMQlGYy5iNiSGmmttBKaZGu2JmTiWMTZrg"
weightRow e4r529 s4 529 "RAQgZ4Ymmj4YiYmGIyBFjLmgnh6GILYKomFZoM0PmjIyGImPQVjI"
weightRow e4r530 s4 530 "QbAzBEkgRJIDhUlRyh4okrKJIyOGykVJUNKMKMKyMjiiSDShYkkowpiibnVAmVHKYoSIyHVBAoWVBkpiMgQ6525OuNZpm7ZrIyMpiE4ookjIYh/IZmI2YoxmITyMgkjYwh+QpiiSGYlg"
weightRow e4r531 s4 531 "Q4HQGo4ljGMK7Ia04VZkCRO5itMgP002ZtsgITghQyD9gqZk4kowg9iU02MjJkaZGRmJZimmuZGZm0yGTKZhW"
weightRow e4r532 s4 532 "Q4GgGdjISIMIJbIG7IJYbIyGYITDDBsrYwoJChgjhKJKDa5iAktiYSZoxNGQVM5kymY+JmIaMKZtDImJMMIPmg"
weightRow e4r533 s4 533 "QSBmBPhg4wQMIPENCUHoJGZGKzMobEAnsowQCGzhgoSYwgMzNGTQJziThgximQ9D04mY4m0JQliUzGms5jiTtGghK"
weightRow e4r534 s4 534 "QgGgGGa0JQyaZO0JuFUZDEMQxGQIUZDEMQxGQPEZBJBtBJGYPIemQm5kaEk4mZGiY+4mMuMQyMjE"
weightRow e4r535 s4 535 "QSBqBhIJYkgwo8jIZMrhUxjjCDCDDmICEoSKMKEjA2KYzhKGyhIwEWJYlDJiCbRiMgSZok7IaPIaYhiiSjLiSCY8xiGIMI"
weightRow e4r536 s4 536 "QgGwGeGEZGmRolBJGTQmGE0JghYemQxAwQxBJBtBJDGDaa4mMmmmmRo+5k5o+JtOErjEPtiYxDJrg"
weightRow e4r537 s4 537 "Q4G4GcgYIYhimIZtBiJYmMmYltGYOSmKMIYwMGJgtIEmPQNpk2JQxDE20JYSsgma2MKPRolGZkYgmYrZom0JRiNA"
weightRow e4r538 s4 538 "RwWAZ0HkZDE0GEZDEMQxGQJ0GEMRkDZDEEkGE0PTQEKJiYyPuaZD7Rom0Fbj7jI9BhDE"
weightRow e4r539 s4 539 "Q4GIGdDChIpk7OMYbIyiYSmI0JICEweZmxIMGyBJAkQbYEtBUhmMZkZCWPIJYSiU049NmTTbQxNmbZmGCA"
weightRow e4r540 s4 540 "QoFwGdDCDI9NCSNBtjEMYxgtQxDEMRjAtThIgJEGG0BItCYxGYlCY9D0JQlBhGYmMbQlOFUZGibI"
weightRow e4r541 s4 541 "RQXAT4JIyPjLgnhKaPuCeMjI+4IbhiDa4SgwRoYmmu4bhWaaaMuMibmiZoYuEo"
weightRow e4r542 s4 542 "QaBiDQoSIYeBmEmsokoxmKJIzGTEAXZhgSFg8swkrFGEGQVIxgLbYkSMIZiSMUYxhAkQztGO2yBgSJIyAnEGEDBAwQMEGEA"
weightRow e4r543 s4 543 "Q0HAEwzMG0CRgkKZNCWMIaMIZAhICRBszMBUbQ8jhJiU0YobYSKPbQlNMjhghpk0yGQSKEmPuZNOMuPTTmmua4"
weightRow e4r544 s4 544 "RAVg0hKaHoJIyGJoyMjJoPJoSh6aMjIyaHoSmg5jJpoYjIyaEoYhKaMjIYmmjI"
weightRow e4r545 s4 545 "QoGINGEkZh5AkYxhhmYxDGMZmDZmbQShtmbiWZhVAkQSgRYSjLTjEZGYyMRkHrTjGErTmZkZDGMZm"
weightRow e4r546 s4 546 "QgFgNISQlhuDBhhCUJjGPTg2QP0JYYQxGIFWEkBCQlD0JRkMtmmmQxGtNBi02G5prQ9iYSQ"
weightRow e4r547 s4 547 "RgVA0hJGQegkQxBhGQxDEMmgzjIKoyJQemgwmgS0aJhhO4m7QKma4+MiZkPmuJQ"
weightRow e4r548 s4 548 "QEMHYNAoGBrCIbC4JAiEiBgNsobZhbDwkwKhISDIkMBsaEhxjGDwSFmOxQYCQeOBOMYIiQoY5ggYax4wWYYYeJGmCDEBIKGbCAlGCJhTZjmCbCQw7HMzC7RhpjNmYkKMQ"
weightRow e4r549 s4 549 "QoFgNEG0G0CRDECFCUMYSZiAqIDYgKpitGTYLUZNAS0ZiUZGRrRpmZmiWZAkQlD5rIZGQliUMY"
weightRow e4r550 s4 550 "SHgTIEKCSHoEiDCBFgqgToJ4Vgqgzghg"
weightRow e4r551 s4 551 "SHgTIegWoeh6Bggqh6BjhiGIEWGIIY"
weightRow e4r552 s4 552 "SGgRoLYKoSghgV5oKoEWDmCeAq4"
weightRow e4r553 s4 553 "RgZg0gthJD4yaZOC27uPuHkEo+Eru0G7ghh6aa4mEpk4J4YmTj7hua4m4VuJhhOPu"
weightRow e4r554 s4 554 "TDoNISgkgqmhiFYyBOj4+G4IYIYyMghuDCaGIYuCS4mCSPg"
weightRow e4r555 s4 555 "SGg0gWoM4IYFqBLgkhWBLhWCeCG"
weightRow e4r556 s4 556 "RwXgdkZOPQm7QJ0Ju0JRoNkJj05pkPmTg2j4lGQVuJQyDBOa7QmaGEMTghjGEkaEkMg"
weightRow e4r557 s4 557 "SGgaoJ4EKMgWoFeJghgYJoP4OY"
weightRow e4r558 s4 558 "QoCGDSG4bjIm4khkZNGQbmIZGTRkJuaCSMibiSGRk0ZDIm4LZkMIZGTRkPmQmPQJJiGRk0ZCbmjyGRk0ZD5kJj0ErmjI9A"
weightRow e4r559 s4 559 "QgHANEDZjIm4mZGu4JJka7QlGgqjIm4maZO0PiU4LZriZpk7QbmYOUaZO4lBuZGRoYTRkHpoSQ"

theorem exact4b13 (prev : UpTo (fun i => ¬Possible (s4.get i)) 520) :
    UpTo (fun i => ¬Possible (s4.get i)) 560 := span% prev e4r 520 40


end LeapsInBounds.Proofs.K362Lower16
end

-- Exact4B14
section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace LeapsInBounds.Proofs.K362Lower16

weightRow e4r560 s4 560 "QSBKBwIZBgok5iAzOxIkhjg2ICQjGCTmQLTjIVIJEtCSDGPKMIDAYJIPIY4JBjIEjjyDCBIhkEiDCA"
weightRow e4r561 s4 561 "RQSgYYlCYeiYeQxBhGghhKMj0Mg8hK4SmhuZGjIeRkGIxAqiZomaEkGISiY"
weightRow e4r562 s4 562 "SGgIWMgngngQoYgV4+FYGyCSBvg"
weightRow e4r563 s4 563 "RARgT4Yh6aaJgqjI+4J4YjIy4OYSmhK4+4YgqiYVhKG7mibgV5k"
weightRow e4r564 s4 564 "QTBwBnYwoxGMZMrEDEGzM4bRiMglghYwwwhiGTKzjECEjj20aFRAlhhtuyjLjyAkIxIbRitCWPQYK0Ygy5okgSiShIrIJO"
weightRow e4r565 s4 565 "QSBmBnIMYSMZMjKJbYbIMYwww5iAnKMQSIJKyCSMgITMoSRoSI2GCuYjQSRkJsoJGMMMOMIZhUg9uJRijISYYEMQPbI"
weightRow e4r566 s4 566 "RwZgT4JEMQyMTuFUHpkMibgnQyEpk7ghhtDISRrj7mRoIYVRoeQxCbiUa0PtGmuEom4+JQeg"
weightRow e4r567 s4 567 "QgF4E+CRDIy0MYejIyZmY+4J4xjLbibgkRkG7YSmTQ9NGgTkMmRoSYlmThW2CS4lD25k"
weightRow e4r568 s4 568 "RwVAc0Mj0Ju0FZkMjIxGYM4xD4m04IU5oSQxBJGghZkaCpGjIyMZkFZkCFGZoJ0PQ"
weightRow e4r569 s4 569 "RgZgRpmHkCSEoYuJYyEka4VgzuEruMmhuaMuMmuaaJhuHrmj4bmuPuMu5oyG4YhWa4"

theorem exact4b14 (prev : UpTo (fun i => ¬Possible (s4.get i)) 560) :
    UpTo (fun i => ¬Possible (s4.get i)) 570 := span% prev e4r 560 10


end LeapsInBounds.Proofs.K362Lower16
end

-- FiveB0
section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace LeapsInBounds.Proofs.K362Lower16

extendRow d0 0 universeMask "RwLQ7rl65euvuT7n66+5Pufrr7k+5Pu4jnv7uepJJeuvuT7k+7lkkkr7uSW"
extendRow d1 1 universeMask "RgKAIbv65Prnu/rk+uKv65Prl664ji+uuI427+uT65euuI4vrriO"
extendRow d2 2 universeMask "RgKAIbv65Prnu/rk+uKv65Prl664ji+uuI427+uT65euuI4vrriO"
extendRow d3 3 universeMask "RwMIKP/k/+N/+T/43/5P/k//+f4r//5/hP/5P/k//+f4r//5/g"
extendRow d4 4 universeMask "RwK4SiYmvr7+viq+vv6+Kr6+/r7+vmlivr6jY2vr7+vv6+o2b6+aW"
extendRow d5 5 universeMask "RwJoJ71kT+NteS/Q2v5K/kv66m6iE9a6m6hGv5K/ktdLqbqIv66m6g"
extendRow d6 6 universeMask "RQeAnviPjb4j4Q+S/kv6klknv6klkhC/kv5L+pJZJ7+pJZI"
extendRow d7 7 universeMask "QgCyCdeS9USM+vv6+M+S9US/r/l65eRVRPl65eN1RL+S/r/l65eReT5euXg"
extendRow d8 8 universeMask "QoC6ClVXlVV45VXlVV45VXlVV5VVf/m/ilVf/m/hNVXlVV5VVf/m/ilVf/m/g"
extendRow d9 9 universeMask "RwK4SiYmvr7+viq+vv6+Kr6+/r7+vmlivr6jY2vr7+vv6+o2b6+aW"
extendRow d10 10 universeMask "QoDGCZVT+lVP4tVT+lVP4tVtEVbRFVP+Trl66VU/lWuVa4tVtelW16VU0dUuXS6VU0fr5Ou"
extendRow d11 11 universeMask "QoCcCdNXkTVUNTVURNdirvVEveRNJpa0XrnTXpkZVrQ22/RG9ZLXa0lmaYi1euuXSW"
extendRow d12 12 universeMask "Q4C6CciIl7Kipjkk3bSS3QxJpXukt00rUlaS7WkuUiaSVaS7WkuOaaSbSa8jqy1Wku1pLlImlSWku1pLg"
extendRow d13 13 universeMask "RgJIJvr7+vjPr7+vjPr7+vv6+Ffr4e+vv6+/r4V+vg"
extendRow d14 14 universeMask "RwJgJ0v5LXjUq5LXhBdEv5K/rqbqIr+upuoUXRL+Sv66m6iK/rqbq"

theorem fiveB0 (prev : UpTo Descent 0) : UpTo Descent 15 := span% prev d 0 15


end LeapsInBounds.Proofs.K362Lower16
end

-- FiveB1
section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace LeapsInBounds.Proofs.K362Lower16

extendRow d15 15 universeMask "RgKoKOuXrjuuXrjuuXrk+uuS/ku/rrkv5LjPrk+uXrrkv5Lk665L+S4"
extendRow d16 16 universeMask "QoCyCGu2RKta1nadOSalVHSZJEqVa1tdOvqohZf5mmT6qKSVHpJdtbXWrlrulqSqvaRPqo"
extendRow d17 17 universeMask "QwDKCFNNlVOlVZ002VU0lXnbtFVNJdZNa31uk99CNa11v09dOIbtFVNJdZNa31uk99CNa11v09dO"
extendRow d18 18 universeMask "Q8DMCEjTREm3SXRyNNkSbdJdHTbZEk1SfRPSf9KqafpuT0n/Sqmn6bnbbIRJNUn0T2n/aqkn6R/af9qRJ+k"
extendRow d19 19 universeMask "QwCSCSfIRXSpiZ3RFVqmJZ3RFdtUXdUqdUVULp1TV1RVQQZ3RFdvRVdUknVFVC6dU91RVQ"
extendRow d20 20 universeMask "QaAqgsxJRPUkgRxJRPySBEXZXFxRjVVyyzVSLKRyykmNVVLLNVIspFLKSExdlcXFmNVXLLNVIspHLKSY1VUss1UiykUspI"
extendRow d21 21 universeMask "QoC+CSSlSvSVYqSlSvSVYqSlST0vtetapK6qkZel/qrSW42SlST0vtel6qrSSqZetfpK67Q"
extendRow d22 22 universeMask "QwC+CSRNW6aaVCZG3TpJJUJkbVOmklSVa1SW+9JKZVrVLvvSSqLkTdOkklSVa1S770kqkVUtUu+9JK"
extendRow d23 23 universeMask "RgJ4Keu6/j+u6/hCuXqSv7+76iK/v7vqFK5epK/v7vqIr+/u+o"
extendRow d24 24 universeMask "Q4CcCRGdFTfYpGdK0ydipmyNJJ0Rp1emk6ItpiGnUmmk6a2mOmbI0knRGnV6aToi2mIadSaaTpraY"
extendRow d25 25 universeMask "QSArgklIiSGJJIiCZSIkhiSSIgmUiJIYkknbInUlolkT1dUIInUlolkT1dUOlInIYkknbInUlp2RP3dCCJ1JadkT93Q"
extendRow d26 26 universeMask "RgJoKOuXkjeuXkjeuXkv665L+Sb665L+SEOuXkv665L+Sb665L+S"
extendRow d27 27 universeMask "Q0DMCRORKnVJVQpORKnVJVQq0SqVWlVNVS1/qmmpOrVUtf6pJKTqKTREqVWtU1VLWuqaZurVUta6ppqTq"
extendRow d28 28 universeMask "QwCyCSkV03e0kJplVtVtJCaZVbVbSS9JVSpeSVUrXSVUr5ZFQykV03e0kvSVUr0WRUX0lVKl5JVSg"
extendRow d29 29 universeMask "QaAognEkSK0xM2NEkSK0xM2KTkOjspMQQ6JJPIxCEGPrLSRDokk8jEIQY+stJCk5Do7KTEEOiSTyMQhBj6y0kQ6JJPIxCEGPrLSQ"

theorem fiveB1 (prev : UpTo Descent 15) : UpTo Descent 30 := span% prev d 15 15


end LeapsInBounds.Proofs.K362Lower16
end

-- FiveB2
section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace LeapsInBounds.Proofs.K362Lower16

extendRow d30 30 universeMask "QaArAkMcVRhKJcokSckpGhLzCWc0SQiSVTulNzM002U+mi5aNJUjJPEUUuqcotHLEEImlczpTVMzSzZT0ki5UjSVKyzRFFLRHK"
extendRow d31 31 universeMask "QaAsAnKVxDKRRI0pXEMpFEjTlPbMiIV0QtpSTS2yyU3ImjZi2lJNLbLJTciaNjjlPKyoiFJENaUsstssmySJI2Y1pSyy2yybJIkjY"
extendRow d32 32 universeMask "QaApArPKQRPbNIEDykET2zSBFEyxKKhDESSIsvJIiSEJdkmESSIsvJIiSEJdkhRFLEIqEMRJIiy8kiJIQl2SYRJIiy8kiJIQl2S"
extendRow d33 33 universeMask "QRAugmSR80qVTDEkfNKlUwxJHLWjTUyVItdMjclqqqQnIl1TbJcik6jEkctaNNTJyJdU2yXIpOrJUi10yNyWqqo"
extendRow d34 34 universeMask "QBAgK4KZwToFECvBXArj2cFSBTAqwUwK48DacHyBBB3A4QwQGqUE8GsHMJwUwlBNBqgWwrDaUHyDQgGqLBVBrB1CEFUJQTwZoFcLw2weINhMDacDigQQzB7B0QGqUHEGsFEJwUwaQrCaDkE0FiUOIHggGqLB3BrBTCEFUGkLQig1BRBYw0geg"
extendRow d35 35 universeMask "QEMCmCcIKcTCsIsfCAwIKcTCsUx8LjpwvFwkwhGsbPCaHoVGsSgggnPHyF5Bs8JoehUaxKCCCc8fIXj5wtFwkwhGMbPCaHoVGsSh6Cc8fIXkGzwmh6FRrEoegnPHyF4"
extendRow d36 36 universeMask "QEMCuCgIxxzXCaCsQOCMcc1wmgrEDhkeICdoXDBBsfHo00bPPGPGxqGxpBBhsfHo00bPPGPGxqGxpBAQGR4gJ2hcMEGx8ejTRs88Y8bGobGkEGGx8ejTRs88Y8bGobGkEA"
extendRow d37 37 universeMask "QoCqCqr3a9hCr3a9hCrfp3tdL7XVKomta1vXpJFhOrfp3vWtb16SRZl0vtdUqiY"
extendRow d38 38 universeMask "Q4CqChLZVSd0OS2VUndDiJ5Xp3bVN3SSpPVU0ZU3dJKk9VTQRInlendtU3dJKk9VTRlTd0kqT1VNA"
extendRow d39 39 universeMask "QoCyCGu2RKta1nadOSalVHSZJEqVa1tdOvqohZf5mmT6qKSVHpJdtbXWrlrulqSqvaRPqo"
extendRow d40 40 universeMask "QwCSCPIeR1TeJdnkV03iXR2R3TSSVXRWpVRVRVVpEeZUVULdHZHdNJJVeVpFVFVFVWpHRlRVQ"
extendRow d41 41 universeMask "QSAvghK00Y7I1iCtNGKzNYiysQJstWTJadJ5Xad/6lci/VEVyd2nS5yNspk7LVkVUnaJZdLSJf5PInfchdLXdpA"
extendRow d42 42 universeMask "QAgMD4CQDQIAQBAMqA2IG8HUCCJA+iAPZAKCA5IG8HUCCJBsIBOQCogIbAqQJrB4gJUCtAqwRIF0CPB2geICqhECfEICegRGB5DsCbAnQJE6CMCJAhoHiAuoEUC5BEgJCOMB+IBkQCWgcMCpAmsHiAnwJsCjBGgXQIUCGgeICkjQKcyApIEZgeQ7AowI0CJEoIwfwJaB4gLSBBAwQQICUhIITwqxBCwuKDQg8JSoQ2guQpgqIDdTxsNkDDBEgww8xwPg2hsZD7UJ0gRINMMsa"
extendRow d43 43 universeMask "QoCaCGox+nYiox+nYiozdvbVU0/6XQqlVNP+l0KmqM3b21VNP+l0aZVTT/pdGg"
extendRow d44 44 universeMask "QSApAhK2yCWjI6mK2yCWjI6mbKMIt6kJpSJ0yXaV1llJpSJ0yXaV1lnbI4krbRCUsiVtXadyJCSUsiVtXadyJA"

theorem fiveB2 (prev : UpTo Descent 30) : UpTo Descent 45 := span% prev d 30 15


end LeapsInBounds.Proofs.K362Lower16
end

-- Groups
section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace LeapsInBounds.Proofs.K362Lower16

/-- Each bit denotes one impossible position of center five. -/
def Safe (i mask : Nat) := ∀ z : Point, mask.testBit z.val = true →
  ¬Completion ((z,0)::baseSlice (s4.get i)) 10

theorem safe_weights (i m : Nat) (ws : List Paper)
    (h : familyMask (baseSlice (s4.get i)) 10 ws = m) : Safe i m := by
  intro z hz
  exact family_sound ws z (h.symm ▸ hz)

theorem mergeSafe {i m n} (hm : Safe i m) (hn : Safe i n) : Safe i (m ||| n) := by
  intro z hz
  rw [Nat.testBit_or,Bool.or_eq_true] at hz
  exact hz.elim (hm z) (hn z)

theorem safe_descent {i mask} (h : Safe i mask)
    (hg : gate (s4.get i) mask (fun _ => false) = true) : Descent i := by
  intro z poss
  rcases gate_sound hg z with covered | ex | better
  · have len : (s4.get i).length=4 := by simp [Shapes.get,s4,pointList]
    exact False.elim (h z covered (by simpa [Possible,baseSlice,len] using poss))
  · contradiction
  · exact better_sound better poss

macro "weigh " name:ident i:num m:term:max data:str : command =>
  `(theorem $name : Safe $i $m := safe_weights $i $m (papers% 1 $data) (by decide +kernel))

macro "mergeRow " name:ident k:num h:term:max : command =>
  `(theorem $name : Descent $k := safe_descent $h (by decide +kernel))


end LeapsInBounds.Proofs.K362Lower16
end

-- FiveB3
section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace LeapsInBounds.Proofs.K362Lower16

extendRow d45 45 universeMask "QEICqDAchcJzwwFhyFwpEQsFgkgrGwzEkCMITokbFTxsiER8fKhemICEfKnGxc8bIhEIR8qF6YaCSCsbDMSQIwhOiRsVPGyIRHx8qF6YgIR8qcbFzxsiEQhHyoXpg"
extendRow d46 46 0x177ffffc0000000000000bbddfffaffbfff5f77ffc9fffff "QSAlAxEPOFz7EBfEI5XLel1V1ImRHKyUtSdVSaJaWQgaOhGR19S9VJ0iUcrsktfXVXUiTVHY"
extendRow d47 47 universeMask "RwJoJEMTQxDE0FUdU/r6qv665vr6qv664WR1T+vqq/rrm+vqq/rrg"
extendRow d48 48 universeMask "QSAmgkZzlLtpiWc5S7aYkp5XO2mi1adNp1KRUVIrLVp02nUpFRUiiinlc7aaLVp02nUpFRUistWnTadSkVFSK"
extendRow d49 49 universeMask "QSAngvOQROFjkEThc85BDKiJfIy8nJT/qqIiJdSMnJUlKWoWPOQQyIiXUjJyVJSlqyoiXyMvJyU/6q"
extendRow d50 50 universeMask "QIgLIKBwgVIiTRg4cIFSIk0YOQg0qFRMjFejTc1IQlLLEI2zGFejTc1IQlLLEI2zBFCDSoVEyMV6NNzUhCUssQjbMYV6NNzUhCUssQjbM"
extendRow d51 51 universeMask "QaApAonZBsULknRBUaLixSGFFpzSpyTI1s1yIukrsksydyotsslotKrQqLFIYUWnNKiXMjWzSWi6q0ySzJ3Ki2y3Ii6STg"
weigh g52r0 52 0x60be797c974177fffffffe5f3f9e47a1ffffffffffffffffefffeffffffff "YAQEA2ghAJggCMkApkBoQEyB4LASyArDgLwsBsoBmkHBEBgQElARMBtoFDASsUgFkUD7A8ID2gEMwgwIkBEkALggHNDcC4QCaQqA4IBPwFNAmynAayAfwgNEAoIC2cDFAdcBcsBYICtBdGIBaMMID/AioBTIBfmAeMBFwCBwGEgOyGQLrAzIUwFFAtwxAkkFBY4kMiAnBKcE7BMgugOUwsJwFmgIxApAt0gRICjBdAh0LAmwI6AikBFFxiApICmgL84OQmJCaAmFAQsLoCOQbAngCAgJIJwEkQBAkAzoD+LOYC4QCYQDAgFCEQekB4QDygIIwFM8JQMzArIDGgWoBCIDOwJRzINkAX8ExAbIBFIDgmwbwXQPw0COQBUkGoCAJAkCwFYgJVwRoGbA/QeQFCwL5QaoC8QDggOCDRAL7B9BdAyAhApIEYoaJBoQHEE5QboIBUBEEBkPDYEAOoHiAjCA2"
weigh g52r1 52 0x5f41a09b6cc491f7ffdfe5a1c065b81a01ff8fc79ffffd7ffbabaf7ffffff "YAEAMDGCEAJHoAU+IAUBACXIAfOLAdKAHKkAmkAEiEAVyBELACESACNpABHxABIhABRCAEMnAY8KQDLwBKyACEzAE0wBKqAO2gBhTAE2FAE4srAUSACfsB8EAGIIATWgEuQAXXAFWlAGvoAWkIAE/IATIMHiQAnEwH0gFCgDAIAbKQAd6gN0AeMUApkBiQBFZAEXAEpQAhbAE7IB3sAjcAoCASBABQsVAqIAgKAChjAEhB4BnQYIKGBygHoUBMQComAXMBLEAPJGGAJdBSgGGQGsClCiAErBEA0AoBsoAjzBoDoAhpgFPAV7AEDlAfEDWgCyEAE3QOYAgICeCENoBKkA4EAukAwDQUIC6QDQQDCQFw0FKAjECRA4QCWJA/wGiZQqwMxgQGAZMBAsE8C/BCw0gJKAVJgGpAjEFoFQkGCAkkAxEAZI0H8EMHUKoC0h/ASBgeIHRATwEfAgEApQMJgGagfmBtA9wJzBAwsCIEYoDAKZgKw8C0QFKHmApGDxQozxZAVINg8cooOEDhAKY"
weigh g52r2 52 0x414647a2027a0bbddff7c0c1200c11c4007eefe0cb5f7dfbefffbffffffff "YAgMDQCEJIIiA+QHyCQsCigIBA6QDEQCkgLosESAuEDBAI5AaoBDHAmQLMCJA5oQYESBAgYwZwkgKaBlAzQwYDowFugEUgPCCqBYwQxqAuIH4oOoG44CGcEUDDAoMDKgbICugL6BCYKoHyAnwmQegPBQNEJkCqArwZQEAgIJANMCSc44UJBHDuwQMEjCxQbNoVCU8H5QRmHFBYICcahbDIgCIIDEyCYPghDiCZCRceQGzBXGFBSgfgQwKoIRSFEDBEQKpBUWYcLCiGkEkCZDIJnSGWQfEsqKiwiUKI0IEFqjpW0haGoJoIlECTiBpCoQIRDIVCBRiEoKEx08QUjKQIkHiPNEA5PNzEJbaS0UjQyBILKjEUjKSpCYORQ"
mergeRow d52 52 (mergeSafe g52r0 (mergeSafe g52r1 g52r2))
extendRow d53 53 0x629eebc0000000000000314d75e668aebccd15d7fffffff "QEMCoBvcbTClxtMJJIegpdIIwoVxtMKXG0wkkh6Cl0gjCgIRWwpcZTCSSHoKXSCEKGFbClxlMJJIegpdIIQoE2ZnPMZFsgiQ8xkWyCJD5iliUDwVeUxYlg"
extendRow d54 54 0x4924927924924bffffffe492493c924924fffffffffffffffffffffffffff "QEQDWCsVElFxYUFRJRcWFBUYUVFHPNESSRM0TEcXGFETxRBMQU0skRESxE8sXFlERM5BMQERUYUVFHPExCJEzxMQhcYURPMQVFlEyoRETxE9xcYURE2QXFhElldnRCFECEVFEpuvKJZJmjMjjVYPRTTQkg"
extendRow d55 55 0x6100102c200205fffffff0800816100102fffffffffffffffffffffffffff "RgIIKKWGKWGLmR6rrqrqqu6rrqrqquOuZHquuquqq7quuquqq4"
extendRow d56 56 0x1ffffffc0000000000000fffffffffffffffffffffffffff "QTA2gblVJVSVNVSVJVTVJVSVUlTVUlSVU1QdVUlVJU1VJUlVNUlVJVSVNVSVJVTVB2TuSS+S5O5JL5Lk7kkvkg5k7kkvkg"
extendRow d57 57 universeMask "QAgQDoCQD4QCowcmDyB8MA+EAoMGxgRICCMBwQOMDAYCagLJQfwNkGCDUKQNyAtx7BRAjoDRwWx8DIgL6AkJoH8DdBggpDUDYgL8ewWwJCAyXBRHwNCAtoCOokCcQOMDSYCcgMJQI0DVBmglGQNaAsQkwUQJSA2IFsJQNCAtoCWkgI0DXBmhkJQNSAtwkwWwJaA0VBRCUDYgLCAlCwIIWCZhlkBQUPFBqYJmEZATlD7IgbGB4YsEBBxSMaD4Hhw6QIiBCY"
extendRow d58 58 universeMask "QwDSEmZJimMkama02RKn0tHWul2TrS/tpLrSkrrpKT6VKk/rSWSV60lyE0tKpCKutqSuul5P16l9LSW"
extendRow d59 59 universeMask "QSAoBJmI4kwxFchk7RT26Uw8iJf2yXshGi3ezCCGKUtJy0iZWQqUgpttIvfslrchEjabLZ0mQlEdryIqke2i0"

theorem fiveB3 (prev : UpTo Descent 45) : UpTo Descent 60 := span% prev d 45 15


end LeapsInBounds.Proofs.K362Lower16
end

-- FiveB4
section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace LeapsInBounds.Proofs.K362Lower16

extendRow d60 60 universeMask "QSAlhIhmMYxkMiGI7RCIr2jCbI3MqRDXTZSIyVSpiOQkpEmnIzGaJogtNvIiJbImnITKlyIyIIVFkL0i7IUpCJTA"
extendRow d61 61 universeMask "RwJ4bQZWKn5FWSZGXrl77Xrrl664jr/rm4xGXrl77Xrrl664jr/rm4"
extendRow d62 62 universeMask "QCDA4A1DEMBEMQwUMQwh8eOCcOw1Fx5AlHRsOHC8MQlGQgg5CRRUVDUZGoZGSR0WQMx8VDeglHRiGRkkdGQ4ncXHIbGjgnDsNRkeQJR0bDZwvDEJxkeg5CRRUVDMZGoZGSR8UQMx8VDmglHRiGRkkbGQ4ncXHIbGjhiEmCAo08cRRpxIwUYe"
extendRow d63 63 universeMask "RwJQShKPSWPSWqqopL05PqrXudEu/v6+STpEjUl7kqvv050S75PqpL+kS"
extendRow d64 64 universeMask "QSApBthZIkqIJZCIloxChElpXIQkidSEJSXKd0nKqbvJSclJqiOszhAtpXIQkiVSkdJVKd0nIqI73SJJSIqbrM4"
extendRow d65 65 universeMask "QwC2G0Fm3IKZE1IVpriaSp2kt0vtqnaRUulvq12vpbWqpqNpKnaS3S+2qdpFS6W+rXa+ltaqmo"
extendRow d66 66 universeMask "QSAqBtBd2izCUVypzFKEDJclkaJclbIlc2dp0iduUiJV3p8js+oRMlyURIkklbIlcudp0iduUiJVSafI7Pq"
extendRow d67 67 universeMask "QbAqhIwSMPEWjjxMiKVSXKKsyPVzEInNE2Q6EVcpRLsydqYqUsRKjJ15MQnY2zo9XMQic0TZDoRVylEuzJ2pipSxEiMnXkxCdg"
extendRow d68 68 universeMask "QIgKQbQXOhUSKRSIVEHCNoQOcTJPMxiEVPIZxEs8xB5KExC5xSE1EWhEUtFaJNTQ9xMk8zGIRU8hnESzzEHkoTELnFITURaERS0Vok1NA"
extendRow d69 69 universeMask "QSApAybJMOTJK8RZCDCSWiZCVKn2yXaJRyIlom07JUqfaJvrdBMl2iUQlypptyWiZyIlom+rJUqXIibT3Q"
extendRow d70 70 universeMask "QEICcDELQmhUeOCcLIfFFERCPPCQ0VGITFxDCcIQkiIWQZFIXExBxsah8InFsJwlCDJFwhHnFxUVYTGxKExcQwnCEJLcWQTGoXExBxsaglGnFsJwlCCfFxsJHFxUVY"
extendRow d71 71 universeMask "RwIQShKMREoxESr7i6SkRNL7pJESkq7q1k56qRDapJFWTtKRJKSpqk0uI+pE"
extendRow d72 72 universeMask "Q4CqG2FGUlimmUsjd7qJrdkdJ9JpPJZHVGWkvSkaSfSS9K0VjK3ZHSaSavJZHVGWkvSRGkn0kvStFY"
extendRow d73 73 universeMask "QCCAnhIICTiQgMBEQFiDgk7BIQFKDjOwtCkUKCDCrBJFw2QOofHwQw2QIMEUJQ2gIAoECD6COUE6HxsNQ0w8gQrwgwighBANCDGMMQtBKQFKHx8LwyQcwRQlDqAgCgsgUoI5QTofDMMQiwUILrwgwighBA"
extendRow d74 74 universeMask "QIgLQbMGRsaKMcbGkHkdirFISj3KzIsRJ7FISj3LE0Zo0R1IcyLESfNEdSG8aoyxSEo9ysyLESexSEo9yxNGaNEdSHMixEnzRHUhvGq"

theorem fiveB4 (prev : UpTo Descent 60) : UpTo Descent 75 := span% prev d 60 15


end LeapsInBounds.Proofs.K362Lower16
end

-- FiveB5
section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace LeapsInBounds.Proofs.K362Lower16

extendRow d75 75 universeMask "QIgKoNRsUERsUzGOMEIQjcQxEsQhFbEIQjcQhggRTzXKQRLEIRXEU1NcqJSOijxCEI3EMRLEIRWxCEI3EIYIEU81ykESxCEVxFNTXKiUjoo"
extendRow d76 76 universeMask "QSAsA0LKESykLNMECyWtU3dpXbLciXVUV2nf53dp1d3+VUEyyWtU3dpXbLciXVUV2nf53dp1d3+VU"
extendRow d77 77 universeMask "Q4CqC9pBBJHVUicgoiVWlVN1SVU3VJVSZGdN1tVaXRE9WkIiSJVaXTfaVU3VJVSZGdN1tVaXRE9WkIg"
extendRow d78 78 universeMask "QZArAyKEinEI0kRIKTKlLPKQqU8spDJSTTJzIlFJJUlJFMlNJMiSVJSRKY5M6UsspCpSyzkMlNNInIjUUklSUkUiU00yJJUlJEag"
extendRow d79 79 universeMask "QIgKQMCIYECoUeUVGjBETbPEMRJoRNTERNs8QhjchBVopJBEsqEToTSyFUhBMo4TFUxE7ES2jz7PESM8ShjchBVp5xEloRNxNIlulIQTK"
extendRow d80 80 universeMask "QIgLAMSSBETEnESSIZGDRMsqERBBE86VTsRLKjzo0ydlNMQkkhDTzpVFSS236JIExMsqERBBE86VTsRLKjzo0ydlNMQkkhDTzpVFSyW36JI"
extendRow d81 81 universeMask "QbAqAzMjBA6O/SEVEDCTxLKRzSIlTMRLbPmEEO9yVSaL2iTSskiZCxJGRizyTMQQt6NLIyxEyyHOQQqUqd0ss6LUjJIibJEkRE"
extendRow d82 82 universeMask "QIQJoMxcYERkWIERA48UnUUzTyJyTEFRSVznJIhMQqEmNNIiXOhJBDpztkEDDxSdRTNPInJMQVFJXOckiExCoSY00iJc6EkEOnO2QQ"
extendRow d83 83 universeMask "QSApAnIRIrZCjmQpTMklHszIQionKnyEZCKkkmiJUkiJMnKnyJ2qaaY6zMhCKicqXIRkIqSSaIlappMnKnyJ0kiJJg"
extendRow d84 84 universeMask "SCANIUqE464uFYRjI2FpIuW"
extendRow d85 85 universeMask "QaAmAnEmbKUVKMKUVKzMQ5jMrIU8pTSROQpTXIQTdMRTySFSPcVo9vdEEjTMrKU1NI0kVkIU8shBN0zyPdHPJE6EbySEEg"
extendRow d86 86 universeMask "QCCAnAnCBgQsE5ASoJDATlBLCTFEBTBScIsETGlBPCrHoMw6g6QaQE6CsMQwQE5QToFqaMQfDKDsOsE5AW3MwpCkKRMTEiQiwRMaUE8KsegzDqDpBpAToKwxDBATlBOgWpoxB8MoOw6wTkBbczCkKQpExMS"
extendRow d87 87 universeMask "QAAQADAmgsAA8bCAADdzwADlxDQALNhQADG0wADP6sAA6FqAC66AC1CAA8bCQADI4sAAyZRQAG2IQAEoaAAIPjAALTNAA8WwAM3IgAB1pQAFOkgACcYIAHryAAMG+gAECowHvAAIMnAAXJUAFz8AP/nANNAAaV8AAo+KABWpAAQn8ABt1wAGXuQAMYwACBoQALvrAAaMsADx2gAHO6wAWYCwADI4sAAyZRQAG2IQAEoaAAIPjAALTNAA8WwAM3IgAB1pQAFOkgACcYIAHryAAMG+gAECowHvAAIMnAAXJUAFz8AP/nANNAAaV8AAo+KABWpAAQn8ABt1wAGXuQAMYwACBoQALvrAAaMsADx2gAHO6wAWYA"
extendRow d88 88 universeMask "QCCAugrERAgEEEARBBBAQEEEUERA2JD5wRwRkBDBNBMhUVCZwRwRkw9DxFBHBHJJIiSEBDBNBMhUVCcEcEckkiJIhUUEA+cEcEZAQwTQTIVFQmcEcEZMPQ8RQRwRySSIkhAQwTQTIVFQnBHBHJJIiSIVFBAp+EeQIRMS"
extendRow d89 89 universeMask "SCAMYRjp4ThOSIi4IKjJYYhG"

theorem fiveB5 (prev : UpTo Descent 75) : UpTo Descent 90 := span% prev d 75 15


end LeapsInBounds.Proofs.K362Lower16
end

-- FiveB6
section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace LeapsInBounds.Proofs.K362Lower16

extendRow d90 90 universeMask "QIgJQJ2JGsIDxpggUVaFWYQxDZRpCo08YVoaUTtzJzTTJkRCxhDTTTNJtTorKIEsS0UYQqLNGFaGFFbc6c00yZGQsYQ000zSbUyKyg"
extendRow d91 91 universeMask "QaAsBuMFCTMwmYxjFJNIjmMzMhRO0iS1KQkSpFTNzLcrJUqTUtIiLLbLUiUso0zMyFE7SJLUpCRKkVM3MtyslSpNS0iIststSJSyg"
extendRow d92 92 universeMask "QCCAwgyGBANlHEEIRBjCsKHBSYeUKQTMOIPIIwnMQFEUUZHxaHxcKzpQjBBGTIMlDkbC8sNQygSECCCDEQuiCwUmHlCkEzDiDyCMJzEBRFFGR8Wh8XCs6UIwQRkyDJQ5GwvLDUMoEhAgggxELogsaMZTppixBBCCLfEMooahQYYFFg"
extendRow d93 93 0x4800004000800044043 "QIgdAYXKY5BBBGcVJaO8WUYIFoWi0iWIIyhI5hRRBRJxRCxCNMV2cXVo2iCRdsQEcpikZHR6mQ5aLTYQOBRO"
extendRow d94 94 universeMask "QSApAq0kRIkqKNaJKiEaJYshEiSFcqdWWiUlSKkzIqSbRHMt2qaI0ytDWSiSptyLVlSNaVoisiaojZHIlyIiorol6Q"
extendRow d95 95 universeMask "QIgJ4KLIYzFRgQEaEkaFpRQkSRoVFKxczUSU7EyoxAg9REpClEISj9TToQU6JVo6YsSRoVFKxczUSU7EyoxAg9REpClEISj9TToQU6JVo6Y"
extendRow d96 96 universeMask "QRAmgtTOQwRMjvLSdyCjGSdI1SLVkZEkjo7+7fTIipyZG9aRENMZJUi1KiUVkSSEc6uZVbLciXRE96RE"
extendRow d97 97 universeMask "QaAoAsbZRUQElCCE1EtpCRBhCNo0sQlLbMVzkERDeqJUhizyMQTfFL7SjRBhCNo0sQlLbMVzkERDeqJUhizyMQTfFL7Sg"
extendRow d98 98 universeMask "QSAsAtIylNQ8syTbd2KKQidpNWneyWV1IqJ1XRFdkdtdpJpNouso0pCJ2k1ad7JZXUionVdEV2R212kmk2i6yg"
extendRow d99 99 universeMask "QaAngrEiSxQ4jMiMVRMSJEkaPIYiNNbOUkiSNxDVRCLyGPcSUsqIrNSsRpChJGjyGIjTWzlJIkjcQ1UQi8hj3ElLKiKzUrEaQ"
extendRow d100 100 universeMask "QIgJAK1TFFHSjhTLHNpvxAkScTEMyFIqNMcREoaQaWhU8qkFSzMyNLO8UpDMwwScTEMyFIqNMcREoaQaWhU8qkFSzMyNLO8UpDMw"
extendRow d101 101 universeMask "QAQCAmgvALYgC4BQAvyALSwP8AhsBNIBtwCIQCEBABboB0QCPIAhcBOwH2gHBAQUBMwSoDIgXCADFIA36AKywEkgEnCDAWhAGRAJxATSAcEAjsBdMCmgNEBBIEDAko6AQSBoEQGigGdAI8gCFwEHAfaAVcBOQGbBKgJSAkCAC3oA36ALmwEkgFdCDATRAEfAIzAaaAY0AncBqMDlD8CVAQSsCSgdoBBA"
extendRow d102 102 universeMask "QBBAOQKB4bMglFlBHBcgVwawRjgqg1BAg6wcQygQQSQbMCUgYmCaBYglBJD8EyBygsgdQjCUIMKwZsCBB9BkgYIOoFTDyFpILtjgqg1BAg6wcQygQQSQbMCUgYmCaBYglBJD8EyBygsgdQjCUIMKwZsCBB9BkgYIOoFTDyFpILtjh6ETFGsqMwuKHsbGQySQ0h1sUhSOxiCJBpsRDRDyASsRDRDyA"
extendRow d103 103 universeMask "QsCIC9EYQRG6pp2JZE3tppJNW5GR0l0fSaaSSRbVKSLZE3tppJNW5GR0l0fSaaSSRbVKS"
extendRow d104 104 universeMask "QRAmgoIJaQQbRGkiSIQJZE3KzJotey0mQkjITaSoiaN2lKuRyJWEmRNysyaLXstJkJIyE2kqImjdpSrkciVg"

theorem fiveB6 (prev : UpTo Descent 90) : UpTo Descent 105 := span% prev d 90 15


end LeapsInBounds.Proofs.K362Lower16
end

-- FiveB7
section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace LeapsInBounds.Proofs.K362Lower16

extendRow d105 105 universeMask "QAgMDKDEB1hICIwHCQB5oEaB/BjARQ4EjAiwPrBcgYoBKQYQSQWIBECAEpOwUQERC0FyB6gMjCcDNAxMGEDVARiAoIOoCJBuwPkjBpBAgJBgM40EjAiwPrBcgYoBKQYQSQWIBECAEpOwUQERC0FyB6gMjCcDNAxMGEDVARiAoIOoCJBuwPkjBpBAgJBgM40jUKDASDQKCFBQNERAqUecNwToTCaFhk8NgxDcE6EwmhYZPDY"
extendRow d106 106 universeMask "QCCAtAmOiAiDs0ehcE8PjBqHHFw9CqBHDMIMKIUIDTDUEcNIJIIoOyxEKMfBRCqC8fDiDSOglCMIxIVGoccXDsKoEUNQiwohQgNMNQRw0gkgkg7NNCbHwUwqgxHQ2g0jIJQhCUUFQ4JImJDIgqcSQSMYoYNM5DxIEyQ8S"
extendRow d107 107 universeMask "QSAqAkMMKRCElMyEMqclN2JJI0RIqJciXsqaTcQom3LbaVWqSyIiTsgqjZ2mlJaJVMiOrUqkojbV02l6S9yIquyA"
extendRow d108 108 universeMask "QwCyCNDGV2JUh2RyU0pkltESSXSV5HeqV5dqvRK9WTVqTl0JSW0RJJdJXkd6pXl2q9Er1ZNWpOXQ"
extendRow d109 109 universeMask "QEICoCQeMCxA0IGMaxRgqwixokIszC5Rs7FpRssLFCqFcJINGMhaCtxaLRTIch9oseQkZErOh0ehAgJMjCxRsjHJR8sLFCqFcJVDSkMhqCvFp0UyHIZKiwgQkTGJyoIRiEA"
extendRow d110 110 universeMask "QEMCmGxoZC04owgSQyEoJzxpgmyMIlHxxQhHyxpBksKIVExMTHFFzo0VGxUpxkITIUhcdFMII7FIXGCwmyMIlHxxQhHyxpBksKIVExMTHFFzo0VGxUpxkITIUhcdFMII7FIXGA"
extendRow d111 111 universeMask "QAgICyCQD+MA/mAIGJAjCAGOQCMgGOwOQoDCcBFQEiQDDARUBIoFMCDGMGaAcEPwEROwHBD5QlB/ARE7CUH8CXBKQCPA8xMDhAxxCA8xMDgg6gYoHEDHEIGKBwMAwnARUBIkAwwEVASKBTAgxjBmgHBD8BETsBwQ+UJQfwEROwlB/AlwSkAjwPMTA4QMcQgPMTA4IOoGKBxAxxCBigcA"
extendRow d112 112 universeMask "QCDArA0BFBEKBqcF0LkBnDEF6ExMwkNnBHBGQNwRwRo88PsGUbD6FQ5PD0YUfHoMzxMIQgjzkGQScNpoIQtDcfDpUEQ2cEcEZA3BHBGjzw+wZRsPoVDk8PRhR8egzPEwhCCPOQZBJw2mghC0Nx8OlQ"
extendRow d113 113 universeMask "SCAL42E4uNipYIpISjoiEZYu"
extendRow d114 114 universeMask "QBAgJAIQUjwNDA4CQLLAqMLiQmQDogSmB+w6wIZgIzBegKCBbAhEBigRICqgXQOpQuQkegIcPIOGAjEAloIwcsCbBFDSCsKwYQSwoLB+w6wIZgIzBegKCBbAhEBigRICqgXQOpQuQkegIcPIOGAjEAloIwcsCbBFDSCsKwYQSwo"
extendRow d115 115 universeMask "QEICkDIJCgkPCiFwhEwocIMUwyUNGUKQxJbGQrIhUYhUUx5RcfNMnMZTIsXCcL2wncxDxcY4gIMUwyUNGUKQxJbGQrIhUYhUUx5RcfNMnMZTIsXCcL2wncxDxcY4"
extendRow d116 116 0x4824000904804126d2cfe4120004824020936967fa6febfff3ffffdffffff "QAgICMDACsgGiGQCCQJkCuwEZAqCQJAgAgBA5AyQJKAWZQLsBXwdQTIC1A2oBRQJ5wOsDYgeEIQDHNAuoBFQLyATKC0C/AURQLEYRwaiwJAgAgBA5AyQJKAWZQLsBXwdQTIC1A2oBRQJ5wOsDYgeEIQDHNAuoBFQLyATKC0C/AURQLEYRwag"
extendRow d117 117 universeMask "QCCArAxHx4ZBDBDBCgYQYCg0cE0ExAQQ5DiPPDTBLCEIQnC8LoJQkgxDBQ9DxR8eQMx0dCsOQ4gpCkKQrCqPOnZBowNHBNBMQEEOQ4jzw0wSwhCEJwvC6CUJIMQwUPQ8UfHkDMdHQrDkOIKQpCkKwqjzp2Qa"
extendRow d118 118 universeMask "QCDAnAkBMMBGUE8aJBGJsFTaBCKFGCkNoPsbCyBLDsQwXEBNBCUFJQQRMFBASIaQElwmgxDsiCCDCCkKRsOoM2gnDI0UYKQ2g+xsLIEsOxDBcQE0EJQUlBBEwUEBIhpASXCaDEOyIIIMIKQpGw6gzaCcMg"
extendRow d119 119 universeMask "QEMDODQTQRZmQJxwkYQQxKCLGRKCKTPFxrJNFRpnCiJNFXChh/MhkezIYhaJESR7JESJChhBDEoIsZEoIpM8XGsk0VGmcKIk0VcKGH8yGR7MhiFokRJHskRIkKkGiIohSSHIQiIaqZKaILOQg1ARCDU"

theorem fiveB7 (prev : UpTo Descent 105) : UpTo Descent 120 := span% prev d 105 15


end LeapsInBounds.Proofs.K362Lower16
end

-- FiveB8
section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace LeapsInBounds.Proofs.K362Lower16

extendRow d120 120 universeMask "QAAQADAzg1AAbkMAAheIkABxgiAA84wACV0kABBHAAv5QAEFHAAQz4kABVtHAAJNzAAUbbAAvroAAnWiAAZ66AApAQAZVoABRWwAEyYwAFP/AAI8JAGQMABCaGAA8twAICsAAkmiAB5kgANFcACnFAAk2EAAQO0ACPfAAVZiABxpAA23wAGRmgAFxjAB7uwAGA/AAcUrAAUG8ADxqgAFOwgAELogAxKLAAVbRwACTcwAFG2wAL66AAJ1ogAGeugAKQEAGVaAAUVsABMmMABT/wACPCQBkDAAQmhgAPLcACArAAJJogAeZIADRXAApxQAJNhAAEDtAAj3wAFWYgAcaQANt8ABkZoABcYwAe7sABgPwAHFKwAFBvAA8aoABTsIABC6IAMShIACY+YAHqpwA6ZADvTAAQmpQAEE0YACN8cACnicAC5SQAJ7IACZWQD1ABAeOAHoQC5QBLRgASEgSQB6EAuUAS0YAEhI"
extendRow d121 121 universeMask "QIgJ4JDBAciiTCxiKhM0liRBDMVTFIQj88iEcUqFIUZo9oVSMVRkQqIjyJIQhSajxBDMVTFIQj88iEcUqFIUZo9oVSMVRkQqIjyJIQhSag"
extendRow d122 122 universeMask "QEICgC8IIJhkVCMJodGQqKCpgkgqwnHxqEQjbGxkWhMbEsQhMLHENRRBMVGIRERTGx0bckXYhiwqYJoKMJx0ahEJWxkZFoTGxTEITCxxDUVsTFRiEREUx0dG3JF2IY"
extendRow d123 123 universeMask "QBAgKoMQYhoG8HiAkwJUGwoGRAYoCdAnFAlMOQ5AlsH8KwqgIcCHCyBO1BOUFsPwmgWwXwXwkwcQUQQoEEEEFEOQfoEqB/C8LwSoPkD40GRAYoCdAnFAlMOQ5AlsH8KwqgIcCHCyBO1BOUFsPwmgWwXwXwkwcQUQQoEEEEFEOQfoEqB/C8LwSoPkD4"
extendRow d124 124 universeMask "QCCAogvBgQHQwMCw6hqBQgXQiJCBA0QFrDKBGh0dLBEjQWwSoiBZIisEUEBAUIjbFoKwpDzDcJIKwuwxDDCcQgrIw0LCBA0QFrDKBGh0dLBEjQWwSoiBZIisEUEBAUIjbFoKwpDzDcJIKwuwxDDCcQgrIw0"
extendRow d125 125 universeMask "QAgMDADEBbIKBkHiA3wJSAWYkBFEAlMBLEAwIHqAnIBDQ2gLkCPApoHcDmgnAplA7lAgwMxAeoCEgYQJ8BOoOQWwJCB/A1MCZBYw5AkoCCQLx4oBFEAlMBLEAwIHqAnIBDQ2gLkCPApoHcDmgnAplA7lAgwMxAeoCEgYQJ8BOoOQWwJCB/A1MCZBYw5AkoCCQLx4oLHCxBYkIIiRAXFAglBAUeYpAZoIkBOQPBcErCYE4ErCY"
extendRow d126 126 universeMask "QaAqgvaKEkciIiREWKEEKyztoyN1IiXaLJaEkMcyVyys1Sost8kjLXSSKPEEKyztoyN1IiXaLJaEkMcyVyys1Sost8kjLXSSK"
extendRow d127 127 universeMask "QCDAwAzD6BKFQtCEMoJxcKjAwgycKwRQggpBDHMOQxBAwsgsUE8ShxB6EzwnPIg/JD6DfCxAyw7DEEKDCIh6ONDCDJwrD0IIIQSQkw5DEEDCyCxQTxKHECaExcfciD6D6C8sNEDrBDCsOoMIiHo40agiEBCI0OpkCIkYOQ2ZJASZkk"
extendRow d128 128 0x60000002000022211 "QEQCKDMMQwDIRotSEC0aQJCBLHI3GMYxpBUwwbIx8uhwVEMiOQMSkCpyxbGoUhbEshBkWVnCMjHo6MFNtJhAgSJOUpRLRCDBKEIcEED0iFoSC0pkREg"
extendRow d129 129 universeMask "QBAgKoMQNpANIVBggPLDUCYMAgID8cHUEciAhwbwSsC8gTIHsESBYUGyD0FKAgEFQ+wcIFEHUcgtAmQhCME0jGQf3AtIPSQfIqCCMLAgID8cHUEciAhwbwSsC8gTIHsESBYUGyD0FKAgEFQ+wcIFEHUcgtAmQhCME0jGQf3AtIPSQfIqCCM"
extendRow d130 130 universeMask "QkCOC9JBlVSVUMSR9aVURNVSZGWq/v6+qTVUFUkfWlVETVUmRlqv7+vkS1VA"
extendRow d131 131 universeMask "QEMBBAVxaFRDFkEI6FREQhERFs08RNPEzIRNLOhMkShEiJFGETRFoQixUqKio00SjIsssxxSExDGEFI6ExMQjxUSzxE880TIjTTxCEyxKFSIsQYRLPOjIs0yMjIRNKjITLLMdLbREktUndNyEI+qIjIxCmaVEIkilbbd0"
extendRow d132 132 universeMask "QCEAQIPAsYLFEmEigwwuwwUOR7C6DkfD0WQKQpFxEdCqCkXEIsfCEqHQqghKdQnGIZFxkJxjDXCHLGRcZCHLYgMMLsMFDkewug5Hw9FkCkKRcRHQqgpFxCLHwhKh0KoISnUJxiGRcZCcYw1whyxkXGQhy2IbTZTESMjGRAskUISkCyKIUxTTE02zNx5ppGBHmkY"
extendRow d133 133 0x7e7cefbfffdfffffffffff3e77dfffeffffffffffffffffffffffffffffff "QAgMDaD8F4gPkBwgVjQLxwM8GpAMcD5B8wMEDGwLECTDMCwgLqAkw3AmwNsELcHiArEBaYCzAjQbQawIUMIChBtAjoCKgRQdICHFoF0GLBdDAkC8cDPBqQDHA+QfMDBAxsCxAkwzAsIC6gJMNwJsDbBC3B4gKxAWmAswI0G0GsCFDCAoQbQI6AioEUHSAhxaBdBiwXQwEAawkUEkQMAjkcHRQmgLpAsYGjHwZFSBc6BPbbZgiYYBLCJhg"
extendRow d134 134 universeMask "QCCAzARhkYUZGDQUnDMMkBTDMModHEFwhCCDMMoIQgjzoZGIMwyhkYcsbGwRx8ehsbBHFRRBMfHkEjAUnDMMkBTDMModHEFwhCCDMMoIQgjzoZGIMwyhkYcsbGwRx8ehsbBHFRRBMfHkEhMspSynC93IR3JERATOY40LwuOdgUHY"

theorem fiveB8 (prev : UpTo Descent 120) : UpTo Descent 135 := span% prev d 120 15


end LeapsInBounds.Proofs.K362Lower16
end

-- Tree5
section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace LeapsInBounds.Proofs.K362Lower16

def f5s0 : List Center := baseSlice [0,13,26,32,61]
tip l5t0 ((15,1)::f5s0) 9 "QEMDIAjySITEp2I4tUnYUHRwssoR5ejzhfospVSdhE84TFDRMSEXZBpySWxrMx4wzKxBgi05iBYkg0SyGKJHGFMWzM4wYGSyldp2ETTBMWNExIRVEGHdxTHszCYwhjGGjEyBMsotVIJQkcYcxbOxQwe"
tip l5t1 ((15,2)::f5s0) 9 "QIgLQHEsoddpUiygsVAjVIkgadl654okgIFRyjyHd200xQy0zGTIGGckgvkOZCRJisxjjBIWVCFSVBF2GuUsoR5DHVWYrEDyspitCU48pONIxRmJOZsjTMJsw"
tip l5t2 ((33,1)::f5s0) 9 "QEMDGCN2BN4dHx4ODTDnaJIiSI84ICyriCynKKJJORUcg00xVQRNMNIzM7HjB7KzGKxIkYxATVCyywgxxiiWMMJFsrCAW4g0yJIEVUwwSYx1RSyhFUNEMQxLCAwIsSxBmxTZhQ8zZDzixMTFsYYxkPOPCg"
tip l5t3 ((33,2)::f5s0) 9 "QIwLYOzTA4JIBKdokhXYOFQjp2dilVkVBQkgX41NsjFDDGRhLQkQyjCHVC3cjRmJiSMwkphAW4gki54pVMRUNIfhdUNsrTEjDGIYUyiTNDCHdiySW2aJQkrbQls4"
tip l5t4 ((36,1)::f5s0) 9 "QaAsgJ5ULJICzjnZSSBfl6VHQrhOdUV2EeSfRGysQMTbMYriW0E1Q1MQYgkokjTmthxUXrnYQVBRUXnilRIwrbEjyMxiNjGE+L+xBkJOJKYhrbg"
tip l5t5 ((36,2)::f5s0) 9 "QEIC4DskhSSAXODgREFNMIGxq4XVJ2Usq4RERBSSAiFDxQwexLDAwpkYMMUJHNBM84sRER7EDLEGTHGIa2xQWJIIJInYRNNkdhR2UkhyDyjBzEsLDBTiQyxYkczDG2Qsos00JsSaJECRhmaYS"
tip l5t6 ((39,1)::f5s0) 9 "QaAngN12nYs0wU65euEVVEVDSh9URHdxDuFUYzbOZhIoSTMZmO2MbYxhbrl64RVURUNKH1REd3EO4VRjNs5mEihJMxmY7YxtjG"
tip l5t7 ((39,2)::f5s0) 9 "QIgKIDdJIiSCxEQFFSVF64Rd2R2NMH3ZEd3FtND5kYQyMSYgSMEkxBiGEsgwjIMIFlSVF64Rd0R2NMH3ZGd3FtNBK0YQyMSYgSMEkxBiGEsgwjIMI"
tip l5t8 ((42,1)::f5s0) 9 "QEMCyAjySBoXFhc84XLKjTCCSAjNMiyhF3OQspxRinPOUsoRJIQYMEsax4wrTMYKMWJFBIWECSR7FGECRAkrjxQZNMUsoULKUkhxI0so1inZDiTMWxzDAwpiGGM4kUxI8hDTCySStGKJOYcxbI0MCI"
tip l5t9 ((42,2)::f5s0) 9 "QIwJwDgLKIVBp2V2KIKd2MMZjVR2Fnds7IxgyYhjMwlMgw5yyi/bMaJECTBISFlQjp2ESyyk40g0kgRVEMdUQQ2xASMYWyiU4xsoSKxZokQJK4k5iA"
tip l5t10 ((43,1)::f5s0) 9 "QEMDIDsshUBOERCGRjQXJICwsq4gs5XYUVqYkiJKc4okkcEmNJIcwp2QxxMRKxzIx4YHGIYUEikJILdx7HmKYzKJMyMUMFhY8QprVnECncUGSylJIcWPId1FsImCYSZhbQkQPnERAslxLFmmMxJhTbbGDBo"
tip l5t11 ((43,2)::f5s0) 9 "QaAqg7VF4E0sodLKGuVUDLiOuEXcwfVBHi3dsjIzhKJbZmyBPi/TOaJRrM0yDDBZUIVCorzhlUVUEVQ0jK0yj7ZrK5kyBPi3dMQPIJZijCg"
tip l5t12 ((44,1)::f5s0) 9 "QIgL4JIyLmQVdASIt2FFQgkgRVDJSSBS8hkmIYpKRBV2V0eK2QglMrMxQxmZhDbZij0fYtXIzDyCUytGKYgWkZdpiGKJVEJY1DYSUhDDCMzEhIxhTQkwSli1dsQPIJbK0YzbQ"
tip l5t13 ((44,2)::f5s0) 9 "QIgKQFYkgFZ2EREQiSA+VJUXioospVRzjVQcMJTbOxIwowWyiRAWVC1W5mJmIys4ltMQHyyhT0QkhymnVBfkiWysjEjCGmFsQJKPKfiySCpkyCWyNGKYQ"
tip l5t14 ((51,1)::f5s0) 9 "QEMC6B04OOFB0cGughCAICSJ2IJIc4okhXZ2YYNERB4okhJzTRLFMjCI8ax5hLMMFjJ3Y2xBjmMwgJM00JGMIhZUjTCHZwiKdhrlPOcgpUQpxEROxRggMEOwkYWxLFhVnNMNTEGEiQmJIMMxjCI"
tip l5t15 ((51,2)::f5s0) 9 "QIgLQJIYhrg+hVOEuILKVSBtBe3ZdKIio6Yx1RSSBFWQ4jEsjTMPIzGEMgfVC1RBIwjMZGKzCbFBa1RqdBElldjSDVQRVkMdVIyNso8zKY7MyCYxNBJMUPMJIyM4wU"
tip l5t16 ((69,1)::f5s0) 9 "QIwLYEHgR1RREQlQEoki4IFQjp2eK9EdnY0speEVQ05isowrKMbIYrIMhNVIxBhBjjEyNDBgZVFdhYxFR5kd2NQokhCiRDsrIPbmtNmIEkTiySWxBjmEDEyNmmFg"
tip l5t17 ((69,2)::f5s0) 9 "QIgJ4EF2C8kgICSAVuF1Qt2EXdEVHMadUNKPKJKYjED4kWMEBJkVCySTsxiDysjM2MEBZUIdhYgxjVRVQRdi1VtNsQMO0JGOJMFlQtVOymKYwk7KzNDBA"
def f5s1 : List Center := (123,1)::f5s0
tip l5t18 ((19,1)::f5s1) 8 "QbAogZokhrjLYsgqEoRj5JomMQVInZUdEYRY1BRYpDUSGJisrKJIPQQIrOYpiCJysowoWUiYpJFi0VjkORUkPnaI7TQxO5jNsglDLhGRmKYp6RjMpkY4"
tip l5t19 ((19,2)::f5s1) 8 "QaAngQYJYliYxti0KgsRpIYsgUyNlTRGSEWNQ1nQYRLQVmMzMolFikEGrKYxmI0YrIMYWdp2LRULRWCFJC0LKiuZjGaYrbIa2PhHspiGYkhjMpm7M"
tip l5t20 ((28,1)::f5s1) 8 "QbArgQUCWJiUMTYuC2JZpI5Ua02FNtF6RGOnY1DSHIGGROFZjM7IJQxBNJMpimII0YrRpmFnSchpUVC0VCIJkRHaK0ZEiCGRisjZrRIi0EVshmZnpmM2ZGO"
tip l5t21 ((28,2)::f5s1) 8 "QaAqgQYN49C0KYI04zTIInQlNBTKuWcg5HIdGQfQ1ksghDWYrI2JKPQQasxo9NNtGtsgWVJ5e2EuRCEXnnRUGGittMgwhkYjI0JRIggYRimIdJmM2Yhig"
tip l5t22 ((37,1)::f5s1) 8 "QbAoAkh1AlhJDyC4qEUHJZGPQlrYVI2apGORyBpneKjUcgVRisrMJIPYQIU5imQicjIJsgWVolmuoQlYiaE6YuLIimTYxtNGIysglkh2yGKYh6ZjMppig"
tip l5t23 ((37,2)::f5s1) 8 "QSAnAZoI0JikPh2ZEQiNulQUtUW5GOnY2NnWF0eLhAjbYlD4QRSGZkJmbYyFlpZZpYtZI6ORaQuSJKZtDLQlNMglEi0EZEZmnpGbIMY"
tip l5t24 ((45,1)::f5s1) 8 "QbAlgeEMTYJmG0buFbbhVpWVHY6cg2NRyC0NZLQbMzMolj0EGrMYpmJRiMowoWdolCNJFi2VCJkORyD0dI5rj0JIzMpk0RB1shmZnpGMzDDg"
tip l5t25 ((45,2)::f5s1) 8 "QaAlgIQjKCeEUJmkYUhtSLRbZCjp0NY2Eo1ETiITMysokhYqEEUxiGIPIzDBIWdJUWaVC1ZEIZmOlaYti2jNGQ+JKxAm5IcW2ZmOepjMppjA"
tip l5t26 ((46,1)::f5s1) 8 "QbApAwhGCWJYlDE0FYI0JIH7thRWtl6RGFWNY1neF2RBhGMzNiWWKQQSspimKI2YrKMYWdJ2LRULRWOjpUotCyIju0MTYkjKyiSD0EUQpkZuZmKzGuzg"
tip l5t27 ((46,2)::f5s1) 8 "QSAmgQYJYSj2LhmoSj5EG0FNLRbkQVQanQuNktBWZtsglD4QRSGZoidNmtNBbSWJqEEVCJkE6i4tIju0MTtGbbiUSHJGZmYlGIyGmI"
tip l5t28 ((47,1)::f5s1) 8 "Q4CKBmh64VuOglhuFUtFuSSEZ5o2eLjZLYVYm2GIQlZiDuZNiW4W64meL5EImhNDYtKZOPTYm2JQyGCGIJkiE2JbQ"
tip l5t29 ((47,2)::f5s1) 8 "QbApAwQShSEIeQKYJSBWGulRW5JGEWeZjUcotDSETILijCWyCYy4QRSmEGiNmKymszhGV2nRZKRULRY5DkWNRJ6RitDzMomzGbKSIuEZDmONSmKyiTMw"
tip l5t30 ((49,1)::f5s1) 8 "QSAmAwg2iUJjLQO5kKhtBTTRqkhWNY1H4XREGJisoxFhqk0ZmII5m2aZBZa0ItFQuVCEaOlSi0LSTRkMuJbIMRIc00ZGYmZtmuyA"
tip l5t31 ((49,2)::f5s1) 8 "QSAjAwQP0GECSF5opD4yFNrQyFUNQ2dYpDZEGJiMoxlioQSbZpmInTZkZhbSWJpFi5UIZkFYWabmQxGmbKMRIc4lGKJmIyGRiA"
tip l5t32 ((52,1)::f5s1) 8 "QbApAjh6CViSiUPQJEFLJQViUCDaVFW7RIqdjYVikNRLhVGMzMw5CkEGrRimIIRzNmRjhZ2me6YQZWOjkVJC5JyFI02MbuYzK2ZD0FIohiNEpmK2YhhI"
tip l5t33 ((52,2)::f5s1) 8 "Q4CSCSHYLkWSGoLbhCPQmF9Cakjp0NjZ0GESGJk22FbhCVGRkI5m5pkFlpZquWLgoi5J6Tu4xDE7ZkeLhGSZmQmZtGmK"
tip l5t34 ((73,1)::f5s1) 8 "QbApgwg/Ylj2CZBtGkRoSsgVa2VOSFWdGY1neKjURh47M2JIWKhBpMpmYwhbRjGmIFlSdq5KhBZGIYQiUmLi0iOYg8jmMysgkoyIjbMZGZ0rRjmTs4"
tip l5t35 ((73,2)::f5s1) 8 "QbArgwQSQLSCWPQu2GYRQlG7mQKVadF6ZEOnZ0aLqdhhEIHjsriTFioQSTKZGII7RjGTswWWnq5kEFZEIZo5lSYti0m0Yg9CSsowpIQjEQppiuRFRjmbs4"
tip l5t36 ((127,1)::f5s1) 8 "QEMC6BymEjGziRJjiWCBEYuQWIRBQtEYUJOxJVIiTtDp2ZhVmGDGMZxAg4WEBE5zMxIyiMImMYSJEMhjGEMSwiFhEiE5SsRIdDER50ZCEVmHDEMSKysS2QwhsrKZsSymK2Qwg7OFQiYUYQxRhJhTFGEs7CI"
tip l5t37 ((127,2)::f5s1) 8 "QEIDWBWOEDiTojZIwzSOaRpHIjAiMkZmKJMzHZjMrQVSPOIRDIiECyGEFMIEHIQiEBISNEnMLQTMdD2KRmVFKYaYogmJGmsrKQgSJoRECMhspJ1IQQIIXKdOQQEhQsUjsUxjIPTOYjGNGFDiCJiH02YcYrFkSK0xbHGKytlQ"
tip l5t38 ((208,1)::f5s1) 8 "QEQDODBDEDM7EGKMtM5imRhDgjR0JEGIYQ0YhUFmhU4hkpIhUWcWUwgpybSMIEChI0SQ7FC4oSJFtiSCkkIRjCjmHmEiMWxBhxkyuQ4SbFTiWjEUoomUx5lIe0QWEhJBBxKEmFjyNjBQjOOMRCkdRDmHGKc6QkeYWxLOW"
tip l5t39 ((208,2)::f5s1) 8 "QEMC8BvIkcYPaIYYZnQ86OFotEEFZhAptI0oUcqcQV0lENDinKYgULRhwxjGQzOIKEzsQ0JKU4o5I4rCBhRjCRRhTFGFM7EhYRSEWVWi2iBVSlQQKUphwxjGIEM5DiCtDDiTHKIOFJBxhRjsUYUymFGFMzFg"
theorem n5s1 : ¬Completion f5s1 9 :=
  split_sound (46,0) [(19,1),(19,2),(28,1),(28,2),(37,1),(37,2),(45,1),(45,2),(46,1),(46,2),(47,1),(47,2),(49,1),(49,2),(52,1),(52,2),(73,1),(73,2),(127,1),(127,2),(208,1),(208,2)] (by decide +kernel) (by decide +kernel) ⟨l5t18,l5t19,l5t20,l5t21,l5t22,l5t23,l5t24,l5t25,l5t26,l5t27,l5t28,l5t29,l5t30,l5t31,l5t32,l5t33,l5t34,l5t35,l5t36,l5t37,l5t38,l5t39,True.intro⟩
def f5s2 : List Center := (123,2)::f5s0
tip l5t40 ((19,1)::f5s2) 8 "QaAngQoI4liYxtjUIguRqhiyBUmmdNJlhBjkOZUGEW0FZjMzKJRItBF7KYxmekYrIMYWdp2MREKR2CFUKQ0srmYxmmK2yGtj4QqymIZiSGMymbsw"
tip l5t41 ((19,2)::f5s2) 8 "QbApgZYkhrjLY0giEoTiOapomMQVI3ZkVFYQY5BNKLQtFhiYrKyiSD0ESbOYhiHiCsowoWJTYhERIpHY1DUdUPiHI7TQxO5jNsglDLhCVmIYojRjMpkY4"
tip l5t42 ((28,1)::f5s2) 8 "QaAqgQoNY9DUIYJU4taIKlQlNBUuuaUgQRSCEZAgQtlsh0OZisjYko9BF7MaPTTbRrbIFlS2XphKpUdEqIlR0GHK20yDCGRiMjQlFnIGEYpiCFZjNmIYo"
tip l5t43 ((28,2)::f5s2) 8 "QbArgQkCOJiUMTY2C2JZqj1RbTYVekbtJhCVjkOIUgYZU4VmMzsglDEFFTKYpiHpGK0aZhZWiWWdEQpHR4JUVCHK0ZFnIZGKyNmtFntBBKyGZmI2YzZkY4"
tip l5t44 ((37,1)::f5s2) 8 "QSAmAZYJUJiEPh+XaQqLuGaVGumEJWOjpUoWQiKhEjbYlD4RRCGZomZtjGFtLRppIpKWNjUfQqWJKZtDLQlNMglFikEJUZjtGbIMK"
tip l5t45 ((37,2)::f5s2) 8 "QSAkAjh+COEo9hWE4IaQ+JThVNCqQQlYcRUouLiEFZm2yCUPQRRCmZp4htCbIFlpWWeOnR4a0KjVIZNDE7mTI0JQIbZiGQlGIyGmI"
tip l5t46 ((45,1)::f5s2) 8 "QaAmAIMjKCeE0JlJImFoaJSWa2ihCVDmOhKLRU54UMysokhIuEUQxiGjyMwwSFlaVGmkQpJlR2ZjZ3YpjXM0ZD4krECblhpK2ZmII5jMppjA"
tip l5t47 ((45,2)::f5s2) 8 "QbAlgd0MTYKGG0XqFbbhVt0ZFYQlIOjkUg1C2W0GzMzKJY9BF7MYpmJZiMowoWdpSCFtEimdHmQ1CCD0IU5rj0JIzMpk0VBxshmZiNmMzDDg"
tip l5t48 ((46,1)::f5s2) 8 "QSAmgQoI4Sj2NheSEo+kG0FVpZrpBVByVDYuW0FZm2yCUPhFEIZmniE2a00FlrQiSOR0eZBTio1SO7QxO0ZtuJRYalZmZiUYjIaYg"
tip l5t49 ((46,2)::f5s2) 8 "QbApgvhOCOJYlDE0FYJUIyh27YVdJ5e0mFWOY5lahZlQYRjMzYlki0EVspiGKemYrKMYWVp2MREKR2NjZ1ikNJI7tDE2JIysokg9BBFKZGbmZisxrs4"
tip l5t50 ((47,1)::f5s2) 8 "QbAqAvQShaOh5ArhosoggVhvpUZupWEGImY5FKNQshUyCoswlsgmMuEUQpmaemYrKazOEJnaVmqREQpHjUNR4tFiNGK0PMyibMZspZ7hCU5mOWYrKJMzA"
tip l5t51 ((47,2)::f5s2) 8 "Q4COBlh64VuEIa0IhuFU1mupYQiJo6WNi5bYVYm2GIRkZmNqZNiW4W64iIiqlR5oUQuNWZOPTYm2JQyGCGQmWdNiW0"
tip l5t52 ((49,1)::f5s2) 8 "QSAjAvQP0GECSGZohD4yFXpYuFUOQ6VKLQuVBiYjKMZIuEVbZpmeITZkZhZa0IkRIqdHZkFYXduZDEaZsoxFhqolGKJmIyGRiA"
tip l5t53 ((49,2)::f5s2) 8 "QSAmAvg2iUJjLQPZkIhtBVaRpKhWOY5FqFkVBiYrKMRIc00ZmIepm2aZBbSWJtEQqdHRo2dYpDVTRkMuJbIMRYapNGRmJmbZrsg"
tip l5t54 ((52,1)::f5s2) 8 "Q4CSCOH4LEeocgtuOj0JhhYiSoQlQ6OlQYRYYmTbYVuEZEZGR6mbmmQW0tFkuSKgpipYjTu4xDE7ZkIioQlmZkJmbRpig"
tip l5t55 ((52,2)::f5s2) 8 "QbApgkh6CNiSiUPQJEFrYtUIiUCF6VF0rRYuVjoVi0LRbhVGMzMw1C0EXshimR0IM2ZGOFnbZbkY5nYaR1QqWIIQjTYxu5jMrZkPQTlRiGTRdmK2YhhI"
tip l5t56 ((73,1)::f5s2) 8 "QbArAvQSQLSCWPQzTYXhNCUImQKnSVl7aQQlYhGipJWGEUgeOyOJMSLhFUymRinq0Yxk7MFtLbuZDkmVHZo1nVimNVtGIPQkrIMKWOjEUppjOVERjmbs4"
tip l5t57 ((73,2)::f5s2) 8 "QbApgvg/Ylj2ChBtGpGhKyBVt5k6hViEZjmVqLi0Vh47M2JISLhF0ymZjHStGMaYgWVJ27qSOSlZ2EYlWKjVI5iDyOYzKyCSjJ46zGRmIW0Y5k7O"
tip l5t58 ((127,1)::f5s2) 8 "QEIDWBXOOOJOQjajDNEOamRFIQwIDERmYokzMVmMytBVM84lIxCRAohhBzHECCIhBASEixIgwpBQwhD2IRmdEKYaYpyKJGmsrKUgRyIRECCZaKWVIhRByEoohOhASFDRU7FMYyD0zmIxjRhQ0gqYhaTZhxisWVStMWxxisrZE"
tip l5t59 ((127,2)::f5s2) 8 "QEIC4B3EjGziRJjmtgiSY8UKSFjUmFTyISYlI8iYQlZkFWYYMYxiBBzhcQEDiDMxYzIwiYxhIkQyGMYQxLCIWJELEmKiRB0MRWdGR5tmHDEMUrKxLZTHbKymbEspitlMc7OFQiYUYQxRhJhTFGEs7CI"
tip l5t60 ((208,1)::f5s2) 8 "QEMC8BuIRFGD2QhhhmVDzkOFI1IQdmECG0yzBQtoRZVaEUkEClKYgVUpRwxjGUzOcoUOxDQkpDizljSsIGFGMJFGFMUYUzsSFlEJxBXScrIFC0ZDinKYcMYxnEM5TnK0MOJMIKc4TlHGFGOxRhTKYUYUzMW"
tip l5t61 ((208,2)::f5s2) 8 "QEQDOC9DEDM7EGKMtM5imRhDglRUJEGIYQ0Yh0FGzxQlqRSER5RZzHKfIkQxxAsSLElOxQqLEiRbYkgtUdGMLOYeYSehbEGHGTK5ThJo8UIZDJIorIYxZkiCLSFhISUQIExJhY8jYwUejjTFQtFSEOYcYog9CR5hbEs5I"
theorem n5s2 : ¬Completion f5s2 9 :=
  split_sound (46,0) [(19,1),(19,2),(28,1),(28,2),(37,1),(37,2),(45,1),(45,2),(46,1),(46,2),(47,1),(47,2),(49,1),(49,2),(52,1),(52,2),(73,1),(73,2),(127,1),(127,2),(208,1),(208,2)] (by decide +kernel) (by decide +kernel) ⟨l5t40,l5t41,l5t42,l5t43,l5t44,l5t45,l5t46,l5t47,l5t48,l5t49,l5t50,l5t51,l5t52,l5t53,l5t54,l5t55,l5t56,l5t57,l5t58,l5t59,l5t60,l5t61,True.intro⟩
def f5s3 : List Center := (204,1)::f5s0
tip l5t62 ((19,1)::f5s3) 8 "QbAogZokhrjLYsgqEoRj5JomMQUUiYpJFi0VjkORUkPnaI7tDE7mM2yCUMuEZGYpinpGMymRjhcidlR0RhFjUFFikNRIYmKysokg9BAis5imIInKyjCg"
tip l5t63 ((19,2)::f5s3) 8 "QaAngQYJYliYxti0KgsRpIYsgUdp2LRULRWCFJC0LKiuZjGaYrbIa2PhHspiGYkhjMpm7MFsjZU0RkhFjUNZ0GES0FZjMzKJRYpBBqymMZiNGKyDG"
tip l5t64 ((28,1)::f5s3) 8 "QbArgQUCWJiUMTYuC2JZpI5Ua02FHSchpUVC0VCIJkRHaK0ZEiCGRisjZrRIi0EVshmZnpmM2ZGOFttF6RGOnY1DSHIGGROFZjM7IJQxBNJMpimII0YrRpm"
tip l5t65 ((28,2)::f5s3) 8 "QaArAQYN49C0KYI042yCJ0JS2FFSeXthLkQhF550VBhorbTIMIZGIyNCUSIIGEYpinSZjNmIYgWyrlnIORyHRkH0NZLIIQ1mKyNiSj0EGrMaaJTTbRrbY"
tip l5t66 ((37,1)::f5s3) 8 "QbAngkh1AlhJDyC4qEUHJZGPQlrQUVolmuoQlYiGaYuLIimTYxtNGIysglkh2yGKYh6ZjMppihcjZqkY5HIGmd4qNRyBVGKyswkg9hAhTmKZCJyMgmyg"
tip l5t67 ((37,2)::f5s3) 8 "QSAnAZoI0JikPh2ZEQiNulQUWllmli1kjo5FpC5Ikpm0MtCU0yCUSLQRkRmaekZsgxha1RbkY6djY2dYXR4uECNtiUPhBFIZmQmZtjI"
tip l5t68 ((45,1)::f5s3) 8 "QbAlgeEMTYJmG0buFbbhR2iUI0kWLZUImQ5HIPR0jmuPQkjMymTREHWyGZmemYzMMOF2lZUdjpyDY1HILQ1ktBszMyiWPQQasximYlmIyjCg"
tip l5t69 ((45,2)::f5s3) 8 "QaAmAIQjKCeEUJmJI2FIbdJUWaVC1ZEIZmOlaYti2jNGQ+JKxAm5IcW2ZmIepjMppjBZSLRbZCjp0NY2Eo1ETiITMysokhYqEEUxiGjyMwwS"
tip l5t70 ((46,1)::f5s3) 8 "QbApAwhGCWJYlDE0FYI0JIH7thR0nYtFQtFY6OlSi0LIiO7QxNiSMrKJIPQRRCmRm5mYrMa7OFla2XpEYVY1jWd4XZEGEYzM2JZYpBBKymKYojZisoxg"
tip l5t71 ((46,2)::f5s3) 8 "QSAmgQYJYSj2LhmoSj5EG0FNJYmoQRUImQTqLi0iO7QxO0ZtuJRIckZmZiUYjIaYgW0tFuRBVBqdC42S0FZm2yCUPhBFIZmiJ02a00"
tip l5t72 ((47,1)::f5s3) 8 "Q4COBmh64VuOhtYmG4U64meL5EImhNDYtKZOPTYm2JQyGCGQmSITYltBdLRbkkhGeaNni42S2FWJthiEJWZjuZNiW4"
tip l5t73 ((47,2)::f5s3) 8 "QbAqAwQShSEIeQKYbLKJIFYVldp0WSkVC0WOQ5FjUSekYrQ8zKJsxmykiLhGQ5mNSmKyiTMwW6VFbkkYRZ5mNRyi0NIRMguKMJbIJjLhBFKZmiNmKymszg"
tip l5t74 ((49,1)::f5s3) 8 "QSAmgwg2iUJjLQOLmQqG0FFrQi0VC5UIRo6VKLQtJNGQy4lsgxEhztGRmJmbZrsgW00apIVjWNR+F0RBiYrKMRYapNGZiCOZtmmQ"
tip l5t75 ((49,2)::f5s3) 8 "QSAjAwQP0GECSF5opD4yFNJYmkWLlQhmQVhZpuZDEaZsoxEhziUYomYjIZGIFtrQyFUNQ2dYpDZEGJiMoxlioQSbZpmInTZkZg"
tip l5t76 ((52,1)::f5s3) 8 "QbArAjh6CViSiUPQJEFLZuV0JiUCB2me6YQZWOjkVJC5JyFI02MbuYzK2ZD0FJJmZNEpmK2YhhIW2lRVu0SKnY2FYpDUS4VRjMzMOQpBBq2YpkIRzNmRjg"
tip l5t77 ((52,2)::f5s3) 8 "Q4CSCSHYLkWSGoLbhCPQmF1pZquWLgoi5J6Tu4xDE7ZkeLhGSZmQmZtGmKFtCakjp0NjZ0GESGJk22FbhCVGRkI5m5pk"
tip l5t78 ((73,1)::f5s3) 8 "QbApgwg/Ylj2CZBtGkRoSsgUVJ2rkqEFkYhhCJSYuLSI5iDyOYzKyCSjIiNsxkZnStGOZOzhdrZU5IVZ0ZjWd4qNRGHjszYkhYqEGkymZjCFtGMaYg"
tip l5t79 ((73,2)::f5s3) 8 "QbArgwQSQLSCWPQtNhmEUJRu5kClaermQQVkQhmjmVJi2LSbRiD0JKyjCkhCMRCmmK5EVGOZuzhZWnRemRDp2dGi6nYYRCB47K4kxYqEEkymRiCO0Yxk7M"
tip l5t80 ((127,1)::f5s3) 8 "QEQDODBDEDM7EGKMtM5imRhDgjR0JEGIYQ0YhUFWxU4loxFKKJlMeZSHtEFhISQQcShJhY8jYwUIzjjEQpHUQ5hxinOkJHmFsSzlhJoVOIZKSIVFnFlMIKcm0jCBAoSNEkOxQuKEiRbYkgpJCEYwo5h5hIjFsQYcZMrkO"
tip l5t81 ((127,2)::f5s3) 8 "QbAuAb0pyD6mKaePaYV49lmYq0oVenl0lpBXRYQlRijIyIbZGITjGJR0IYYIYhmyGbRiGI0zBbS2XrbjkdGQ6ZZijIyRNiEE224lFYphJMpiGQkhiMhiOyg"
tip l5t82 ((208,1)::f5s3) 8 "QEMC6BymEjGziRJjiWCBEYuQWIRBQtEYUESITlKxEh0MRHnRkIRWYcMQxIrKxLZDCGyspmxLKYrZDCDs4VCJhRhDFGEmFMUYSzsIhYk7ElUiJO0OnZmFWYYMYxnECDhYQETnMzEjKIwiYxhIkQyGMYQxLCI"
tip l5t83 ((208,2)::f5s3) 8 "QEIDWBWOEDiTojZIwzSOaRpHIjAiMkZmKJMzHZjMrQUJoRECMhspJ1IQQIIXKdOQQEhQsUjsUxjIPTOYjGNGFDiCJiH02YcYrFkSK0xbHGKytlQSSPOIRDIiECyGEFMIEHIQiEBISNEnMLQTMdD2KRmVFKYaYogmJGmsrKQg"
theorem n5s3 : ¬Completion f5s3 9 :=
  split_sound (46,0) [(19,1),(19,2),(28,1),(28,2),(37,1),(37,2),(45,1),(45,2),(46,1),(46,2),(47,1),(47,2),(49,1),(49,2),(52,1),(52,2),(73,1),(73,2),(127,1),(127,2),(208,1),(208,2)] (by decide +kernel) (by decide +kernel) ⟨l5t62,l5t63,l5t64,l5t65,l5t66,l5t67,l5t68,l5t69,l5t70,l5t71,l5t72,l5t73,l5t74,l5t75,l5t76,l5t77,l5t78,l5t79,l5t80,l5t81,l5t82,l5t83,True.intro⟩
def f5s4 : List Center := (204,2)::f5s0
tip l5t84 ((19,1)::f5s4) 8 "QaAngQoI4liYxtjUIguRqhiyBV2nYxEQpHYIVQpDSyuZjGaYrbIa2PhCrKYhmJIYzKZuzBYmmdNJlhBjkOZUGEW0FZjMzKJRItBF7KYxmekYrIMY"
tip l5t85 ((19,2)::f5s4) 8 "QbApgZYkhrjLY0giEoTiOapomMQVJTYhERIpHY1DUdUPiHI7tDE7mM2yCUMuEJWYhiiNGMymRjhYjdmRUVhBjkE0otC0WGJisrKJIPQRJs5iGIeIKyjCg"
tip l5t86 ((28,1)::f5s4) 8 "QaAqgQoNY9DUIYJU4taIKlQlNBVUtl6YSqVHRKiJUdBhyttMgwhkYjI0JRZyBhGKYghWYzZiGKFi65pSBBFIIRkCBC2WyHQ5mKyNiSj0EXsxo9NNtGtsg"
tip l5t87 ((28,2)::f5s4) 8 "QbArgQkCOJiUMTY2C2JZqj1RbTYVVollnREKR0eCVFQhytGRZyGRisjZrRZ7QQSshmZiNmM2ZGOFnpG7SYQlY5DiFIGGVOFZjM7IJQxBRUymKYh6RitGmY"
tip l5t88 ((37,1)::f5s4) 8 "QSAnAZYJUJiEPh+ZJCou7VBTS0aaSKSljY1H0KliSmbQy0JTTIJRYpBCVGZojRmyDGF6VGumEJWOjpUoWQiKhEjbYlD4RRCGZkJmbYy"
tip l5t89 ((37,2)::f5s4) 8 "QbAngjh9AjhJDyDYiE0Gp6Y9CW4VdJyFuSOnZ5oU2KjSSmTYxtNGIysgllhyyGKYgjZjMppjBYjZpKYQRSBxlai4tCCBVGKyswkg9hEhDmKZHiCMgmzA"
tip l5t90 ((45,1)::f5s4) 8 "QaAmAIMjKCeE0JlJImFoaVpUaaRCkmVHZmNndimNczRkPiSsQJuWGkrZmYgjmMymmMFiUlmtooQlQ5joSi0VOeFDMrKJISLhFEMYho8jMMEg"
tip l5t91 ((45,2)::f5s4) 8 "QbAlgd0MTYKGG0XqFbbhV2lIIW0SKZ0eZDUIIPQhTmuPQkjMymTRUHGyGZmI2YzMMOFm3RkVhCUg6ORSDULZbQbMzMolj0EXsximYlmIyjCg"
tip l5t92 ((46,1)::f5s4) 8 "QSAmgQoI4Sj2NheSEo+kG0FVrQiSOR0eZBTio1SO7QxO0ZtuJRYalZmZiUYjIaYgWWlmukFUHJUNi5bQVmbbIJQ+EUQhmaeITZrTQ"
tip l5t93 ((46,2)::f5s4) 8 "QbApAvhOCOJYlDE0FYJUJIHbthVWnYxEQpHY2NnWKQ0kju0MTYkjKyiSD0EEUpkZuZmKzGuzhZ0nl7SYVY5jmVqFmVBhGMzNiWSLQRWymKYp6Zisoxg"
tip l5t94 ((47,1)::f5s4) 8 "QbAqAvQShaOh5ArhosoggVhWZ2lZqkREKR41DUeLRYjRitDzMomzGbKWe4QlOZjlmKyiTMwW6VGbqVhBiJmORSjULIVMgqLMJbIJjLhFEKZmnpmKymszg"
tip l5t95 ((47,2)::f5s4) 8 "Q4COBlh64VuEIa0IhuFeuIiIqpUeaFELjVmTj02JtiUMhghkJlnTYltBZNZrqWEIiaOljYuW2FWJthiEZGZjamTYlu"
tip l5t96 ((49,1)::f5s4) 8 "QSAjAvQP0GECSGZohD4yFVrQiREip0dmQVhd25kMRpmyjEWGqiUYomYjIZGIFnpYuFUOQ6VKLQuVBiYjKMZIuEVbZpmeITZkZg"
tip l5t97 ((49,2)::f5s4) 8 "QSAmgvg2iUJjLQOrmQiG0FdJYm0RCp0dGjZ1ikNVNGQy4lsgxFhqrRkZiZm2a7IFlpGkqFY5jkWoWRUGJisoxEhzTRmYh6mbZpk"
tip l5t98 ((52,1)::f5s4) 8 "Q4CSCOH4LEeocgtuOj0JhjS0WS5IqCmKliNO7jEMTtmQiKhCWZmQmZtGmKFliJKhCVDo6VBhFhiZNthW4RkRkZHqZuaZA"
tip l5t99 ((52,2)::f5s4) 8 "QbArgkh6CNiSiUPQJE4Ttl5VQiJQIXbZbkY5nY2NR1QqWIIQjTYxu5jMrZkPQTlRmZNF2YrZiGEhZ6VF0rRYuVjoVi0LRbhVGMzMw1C0EXshiGR0IM2ZGO"
tip l5t100 ((73,1)::f5s4) 8 "QbAqgvQSQLSCWPQ22F4TQlCJkCrS27mQ5JlR2aNZ1YpjVbRiD0JKyjCljoxFKaYzlREY5m7OFnSVl7aQQlYhGipJWGEUgeOyuJMSLhFUymRinq0Yxk7M"
tip l5t101 ((73,2)::f5s4) 8 "QbApgvg/Ylj2ChBtGpGhKyBVUnbupI5KVnYRiVYqNUjmIPI5jMrIJKMnjrMZGYhbRjmTs4WbeZOoVYhGY5lai4tFYeOzNiSEi4RdMpmYx0rRjGmI"
tip l5t102 ((127,1)::f5s4) 8 "QEMC8BuZGUaPZCmFmRUPOQ4UQ0yEnZhAhtBhRCcQXScrIOZi0ZDiHKYcMYxnEM5TnK0MOJMIKc4TlHGFGbFGFMphJhbMwgFjWhFlUqEUkEEUpiBCVSlHDGMZSsQcgUOztiSkOLOWNKwgYUYokSYUxRhLOxw"
tip l5t103 ((127,2)::f5s4) 8 "QEQDOC9DEDM7EGKMtM5imRhDglRUJEGIYQ0Yh0FWjxQhkMkiishjFmSIItIWEhJRAgTEmFjyNjBR6ONMVC0VIQ5hxiiD0JHmFsSzkhJs8UJakUhEeUWcxynyJEMcQLEixJTsUKixIkW2JILVHRjCzmHmEnoWxBhxkyuU4"
tip l5t104 ((208,1)::f5s4) 8 "QEIDWBXOOOJOQjajDNEOamRFIQwIDERmYokzMVmMytBXIhEQIJlopZUiFEHISiiE6EBIUNFTsUxjIPTOYjGNGFDSCpiFpNmHGKxZVK0xbHGKytkQSTPOJSMQkQKIYQcxxAgiIQQEhIsSIMKQUMIQ9iEZnRCmGmKciiRprKylI"
tip l5t105 ((208,2)::f5s4) 8 "QEIC4B3EjGziRJjmtgiSY8UKSFjUmFSRCxJiokQdDEVnRkebZhwxDFKysS2Ux2yspmxLKYrZTHOzhUImFGEMUYSYUxRhLOwiFjyISYlI8iYQlZkFWYYMYxiBBzhcQEDiDMxYzIwiYxhIkQyGMYQxLCI"
theorem n5s4 : ¬Completion f5s4 9 :=
  split_sound (46,0) [(19,1),(19,2),(28,1),(28,2),(37,1),(37,2),(45,1),(45,2),(46,1),(46,2),(47,1),(47,2),(49,1),(49,2),(52,1),(52,2),(73,1),(73,2),(127,1),(127,2),(208,1),(208,2)] (by decide +kernel) (by decide +kernel) ⟨l5t84,l5t85,l5t86,l5t87,l5t88,l5t89,l5t90,l5t91,l5t92,l5t93,l5t94,l5t95,l5t96,l5t97,l5t98,l5t99,l5t100,l5t101,l5t102,l5t103,l5t104,l5t105,True.intro⟩
theorem n5s0 : ¬Completion f5s0 10 :=
  split_sound (42,0) [(15,1),(15,2),(33,1),(33,2),(36,1),(36,2),(39,1),(39,2),(42,1),(42,2),(43,1),(43,2),(44,1),(44,2),(51,1),(51,2),(69,1),(69,2),(123,1),(123,2),(204,1),(204,2)] (by decide +kernel) (by decide +kernel) ⟨l5t0,l5t1,l5t2,l5t3,l5t4,l5t5,l5t6,l5t7,l5t8,l5t9,l5t10,l5t11,l5t12,l5t13,l5t14,l5t15,l5t16,l5t17,n5s1,n5s2,n5s3,n5s4,True.intro⟩
theorem special5 : ¬Possible [0,13,26,32,61] := n5s0

end LeapsInBounds.Proofs.K362Lower16
end

-- FiveB9
section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace LeapsInBounds.Proofs.K362Lower16

extendRow d135 135 universeMask "QBAwMQKAaBsFiBrBqYGo4EpAUIG0GyBiwSwbIGMGMErAnyyIClApSoiApRskVFQKSApSoVApGApyQVIEcEckF0FSBGgVMEcbBHJBcgRxsbBcKBKQFCBtBsgYsEsGyBjBjBKwJ8siApQKUqIgKUbJFRUCkgKUqFQKRgKckFSBHBHJBdBUgRoFTBHGwRyQXIEcbGwXA"
extendRow d136 136 universeMask "QCDA4g/FCBrEkGDA2QYwTQowygSoKIIwqh0IwohyDETDMasbFoI2hMOI8IlCsKQonCcWgmQJx9RSDKLVSIkwkMkGME0KMNIEqCiCsIoIR8LoYg1FwtHrFRyCUyPDKJCBQpC0JMMzIK2x8J1LUJIVSFI0okacpBiKegqQYgoKxQ5mCEJGMUVORmQEtmQ"
extendRow d137 137 universeMask "QAgICiCgF4XAZhAEwwG8YC4gCGjAOhAOrD8BqsDMgNiAtQLKA2oGsGUEaASMBksCtASCFwIsDVD7AroD8wsUBUwLECqwVwix7A5Q+gbwVwP6AqocgK4sDoQDqw/AarAzIDYgLUCygNqBrBlBGgEjAZLArQEghcCLA1Q+wK6A/MLFAVMCxAqsFcIsewOUPoG8FcD+gKqHICu"
extendRow d138 138 universeMask "QBAwPAE4ShIwGKBicEsCPBKgjAjwiwZwSQZoJwSQnFLBfoFEF8FBg7DCDELIFcJwVoJwnCcKQ2g2grBJDcEhByBVC0dC0SLBigYnBLAjwSoIwI8IsGcEkGaCcEkJxSwX6BRBfBQYOwwgxCyBXCcFaCcJwnCkNoNoKwSQ3BIQcgVQtHQtEiwigidwjbCJAuguIHMRHRBgUSIgoGkNFaZCoIoqOOdpgTnaY"
extendRow d139 139 0x4e239fcbc88ff8effffc2711cfe5e047bc77ffffffffffffffffffffffff "QAgICICgGgJgCBwH6NAQiAQwgBcwEggUQZwGGQCZB4gM0DrAloCSgPCAjQdQIEDqcC1AqoFLARUD+QBBQM0DsgISAQEqAiID2QDsPAQiAQwgBiQEggawTQFwQCbB4gN0DbAlICCgO6AnwIcHEDscCfAwIFLAQcD+QBEwM0BCICCgOSLAioDwQDy"
extendRow d140 140 0x4000000800000000000020000004800242a3e233b892bff7 "QaBwCgwZaMJMQIDCIxxBBc8hSIkyRjoWIKYysVSFJpUhJNKMIjHEEFzyFIiTJGOhYgpjKxVIUmlSEk0o"
extendRow d141 141 universeMask "QBAgKIJgWIFgZAvoC+cDogOgQB0gdHDsCBDqAgQIECAwWwWwWoFsFsFpAbMG0G0GyB0QHRwswtC0LQfMGDBhBhBghk0Ec0ZBHBHBGMB0gdHDsCBDqAgQIECAwWwWwWoFsFsFpAbMG0G0GyB0QHRwswtC0LQfMGDBhBhBghk0Ec0ZBHBHBG"
weigh g142r0 142 0x5003531180006a0005002011a80c7216791428401f5ddd79fbebbfeefffff "IAICAogQgEmQD4QOIPCwugNhAGKQBPEASqBOKB0QCKgEwYDpA0sEKA2IEZAI0YwvDyA6QesHKAvoNoBcMIMG0EAkBQEARRAEIQBuIHosPIEMGCAzICcgFDFwLxAK0IsDfBiQIwOEH5AZwEvBqgQo6DaAQJgRQYnKhYYHEAhmDQgE0F8CtCTDjBfBGgkEDIpQdDxxQaA9AlJAECApg8BWgdkHCAwhIsCwgIJBRAQkC6BQODqBuhaBEgTMTBvPLBrBtAgkBcQH6C4pICkgSwxAiCAUoEpAIhAIBALSB4KA1EBIxzGwvJAgsHM8EkJQWwRkBwQIoCmQUUOwqgqxkH0EoVGIWEBKDCDqBAUInGiARFOjRcxAyYLoSYEhR6IBCKhgTQBAwIwPAK6DBAIAgHyC4sGqAkiDkAoIBDCgbkDqBQgVIESBdsDSQJkB+gUweoEEqAvwQoEJQSjwSoDeQD+QDQQMjA1CyNBYgJEZDQg6AvQfIKsCjBjBawuQqCBgdGAmAmDiEoQghBDMQcywXRA4goJnHHGD4FAejA"
weigh g142r1 142 0x2008470a01a110428120100080c30810903011fdde979feabefffdffff "IAgwJwEIF4VFIcID5AYIgqzxiIgaIOsYwTRiBFIUEMMQmjIIRZx0LxcUwQVOIB6YaQE5hY4SgzEw4qFxLDE8JIEULMEzCUJwUEGIaULQ4kw8oXHCgqxcehRkQaSExKHEEGNMQJChIEIok0QUqIAICAqg+ZAYkA8hEBcoHZACOkB+QMjALcOsHaAjRMGzB5BYQFkORyAX0BDsBTEUC6gaIkJFDEDhAQUzAiQFJCMGhxCAdRDkA2EApoMDgECgLSDyA0IOwFMgYwRMClRQJUBYQLMioBCwKpAJKAtQsUCswTnEih5BaArigfkBugKyBWznBeg8QQcGAwEYg6CYFEcYICQLZApHAIMCcDwLpECJAmYJiwVIMED5AQkOggKCOwaoYg6knBcxaoUQTCMWwsxRQuiQjEIZcYw8cGSBcQGRAXkHDRiEQ4iIFiCCEkD7CUKwswSwmQiaCxwrBaUTHhZjJg0SjmCjEM5R4o5xZRARCjJFg+hIU"
weigh g142r2 142 0x1040012000b02000040280200080001011000241f7ddf7debebeffffffff "YAEAICWBKAIagF0LACc6AW5AAtqQAINEACNaADqYoAKOsAuMATEgCDIAQ4wDiwEzAF+MAeagAiEgH+QAfswBCyAHhiAAkqwEJAE7lCMAVTAO4cAZkgAnYQARGQAdQQAILIAfCOAZiACc6ACMiAHlmAFosAKkwCRFAEbwB6EAV8wKkCxANacAYbANywBl6AHeIAi4IgFaQAQ6QAqBAHTAJwwOpQBBZADJwGIYAS5DCA8lAuQJxQCboA7JAGeBQANkUB1oEcBXHIAgwKQPgSiAkRoULDpgmQJEBQhooK2xSBDGwSkGx5BkagtC7CqBDDhQSwqYUYUg7HCR5DkBqQFaBAKBSQKoFPCpBBTTINQoxqBBaEsTIhKBWgkgmjlCokoYE2Y7sSxTDCEkPSv5BBBpSoxDkMLEAQgsPFA"
weigh g142r3 142 0x2c0000100310006b0280248800098080010080801f5fddb9efefaffffffef "IAEAwJQPACZoBdCAbBEDEgDEkAJuQA7JAJyAiigHhAqsBRkAU6AYakAIKgG3A6QcEAWUDVAJpAtMGiAqQGgcBzQCrGAWggHKBMQBkCACmIApAoAkBAGugEnBTATxAG9AeCAW6MwfQKDARbA0oAqCBLAI0wNiAdggBMIBwiA+gJo4CUOAwoHSASBRaBNASpAFWNArGIjkBYwVgVQFJAoTlHgBAMCcDwBtBsAj6APmQHRAaEAR6AaQoD9AtoEkBMoAj6AV6ALcwfIBRoELAcEBjFAIwwC3MD/AsoBvoCUhUOwdIAkAwAgyAbJACACgJQoAuJAFQg0gGMg/AXECIQAwqA/QM5gElATbA5oBQwFowJiOzFAMMwCEBUOoBaipgeGEwKyBFAlkAZWwNokDMQFDAXUpQRogsQIDAEYEzAzMKkA6ICsAQMCYDwWgSjAfoEwsGCAjkCggCegTigNBARoIoGyOYCKgtBLDZAvBPCRgbQXmArGCkCqJA3oHBAK5AWkAtoCMKArkHME0LIKoTCrDSAgoF8CUwXQnBWwWoJwWIsGrERUfCpwRhGFCEDyFoZBeYRHFBOYQQyM2cNGTDzDggdC4"
weigh g142r4 142 0x38000004000000e4000001008201480140789a1b1ddd798bebaff6bffef "YBAgJgPB6MQGQgHqD4sCEYCKIBgg0NDsLIFyAmoFxgRMFMfA0sPsGaTBcwyglFIMQKiDbBxCQgFyBQMAuICqKAksRBugXwsQMIDMwUQlBlDZQRQMKFoHpAYJiBjB9BUICyGDhYoPCAXsbRAiQeJBCKBaNCxAQo4g6IBAabbC0wAEAMCgDwAbmgH4MAGMIAJ4CwAi8gBjgwATGgBTAoBniADjoA80BNnACAcAwUAKbwBjjB5AEbwEvANfAOVACCrAHOiQDKIAWCgBJaAH0CAB+yANMQBPEAKiQAWGgA6WKADH0ARuwDoMChAE7sAopQA3ugBXSAFdEAECQDMQrAYJACoQAuNAEDQUGAGuwDDIBtoAykBLIAtw0BGCAJIwAuDAvsA2aAZSAqwOECdAF3sAyIgCwUAkMA7cCEEQsQAxZwFVAF4nAMgYNgQAD6MBhA"
mergeRow d142 142 (mergeSafe g142r0 (mergeSafe g142r1 (mergeSafe g142r2 (mergeSafe g142r3 g142r4))))
extendRow d143 143 0x40060008000000001000000300000000000008001b1d5153e9b1854baedb3 "RQTgRkZC6kkkqJRdHkq5EqkiJ56RJJEolF0eSp0qkiI"
theorem d144 : Descent 144 := by
  apply row_sound 144 0x440104002001 (papers% 1 "YEICGD6QxAdGKNCxAwKCowzOxRBUosRF1FEFoSqEIiFoiLFc4kMkCooKDysaQREHIRxUTEoqEIYQyoyKh0ShAFYiZUIJIIMNFDRQfpNGIUpkhg0g0UAgwIgPhhDiAOiKNBQQFYoGJwuJHCAijIQxBBcbCqDyFQnKgmgmhU9IrDEcKBEQFQoG5xYkKiBKEoYxpBM8IoLIJQ4xaDyPESkPCcIgVhiMLHCEQUNCg0LB6jRZEZxYsKjRQ0Kg") (fun z => (z == 61) || (z == 65) || (z == 75))
  · intro z h
    simp only [Bool.or_eq_true,beq_iff_eq,or_assoc] at h
    rcases h with h | h | h
    · subst z; exact special_by_map _ _ 0 special5 (by decide +kernel)
    · subst z; exact special_by_map _ _ 557284 special5 (by decide +kernel)
    · subst z; exact special_by_map _ _ 371522 special5 (by decide +kernel)
  · decide +kernel
  · decide +kernel
extendRow d145 145 universeMask "QwDUEmZpYkgxEpGpbRGqfa+YhKXS/S+l7XS+iCta1T1pVuqVPqWUhl6/r6Vb9L/IIrWvvWqT+l064"
extendRow d146 146 universeMask "RwJoa4ZitHRPTn669E665fRPQrk+uuXk5Yrrr0Trrl9E9CuT665eTlg"
weigh g147r0 147 0x3f87fff1ffff7e7f7fbfdffdfff86ffefb1fbffff3ffffffffdf7ff7dffff "YEIC8EhBggwwJYSFGFtCRDMxwkSzsUQ9EMqchxlykChhkkxBc0SQyQpSyLoXFIIQgcphLFx8aUdCCGRpBbHRMSQWZQhHlJZRUYhsahcWQksqNKhMSFNlQwROLNKLJIURFBQ0pXacg52GlgEDAvhsFgVAumAkCQQMDKYCWysQJDbAztMPwWwTRJAIcCAh0UQSwlBBBrTBWcGsHRQcQblB/AiodMgdwaFBtAgoFcFaFzCgQmDrBvDhQSxSGQ0UewIyBAKBUgiQOxsQQFLCMIxaJRBMIx6CkFhQawfBEkMlC0ELECAQTBcEUOtCxQF4xQ1CqFTlYkNwgxpSxwRY2"
weigh g147r1 147 0x467b6cfefbfcffdbdfffe377b6dfffffffedefdbfffffffffffffffffffff "YAgQD6EgKZgKLDYkCQMApmBWYG7BAwIhgSMFTBAJBuwIzBIwK0ZAmkBnD8FyBxAgEArMG0CND5AaGB5BJBOQGkCJAgEAmQJVoHkFSDEGRAK8GkHaB/AloH0HQoH7AjMGzAoICMQCDDsCCgcQJ5AK7BnAkzkBAYGUF0GJAbwJcFpAI0CWwaQIaC0G5ALEGcCigcQboCRBGFAwYfCCFw4RkNFECBxEcUF5wqgTw6jmEwToXBSgRxwgNwSFBdSCI8VHMNFGwRgvx5QbWg0PxbAkFD0YAQEHQYAmDA2MB2MBYwcCQIDHsDyJBiYD63AgQIBQIECAgIECAQCEwRwIECARnAgQIAsCBAgICBAgICBAgCAIECAEAdsIsGkCBAgFAgQIBzsEcCBAgEB8cCBAgFAgQIBAYwIECAUCBAgFAgQIBQIECA"
mergeRow d147 147 (mergeSafe g147r0 g147r1)
extendRow d148 148 universeMask "QEIC6Gw8GggKOIDRByFEGmCDEMegkghFzvHTxMUUJIIIRFRKHCBk0WjodMQ8dPLCMqCk0yEolo1TRSFCRzKwggkgjExDcdEzxRQkh6NFRaHmodNEoyHTEPFxE0ISywtLKhKIsRXFXEA"
extendRow d149 149 universeMask "RwKYYqCKozWtZpK+vv7k+vpCvr7+5Pr5omSvr7+5Pr6Qr6+/uT6+a"

theorem fiveB9 (prev : UpTo Descent 135) : UpTo Descent 150 := span% prev d 135 15


end LeapsInBounds.Proofs.K362Lower16
end

-- FiveB10
section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace LeapsInBounds.Proofs.K362Lower16

extendRow d150 150 universeMask "QAgICgGAGSwGSCEBksBkjASoEsJQSoJGBuwbsEqASUC3ASSAtsEsDdCSCUDcQEqASUC3ASSAtsBtnA3QNzA3IDcUEsDdCSCUDcgN0DcwNyA3MCTAkoCSQCScG7BuwSoBJQLcBJIC2wSwN0JIJQNxASoBJQLcBJIC2wG2cDdA3MDcgNxQSwN0JIJQNyA3QNzA3IDcwJMCSgJJAJI"
extendRow d151 151 universeMask "QEICsGDAkjxaCcORMICgkxKGRkfFEHxsWiRxBaHQhFxDBAIGoSs8bEkGTxaGRyCfaNCMRaHtbigkxKGRkfFEHxsWiRxBaHQhFxDBAIGoSs8bEkGTxaGRyCfaNCMRaHtbg"
extendRow d152 152 universeMask "Q4DABLEVSVHbbV2nZP19N1SVJ2IVJUlRVVVVVX65PrnbbdUlRVVVVNXadp2IVfrk/X1VJUlRPrg"
extendRow d153 153 universeMask "RwIQSQmJQJKXRIz6+9bRPr4yqST1tEqkkFfr71tE+vjKpJPW0SqSQq"
extendRow d154 154 universeMask "QEICmGyBo4o4gjDUNTtRkYJDSCMIwixdUhaEofFJodHQwxckggNECVwqikCSaCspRcTHoVakEREeLDSCMIwixdUhaEofFJodHQwxckggNECVwqikCSaCspRcTHoVakEREe"
extendRow d155 155 universeMask "QCDA2hIUJGiRQSGiRokaJEDAowpCkKMKwnCqCcJwmQKMKQpCgsKoJoKwnCcJsKwnCqCcJwmgqgmgrCcJwmjzo84QCjCkKQowrCcKoJwnCZAowpCkKCwqgmgrCcJwmwrCcKoJwnCaCqCaCsJwnCaPOjzhAUxMTEtKIEsVFRQuSapkSUdHIdHEKqghkgqqCGS"
extendRow d156 156 universeMask "QEICsGwyGQyLDJwyKHCiMLwu1DNIIVFIZPKQLwu1DNHIxiFVCDLOghUShs8qGoTUIMs8IyssIjCMLwu1DNIIVEobPKQLwu1DNHIxqE1CDLOghUUhk8qGIVUIMs8IyssIg"
extendRow d157 157 universeMask "RwKYEr6+KS+vv6+/r5kb6+/r7+vhNL6+/r7+vmRvr7+vv6+"
extendRow d158 158 universeMask "QCCA5gSxMxBIoWwvHIJwnC7Cs8IIKwrOQLxyCcJwuLHILIdHx8LMKzwggrCs6HILIdHx8LIaQbNMLFsLxyCcJwuwrPCCCsKzkC8cgnCcLixyCyHR8fCzCs8IIKwrOhyCyHR8fCyGkGzTCwoyWlUjIiJUUlpVIUMiDlOyIiVFOU6GkGkGoSCMhCAqEgjIQg"
extendRow d159 159 universeMask "QCDAqBsFAWBQOBQQFBwJqBgUGAsGqOgfQQo6FzwohUVBGwao6BLB0jihUWwQRUUgohcEEKIVFRSBHFs8VFIKSFFxcgwGqOgQwfI6FwRwohUVOwao6B1BKjigQRbFRUUgohcVCiFRUECPFsEcVFIKMiJFxY"
extendRow d160 160 universeMask "QEMBCAVhEqNEoRLEo800qJFSxE8TOxETMhUVFIShRBTERCEHNNNEoqJNEIQhCPJIjIRNNOYTKizoTJEo0k86NFSzREROxM8QhURFIShJBLERSFHLNNIjITLMioyPEyoQiTxE5ikKiIqrTKqJtVSVaSRLVJHd220VJXIR6Y"
extendRow d161 161 universeMask "QBAgKISA4GAygkDTDTDJgLjDLAziQSsEbBegMSDsEJAYQ/Dc0DEcChBdAnoF6AnQWHAnoFYkCbBlHIdBlwceyQXwfrBygfwXkIYErBGwXoDEg7BCQGEPw3NAxHAoQXQJ6BegJ0FhwJ6BWJAmwZRyHQZcHHskF8H6wcoH8F5CA"
extendRow d162 162 universeMask "QBAwN4PAUGBEUEBg+KCrB6wig3DcGUJxzBzBXHwhBPBOQFqAgQzBXBAwdQwUOIFUPMERwRwWRMMQ1C6BlHQyjoFEYg/DKBLHsacKsHzCKDcNwZQnCDBzBXHxsE8E5AWoCBDcFcOsHULFDSBVBCwSHBHBXEQxDUMIGcdDSOgURiD8LoE0IMaPGwSzlExZAoQUjQjCxBcLHCAwIkFIUY5DI5AUDjgUTg"
extendRow d163 163 universeMask "QaApgRhkYUZGChDI886VbJVc85D1aNMjTFdp2nYgkkskndSHdTjCM7LPOlW1Vc85DzSp0nZXaNOnYgklSSS3U53Vg"
extendRow d164 164 universeMask "QEICkEgqC0IiBsYgqUIxgoSg1LFsKELDULN1oXC0KsVzlDZBBx0LsKXFIdxZFoLxcqErPEEQkSg1LFsKELDULN1oXC0KsVzlDZBBx0LsKXFIdxZFoLxcqErPEEQ"

theorem fiveB10 (prev : UpTo Descent 150) : UpTo Descent 165 := span% prev d 150 15


end LeapsInBounds.Proofs.K362Lower16
end

-- FiveB11
section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace LeapsInBounds.Proofs.K362Lower16

extendRow d165 165 0x1042888000011 "QaB8BFRhJRA3ZGyEESJjyWVCTNTUiIqORFLUQPMRs5CyKPJlYlNXo6ozJLezXajGUuZUBDhIiRkNQKGFGig"
extendRow d166 166 0x80002000000000000000400010180008962320f1e813fb "QwGwSg0IiH4qyFI1QkllZG02cjITVKqJRF5kJshSNUJJZWRtNnIyE1SqiUReZA"
extendRow d167 167 universeMask "RAWA/iIhC6k5eS6llq57qaWao2pOXkupZaue6mlmq"
extendRow d168 168 universeMask "QEIDmBFq0kOEIdFRyxWxEXEITFxLGx8aix8piRCEMyNGmPLOiSyUiREkkkRJFMUiyxUooQh0VHLFbERcQhMXEsbHxqLHymJEIQzI0aY8s6JLJSJESSSREkUxSLLFSihiLcrYhJOopTIxjmqjIwscDaBRg"
extendRow d169 169 universeMask "QCCA2gRR0cYUOMwzCSLLDMQnDEeg7DsMEDkiCsKw4UMIKwqwwQMGCsIw0h0dCKCKHIIsdEzwRyI888gozDMJIssMxCcMR6DsOwwQOSIKwrDhQwgrCrDBAwYKwjDSHR0IoIocgix0TPBHIjzzyDReQWQk5CEFFFHJIxxBwgLDh6IQ84fYiSBFYiS"
weigh g170r0 170 0x3a18ee4feffedeedbbffecbeda5ff7ffef66fbfffffffffffffffffffffff "YAEAQDEBHACLzAEPkACS4wAQAgBdaANygBecArKAKOwAubAGxEAFTwDKIAK6oA/iAIygNMAZEIAO2wCWMAeGYAeRAExQBLaAMVALFApIAWQQAIjQBGxACeoAa2gKzAENCgBeyAGBoEqACckAvyAEWIAnMAcPAFTo6ACObAGqIAW8gCfIBJwBhJAbQAhuJA9wCulAHOwDKwBALAKxAGfwZQAhEQAqMAVVAFwwMiAJkgG5A3wBC8ApCALmKBggCRkAowBNpQL0AyZAF0wOaAFdIOMARIIBkZCgCniAUQRQCtlAIAgIDAU4gAkIeAehh6AkASQEmJAMcAQMCqBDBWQHhwKIwKmBTBzESIPIFJANrAuIHhFBcQCfAgMKMWwjBGUYg8iwKjOYHaDkCQgToGkMjg+haD0CkggwVQWoNMPoECAkpoJQIBATwXmAisH5wnAjIGFwYIFBwQIC+x5AeDASkCMWUPlNGIJmwVCGcxSkMIDU8rGHHkDAKxIKhZRQIRAk4"
weigh g170r1 170 0x5544b5fafd7e9bcfb3bfc92353fd7eff47e6cbdffffffffffffffffffffff "YAgMCkBHAZDBUQeMAqopAxAZiBUgI8CFAtkAZ0WgGYgEagJyCUCUUFDBuwO5AEIYDfB+1ArID1HkAxwasCAwJENMCoKAnIDwgP6ATMC6QFcDowISARjAS6AUJAVwNpAKxAE+YD9BwUCuQKwEqwMRATICSwmgOSAksMCgMhgXGQxsLlDgoEZwXoLoSgqU0SwICCqNBMCgKAUTiQqAEAgM4EcAhBwCEDAXoBjIFqAWMBYoDOhcBaQF+QBrQEUgEAgPaAvIDdAI0QBTQEewNDAR7ASMC4UBDQE9A4oC/AU0DAgEcQCnAR0CdHSwFigMqAtxyATQoF6AX6FoBrQFogEUgWwFjAYxAFjAzoD2gEAgNyAvQCNEAR8BIsC4wFMwEfA0FA4wFNAQyAwQE9AvoBYkAtwE1AyxyARyAnICnHIBHSiQaICiRwLxQL0CiRsBGIBGFBCCAEEDBAqFAqIEDAwEBsQEgeBWC8EhAbAnBW"
weigh g170r2 170 0x10e3a150c91d865de6b7d260760b349e0177c7cfffffbbfffffffffffffff "YBAwKoPwcEkAzHAijgZEBxCyDqCMfaCaBRBQgJSBEgigfQeEAiwXGFECZQzAo6CUEiLAhkHIZBiQQgXw0geDAyUGqBQwUQSFBWgQkAqsDeUMMGLBqwLcJlAmxEHrAlMzBMgeQSMSgaF0LBEjoLRhDRsNEKUMCQgcJixxilFkaCJQmGgiFQwC8JjQmAQMCeBDCosDmMBIgXoGyHQQIEbAlwKaTBuQGiAtI8PkD8HTAgGBIcVBwgTQIMMIWUGE7DUZBOUCKKDaBChSJDyCaBPC8C2QC5CqAqKgygKUPED8GRgyQDIYC/BUUQUHqB2gIECMQNjQogWkHwkExkSICBpgTFIJDjOhabDBBgKw2BOI"
mergeRow d170 170 (mergeSafe g170r0 (mergeSafe g170r1 g170r2))
extendRow d171 171 universeMask "QEMDCD8pBTOYUjjgkhqNckeglJGpzIegijofHoURxaGMW2hhVGxxBs88jc6HJyRyOjjQkhqNckeglJGpzIegijofHoURxaGMW2hhVGxxBs88jc6HJyRyOjizkYlnEjDIrMUpuSmcxDJg"
extendRow d172 172 universeMask "QIgKwEM7PCLaCI46GoiEyqlPMiSzs6o8TIUsqJMhtM5hfaJLckxFK2xaV1Qo6GoiEyqlPMiSzs6o8TIUsqJMhtM5hfaJLckxFK2xaV1Q"
extendRow d173 173 0x6ed24b0182e93818282eb7638092c174724805175ffffffffffffffffffff "QBAwMQEopBSKcUhMrAQJALhAYxEFCJEwfw+wKZAPrJEIxgWQSzMGfBuwWyw4gUILwVwQRcRAqIFkVEIEQgMmFITKwKxAEMQGURB6gWxKD7A+kApskQjGBZCE0FaD3BqySwXIEyBhBXBBAjxFINRUGCBEIDIURAohYVFoKoWUNIIkFMhB6CaBAIBKUIAkCQLQgCQJA"
theorem d174 : Descent 174 := by
  apply row_sound 174 0x22000440104002001 (papers% 1 "KBCAhg+MQw8HQkokW7PEyiQ0QJCgsckVGToUxMYipISiEH1ILKJFMjURECQwQKCgsckTNEoaxMYhCIjo5BElAWTChJBYgyRJ8qgrFijkECmSc5SkgIMCID4YQ4gDoijQUEBWKBicLiRwgIoyEMQQXGwqg8hUJyoJoJoVPSKwxHCgREBUKBucWJCogShKGMaQTPCKCyCUOMWg8jxEpDwnCIFYYjCxwhEFDQoNCweo0WRGcWLCo0UNCoCDAiBsQFBgcA6SjgbsIiAvLDiC0IWwSCggczFwgwvHEBSYKxhDtWQWguiiQXsICAggsgtC8WwSihxxzccwtHkBgYLRhxcpBURCwFU5EQYEimGiAqETjAmMOxNEGBIpiiAsETDAmAgwIwbKFBgdOQDoJGCgUIZCcehkbIJCjBaIC6EwnCBAsUyDCHEBcYIlCcqYgaKBeh0ZHobDViQmwTiA0gjHRxB6GOgmhpAWmGELCTIBWChRUhTBIUc0jIMCwdCZilhIIiBzQwIHMUo") (fun z => (z == 75))
  · intro z h
    simp only [beq_iff_eq] at h
    · subst z; exact special_by_map _ _ 66982 special5 (by decide +kernel)
  · decide +kernel
  · decide +kernel
weigh g175r0 175 0x6d36d11fac878a31dda6ff9bac8fd7076548eec77ffffffbfffffffffffff "YAgIDODwCggLZALZAKBAKCAtiwaIE0CwwfkB+gKKAjQKUFSAswKkCwYC1B8gRMCpAgQKiAoQbQLLAloGMCqYCjAlQfQ6gJ6BRAkRaBCxLAuwjCRAuIAkoHcCkwREB8gLSBxAswboClArwKZgKMH6B8wK0EECugLUCPApMGaBhArGAkQKEC3C0IwJSGQKUFCCbEsHqBCQOCARIGZAZkBEQESBmLBEgZkBmQERARIGYJAiYwUFkCIMQiIFhQwQCIAQCArgQgCEkAKKQAgaAJ4LAKsgIpANxgG2gI8BRQFuwClwGecAnyAxMApED7AQjAScB2lAUkBwmAJjBpATcFEEUAo7AqWgdiAGmMB2gHvDxwGygHagF/AdkC6gHFAWsQYHcCcgCQMDDAUEAs6AdsBXEAYzAVRgNkAq8B/wToDnCEC1BhDwgC0YDkIDSB5A0MGogDOgIREYHcHCBOQC4QPQVMLoCcCIF4gOBgLjGCUKoYGgQA"
weigh g175r1 175 0x5803000b6a0082900000788100051440011010001f7dfffbfffffffffffff "QAgMCMDwBcoDsQCqIBIPA/QPZwGqgdobAQsDSgF6IASLAQTAhQJMG6AXsEhALTBeYEcCVATxALaAQEDMIA6mCogDiwFGwGKYCAgJsVBMwKsBbGAUsDgUCrBROQBelA1wcGAYCMgYQLTAQrAVBgISMMDiGiA6QCQgZEEHCZgZWwKhAXIHs4CSEDAg"
mergeRow d175 175 (mergeSafe g175r0 g175r1)
extendRow d176 176 universeMask "QEIC8DwxjEOY4schcWxxDo6Fxc6PLGlGIXHMYhciGoahxBpyTR6NFI0ejqzTRRDSxBxyFxbHEOjoXFzo8saUYhccxiFyIahqHEGnJNHo0UjR6OrNNFENLECkJbTYoohoQikECUZIUMEkQFFA"
weigh g177r0 177 0x6f9bffffbedbfffffffff7efffffdf6ff7fffffffffffffffffffffffffff "YEEDCBGIiEIiCR6FSseQUhCFSxSETmLFIeyxRDxCFR7EIUU6PETTRE88RNFEo0ROpBRh6FSseQUhCFSxSETmLFIeyxRDxCFR7EIUUyPETTRE88RNFEo0ROpBRkhJEZoSRiBKRBJW02Eh44eABADAzARgBGKAEekAFSIAhgkAISIARPAO+wBvxgEmgBYaAHcoAQBAMkgPRAIEAf+gAjewCWwBViAFFIA1UAWagB+kAIMsAjaAJMUAbwwJkArMAZNAtwBi8BJwD/oAQqgC8QUwU3AeMAV/APDBRAUEDUwDjGAEEoAccQA3BAB66AFHIAZ3AdEAnSAFNwDuoAk5AElAE1oAekQAaqgCkIAIzQEUgBqUALbsAQkgBj5QBwqAE+QBZyApwCvwCuQDpQBbsGMAv6AgwdQH4gToA8zALqwBQhgLSAN3AWTAOAQFhADLQNMIoCsIAGNmAKWIAbAVAGNjACSoASyEQdA"
weigh g177r1 177 0x70e7005ffffdce994d805a51b00ffbfd9f623d509ffffffffffffffffffff "QAQDAsASAFWYB0iQCkoA3RACVkAQiB4gENAbMyAR8B3GAQ8BBIDswdQEEQbA+IBvwEAwEcgGQUBVoBaQPcCegJEDfAeMBMQXQEsYCPAaDA7oBGoCOYAsSALrAosBTkA6oDIgHYgG+gcQSoDoUBIoAoTAjQCQkA+wLjAXbAvoHZQCWIRATEBloC+gQoDBAdaA0MBLwN0G5QEUgF8MA7EApEA5oCUJARTGMHkCEUETBUwQhIDaOAWYLBYFEEI"
mergeRow d177 177 (mergeSafe g177r0 g177r1)
weigh g178r0 178 0x1a3327bf6bf7feff7fffcc9df3dfb5f1ff7ebffffffffdfffffffffffffff "Kh4EioTjri4VhGMjYWki5YAQDAnA+AcRAgYA/SAEzY4ClANecB3lAXkBuIDEgJsFiAKgYDggYwqgLJADfQQMAoqAJYcBGQF/AbKA3sA28BWGAWkEZAI8DzAaaAswMggBuQesB7kA4FA8QQkAOqwDwmBggGIgEPAKIQBAkAVCAJiYBPwF9ALPAUxALkOiAPkBLQ2QC0gJMBuCQasBXCgFggiEAFQIBWKCTOIBgJHiR4E8Io8ETB6AQICcBIA4ID8PDEDmwTCQRQOiCSAiMCyYYhqEwdkAvQ6wOCBqcRAgwKqBSKCJwkjQgJAssDQQyCiFQnAuoagLjAQ5haCyNA0EAhQRMCKgUmCiUHaAq3GQdRqEoLEKQ8DegxCggI7YmEwiQQERLPMQEhA6cdig4CAQJRAoU4AQDAlAQgLpgCeIAk8Aro4DjATzAI6QFpAdIAkqAWSAhQE4gGqYDKgPjAMcQBAwM6A3wJiAJIIAcMNoAyCAqQHTAT5AFSQD8QGsBUoBHQCECQDOMCyIAcSAdKAXaHwIIgCSgHKgCIQCgkATxAMiAeggBgQygGggUGAIDB5Ac0CzAazA6oBfoAkQoKsCsQBVCgVsB1GBsJBsPA0ApBSBBB5AmBoCcGAQA"
weigh g178r1 178 0x5c8e3edf69aafff15bdfdf6013cdb4ffddad9fefffbfddfffffffffffffff "IABACAqA+AfpABFJgA28gAocPAMvAHxMAbcQAWwgL6ANygB6CAGZIAWSJAG5EAGQQAnSQAYTAfrAHdIAQYcC7AH5QAiQgDOICaYAfYwHnAa0AQkQAS+gBq8AU2IANnACcDAFEkAFAmANugAhegBakBioASOYA5KCMATygB45ABaLAVMAfSgBlBgFjAGYwCmQAv6UAUVAoIASOgEJAGuwBrBACkoA8kAfQgCHwHsJAExsAgwoAR0cARUID5wCjMJwGCISATjA4EAc4gA/owGpgQBIAVqD8AxQSA6MLAQwJYEIImD6CMIDxrIQiOxUeQkqCJjs/DxBscwqIJExEqCiJHwkjNSojcQME7EECKOhcRCpwmYWhcsZCJDRiJHJCwsiwmUQQKMcjC9CyGGOYg8gkQiBlThpBMoJBAAgMCSBCAvGAWSAZA8LQEuwRkApFAhwEcQD9BWgNpgIyAvw3D0F5AFHBwlAIagNJgLMCfAiwFKhrAWsECBMwI0DcUHqCgs8MMBukAqIegTwJMCUQBVsBkmASiAQkG6AaZAKxA2g6IAxsAg6D0KRhAKTDEGUDiYLigLg0DSQSCEEyIIBcx0CYODIFEE4LQXg"
weigh g178r2 178 0x2000c61f3902fe00938d8002092d8e01fd00818edfbfdffffffffffffffff "YAgMCYD4CQMATI8DdA5OQGpAWQPMCQgKyAssBZGCCB4gcwEwQD9bAgoBaiAPkGKAryHA3QUQJUC/Aa5QLiAyTCAbwIDBsQBNFBVAQCBmgPTAYJgwgqwFWQC0QD0gEoIAUcCWgNyCMDFA2iAYED8BGoDlASQkHLAmhsHsFAgaEJQSsCSPBQFg+xINAqQXMFRwgcZAEDAmAQgiYDKgSQSDgK0GzAjEB8QF8MQcoCAgwJBSwVVAskBpBMnHIEJw9DkGKEsHsCYgQEDCB+wRoPoaJHQYsCmQC+U0CegI6AiiSsLQrAnkChAVoWIBfB+hjDEEZAJaBkgfQgQECAmCg6EbBoZCTkDaDAkEIWD5GmGRAE4GySg"
weigh g178r3 178 0x1940069feca2fffd5fffec00078fd401ff2eedefffbffdfffffffffffffff "QAAQADAqAQgAMBpgAD1rIAAQUuEAACABMABObkAAIWOgAERcgAcwQAEGHAALd6gHCgAEUlABpQgAHJ+YABK0oAB59IADRrAAZt5AAGqfA1oAGUEABqpoAAlqRgAIaiAATCMAB8/IAB1lQAXTIAApzEABJYIAPHoABa5oAKlIAGgJQACrLoACCTAB7EIAHUQAPybAAfXxAAN5xQAOkMABvVkAALbMwADY5mAA1joAHDMAcJAAlhQADOpkAAYz8AD+KUAB7dCAAGCbAB9QgAC/vsAC+9AAWLiAB1SgAPqMAF3kAB0sIADfLAB2dABagwACy4CwB2MABGFDAB3sACgWQACYmJACf5QAeekAE0kAAUcYsACCegAJhhAGYFwBmwVAEdA4AAxmsAEDAYABv+"
mergeRow d178 178 (mergeSafe g178r0 (mergeSafe g178r1 (mergeSafe g178r2 g178r3)))
extendRow d179 179 universeMask "QSA2gViayJ8qVet18tMtWvXIpKJ16dStS/V69Ui9omsgkmsiLVr1pS/V7fKlXyKSifVIvb3Xy0tenUqJrI"

theorem fiveB11 (prev : UpTo Descent 165) : UpTo Descent 180 := span% prev d 165 15


end LeapsInBounds.Proofs.K362Lower16
end

-- FiveB12
section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace LeapsInBounds.Proofs.K362Lower16

extendRow d180 180 universeMask "QEMBAAV0xjSGRMVJbHxE0kVEEIhk0TNKhs5XNFSUnNNIQfFyVFToRPIlESyoTOjSCkxraGyxE0rHRctRc5EhsREyUhcQUk0RNInESzEHRM8kREIXJaUs9oTOiSDTFJZiFZnZSWZmc0hCFIdzSLIjSCIlD7RkDa0EkZA"
extendRow d181 181 universeMask "QCDA5gVx7CTBBCcJoRERjD0VFRMJQkQIwjCKERELwlCRRkWhUVFRkahcYQIRkXCkIQghMTFxcYhkYgnCaGRgoJMew9CUJIVFxLBBEREZCcJkCEIQghkXCcJwmUZGITExcZGIZGECMTEQvCMIoVExUXGIZGoJQkhcWERcWLFxZRUU6FxYs84mhUUIPOhcW"
extendRow d182 182 universeMask "RQbgWkvuSqq/uee/uqqS/pBFL7kqqv7nR7+6qpL+k"
extendRow d183 183 universeMask "QEIDgBaHMRMjTxTETzIVFxBBkyPNMUUjToTFISiTTRDEREyFxU6IjoTNNFoTEsUNHMTMjzxLEREyFRc5BcyPPOUUjToTEoSizTRDETzIXFRCMjoRNNFITEsUNK3IRFotmIQpSJbporKWnKyIyTopCGQFFA"
extendRow d184 184 universeMask "QEIDUBcCaGIdIhCPPCSaFToJI6FT3OTaF6H0lPOjzoZJCZB0RFUkhiGRKxaeOCSOhU9zoZJCZB0QgmhiHSIQTaF6FUkhiGRKPPCSaFTx9JTzo86xaeMGIhOXISyE5xSHCKkyEjRyFA"
extendRow d185 185 universeMask "QCDA2gxCgSCgXCKDaGoLx8LsNwvGofC5AqgmglCsIyEESIZDyGxjCURIgmgrCMJoKwkiQlGMbJEIJyIPRCGDAig2hqC8fC7DcLxqHwuQKoJoJQrCMhBEiGQ8hsYwlESIJoKwjCaCsJIkJRjGyRCCciD0Qhg4iIh5SIjHkGIiECzJEOQIIYiMQzkRAgzA"
extendRow d186 186 universeMask "QCDA2AxGBIYFwkgRoKIPzQhEodC8LoTCMawSIKoEE8IRhRKFyoZFNwrGQgxkOQojx8Uh8YyQpHwggkQMDQkgRoJoEE8IRSGw1CiPCUWwSoLIPzQhFlEoXKhsWyQrHQgxsMwuhMdGIdFskKRsIIJEDA0OoQkkYRnOmJFaDLE0ZkE0YQchgRA0gY0"
extendRow d187 187 universeMask "RwI4L0kEEkF0vqk9b7ql6RJ7+/rRb+pENSql7+tE+qSRJ7+9b5L+pG"
weigh g188r0 188 0x4002000d86d557f8c8000a004436c14608edddffffffffffffffffffff "YAQDAmgWQEtAMKcAjJQGNAT6ARCA9CAFKwECwdkAVyDrAJlAIcwGGQDZAK/BUQAisB1sCmQBIQJCAIDALOgPgwBuwFcwJpAGqgIaAUKAJsioAkUagPJQCtMBAsBNmA9IBZQEIUAmqAJEgE0UCPAhwaIAhaAIcwCGIBwQ0wFEPARglMDiUCOUkFaAUCC5QgQCUUHcGhQF0QMw4cD3B0CUEZARA2AhGHACBAKwLwL4KgFwQPEDRAzwcEAqsOlHMCogpBeUBewKiUCdB4wNMBQIBFQLMDXBQQEEfA8oCMcCdBWgbQIIwD8wWkAtIHTA2sIsJoBMlApwKyAyoDBBKQC6gfsD3AT5wO0H0HrCEBKkAtoqA4sRAxoBShQPlBWwKqBkwiUGkyGwlLGiSiQSFFQVHAjwZMFwoFKBHHMPFCoEYPCzA"
weigh g188r1 188 0x28c078001a09200b01994a30062000800301a3407ffffffffffffffffffff "IAQICqBZBIQGZAJaB0hUJwcIFSGsCUUG8iEwJUOQXFBdKgjBlBAQG6D88FcCWQ8KsyBoYHaB2MC8HbBmQHJAYSsCyKC8GSBOnBoQHCAksbFsFkFaJAmQIBgUwUIHKoNxyBAwXQSCwqQxBhR0YceIGDBpQXlEEBFEzEKgUMOWJEQiBRHx4JCgCAwLgFkD/AysBGkGoiC0C6waoCmwE8UDQUC/AysEUMSMFUF8FZANyBfBhB3B6QBTEAzoGSBtBGjsD/A4iwP8C60QERgEOgFYgRQuggUEjBnAuQblAoQXwmgQQJpAO0BIoEyAU8C8QDzDcCygJKAhoEUC2wRsYLMQHZANZQ9BIQrEiwWECSBeQFrERKDQsWQMwUoCTBGogeYwSCQ0FALQUhcGg4UAQMCiBZBsQCWQG5AUoFBATQKiBQUCFFICPD0PQUsTFosKIPwXEApsC3ByUFsOokCKQPmBEMEwuwL5Aig+gXxMGSBShAgC2yMQQEcCNBsw6cRCCCZQKbBegQoOMJEAyiyjTxhxonGmwoghLGEBIgkw+KKgfMXEChKEgTQ0hkegkGQi"
weigh g188r2 188 0x11801800000243559cd438501814420102eccffffffdffffff7fbffffff "IAgwKoFkZBOwuQFqMgoQPpMOmDCHMJkCCDDFkD8FaKh0NkCkKwkYNxDoEMEIsbBEwmQLkCUE0IoKFCZQ0QRFUyQvC7HwpBG1DSGwrBFC7cIkDqOgXwgjjyCCGGkOxghILwqJVmU8p2QyKxMejiBYJmCtVYBAgJoFkfBgcFSBShkPwLqAjIJsCuUDIUbAikoFs8FiEGBCgKUFhAJUELDCFIFMH6C0IIfDAsC3BWwJRAVkBKgLaBIgmwclDjBhAgoDEJBLD7DkDeg9B7AvQQEBVEHGMzEziwQEBCQKCh4wYYKCgQIrFlDRTtIbBagkPIHlYBAwJwLwfAqEigowcQQkBuw8UDJBSixhgZwnB4gcwKcPkGoGLAnED5AbIOMC80gVQmLBXBixBEUzBIg7GHAhMHEFMFMFJAbykBZAgMNQVoGMGUUUHhALRAcMHUCYgQwSCwnFseQYIBEgSNigqUkeNCcKkEILkElUaKKgmQGYEsMA"
weigh g188r3 188 0x34201054a400128080202042000a2000918008041ffffdffffffffbfeffff "IAQMCgBZAowI7BSQCihCBxBfAoILIIsKlJBOgXwhBQQGsLwSwwwXlFoagrCIgOoD4gjHICtEjiwJ7AjEAxlBDCCBWg0wsU8YgwgcQ4Q5AogI7AnMJzQXFAjQtAkoNkAmsaw1BgGBcESZQqKFRhiCAeoKIFUWMD5Am0JKGg4DUfFhcNAEDAqgvCoKw+wekAxIELGwJ6AhpMEhQJEIIIwlBRENQaIGJAeMEkFKBWgMEHzwhBzAgoFAgjGiwJkIsHpA4guwXQ8gqg6wJJQYxiBdDaArFBNB8gTQZFBQwKM0WQQQNoGaD0ERQMQwOEKQxAzcqCAqMKpgYoKodZA9GnBI3FsQIgUAmhgBAwKQEICqFw8REBWg6gRwswfFD5QUwKSB2wWGAgsCLEOywIcNlBBBZFIEiDCAqMCQwJsEosNiAXoUh0dBoQC4woUF7ND6DBQYQugI0FxwIKBVArkAgQbwugJhQQoEceg+NChxJQ6wogg5QoQIqQMIKHLCYlCQwY5ySwxHgTQpSJFgiCY"
weigh g188r4 188 0x1480090c1075210004c40a00d0808011d00100b5fffdffffffffffffffff "YBAwLIL4KguQFRAPCDaAkQXQQIFyFMFRQSQWoE8EkKmBJMwzsJwMKBoiQiwwgRxqBKgNiGscxkG4wDgciCqHwVQXEDjCJQbsHMEdwckBbGlBuwyxcbB7BAQbbBcgogLsGCBpAQbOLCIgUSgZkIxhR5DwSHCJx0NoWgxCpUcMMrFSlEAUzRULAAQAgLIFkARtAH8MAKREALYgGGwDHQApwgB0iAE9MAuRQFAwBU0C/AccAXEQB4wDbsAucBBQBv7AFTwEwwNcAJgQBmZABvUAYtAEWIAQ8gPSAC35ADijgAkjBSwA2kQAdIQA4UA2kAJnoAUEgBWsBFoB/GAE3oAr6APVAEJlBfALugCBwDNFACg6APSgBrsAYsQAikKxsHjACuqAeDAFiMAY1ASgwDkwwQAihYgAVaUASgwHiwCslEiQBARAciQ4QAjEArKAGakAEXFAioByhgagMINxLAcoVAIUNAIq"
mergeRow d188 188 (mergeSafe g188r0 (mergeSafe g188r1 (mergeSafe g188r2 (mergeSafe g188r3 g188r4))))
extendRow d189 189 universeMask "QAgIDiC8BDhcBDhED0gMRAWEBagFogWwIEBrsJwnBYgWoFkBaFAV0MwnCaAxQzB4gzGwWwnBagcwywnAa8CBBYgWwmgzBzCcFrGwzBbB5DJQzAVxwPSAa5AWEBagICBbAWkDEwnCcFiBagWQIBQcwzCcJoBrwzB4gzGwWwnBagFdDLCcDFAWkFiBbCaDMBXQnBaxsMwWweQyUMwciQqKBawWwqKBaUOwkQKwkwkYOwkQKwWmCUOmCTCRQlDo"
extendRow d190 190 universeMask "RQeD7lkmqSSSq5+6qS+SIqSST5JJKioqruoqKvqqm7k+aaSKqriY"
extendRow d191 191 universeMask "QIgLI8W0ZNGMYSUTbKi3EXKJEtoShEuxUssuIEMjOUluhHNJOxZRAwUZSNITUTMyUcTM3UwgjEFE1cRKxEfplSLLFoqPIVckTkKUvEykFI6JxLs4"
extendRow d192 192 universeMask "QaAsjytGshjtMxCpvEKhNGTIQiVTyM0RVqcxhBBCtWs1SsxGooqRm1MnJJLOZKheUp7K3KmhJCSTSKRTs91KkRLU0lEIQ6ElErSSK7M"
extendRow d193 193 universeMask "QwCiEkZNCZ3ZFdrntNXa+1VEQlHdk3a4h2Ldildr92XpUNTT3aVEX7TV2lSdiP+deReKRO"
extendRow d194 194 universeMask "QZAkAsNMU01SyjjTVLKRSyyBM0xTTVLKINMLNMLNNUsqNMdSyhQ01SykUsshzTVLKjTHUsopSyyNSynIFUEkZAwRkEkAhG"

theorem fiveB12 (prev : UpTo Descent 180) : UpTo Descent 195 := span% prev d 180 15


end LeapsInBounds.Proofs.K362Lower16
end

-- FiveB13
section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace LeapsInBounds.Proofs.K362Lower16

extendRow d195 195 universeMask "Q4CkG48iJaJdLYulUi16d22ESp2nVrfmaLY4hnJa1mIev4pJ3bW3cjRHVpWpSHr+3VNk+vnq"
extendRow d196 196 universeMask "QEICyEmJMNDSCUQhTFRCFIJxQlMIyMfwgh8kIpQhOKIQYgnDKMwlpwjJMQMIbCSEjzSFCUQqDlESPIxCCERCbMKIxkiCKCzJPGIXPCpC6FxU0JnMw8hiGsrNCUJIfIxyaCrCaZH4"
extendRow d197 197 universeMask "QSAtBJiUJIQrJbIkmnQlIqSVW3cjWKZDN2zJJ1RSslj2lbKmlVZSLSRXpiaMkiLaaaUioiSfdFaVIjpNJXIt6bp6WiZE"
extendRow d198 198 universeMask "QBAgKAbGCQQlB/AgoDRBGwfoJwxApyigXMFiLBbD8EcJsPIChB5BzBAPAzwKSEwbMESCCC8GECqUC1BagK0EQ8MIcQHiD8FcCLKcIIOsCXB1BswaixTAgIFqAsxkNFAsR8F8HpAVosKQ7DkHRgwhzAkQJsCQwyUFiAsQeoErBxBfB8wJI"
extendRow d199 199 universeMask "QCCAnBJCRQk5gWwUoOsOIFMZFQ9YkJMIIEkPwhCJARIJIFEMBAEkGCGMFCCsP3BAcF8EyMNDIgPoEsbGwXFCxgusFcSjCwSMNIFsdCsXMwig0g1BCQKIFkIwlDBQyYHCER1opQ8hqCsMIEKC8LxaHsIA"
extendRow d200 200 universeMask "QCCAoBIEQk4kEJQogSQgYEcFUbDsgkQUEsFUZDkrBQQEUPCgRlCaBDCZgTwUx0NSFCaBBCo4EFIQcE8FUdDdEBBoWwVwUqiWLEFBJBPGw/bBUQE8MmBFBPHQ7KQEdorBPBSjI0hQUkBPDKBTBQiI1so"
extendRow d201 201 universeMask "QEICeCkJsKxrCkbHoZJQwMR8SgjNTEx0WjhANsJQiwlFRqEISUJMMRY8exjC8JzoJWce0hyLSHRg0IQhMgqjMIwjFtkC8RGIVEHCrKiIVSHxJBEfCCaOginIhcSx7kHg"
extendRow d202 202 universeMask "QEIDGCgfHpSFExKERUIDREShEVCDGx8eqFjR8eiWUTEITEwgQfHoljlaGxxRMQhURCBFaGxyHR68S2NERKExMIMbHx5BZBMShURCBHSHRqHxy8S2xsfHvFx8cvEtxUUcgwSEhJy0C4SdyBFyA"
extendRow d203 203 universeMask "QwCcG4xkIkmkl1iaXaSTaaSY1kIkl2mkQhGkKYppJddiav4pJ9JdNJpJNdpJpi7+2kmr+vkkg"
extendRow d204 204 universeMask "QbAvhI4liSIQUkrckS3ViUnJOy1o8kqXIKKjlJM1JOy2xJSyiymdsksQ2nKYltWiPIJaJLO30jJotSMkkQ3VSmJRCIjyonIny0sqM9JNTSA"
extendRow d205 205 universeMask "QEMC8G2MCBBxRDCEbGxglsYxUTCUaxKExUkUNHEGlGMbFx0YxpAgMFqRlEsIxkVGxKRLGR6CKKjCmxTGRkdGM6FxcsUQax0THRkYkSxschyMjkaExUVFoZCCHI6KxqG2EmJQlmaME2G2YqOEDpg3Q"
extendRow d206 206 universeMask "QEICiEgiJQkInCE5AmgqhEVKJMxqCCEQjTHIbHQmkJCJwjOQcgkhMJCB8SLCUaXGECiCaPEzQjHlUchtIYOKwigsjxE7HoZGwmiMIIehEJoIxxVHIVoeIGIIR8KsI2jmVVaCQ"
extendRow d207 207 universeMask "QEICwCcJFLHsQhSHRsYMFIahkbFsKwlHIQkMHlPCbFIehcZFMeUkICwgY5BSGIXGxSHGFodKyyRY4Sh6GRMYwlCEahqTOhSGxUagkY6CEzUVElCkJRiOiRs7LJEmMihA4SJIUgMDZYSKKYM4"
extendRow d208 208 universeMask "QSAnArJKQkkidWMcki8jLJIQgQLMRSSJVRySiyyiiSSJckkpena4QckiVWzXZCNySJ1csojSVHJJIQl2uWbQ"
extendRow d209 209 universeMask "QSArhtizIp1JSdSCmnJp3ZFItyDCox1JScuyoo9kZldLLImRnIiX2Ka3aJdslNXTdUiXaIRFSpSXTUlJ3qklVyOo"

theorem fiveB13 (prev : UpTo Descent 195) : UpTo Descent 210 := span% prev d 195 15


end LeapsInBounds.Proofs.K362Lower16
end

-- FiveB14
section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace LeapsInBounds.Proofs.K362Lower16

extendRow d210 210 universeMask "QEICQCkJnHobCMIx40JIbGwjCBAix8dCA8JnCCGx8JxxgmOCsYjiAghsfCEIoKxKFGcShSaY0IIbHQhCRAix8dCBAkhsdCMegrEoUZxKFJpkGsIwjHJxCFoxRSZW"
extendRow d211 211 universeMask "QCCAkgnBYgUHC8Pwyw9BQMCsMwywSwWMTC7CqHDAToExwrDkMMEcFrBYgUDx7cSYLw7DTBBBMgg1GkBFBBERxAuNC8PQywRwSsdBKwohjCEOwwwSQXIIEGkBBBJOULkNBCwkgrBTDsQUJoJGJY"
extendRow d212 212 universeMask "QIQJ4KBUUcTNMhMSNEzTITEkOTLKNFRRxM0yExJRUUOPOKEzTITEo84jry3Y0TNMhMSQ5MkrEzTITEo84jry3ZDkyy+vLdoUxEQ"
extendRow d213 213 universeMask "Q4CaCoiI3dpXQxXaV03VtBEiI3dJSUciIPkpSUlJRkb1SjSVIlVNXTZCVIlVCmteqSV02T+q4"
extendRow d214 214 universeMask "QBAgJ4KAJqB5AnFAnwqgVwIMFY0FEKoCJCcDEwUwXQZoGME0KjgICAxQIBQbx6BjBnAllAlICHAphEkWg0wJcIIFMHUGZwlSD8CiQC8x40CVHoNQJcFzBZBjBmgRwUQ8QHEIICNDsCCcTCKBJAkEAwMKsE0bAhoE8FsHCAuoEksHBhRwMw"
extendRow d215 215 universeMask "SCAIYUhGWEo2PheOjIQhXjJ4"
extendRow d216 216 universeMask "SCALZI2NhaIh2WeGYuMlggio"
extendRow d217 217 universeMask "QEICaCELsJsJFOQiExcNyHMYeUKwkxSHQjNGHCjMwsU8rHo0sNTjwYRTY4VKgnCqJbxpAjCUINiBzEMSUKwsyIIQjLEmNKhkehMQ8IEDMJxDEmDcQhEYg1IW3EoWQo"
extendRow d218 218 universeMask "QaAlghOxTMU9OiyI50ysUUxDIs9SnM2zFNbEo9IwQLEmMzmKnIjzqjpUjt2KEsjRSTMqMnKU6yLKiIQloiNVpGEslo5DtIu"
extendRow d219 219 universeMask "QCDArgsCUNlCUE8TGQ+YKsMsNFDEcwQIMoNhMJQSFCUOxMZD44ECDdFDLC8QUE0JoLQRILQ4xkZEsPQ0hIsNMEDChQxbDCDEXDZgvDiDkMIEsJsZGRDDEEaEiRaGwrC8dFoch0PxLCcMxswsYYYExhBacWC9xTSGChI"
extendRow d220 220 0x7924f3e9349b5727dfffe4d25d9c9e7ffff7effff37dffffef7fffe7dffff "QEMCYCsM2XDaESx4kLnCEIkC8IQgFFDRQ3SPPCA0KQm0ZJZXDSCMIINaRh8IBALnCEeQLwlHCA2x8IJQ2kYfCQs0RCBBE0ekLCMgIj0Ux42XiONMpDiEBCSuJg"
extendRow d221 221 universeMask "SCAJI2EY6E6hGGIRiYThOSIi4"
extendRow d222 222 universeMask "QEMDWCMQQIEKgijR8WzQgJHRbMQShqExEQh1TiRpAgQiHo0fEMITCxE5joQYbFMWUQxcUhzEkFpRqKhAgTFs5BiFIRExyHxEjHlF2hkYhbEkELErNMhsIbU0SxcUhiNcQiTIT0cwYJEyBpqTQTVxIpjSDShtBFdEQ"
extendRow d223 223 universeMask "QCDAugkDTDJQ9DLC6BJDMJiAqw2wyUM7HIfCsNQmKDTDJQ9DLC6BJDMJjQ0YKUglCBSEElCMJwoQLw7GMPwjMxkO5wqw2wyUM7HIfCsNwmQSUJQnChAxD0Ww9CUrGw7kOgvO3C8awQTQggkgSMQKhoUhTEhUKGKFhSFMSEx4OAmYg"
extendRow d224 224 universeMask "QCDAyBsokNMEhQzGsMsITwtEGD7D7DhQqQegtCcXBKKDrBGULysEjFR0KWKBKYLsFaGECJRJA0g5Gx8jCsNRVSwugiglFZwSsOsKFCkSxiDUKQhBEQKkD6CMXC9sZDE91DiHIJxtEJBGscw3BExskfEIXEIEUaCMeKCRijDphgaKCxjAQiK"

theorem fiveB14 (prev : UpTo Descent 210) : UpTo Descent 225 := span% prev d 210 15


end LeapsInBounds.Proofs.K362Lower16
end

-- FiveB15
section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace LeapsInBounds.Proofs.K362Lower16

extendRow d225 225 universeMask "QEIC+CcIFcIsUhKCMSKFspRsSxyHQnzSDAmU0IsWhCHR4txZRpAmVxAgXHoJTsIMiCdzxsyILFMpQjFMch8JoVnFRqCU1oazoJXExUyMUfMwtUsIehMIRJjIgkxoSJEytnhGa4QcZudDoOU"
weigh g226r0 226 0x5f3ffffffbffffffffffffbfdffff6fffffffffffffffffffffffffffffff "IAggLQJAwcK0QNILsJQiJGnEw6QNw/DSEILCQocLRJAUoEKUTHiwxBgYMIWYNEBCUNxUIxMcgghU6FUzoEdigucMQQkBFC8Po9Qsw+UJRSD0JILNoJJIYg5HECqDMFZAVQyVMEUSh9AkPFTSFCgSFkKzhURNPMUJgSBZEWAQMCiCQERwMUCWQCogSIEMSEg4RwI0FCDEFkEokCWcHMFxDICagTQVwkLAywJAgHZgRQRsCKUGbFMHqB4wMsHZAnDQsInDECMQGsFECigdFBQUCPBfBVHQYoKlCRA6gIcpAZoEyBLBygI0NQxBvBKQXBLDaZSggCsMHDISC1QoGwUHCAdgqFw6IQAgMDCCQDMcBKQWkAyIBCoPQJkCsJAzHA2wNJAI8BIwOyBVCsFYkCccBHQSkAsoDshsCRAQIsBDwJRQ/GIDIYQQDOUDnBzAyRkFqByhkHSAWCDiOgawIooDCcGcFhAJkBNQLKBmgJLAulAuQawICB6gICArQVIDzCEFqHoC/AlEAxoHkChCjA/QpAQcEEDsrNBmg0kg2CEKQIKFFDQSAihwEcFaHlBKEAdDQmCsCWcMgsY"
weigh g226r1 226 0x20000bb006c0f6009d3fc20325d8c97cbb151f9fe020926c443e7f879fffb "QEICWCQIjBSFoLoWJGnHzkC0VFI4sIHCGQehiCCCAs0UIGnsSUbHRiGoShggsgTOQIx7PJsUVoakjI0kKR0xCx5RrCRAsnEnIjTyoMhIUPEUdhIoooSKIIEBwODoxSND4"
mergeRow d226 226 (mergeSafe g226r0 g226r1)
extendRow d227 227 universeMask "QBAwMoKwK0CkQF8FEGKCULQWCQKBwQwRkCcHkHSHRECwEAJUCiQHcGcEqDsLwRCgIkCMXoPwQlHx4gCLAmoMwxBDBDBAUFsHMLx8KjQIZwTQREDMFkGiFR8C2cCNB8g1DcNQQQRlAgQZSw1CpwVQTQSILQrNJcBAQVwWFPICUEsIRghTBI8hExUoQCsXCogVgRnFoWVpTg"
extendRow d228 228 universeMask "SCAJ42KhCE5YdiJ4WhS4uCDg"
extendRow d229 229 universeMask "QCDA3AhHmCJQQQuw2hcLIKxxgywmw2UfCLHIfFQRyHHmCJQ/C7DqFQqgtECwoxMcUOQ02YKIIwmQMz2g9KyQux8KMXMYMsLMNlHQixiGxsEdkCaCkaQMzRKDk7ULsfCLHTGaBNDkJzMEcbJGIRHoQwkGSCAqQWimISLTEsRQUChDIxjEZUQSEYph2xTLQSI"
extendRow d230 230 universeMask "QCDA0hsxg4YKGBEwogpCULpmCrC7DBQ/HsJoJSR0Ehw4YImBCwsgtCsLJCgRlOQLIJRaDRgvDSHkCk7BKh6wpcVCMLIQIC7DLCxQ9GsJoJXCEEZAtDaHECszBIgiiwpJEwhDCMUkbIh6HR0XEoSg5CaDEIxexYcIUrCJBwlCzSj0kJIwkQIuBHLIPag"
extendRow d231 231 universeMask "QBAgJoJwMRQJhAKyBLBvBLAmnAimFFB1ApMIIE8CbBrDg0DYUCQQCqgQwYwZQJAsEUewKBQJEagKWIApwKxQfQcsZCcGbBHBqg9SKIAnGCJQZQJjGoFUCVB/DxQJ8CwUCTBwQXBvGoKQVIE06FlAvx7B7AhoIw6UZNCyAgwIcJsEA"
weigh g232r0 232 0x7ffffffffff7ff7fffffffffdffffffffffffffffffffffffffffffffffff "IAggJ4LASkCENRDDUE4kLHB1DBBUPw+gQBMFhAzDEUwTQRiwuwsYGsYhRx6C0NkDMIzQRQQEFQ2jTFGCQwcF0LEDMOQ0gwkUNQ2QMxUTDkEDw1BEIFMQmwURkIwzBCIDLCKPHh8dUTORBQaG1OhoE4RFACAwLQLAPhAMcChCjBTARwkDmcBGwTkBvAtwM6AmIDqEQNJAMkDXBKwcwPQsDVAyoOGAQ7BjB6YD4gL0DcYDtAsQLjEQI8HUHLCbBMKAxnAUkHxAPkDTAoIEaAQbA6ICBASZAawhBdAnwJ7cFMF0CCglAisG5AEKwbIDOgI8HMGCA+IJQbIBFxqAhsH4IAhBGg6gfICWFQkQxgwEQICFICYgZgSxhEYaAggIgLASEBDBBCLDkFwkPnBrDhBsEMEaCyHhEExARQ/HsOQYCwTQ0ggYEbHHBmg9BaQEE0ZBVDhMIMw4PnBrDRBcEEEiCyCLBmg7BaQEE0ZBVDhMJMggKSRrBcjxjMxaBbBHZCA"
weigh g232r1 232 0x9c4dffa59ffffffffffe967fffffffffffffffffffffffffffffffffffff "QAgMC4CwBEEAoQERCDB9AUYkDscBjwKZAJUCrAQKB2gMIRA/kAoQPEETAgQEmLAswLKAimAUDBpFGA2ICVAQ5AJMKwKcD3A8MfHwLUEaZAWigPxwGNAuEAkwKkDygJKAvMDagKEBFkAxXAmwPkBDNXAsQRIcQPkBKjQWIBIwVIEcFKAjoF8LIBEwNKBGgWQXAgBnHQ9MgSIFIVDIaBTD8Jx6BMgUASwk"
mergeRow d232 232 (mergeSafe g232r0 g232r1)
extendRow d233 233 0x4f249fff27fffffffffffc9e7ffffffbfffffffffffffffffffffffffffff "IAgwMAKw/D5AjDkOIXFhEXFkCsMwygtC0NBAPw+QJw7DqFxYs0yDEMFBDBCLDsOlDkOQ7POhcWh8ejzyhMfHkC8MwygrCsMEDcNlD0PQzNMhEQgjCKNNMYOQjCKD8PkC/ofHxkbGhAIhUawjERAWQp2EBrHxEQD1D0KdhxB5AEDAqArArQdkBtAlw0FAVFHwaQZIH6AxBACrBwQCPBFCyDI8EUcUOwZIEYkFxgLUGMJIYhkcgJUEiMQcEQhEEBTBHBwgMqAoECcpQJsCFEIKoEcEKB9BagsIAnwI8LoCQUHcTBemgIUIwQxiBYNDQVD0kIwog4ZBMghBAKIKQuhhgyOZBwJRQSEgkKAEAwLQKwPMAgJACVQEvAWDA8BEBaQCokA6QCoQHsgpBjAXQQAXMB8kAdEBmwHag1AegsFECggFlAMEUAmmwuIBNAUJQzAIhAW0DuwEfDDAJPArIHyBcEgEvB6QBwwCPwKjAWcDGQF8GhQFpAe0GkBosC0QAnzA4MB9EA7wPMAoSGwCpMGUArcDgUBnwJEHSAwDganCA4CpDqARcDpDgaBKFwgwEzAthgNhgDACAPMDLBmIOKBOYIiBI"
extendRow d234 234 universeMask "QaAuAkMQyJMrESJTCyEaNaKySIklChBDosis8iy2PMz0UTQkqdsq9SNySUnYpkSLaIyUizCDokjMvUrdciJRTLNaIqM2lK2CEgbSkhUgFGpoq"
extendRow d235 235 universeMask "QEICyCQ5KFRKsREoRCMUKFEIhEUjsXEoVFwgKOSjxSOxEWhk0UOaFxSCBDoRKYchkWhMahaHsSgghiOxAoJEIhkQhLCE6FxFFCCEyIsehSFsJIShKCDHlHIsUhEchCHMUhBBoRGhEWVhUSCE4wwPxI"
extendRow d236 236 universeMask "QEIDQCgyHToYQ6FRssgkYQWjRCMxUYjyRA46GTIaQQhcbJINwkjRpSRyCdlFsTGoWQTIhkkRFMXMmKEEFosShLFxKNNEFFMRFoWQTIhk08WxcyTaKh1Tx0yGoUxaxEchaMLMMMIFkZmdCqIYwTGEeVgR0jmI"
extendRow d237 237 universeMask "QCCAwgkCpA6wzHMKoModERkaJBEQKsPwowRIPoKQxGRokJEDrDEawkgwhssIR44JQmw2UNMPQ8YLoJMLpQtC6CBAkx8ULCZBjD0NsJoPoNwnCEIGCyCLCzD8OoUQILFzGBYglHQlcFkJHLHSQkjMZGB0JQjOY4Lh8dEGEAxEHOEXJRmFiHI"
extendRow d238 238 universeMask "QCDAzgkBMQJMbCpQ0hs0PyiQ2QJMEsJsMIcg+gpOJDhBDPDpQmgjEw1EjwRzISQahUOIUQKofBGxhA5CSFTwsguiTSRkgkSQYwQwiwymgRIdGkCCGwTo8aQOQih8kKIIoRGIJyMFLCURFILQgw/EkCsVEEFhYchQgdOcaEqZjBQZFmccHBR0CcYYwMRA"
extendRow d239 239 universeMask "QEICgGziQuYYghKgpUKIfJOKZhSDWiRkah0VCIoLGCCGzoKSQoj3HjRZBaPFIcQcUxA2joIxkIoTJKjoSPIYNIUxsVKgjGxpA0QyKgjLCKLGRSOpBJBMLxLCxByHGzI8IA"

theorem fiveB15 (prev : UpTo Descent 225) : UpTo Descent 240 := span% prev d 225 15


end LeapsInBounds.Proofs.K362Lower16
end

-- FiveB16
section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace LeapsInBounds.Proofs.K362Lower16

extendRow d240 240 universeMask "QCDAwgsCMECCMdDDGw/GiQqYMoJR6BBHQ0gURgTCMECCEdC7HQ9GiwuUIMLmCkKsNlBFDTNCEOQwgyxNQhER6ILCpgyglHIPx0NIFMaQOFBHDLNCEOQug0xVQhERyIQFULQgwkggw7CUKRFsJOowaZjiRUWISGBFhksVFCEhg6LFAuY"
extendRow d241 241 universeMask "QCCAnAkBKYGEESIxLBHDcZKJBUQEqCsPFHwwgtDcIig4YEUFKCDbDcFqEjAXFBUwUQ8UPMMwQFDCBAhKBYwkg4QEkXYsYQMoMwsUKRaBbDsawQQgUEEOQSIKoEKFToPEC3PIwYR7NGxNQshKDRQ8wlDI"
extendRow d242 242 universeMask "QEIDWCgrIhzGRTFRcokaQWhsqKxkQhyE2NIyoaxkSxcVKKCRlCiExhSUxhQjOhqCCEovPJPcRCKECxpBSGTIrGRSHcRSFlCU6GIIoSio8sRU0IITsKRMWxHETo6GzcShMtITYQSQ5zRJEYgTQXc8Q9GIBJY"
extendRow d243 243 universeMask "QCDAvAkCRwRRTDhAlDMJRIkNkCTGQSMMoFqD9QgKCBwQSsPECkKQxFCw6cexpRcKoKw4UOVGEDEEkiFw+hrCELCwQEGsfBCw0gUoPSRzC0NFDqGEDkEkyLDqCDCEMEDEPEDUyDsQwzCaGzSIREBJCZzzMaQcQg9IoZNIxhB5DhcgMBA"
extendRow d244 244 universeMask "QaAmgkMQ7cQyoUjJ4lkIyyMqSEIsokQQQ1OxCEoiJihAg9oQSmzkM86o9OrJEUKKQrNMyoiOnIzkK8ioRTaIQ9EEzsuzrJSaZCA"
extendRow d245 245 universeMask "QEIC0CgYxkYxKO3CMIiQiQ7GRjEIJIIJRo0YxcYxSENwhCAobCggJHbMUMxqNawinIhKHTRiQsIkFMXGsyCKCDHIhQ1GIkicIpSIUhs0akQLQgcIysTCDJIiMWhYeUTMLKOqGcRMScoYgsY"
extendRow d246 246 universeMask "QEMDKCoUh7JG6FxcWEDoZGoXEQihcbGBAehbUXaGRkUMGobGlGWjQmYQhJwlCMQhMfpo9zVYRFo8agpGRKFxMYxKEHER8JMJRKJd81TkHRcIobFRpG98VForypCSmajCxNrJghY8lyMUBYY"
extendRow d247 247 universeMask "QEMDICg6HwiUROhMRFDmhEUhjNFIbFzxQ0yCMeURKhcZMLCxAsUI6cImFIIGMgknJwghMkVJFsWOOhkShrExSFRkTEIJIaYqHo6UIoYhU8UxTDCoZGMQhdRDFxMaiIayCkRBBzadyhVJlhQkmiSSg"
extendRow d248 248 universeMask "QAgICWCgBXEAUDBAgEqgI6AZsDkJAyEB6wFlAoMDmgMaAUEFaAiDQFqQBUMFiAUCAsoBbQOwsBLMEUD4UCdAZ7FFDsBLMBYkAWUH7AuEAqwNyBGgS2MAvkAqsBRwNDAqoCmgEJBqgLKBDATbAZJAFNAusCNCLB9A6oKIG05QFBBVB6QB8oSQFUEEbDCASKMQD4g0"
extendRow d249 249 universeMask "QCDAyAoKwSkCKCSBDGoFAkEBAsxUErDyDqEoLx42wTkCSHoEMagUCg8yIFhAYo4kE0PILkC8OMIz2hcRNOgmiogkEBAmxUErBCg0hSC0ewRw8gwQKw4wlEWhk08yCiKmgpCsSw4w7TPEIbExKOwnDEcKKIOMFy0iznFBEgpDxdSo8xxQEc4"
extendRow d250 250 universeMask "QBBAOAKA8wbQI7BcgWIGsEEFg4EDBBDzD6DSBnBJBXBANEMCHBYwaoECBdEwbiwfRTBcUCWwVRpgVILGGwRsFkHkVMg9GQVMEkEI8awVxbBmgUoHcTBvBCgSoKGDcLosEECBCMIobCkErDENkBtEQXoZNBYgawoQEUJwjB5BKgiYLiQQEQRBLMmhShQIRRRasIhAKQghSGIWIGDhRwmFBJ0ElC5R6GtBIUcw"
extendRow d251 251 universeMask "QEMDKCYIIInGxcYixMwwYhZxMZFIXGxgwIoIHFRUYjRcw8fGIYYJTo8YYQhNsIokbCMYQiE1djBiGnExsQhsbGHEoRaUIVUZCMaRoTV0zo6HofPCKOlU9IJppJogdxGxKQYaIdKMxWxIFAiIa4"
extendRow d252 252 0x4010dff09a5fff97ffffc2697ffe5feffffffffff97ffffffffffff9bffff "QEMCgCgYIFQohcXFDByHnHRMWhUTEjhggVCiFxcUEApCYgs6MQqFxSF2hycbGxyHEHDxyHnHRMWhUTElKhcUhdocnGxschxBwgMpUhaNEMksQkhKTEw4LECYoQUSFWHBBRIEtg"
weigh g253r0 253 0x1dfefffbfefffffffffff6bb7ffcffeffffffffffffffffffffffffffffff "IAQMC8CYHiBWcOIGaBjBNBWMCaBMcCDBhCiBjCcFgwCKgQnDiBegcwVwSDwWoC/ElC0HiDVFCLCsF6DJAZwaxMGSAhlC0XBXFiwwgqcCRBtOgXwzD5RzDUFyCJAcQfRsGyB+UPxkNQ0gkgXIPQcsH88Cy1BPBIQNIOhEWEAuRsFLHhIJwkhyFhUIEGTIErCQEgIwkiocAICAqAmAoIDIcCggfIDRAlwNIwCqgEccC7A/MBGQERBMMAUaAoHAoID4gJcCFAojwogHbAylB3MIBywvAR6AYJQUoGiARpAK0FyA4jAK6AVxwFbAywYIOwMsGggVBqwZsGcDOgLhwpB9AnQdoHCAvoGUBLQIqE3AbjAqzlDiA5IEQfAkoIICFGoOsSEgiYaGAesDIwgBIChBqHBMHIRFACAwJYLwEWgEogI8BGwSDAKCDIkBLoD/B7B+MA6IC8JA0IBUQYQEUPARCAd0HBgJSAjmAbLAxQTISQCVAvIWcFCARUCmLDaB4cHiArIBFQPpgGewtBeYDdAwwTQIzAT5AI7A5kDCAgMDpAtkAxwewEdBmgFYCUFhwbsE4RCMCGUYQFoRDpRxQfAsDwbCkJFAqEBAWDEU"
weigh g253r1 253 0x6221bfdc2fd7ffb5feffedffdfff9ffffff6fffff5ffefffd9fffffbfffff "YCCAqgmBEhxw0joE0MwuMQkFPGIbNHjA0LEoMwXwQDwRoEceYMoKiQpBCYdBPGwyxZiDAyinDsawygQFOx0E6CRAQQ/cJIHJBENIQyoWncIxsPoEaJcRGExxQTjRIXCoVFwkpDI7c7YoWhCHNM4KzkIGQjEgBAMCwCYArqA/nATSAfqAIVAQ40DMgFqcAm8B+QeIBgwE0NAKYgVnAXqAV6AXkB1hICqcDuwIZQRMDDAQCAqwWsAnsBmJoBtwiwHHA+wFYNA2CQExAZcBqIAjc8BmFAQbAQcCAgHAQB/QEFBvBogCwkBRMgCHlAOOgHZA+sAoCAMAwdRUEJAeIH7AICHg8g2gcsBSHAkDg4UDLBUIDowpASMDmwIRAEQEAJQ0D0OGDRYwDCUH4ljyA"
mergeRow d253 253 (mergeSafe g253r0 g253r1)
extendRow d254 254 universeMask "QBBANgJgXIFxx0EcyDkGEFgwGKBOcFMHUFCBtBjBeMBagXHUFsJIF8NwSCwIhAJJQJMWhsCeYqMYQgZIsHECTAhIEKCiD8XC8NDASIGhwUQXwUoGMG0HTMimKgJSEQIMGMHSD6CqBDDsIxzBdBZBSgUwUwWILIMoIQxDEMoaQ5AuLGoUEQiw1BBDIVFSTISkctSDQRsLwtCgEsShCU05G3K"

theorem fiveB16 (prev : UpTo Descent 240) : UpTo Descent 255 := span% prev d 240 15


end LeapsInBounds.Proofs.K362Lower16
end

-- FiveB17
section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace LeapsInBounds.Proofs.K362Lower16

extendRow d255 255 universeMask "Q4CgCFIhCESaSIn2dJ7ZEml2n0dpERCJp9p9kIQiiiCiIhPIkI+6mae2RJp9pdsiIryGRPuqaakZUk7Q"
extendRow d256 256 universeMask "SCAI42GJI6LggnlghiJ54The"
extendRow d257 257 universeMask "QEICqCEaysImEMU8dCJxbIxRQpCzIh8K3McIMSxxrMxEZCJCkMggKMggQUVQkxUXLCphCoIxUUjCRTKxZRsKMiCcLXMTCxAjFwkYSjxMZJEiAnCtsIILWXFsILFB0hzmMLKCUxjFOBPg"
extendRow d258 258 universeMask "QCCAuBsUJBYIBWQFaCyCKGmBewuwQlDBDIKQRQzCIoE4gNkBSgSoeggcMxgsNRBQRWQfBFCKCMIoNwWFcSh0UhsIigRszBgUIQRMLIKyQxGEGQ7BcgtKg3DJQjFIbCzMICbDUdGRxAmgggrDULRUWholGQTWUaQUoKjTlLTSmMcQ"
extendRow d259 259 universeMask "QAEAMCwCQAXaIAGJkAGHIAYegMsBbQA5yJAG3HADBkAJoEAG8QAuJACTCATyAI8JAGjiABZBABk6AFloBuwFJADWDAChpQBtgwAbYYArcCOUAdxAGgQBNkAa1FoAbpAFIFAWCAGCwBoLA0QO8AQgLAHsHAC50AJCkAHnQAwtACXqAcCA9lAGzQBV0AVNAG3sAdVAGvFAWEDvAEGwBxEWgHwgDxlAOFAswBIMAK0wCbsCzAEgwArSgRIAUswCbsAUsFimKIAEjGAPWOBMCIAzpgD8EARBAdGCpAFCQEZgRgYwJo"
extendRow d260 260 universeMask "QaAmgkMc8hCzRCVyiTnJOQ08q1IJKc0QQ08qVynPMLPOKNLEpaFTF6VJUNKc8pDyTpVIzRUqVIsSXS00c0spHLKdttyY"
extendRow d261 261 universeMask "SCAI4Qj42IhSFIqLh6WKnhmOg"
extendRow d262 262 universeMask "QCDA0AhKwiw6JCyC8EcLCA4wywyYKMWgnEQvC8aZsKMOiQwgvD8NFDsMDypwigicOQhCMMo0ECMwkQMQWTpzR4gEDDbDJgixaCUXC0MRJA7CMdDaEQ8hDGkDUFc6c8IlLULoMwzwWo6DqGo6CKTJOEhwSENsYhI8gojMEitMWhg0aLKEEHUeyMwy"
extendRow d263 263 universeMask "QCEAyghBCPDSFw3DUKHCTBCw+UJkD6CU8bBScEg8MIZDsPQmUEWOPDSCkJHEQ9CqCsLoNwmwsUPRUIRNSSiAowRMEBQsQOoKRkJQQELD8LIKw0g5CTCxQ/GR8R3ZhUk8OINQyjIKQrC0iCtzRKSKNEGhQQ1EQkSFRIhjWxTUsJDRgEI4i"
weigh g264r0 264 0x523de6d7cffdff7fffffeb3ff3ffeffffbbfffffeb9ffffefffffffffffff "IAEAgKwJAHmMAXUBGwFswL8AkokBQiACtEAbsBiQJaAjwEPARIkBoDAFrA6wFewKcApzAtMDAOAJ5aAoHATyAQsAhiAT7AiQHMgFaUBLwJbAQbARQoC0IAI+QB1wNUCQgK8DtASjAS6ARcB+IBtMG8BhoBRlATsCowJbAVBQEFFQCKQDGwMjAYsAjMC9BWwZoBqwclAIAEgN4SAjEAoIBWhMNFCSLDoTCKAjEAsIBLjwGOOBiCwHpQIaGAQwKQJAkMUSQfEBEQQ8JwonGyiTDREcwmQqJHjggQOmFxUXaCbHzoYULSqOQgQQbHQoxO3CEKsYz0hRQrGighKQ2hKHRDE16toIBAQOkIyy9lKMbKRBgUUTRIEOJOQwLTAIMCaCQPjApD8jCooEogJEw7C6CiBaJFDDQtBqQE7BagnDA4FhDGDUEMFLC7C0KIWUFaIYMiRwgKkDkRBanCRRUNQ2gUECxwrRARIaQPQ+wQkCEKQrDjEREPxxThIaEXO3CCDO4LDsIpFMBKZEhyM"
weigh g264r1 264 0x240dc40a07fc03b3ffb7dc0e900207d641f5ffd8f25fdb7ed7ff6f97fffff "YBAgJ4JB4wPQKkCCxkFYkKiAdEAwxUOoJICKJAjjAnAmwSsFkCawI6DsCIOA5igYQnB/B0gcsF7C5QJjBaQ4oFogGRB8EkYQOMGEGsHcOoWwawUoFJQfiAVsH0FLAjx6GICRBiTEFBag8EwThEPFLCkSxIUC5DoQFUghDoEsMRSCJByZBYIwIwJBA0VFtziSDDEyihAwtkkEoQPY8pCBhCJDzyI6GEJNKjsVOcsk0xW3EM6OhFTTkEYYJYUYWWb6I9jeZytO5WOY14RY"
mergeRow d264 264 (mergeSafe g264r0 g264r1)
extendRow d265 265 0x400400410092012093fbc4024804124e3c9249e7f2093fde49279fcffffff "QEIH4MDQhGINQsKCBwtCxRcesoWNGQggtDRQ9Dw484oIIlRsIoIwihkQUJRNsYMCBwtCxR8Wi5AhIlCMagjCKERhRMJWxhgQXYgJwmUVFEM"
extendRow d266 266 universeMask "IAQMDGCQeJBowqwrBHCUFgkMGBZBegIpAXoIwdRIoeJBowqwrBHCUFiAgwflEQVCwcQ+UHMEqNFsLweQ5BOwblDkbBUioEcHMPQ+KDBgWQXoCKQF6CMHUSzRbC8HkOQTsG5Q5GwVIqBHBzD0PsMQ3BKgbRrAoEHQtBnCIfGxZyIERg0QEo8JULKYJiSIERg0QEoEUJULKYJgnBCZAIMC+DAKMMwxCUw8NQ4UKRKHRsJChQwIsRLCNoPwwUMwiLG5XFoJkCsJFCJQjCMfFwkgjERMJBAEUEKDjCs6CEdC7HzsEcElQiylNEQrDcegrGRkewWoIIkrCiCyCsXFwpFwswUwsNMNRRJBBgsQMBAVKQWFzITEsJkCZRJDg+IAQIC4CQEwkELBewxEwIAQBbBWgfMfB4gbwbwXigSCQTsF7B5DMNMCDBSUG8JiwdRpRbPDjBzBzDUETBwUCCgIsTCaAhIwsFBg1Beg0wYQYoJVEMORbBjCyBCwZlBygVpICUYDzFwmgSQ0wRoagYQIUGrHRyDkYgyHRZAbmBKhiCDOCkOGDpA+BGbPCkaQhTo8e"
extendRow d267 267 universeMask "QCDAxAkDhwkUNwiwpCgoMEEMPINMMw+g8ixYkOnCRQ7CDCkKMEhQvCwsMQoUOkC8Lw4QKSQwYIwyjw0h0JpRYoKEFsOoELDEOoOI8SgvCkMsRDdQ6YTCKcLRUIQujTECUSgogvHxaCaBYwmwtGIKhNCkYqEEMhiHBEqZDlQQOhZCIyGARyGMUg"
extendRow d268 268 0x7fbff3ffffffff3fffffffffffffffffffffffffeffffffffffffffffffff "IAQIC0CQOiATMFBAaIGUFAkCmcFkHDAgICCgZxMF4oEIgGrBkQEiBLBSgYQqUHg0IlDUGCDsCIwxDBCCA2gwhEdAlwwKBEcHECkwJyB6gcQlNDiB9C7BrBTBFD4hIPEBLCsCKQCTD0FaBFBYw1CrAiQeRsSgoxAIDkDpgaEEQoFhJThAGhg0QZCAREHCZmFQojBcWUoYEgEDAogkB4IGsGhA1C8CfCokHBwJ8CKwZIHqAlTwtCokG4gCkzkAkQUQvBmgLUCGUGI0H5Q2wzOwRwJ6DKBMYGaArwlDzBVBGLAgnAhQYsHyB6gRZAjDxAJBAgIBwg+QGhAQwIcFBgJcFrEwkcUH5QRmD5AnDIbYQCphhAgBFEGmNGkOjkOEQ4EQ0AIDAvgkA7iAL7AxEAoywM0CqJAUpwO0BAMBEIBHID3BZDUIiQMIgDEwMRAL00CzAvoCxAvlAqDQMRQJ0CCgMUCqwVQMyaAiGBfHwKhAtHwEgLA7nASkBAsBOoBEIBCQTwlBIgI8CSwewMqEoGZgpC0C9GsZBzA/EAxwElA5oE6CSA+QQsDdAqx5QxCIJAIxgKBAtBAPIKFxVmMKAnGB8QOQ+EQkcLAsCM5UcS"
extendRow d269 269 universeMask "QCCAmAkCxwVkBCg6gVwhCkaJBSQEbC8NsNoEaC6BNGCQmcExARoOoFEIwpCTBUQFgwEaDJGkgToPIEKCSBeICEYhc6GSSCgUkBIwvDzC6BIgsgRRqBGgQIESCaBaIFwgh0qNJEMF9wwg+mguxJAURLD7Y"

theorem fiveB17 (prev : UpTo Descent 255) : UpTo Descent 270 := span% prev d 255 15


end LeapsInBounds.Proofs.K362Lower16
end

-- FiveB18
section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace LeapsInBounds.Proofs.K362Lower16

extendRow d270 270 universeMask "QBAwMgLwpBtCyBBB/D4oH5gYIGTBhDUGaAhQSQehULQfwog/BtBAwfoH4QBCgQwLRgaQcwaoKwawQMPIEkHZQrLCtQkjiwfmBkgYMGkEsGCB7DUCEwawawaIEEHMKsEaD0HZQrU8sJIKlB+QH5A/BpD8JQrBpCqDCFkFpDwsgsNKxaEUh8MTUgyCwRLFUjQzH0gwAgRw"
extendRow d271 271 universeMask "QCDAvgoGCARWhcLQoKChAyg3D5QtIg1BFC1jQiIC86CkVBGwYoFQ8IQ4g3CRgjCbDMLw8g8QNlDs0qDMUMDhB6BBDRQhOgSQ5CDHQ8wlCMJIEBARFDEXoN3HzM8EsMrUEk0KoOIJxMVDTCQdEiToRZRSdoaFqYUMyoYyzxAFEg"
extendRow d272 272 universeMask "QAgQDACQDOLAnoCSgZoCdAxCQYkBqQDyw+gEqgdR8BBQeCQEaLA4ICegToCXA7oDtARDBkONB2gEVAwlA4QKEC6gaICkwJLA8wN5AL6BUwXDAIxAckA+sCagEugTxEBAwJ6AQECLAmICqgMjBkwMkDkQDkgUMeUFEFED6g5AUsEkF8C3AmM0FyBTB7BkgKCSBEEgaD0wSsCsQKR6BGEB5TECBgRijsFzAokD7gSykBUYa"
extendRow d273 273 universeMask "QAAQAEA0gkAAbeZAAHXkcADRWgAHAwgAEKJAA80oABxviQAJSRAAMFrAAaZZAAHiqgAOFaAA9dwAeFQAKXcABndiQACCskAAImgcABHJIABzXoAC5DAA5vIAB6UsAD6/AA8RoADMgNAAUMaAAbrsAHCKAB0OUABVEQAFMrAAnloACb/AAIuIwACPzlAAQ5RAAytABCFAATI8AN4QAFlZAAn2wAPvAsADE2QADvSwAG6mQAAhHCAAxBoADszABQvAAt4QAG9ugAFnTAAU7sABBDoACaxAAI08wACCKFAARJhQAUdwAEePABUvAAV9kAGNEABMCkAAcxkABawwAYXIAF6MABRIQAHGFADD0ABiKEAAXA8AB47MAGBcANnoACF/AAtuEAAp+QApmEQAJdQ4AgJAAdvMACrmwAJjhAAzawEOMAAjfFAELEADYqAAzUjgAguQAGfDAAj4sACd2QAI0jgAKPhwAJz4MAAImpQA2WQAJFIACkU"
extendRow d274 274 universeMask "QBAwMIKAqcGKDSBFBRAhigXEDzB7BqwXIEaBygUQSDQRHBgg2gRwVQfMCogIY8NMFQgVBCg7B/B8gewmwalBogfsEMLiwakBaweQaMGiCqBwgXwTs8F6BFB7B2gYw8wWlBmgesFEMED0CfBEhUFcLIGEGrD8FcIxaHoIjynCA4NFoXFMZDaGkYowaCbPNpQuxEOIhCi0iSg"
weigh g275r0 275 0x37febffe7ffffffffffffd3ffff97ffffffffffffffffffffffffffffffff "YAgIC6C8HkBFweoEkBLwYDAN6A2nATUCFA4ICzB7AvhUDTAqwVIGUCfBWcC0gMEBRDgFvAioCLDqA+wZwNSAhwYQcGAnQeICGQjBvBTBFAwiwJaBEcDTAywFUgN8CHCbAuwfwKCAhwZwSQSFA7QEKgOBAYIJIFiDqBnAUMGCDMBOIPMBBoPQLsD1ArBUKIEYQKgkIBMgUIE9BkKTDQVIE4gHxAdxAEgEYgfEgIIDEC8Kw9GIRBJFjA8gucFsdBCh0MxgVGwQQshMNSnCKCMFo4FkKIKRSDEIw4hEXCUQULwsh5CIRFyx0Kiwug8cEcMwXoTHRjDUIwsgtC8YYMQmg0QSizxMsShsFcahUFcUQNMLQ1CwogtJBISIEo9RVBZM90MFKIGoQhgE22hA"
weigh g275r1 275 0x597ef6712fffff77ffffc0fffbff5fffffffffffffffffffffffffffbffff "QAQCArAvAQcBSwCXIDfATkBajAdoAhxwDHQSQCasBHQESFQMcB8wHigO0AlMKnATKARcAzo4BhQN6AfkDqgEhwCFoBqwGCgFmUBYQEIgF0wNbATqDcDsMAVCAKAcAxcBWwFWwH7A3sAnUBwwCAsDPAbJgERASSAW5gKEBElAlQCDwFiwCXwWsFkOoDvBtAgwCtGNAdcDkgO4JwEowzA8hcBFFCAWAqICFB1BtYEYKMLsPsJA"
mergeRow d275 275 (mergeSafe g275r0 g275r1)
weigh g276r0 276 0x647ee9749fdfefdffffffa7f7fbf5ffff7dfffffffffffffbffffffffffff "YAQDAtAoAdIgDrAcbAW8BDDgFIcBXwH1A6oBKQGtAIkOAc4gBFwGegGAgM5QEsgF1AWI8BCIE8MoArzAUUCMgCGQCNQNUCwRoBWwHmwHChCAYjBEOAURwFfAfkDigGjAU8AgpAM8CCgCAQCNwFPArkEIB5wFmwF2gZIByGAdEBbQdEATqAuIBewvAQUBiwFpAbxAsEShIBToOiAOaAlMCQEw2wVlBSMAVKD5gKiAmJsDKPCY0NgtBLEoNlBGAQMCoCgCEIAjwUIHKCo4OnBGgfICgEAJIgCTCiBTEWUCegJkFgSBggkwlBagYRkXEEGoEMLsHxAbMIDgYHC8LwLyDCAmEBXGIGcHMEmQWgbQRsHiBAgTsEjCsCDBewTw6gSIFkJwaugRQ+YIRAsQOChARiBaEFBAERyDbCJQyMBOKBCUEwcYaCeEgm4"
weigh g276r1 276 0xabfe1b997fe7fb3ffffcf7ff6fb5ffff3ebfffff5bffffe6fffffbfbffff "IAQICwCgKCAJMHCC8GsJjh5wVQWwIDBnAnDgKQgLQugUQfQLRQfoJQRoPDwXwQoOMIsE0FkGUFRgIcH5RzBWmOnBLAhQWIGUGEGRAYwihCC8CWYEcHpQyj1C0RD6BbD8CYQHsOyoEzDMF0FDFmMMhIMCGhSBKwkMZDkFoMoaPBWKGow4LkKDcYQPkCIbCACDAqAoDwgLQToLxMSOFnD8WxkGsQOD4gPwTMKw6UPIEENoJjQmUMsMWghCcE8YQegvDLEoNoFKQ8KHDSGo0Iw4QZCCFQQIacETBEQxgvD0KPBYg8lOnERaCscx0o4aNIUUKHtoJBZoSPMKElEgQ0wllHMnEgCBALYKAaCAK7AUaAthUC7AQMCmgM0FkCuOGCAEvCCAowuIBawJIQA7oDIwI0CEgOSBucCrKwoQCkgRjwcnAhQMsagE3A0wEUQCbDSBegMcBUkAwIEkLsBSkAhQWICowOEDaQKwK0NRyAzICLATEPQkwcR5RQwKoUEAYoCGYEqC6DSLDARBoyRhQtDQwCggKZhZA2gpAiiwShEKBMUc0GATCE7CiGg"
weigh g276r2 276 0x513ef972775faf07fffff0ff7fbeffffffcbfffff97fffffaffffff9fffff "IAICAogoAnCQKKCsGMBKDgIJwM8BWQSoBEQEDAkDgKQkC4geQRwO4oFA0C4gNLAzsCBApoGsFMDZAQxgWQKLBKQDaxQ4CwcDPAUUEaA5wEjAokB1AwoCRAqwOMCOYF0H5Q0gOhgElAQTAuICqQYgE5ARECHByYEKAVQ0OhIFqAgGHoCkxaDIVCZmMBwgSmDiByyRUEQsJhECSC8PRQEQCcDFsbHDgkcZCBAtHDhYsVHxhRqdoJDZQszRSFQncpDsxw5HWFjTRLEQqclx8WY1mDMYcQxEfOiqglxULECIIxiIaio0+OTRVYRFiBiRUBCVMhiMhDCSDZEAgwKIKA+IDcEaFILjg2cXFwXIZJCQ4NiBsE6BBHwuUFiBRBGhIVyoJw8IDMPsEaGpsSODJwrD2gRQ0UKyIIRULHBFDTBGQPoIxbDsMQ0QMoOs8VIkhUJsEdjho5kFiEhxQiEaC7MUgwaKFFCQJ2KMGBzlM"
mergeRow d276 276 (mergeSafe g276r0 (mergeSafe g276r1 g276r2))
weigh g277r0 277 0x7d7ffeff3fffffffffffffdffdffdffffffffffffffffffffffffffffffff "IAQMC4CgFhwaIEyB1BdCIwGKDpwJcFrBzAoQ2OBocCYgSIE8EcCyUCWwdwIQ4FrGwQsFCBYgeQRxcLlAqoOwfoGGwjAiMcLBkgWHBJBXBGgXw4QGqBEgR1BGYHDOgcQswQ1HIyBTDkJoKwXXBjBeQPoFcPkC5ENYSJBEZxBQigShMxkPBAceBOc8IMjCkLCx4SGAEDAsAoMcOEBVCcCcMAgCQpAhQKqKgJwVAnkBLCEIFEsPQfDhMHyBIQHyB4gRIIRBQTMHyBOw5GwiwaiwsJAixMEKApQJ8FjB+gIiBXFohASwYrBcgTwQMMQWsegIMLQ4wKMEcEUEBAJcEsW0gaEBNCA4OBENmDUEhBMkJhEJChI4OsWxEMkcOQS0LOD4SAQMCeCgCecHiBighDkGowEiBOIB7AlICmEAdnCZAYQWGB6wLUIjhUFKBkQE6BmgVwmcECDzAqkBIPCaGnBTCcCGgUwJUFDBagwgVwjBJBQQMwNCGRSBNBOQFjBIgSoCUgewQwcQRwMYkSg0EQgKEFCxAWDh4SFkGkNDowKwUiBBAwgQCihtBIeESA"
weigh g277r1 277 0x2a8a370ecff7f1fffffc0b37b78beff3f87fffff3fffdfeffffffbbfffff "QBAgK4LzoJIHcCdBgODRwIME7AiQUwIY4CAcF6OgewIkCeUF7cEI8HiCEKFoGkCBHQdlA1ILwfIMZATsYLC6McGcHMJoJwewRHBMgJMHhA7B+gQQVFDqHsE6Ahx8cgbQ1CMJQYxzoCPBOgggQhENhIOxTFkBGQ8WEBBJAoQQODJiwnYRBYDkIiBrDY"
mergeRow d277 277 (mergeSafe g277r0 g277r1)
extendRow d278 278 universeMask "QCCAwAmCiDRw1GzIJQ3CwwUggcEkNQigvCkLjA0goc0Nw0gtGwkwWoFo8LzI0LmHQzCyDsNQqguQLlCaFIJzR0JjAghRwjCkEiC8NQuwtDUcgrDMOoLkC5QmhyCcJxUxA0w1DUNIMIIIMQhCEICii0kFxLTHRuFmxc4UEsa9RwEw5HFg"
extendRow d279 279 universeMask "QEMCqCEIIYQYQIECCGCwkglFMJECSGIJRUJIZFRhxiCBAgQYQYggcKoKxRQrFIUEBcTFyyRLFyoqLJKhMjKKCSCUUwkQJIYglFQkhkVGMXExcqEyIXLJKioqEskpjo9kPPaZTs7PPO"
extendRow d280 280 0 "g"
extendRow d281 281 0x7824001f4da09177b7d3fd361205f7d34dfffffff6df4ffffffffffffffff "QCDAkAkHiATEBcgXjQocKQRkBFBLFMKigXiAWkCCBKcEKCkMFCkMIMhALwlBdaGoEcbGQ0ULILEGjASHBHEkC0JwRMMkDMEsbEoLIKwXIOFGIcQKmBPC8NoKxiC8NrOUKxhgQhGaMEmEgnGjxZhIFca"
extendRow d282 282 0x38240008209247279279e082491c9e49e4966925f279279f69669bcffffff "QCCB6CsClCxQ3AljQTnCMUQFEdEoJw+EQ1AllAjwRCA7CZQpD4TBKgaR0dDCBohkJwmUMxwQBMdwqQFEIRSD8JkBLBTFR0dDCFwVRkJwmUMxwpsMwuUNQTwTmCZQ2"
extendRow d283 283 0x40000000000001000000000000040000000000000000000008000161c0597 "QoHoKKWZBKlRkEqVmR0kZkj/tOkvm0EaVGR6rTSpLuuZJGREDGMlkmi5oqLmg6ljY"
extendRow d284 284 universeMask "QAgIDICQDMRkA7sDmQBCDAJxANzDsBAsCGgXIDegMkDMJA/kAikAysDsQDGUDDAwsCsUCswETASo4DfA2wKqBkg4gJsFzBJBOg1AmMFKAwQmMAxkASzAlQOTA0oC4gPSA4wMyA1QNsGaB2gVIHUGjAuQJaLBWwaIJxZQKECBDaBZARkNINwYMIQjBZBAgPaDkFiDiExQaKUPsHDBMJB+FxooF5gTsOR6BacWgkh7gSBooIAiDRw0"

theorem fiveB18 (prev : UpTo Descent 270) : UpTo Descent 285 := span% prev d 270 15


end LeapsInBounds.Proofs.K362Lower16
end

-- FiveB19
section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace LeapsInBounds.Proofs.K362Lower16

extendRow d285 285 universeMask "QBAwLoJAVHAjGB+gJYwGRA6wZwZMHCBYgTQTICEJBucCOYCCgJhgeQfoFhANBQyOBtB5BeiwRkDaJB5AkMMwXoFE6KMBqQPMGsGjB+gYIE0EaAhIGMCBBUiQUEDaPB5AksLQXIE8yKUCJDEF6FwQwdoG5RaDKDqFzQ6gToNB2hhA8wgxxaHkMEBWOoYQNMJMecYQoEYW"
extendRow d286 286 0x8000000000000200000204000000000000100000000100a0215f5 "QaBiCY6ECzoQMSIIEypxVDBKOLEIp6c5hKEDDTTMyKzkMFjIpzRbNEEJJKyISzkMNMjoyKcQhJERA"
weigh g287r0 287 0x6fe2199dbe5f2df7fffffff92c36df2f97fffdffff7ffffffff7fffffffff "IAQMCsDECegdwJQ8HggCvDKB1HQRBcCkgZQKRgKSDkMGGIDFB2OB3B+gQwVQeoEiB0wZwRwYHLIhY0EYgPxqBPCM5AIUGCFQYwQIEqBmg5BVBtC5wloLIEsIR6EwlBAgKyGIHrCiAhEArIfEjAUiS0UYwUzCRJQ0JEihQoUKDooaUEAlAQA+KEoWgizgIMCsCgWJFoKQWDRqEiJAvCwXI0YOITC6DBgrBSPCpB8FkJoag2iQ+UoQDKBEIPFMFkFZAtCSCdQQQjHIqDUVHwmcLwijIMQnDjUOoLoIpoIQsgogoGxAgMihRWShAgqEMjsWQ6IhpzxRhiIiUjKgkgyD2aAIEAtAoBoJD6AgwL48C4IARTAgwXwKg4HQkESAlwIJgOSA0QMSBYQHiA3QKw4Cuw3BXCkD9KgKqAUEDBFQXiAKiAri2gMIgCrKgawZQEkQIMFUHsCnA0wFIgbsLQM8CicCiwKKAoQJcBoEB9FQXREBIIGEQgEuhyDqIwTjAoJGIERwMgoGKHsIocQCELB+cYpw0YDEZoJIcUFqAjkGAQAI40NA"
weigh g287r1 287 0x10000002400000000000000000010800000000004000000102400130315d3 "QEMCeDMg46GCAvSDAQEiaCFmKh9IaYJxY4k6U80KwsgklE3EnNKiCxSGCAixiZAgURE6CjFoaMCcVvNEMQgnECBrOMjtM6ENNEMlaEkswUIKKESkIxSQOSsQJK0e"
mergeRow d287 287 (mergeSafe g287r0 g287r1)
weigh g288r0 288 0x5bfcbff97ff77fffffffe6f77ffcff7ffffffffffbfffffffffffffffffff "YAQDAsgmAxoHAkBgsBkQCgDAEIgGecBXoBgIDtAVsBNDAC9oBGiQGawDPwCKFAQDAfkDqYB4oBMQGQMAdRAE7AYcBYwHBAaRAnAIjAQcKGAL2wkMFiQFOgFOgClQL8F7AIYgNKDkLQHdA2QEywbQjA+wNsB0lBRAUaIQAgSALGgFVCyASDAwMCvAUsBJIBZQGoUC2gCOBUBBCQGJAQwgDCwJYYCwkwkEtIGTCjEMFIEUEJQmgLxAaIUUNgAQAwLIJgAkwgBBAkAJ1sANYQBiowAJcoASocAfAQAIGIAI9jARoAUgJACxrACK8AfQUAdCwBL0ASYYAdSgBTcAIdjAPJAD8QBYMAUxACBsAU9AWjACKEAnUB+QmYAZEwDnjADEIAppwAt6gBBCAeMBtQBTTAOaQAXlATEAIAwBMUAfwQAq0Af9AGvwDGGACDDAVjAFPQDKwDHkAY8B3oBGQBoSALBAGUwBD8BrIAVAwBsiAIjAE+IASsFQD3CAMUApjALiEgOxgP5AM6AUjDpAOg0OQCkmIwBGDAMIBJAKsgasCWJATI"
weigh g288r1 288 0x2462b00ffedeefbffffffdfa40ffff6f6ffffdfffbffbfbffffffffffffff "IBDAnAmGKJCLFj0cIIagsOOhoSDTCFGCCPYwKoyNkTCcehYgg0IILHFoKoIFMhaFyRxhcJ+YWiQo82hkeghCaEtxDCkIkLIoVRMpBIkYUwqIOIEjcxXI5UiCB6hCCdAQgKYJgghQkSwhCwwehpxRAjwqMHogmwlGiBkQYSh8IjAohicRFnGxcUZsgwWjHGkJHzMKkUkIRE1IiCMTKYaYkQR1DcKopAo1MySLGBWJNFqZjIlmnaQk8yKZsxEBRMkzgECAogmGoGIkew1BGMBsgWnBSgMKAlzwVDAVoIiQLDA1QWlA4MHsQYFqJAkDAMaHICNCUHkOwkyRkCPBsZ7BCMMgWHAjoLoCogUMCwgSILQZoNFBnD0ICRJgRoGMKoCNAsoCKxBAfmBHBHBSLMKCYkLFRA6yoMocIBIHjCQuwkBED5j2cIh04"
weigh g288r2 288 0x360301b2c920977f6fbfcb25824168f6dffff7ff7dbadbedbf7bffbfffff "QAQCAoAmAIYgJ4kB8MAgcDwMAXyBWcBqoBVoB0IAjYwBhoB0CQE+QBLlAOawCOwTGAXCAhwHkMAcJAF4gEVArwEIQBYwCnqJAJCMARSAdpwCKIG6AsoDWwCeEAwQIcBvQM5QOsAs0CvAzGAIOgNkErAacBCwCfkARcB1wPqAdhQJCAWLBnBNBUGAXMCqYD8xRgKZwKBUznOUGhANI4PmAxsGZwUiAEWBGASLBoIB0"
mergeRow d288 288 (mergeSafe g288r0 (mergeSafe g288r1 g288r2))
extendRow d289 289 0x4000000000000000000000000004000000000000100000000000004020151 "RQ4CZiahJCYSR0omKhP0RlqSPiaiE0KIdGSio"
extendRow d290 290 0 "g"
weigh g291r0 291 0x30213000108182c10114804004000820836020924801114987820bf6daffb "IAQMCWCEFxgKhAqYCSEQIRCkBUgQiwKpgZkBwY4SA1ICuwQGHnCqEsE8IpxSOgJRAKqBhAqpHAlCgyQFqDA4EMFrDyEoDCQC0gXwIpgggIpQXRiB0g4QeQHkosIBgQhdTCjnBCxcSQGEQKCUg8PYsF5wgDkOWhQxQ1OCQKjRIAgQCUCEHZgIhANhgLYsDKYHwoFosHBgMBALxgIISAkoBYaAmGAmQeGB8wFCgKjlBFA1sBToDpA6CQOhgLIgUgfiQ0wEigOQgCrA+MBEoDJA6mAQxgNcD0wCOCgiwG+JEDAyMB8goQEggHpxTAjqcSQESBIgsmQMnBygakBAIB2cQPDgKgT0ID5Aig4g0hKDoCCAgArDRgUiwmgXDASIKiw8YeQEhgQhQUJNGmBasGDDqKcyB0wtxx6BEIGkBGgqJMwYOJHIOMMQvDJMPwXlBwJEkBcKOZhIKpEHILGIRBK2EUMLFCBo8PDSh4JGxvI"
weigh g291r1 291 0x20000c06586587c000201900220341a6d3ed24184d869b6ffffffff "QAEAMCmCEAaqYB5igOIsAsRgBpxABWxABAqAb4sAUiYAYaHABVCAHHsAJJGAGbwAmWYAcSwBGaAHawEcUC0gBF8AXRAPSgBuaAO3AF8oB4hEAeGYAIACQGMwBHCACD0AcSUA0tQDVQBGEBiIAdxAgwBuMAZQgCvkAKRAPvAGBIAlCAHCkAQqAHboAlUAlsAvyACBiAEOoAtEAJZCQC6BYGyANkgC5kAKmYBKIAQuQGrALmUIiQBORACAxo4AtqAPkQAwIgA1SAaiAVzAJKDoB/QocAuCATJgZA"
weigh g291r2 291 0x800000044000000000084120100006822100882c0010488412a0b4a8edb7 "MABADAqArAG0GALwLAIWgD5iAHKQA8aBWEQFaQAQ4YALchQBRMA35gEFAHmiAIkBbID5AHNHACGcC5ACW6AEnoBaIAQ9ACCQkAQiQAhJAAlcQASSgB1IkAe8wB9CAF5QD6segHkwGpAFeoAW8wBviAFBEAFjQAi3AFHIAQIgBIEAIKQHVALyUATagDNIAqKAHfMASIJAzkAfYgBgCgCcoA/iAJSgLCAMiIAXKAK+UBXFAVUJlAnITAV5QHUwNiAnQGiYAaCgBH5ADiIBeh4AaWNA+Q0CUBBkAJqAQQCMCEOmBwQHARCaBQQGxA6QIDQTGBeQDAGAYICw2RsIGAoFBxBKw6QLQVQboFZFAjnBcgwQGhAXkCQQA8iAQwMEE5wmYSgIdoEUDcYCazDzBYagkggMBMQELGsPTQkEhQgNKRjMIISgwPCQkURh8MjwREBUmyCQYghZmSaLaYyouCJC1RkPREFERJCZVrSqqRNESpaWIkX4NouGJJpIUhuJBiCGCVESQtmZJoSQtUaVa0qqkTR2mMqJQ9ER0qWliJF+COSaSDuPgyh+JBiCFmZJo2RkkYThxFR0JTR0EkIRkJrpbSmSrRFWpJl1l4NpYckipIShu"
weigh g291r3 291 0x1a00850020000000001800800080200200048040000000000000429aaa3 "FCQYgnhdCEZC2ZkmhJFR0aultKZKtCZGSRjk0dDVWpJl1l4IZIqSDmPgsglgBAQCaCEBHGBSKCYsBdIAtJAO5ANpACDoArAsCSYGAcDSIJAN3ASZgCDFAJxA3ICSwZweIAkkAhKBQUBZHAUqAb5AFOQKEAT6AYwkBwFAMFAtoC2wIjAIHAKkhpQGqQAjaAMMLAgFAJEgCSMKBECCOFQlGIDwQBXIFjBVBiQDahqyBIcICpQPKCiAlkA1oNMFMpAfoGCB1B6PAWoNQEGQICATigaghmkmi6kiI1GQIWZ0LYxlR6RJERJCU0lRb0k5qRKRlTpUCOaPlmj4mKqSEo6KBqCFGQVpEkREkLmkmhdmdGTSVFvSTiakiIQYxlRKRKRlTpUCWKqSCSaPj4LJo+4wGwISGIRGQtGRCGILmkmhJq0SkdGS6YSpEkkqJbp2dqkmJaapndK2F4IU0HqqIqosHIIZoqNkkkjZpJoSptGdi1Ra1RFSQmIkhB2IVKl+MmdNlYIaRITqIi4ipI+DpKIjAbAhmkmi6kkkSiyGIRGQSa6RkdulZ2qaYpGRCGIJSkTphFpKmd2rYuGqqIqoOUDlDAaAhRopBFiI1GkRkEkm2bYlJ2WRqniUZCGOSci0pERUdj0m2Lh6PRkppY6aPg5li40GwISGISaLaZGIY1mYcZWZiZrhKkSRkSYlNIlNF0iOkaRqpFbaVgvmi5po+KqS4dY2"
weigh g291r4 291 0x4208000090030582082a000820826d2092ed141b49a4024b7fdbfff "ONBsCFmYVpEkZEmLIYhJoSZWZnTSJTRdIjpHaZGIY2a4RkaqRW2lYJYqpLgtmgQZpoljYSByCFCkaFURKEUSZBQrZnEGTTlaJeRyJiUImQm7RWnLRCWmOEEZmyghakYiMleLYtqRiIEKV4thIHwIUZkRo2REQRIZhwqIyHIJSLKIMPSRGRmiWuntpIlSIjakUjaaImkiJohIWjKkj22o+VH0aIZaQSB8CFmRJkLQ6kLZiBwqIJJIYo9IrMJZkSRJibIiWtpN6aJSkSImiSNpEaaIoqGJoidtluIQ6m9HiEABACAmAhAEjmAHKkACHRgfiwAo4gD/DgOAsAVGEAAqQEgAk0gAzQwBqBgDXQHiYDIwAnwgtAE/MAx5ADQQBHEAtKABAAgBH0AXUPADIRABb48AZ+wCeoAMeQBGrArkAFHQCSQAoEgCyMAZDAJoUAw0Ao0B0IA6qAlQFkwAp0gBYaAEXQBYMAz5AAnbAJUgAsgFQC5iwMEBeIFRAGAIAKCgFYgCZsARMwKEA0EArJgMQUAlEALdAX0AzKAfhgCpIDWcAlwOQBEBR4SB8CGKRkEURkpBEhGGDIolSjCMhikIKRkRkpiSMjRWiVaItplJlV9Joiab8gmHGkKlkpqEZkkpIqVg"
weigh g291r5 291 0x1800000a202001040000080000020800200000040000000000001469a8a3 "FBIHwJ5EZC0ohGYsgQYSMitHKYjKYhCBBKREZmJTaJIVrchCUmVX2nJpJuUiyBWMRIxlkiGfi0pKQidhIHIISGIKi0mIIZi2ZkmQSMitnIarJbSTIUrIeohGQm2jyNlZStFLImZEKHoyOR0SIiENSQypYOohiISB8CFmIFWZEkSYtmRJkEiogkkhrIiWtpN6aJSnQ6kJKPSKzGSImiSNpEaaIoqGKb0eIQIZoidg5ZbiEEgfAnIRhFGRGSmLikZBIyKJUpiMjRWiVaItpjURkpDyMhikIIJlV9Joiab8gmFkkpIqVglaQqWDqmoRhIHwISBBi0pERmYRkRkEjIrRymTaJIVrchCUmdKIRmJIymIQg5X2nJpJuUiyBWKSkpCJ2CFEjGWDqIZ+EgfAhIZhVJEZGaLRmRGhIqIyHIZrp7aSJUiI2omREQSSLKIMMUjaaImkiJohIWi9GiGWkCGpI9g5aj5UGwdAhZjimLMpIgiMLmFCih0WdFMYhDozaMcqRGISECUUpkQ6O2jGEkJJVTFOzJs4IWiLWZiIShBornQjj2DhBoHYIRJkRhFJkKQ5I0QaQodFhAQi5StM5THSRCkEEQ4yEWVNspTFdUzISjkZCLOjgg5mIIRqGEJR0IIqS49g+hoHgIUY4o4uYhJjizGIRGQSKisQStmTIs5WtGJOISiBBjCSujTlpyGIds6OQyFOClqNmsoRplmMFUGyB6JQplQ"
weigh g291r6 291 0x60000000010400000000020400000000200000000820000000000468a8a1 "EhoHAIZiEKZCyJkQVIYpCGIEiI7ZjRBjMQmSqNUiOMMjkISPFLIYiSLLKhA0iETiBAdQxBUgwiZpSCEYg9A5QRZYbAhAhKYQQ5mLOmQQQoRIZEIGBKENGIMEmSJEDyJkRCGYkraLIpXsRyychCXouxHKqIYlooIajEdNKE0pm2RCXSTQaB6CFmKQgRohCEMQg1GZDBhI7ObKJIj2VLbEFIejERDkKNUiPIVMjKWQhioaYSCpDiEtlIJi0fZohkuGEWHkPlZIIwegnHgwFGkYYOhLKZxIgsQhUWV8kjFlIc4oQPuhczIiIqOiosiRKSKiXKQQhhBxTCYwoxIxEPK7hpHiCkbQO2JQlUCMHoIR4NphQphI6EtmLEmFlFsrZBCFckiINOKECTM6LsiIiyaForRNykHJEEEKiIYzCSjIxGQgxyuJhWitHYlAQW01QaAkgnZDGINOREZGjBWZBIhSHZiMQnIUy9Imi1iWQgiijznKjmJMITddNyTXciIsgfaISkKSQpBqqogj0k49jUHtZCGQaAkgrRosiiCkY1iiGMEiCyWY7OECokx0mIMQ6YkjSJIU2ixCa9ZXXdyERCJNyTcgISL0pkqlknWRGIJaREiGRIUY1AnQaAkghYohjC0mIMQ6YVRoSILJZiNIkhTaLEJr1nIogpGLOzhAqJMV13chEQiTck3IH2kRIhkSEkFCL0pkqlj2NQenWRGI"
weigh g291r7 291 0x440e000000000000000004000002000200000000000000000000428e8a1 "EBoCOCEgQYsiKQxCkai0EDgkbOyuZI6UnKeiEKQhCIokzEMriDrIikVIrJdoiKiIhHVyCYWSkpEpKkRkhxmaSqkpoQMCpBCCIHoIUaQxkNIIEEOji2YhGY4SRRRhUSY7OhUpyoyEJjDiBJCIUJMzIREHaMhSILYxmEQkCEQSikkqJeaIZogqqhBIagrZ45AiB8Cc4oQESiCIUESEKZBIyEsxjRQkjKykJJMhSIlQ0pCkEoQMENMxDJIWQlCx1GGISbEB+iKRjyE0U5kETpkj2KheGVRWaEYIgIAIRRikOETGIQQSkLKYxCmYSOj6RhUhhRmUjLIknc46QUShYkQY5Uy0hCUtDCMQhpBSFOCZMoiS0yFSKEYw4qVBsoebZCBGCMCYCEQY5GESmOQ4RKYxEGDpshEhE5jLOrNKjfKUSznmMQo86yorLoujFPoSY7zmIhFh1DKSqZop7KkJiK1nqiiKIdA5KokopVgjAlAhOYwpCzGQoos5jCiBIyWhBiRAgpCtIyE1MmsyEnOZChAspDJSIyEI6XyIwwxCFU6PYtBiijiJNMp9tk556KSISSQPCn7RFZ4EMCOCEYYgocLCKGkHChAsIGGChQUGCWGAwhsIiRyEkHCBKGiSMyC0Io0qKnNSzzyIWQRLNIhDMQUQVLoIsYFY6Q5Uz3aTYgSYpD2OKhBCmMjHjxI08wKhY"
weigh g291r8 291 0x800001000000000081000000000002000000000000000000004282883 "IBDAjghIYYQcERxgiQQQaNGGCBBQaGNhIMCBsIjxyEkHEGkEiwijUsjKizzyTILJzIWQQjIVLyzSMUgixBhgmGDo92IStEY4phJD2IKjEKIEEM48SNPMDAWBCAhAhHCjmMLEIYICRjCzihpiBIWgixphkKGMxCDJBBEhZBM88pxiHCAkYgkQxKCJBpDIYQVy0UNyIJBAMJQgH6MYWIZxRCnIVGOJpGFiCnKPnQRKGiFKYaBDAjghCBhgoULHISQcIEoaLGGIKHBQYJZyMyC0Io0qKnNSzzyIWcIoaQcKEBoMIbCJhcs0iEMxBBBUugixgVjCoQQpjIx4RFhKQ5Uz3aTY8SNOCISYpD2KM"
mergeRow d291 291 (mergeSafe g291r0 (mergeSafe g291r1 (mergeSafe g291r2 (mergeSafe g291r3 (mergeSafe g291r4 (mergeSafe g291r5 (mergeSafe g291r6 (mergeSafe g291r7 g291r8))))))))
weigh g292r0 292 0x2008000000000080020000004000000200000200000220000000242869b5 "OAIEAlArAjmASgRBsQD6QCsgchUCeQCigNg8BVQGgYGKAwGA0wdiQUINsBLmAQyBOFgEAQDsgEicCiUDGYDKQNsFNoFiBTAQRAUQF3AyoCYQ8BWMPiSwN8GgeGwaIIMOw+YCKZMEBQQsFhTnBaQEhQaGAgKgNZhaBKcLIYHSDRA0OMFogNkCbCjBsPDIXEBMHwI2REZI+QhERj0RkkIEchiIxjbZbdGVOVCWSRkQllTdGVNFTzGMiGJgnaQpCZ4lCkmbRGZArgkRmRYaB4CsxDBcpEPKQxIVcxioSYTbKVkMY0miKlh5lKzSGcjKUzLaaaJNkIlI2UofSIRmQZRk3R1VERmJgc0FGGgegnKIooMDEMETWYSimcSLJMmUsiIiooSZCjrMykyTIqa0QlmzIqI3oidyggdUSZCUCF2LQlg7RVYlCYIURhoHoIyiJigwOQoRExJmmYszKVmKQyMQiJYRIRiWUr0iEqQiLM0nIiohGQyMQt+H1VEZolAiVkY9gQ/Zk2CRDGCMHwKzkEhcpChMwijjxEhhiOYkY4gToxHJOjIq0CYs6KU8qKjIQUspsQjozdo6ckQCAkgsgllZXIJQlEJdERkJYHRkY"
weigh g292r1 292 0x80001400000020000044000000020110800008000000000004a8e8ad "EBsCACchGQqYRMQpEoRIQpKY81GEoxlEi1IiFVoiSY5EIRoo9SJlVppJjDNISQyTEghUhZiCZW6YTIRXQTYI0GCFpCCBOCIHwIzkMSDYSQ4RJEGOhhhkrKUzPKYsrOUQESkKJMUrxKkPNSIRbPMiJok+Qqc7ZRAfVWRmIJQISIhGYgE9mTJaghYUYIgegrEEOFzEIPOImMPGRhiIhjxDKUzdIhqoyERAeOUpjEEIQQqLKyIsiKikIQSjkPJVAgJZCDyjdSGbYlXRCGQlgcmMYIgIoI0Qwow2Q4oo1kMKKEBQgYcSxYTGIQMZEISZ5Wyy1IQssSnUixDEyVtTJkIY9TTIoIMhCGYmKI7ZFR0WiKtFpnVg+KKKCICECMpCCijURiEmNMQgogQFiBRxbIUpBN5CzTopDTCSkMKZxYTEoWY80tvMaQiPcRSKH0mRW5OZ0IKKKPeRmQkgEBtshNHgiAigjQghGijSCEQiINKIMQyMFhaEGETiBIQFITMJOIOQyKMEvlSLcrEiac2IEIU/KCHchF0FFlchLuJP0XkKBGqSoSYxj0MIBCB+CMOkCYoKjQgQeRGCIZCoRDBx4gK2IMxjZBUhxMokwgEBmcpRbdGIhiDBBpAjEQkRQpEKYIRKJInNYIDSERhISiSlFChM1EKPMRgoGDTGIU4wo"
weigh g292r2 292 0x1000000000000040000000002000100000000000044000408a021 "MBCAhgjEEEihY0YQSKONFEEChQ8LHCwgKCQoYLFCwRMRkIYxxZRE6GxBghExiFpIdRBklIchkSsII7HEOhU4IDzzCmJKUglijo7M9zFaIQpCJOjg9EjhIEMCSCMKECooJjRxAgIEIWCsKiAmcJDDCBhxYkxCiAQoxxRRbEaFEPGyISjITssfPEoUhUjFJo0VSKhMZdB8lxBEZCTmSlZj0dWUs0hDmKJISNjXEDRY05kBDAjA+FEKQEJmNCpAkKCw8KHCQgKEOU7cUhRFETIWh7ECRpBhBBggPMceIEkFXFxSKhklIqGMROhSFTph88s5EYokglBhzUQQYwlEQ2NQfnIRkc5qEjTjRQEMCMCMWQ4oUNIQpCGMNGkEijjwkcLCAwQWURaGxiOQbyIskQgjOJCBDCjjAsYJFDAwZGRCGIVFoscQ0JEaICBXKVIhDkMq6IcSOEij1KKOJKDsolCDIqENARAI4PiEEiAQoo0KECgoKBAJiAmcKsSUaxDFEPFUjoShNiRxBYgQggEBggQcSzxUsehiNbOhSUXIiI8XOCAs8hDGKJIJQYEVMRGQk5I1jYepFIY9nWxA040U"
weigh g292r3 292 0x8000040110000000001000000000020000000000000000000004002821 "MBDAigjKQpBJBA8QREOQUPGEHEEkFBEJRpgiJCjCokIGHQiERhAgQYQSJCYsWyII8UVTuxTLJCaEGOICIfPWQ5iEZkUhkQhjk1OVxpUPFyg7tuKTYk4UKcgUOBDAignFkGEHIQERpBhAghAREkKQqEjxsJCAiYKEFCwmxNskIkOOMQpCoWPCDCphyCIlznCURYgsyJCQIhhBhmp0iHaZ0LRH0KOmc6QITkKFCFpGSEHaMCEpDgQgJQIzEOIaEjTEFCjDTEKIEpjwhGmCCGmCEaxgk4gYicSzCTEQgYjDUy0IGxHbMxsIIIBAahsIAhPNEEmQkolEO0QRKcSUvKQxjUIOH0NQ1HEMzMQlHIyjSjSgQwIoIxxBpBRBI8cQaQWQUPEkkEEEhEJwgYcJCTCIg7bMgnJEM4wpCkMQWJCQkeYIQoLszFIJIjEMwgJB8kWWKlGWVNhBtFOkQ5mSVSAhKFDmdFRGYQRIwIThQoCCAjAjDYgKECqC40NiAqQLoNDRYgIkHoYFgRoFJgRQ0IBOymEoKx8JaBCMKICBAggkMBEEAVINwQmIhsJUIBMgRMVwsCELXMUSUNBB8pSShMZCBDXOQglghFjBo8kspR8cc7QJB4wS"
weigh g292r4 292 0x80000000000000000000000000088020000000000000000000004002001 "IAhAKAIwmQcQ5giNIQSQMBMpBRAgY48NQQGDSBAYNQQCFIUaw1FlIyigmQeKDAwLMMIkUQbDBwkYEDDSBAQNIEDDQJyxkcQSYYWQQUWQhRYgchaTGkFxuQIGGlZDh8V6iRZ5hSIJHCBaIhrGIg1ieyAEDApAjBSQERANJgXDQSEBqQFRgQjQbkBoQHZgXgnESpocQ0IQyQQxooHpAJJAZGB0McSioM2SOBywrCsLwzFyxyMgSQWQRsPMJwUh4KxSMRohGYQhMKpHBW0KUFYkUhdkEoxBxAoTEI6BKNCA0EEIDQXDQqYFA4FIgLjQUDQ0AIEAogjBQQH4gBLICeNB8QCSIAsoCUNASZAOYgBZoDYCKYEzGQfHHRkKwtGMQJAR5AE4IAvIDycEokEYo2QSwLsESBywSoKQNUeUHCD6BVB3C8CnAxQsHwrEQyQJQgzkDEKGDMPnLAxkKYDGPHsLoNxDBEg2xZhOwYDQfjQeQIA0G40FxgIgoCGMAmjQXDQdA"
mergeRow d292 292 (mergeSafe g292r0 (mergeSafe g292r1 (mergeSafe g292r2 (mergeSafe g292r3 g292r4))))
extendRow d293 293 universeMask "QEIC0EjGEIWKYwERAgmYMIRGMhAogih8kShEdIKDYwJEEpoK1CqOlUJmFIKoqSJNCrHyxzPKgshhicYhqFoZmHokIMSQIpIJIIIJx0QwlcKIVJGIYhRDobNZDIToyEyWhyE3CJRTIh1g"
extendRow d294 294 universeMask "QIwMoJDjDEEIxiIxDEKiotTo0vQgww5TTMkkQQs0QZkPNbKUkRbKhFFLMyI8iSZTkKiFPM8s0qJbIjpMkQiEMiMto1SM0qcRImhFlfcjyqYlFUlukTmSQNUbQIpu"
extendRow d295 295 universeMask "QCDA0BIMmDLCIkIDAgUPR5h7CLCBQlDbCKCUNy0KCAwIFDkKsMIEqDcjBKYdCENyMdCFlBIgQwpCESwQwoUIzwjEsIxEkxwyxjDJQtCrGoLQpHWQPoOwtCUUw7CxQrEQlFMKxExREIIsLsIIqaCkLoLsKQuyDwuhBhAqhRIgWZGFGFBajEiDGEM4OTmO"
extendRow d296 296 universeMask "IAggLISDBguMDYwNlHw0YMMYwwULQ2wgg9C8WLDIwOkHoNMJMPRkXMw2cXGSEBDBCQJw4hM8ECBAYJEBKhxAmcLsJMMkDaDDFQyg0hZAmg4gS7D8SUJoEEzGoJlCkZCSNGIJxpBsMw2hs6DcMhNopSskhgoYIBVopChQeYKgSzhAwCDAshIMiQThUOFC8KCTMWUfHMJIEsNhgKECqCbBKw9NERLHGLCM5DQSQQkJBOhiMgRIIEEoMQpDaCiDKYpMcQIoYxkEKBMagUR8UQFESUTDUEEKMJQ1ZQZxkKoXEiAzDZVFofCIRNOUTYkUhpBYUPaKQcFBBAmhYEs5CoYAgwKwSHmBQMDAwQUecewqxpQ7DrKg9C0s4oJDBRBxQywZzWQMnCsKEPCEeQdDSEQpBOgTohAiQPIeLCTCjHEDiDzLDyCk0QQYg3NBRCrBNKUegQEGnDMOQ6jzoLwyUNQ0UNQwQWMCREUSLGmHiJDIIBVDBxhwqiECQEu"
extendRow d297 297 universeMask "QAEAIDEGwDECQBkwwAZUUAjEAbWYAZkwwwBuxQAiRAGdFAC5kAbggawDIBkAtcAILkAGPoAJloATvwFugAkGYAQSgBlSAPGgDLIAKzQZUwBpkAxsBMIAS3AGoIA3MAxBQBFMAsqAPNAG+oAxMD8QAngkAIFHACM0AQWQAdlACY0A+iAKHAKQYAJwwBEUBGoAX6gAtNAKgUA4kAi8Bs1AMKgH3AFpQCjwDLkAEkQAgxAMRAFEwH3AJygAj7AL9AJ4QATGwBEMBhoAVuUApRgeGALagCCoBVQCkmAOKJA1IAqpANIgBfAmAEBwDswF4UAqQFEFkEKAYA"
extendRow d298 298 universeMask "QEIC0GwgGR8cKGHGxxBkdFs0IBkdHkDcTFokskZFlGxidSRkacfcahMZExcSUsYghFTxE5IkYcfGkGxUcjIIMfGyoXGRUVEFFTIXGTRMQSzRcbGEFRMIxEQRmYkQY0TEhGdiUCZ6Q"
extendRow d299 299 universeMask "SCAYjIIpIyCCEJIThCOmhGOng"

theorem fiveB19 (prev : UpTo Descent 285) : UpTo Descent 300 := span% prev d 285 15


end LeapsInBounds.Proofs.K362Lower16
end

-- FiveB20
section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace LeapsInBounds.Proofs.K362Lower16

weigh g300r0 300 0x7f7d5fffdfffbfffffffff7effffeffffffffffffffffffffffffffffffff "IAggLAYEMICQRjB5REJGDDKwoUGkETCSDUIQqIBGPEpRxhqCDGwqgfwSHCpDM8LsEM6CSCUiVIUUEkJxEKwoKTBKxqD0FxgrOQEuxSBaYNWXGQakaBTCpBkFkSgeRbD8csJoMI8MhMUisxR0okIoaHoVEEMLTFEFAQSAECAoBgaMDQwHRQI8CeJDrCZQIcH7DyEwwJBKPBygKEOGBOgYsCfBmgLAgHxAKUIoMEDEOVFoGsGqApQYoIQakAwMH8goFhgXIPwJ5lCsIsGBBKBJBHB4QCrBSUEEKQMSCzDUEhQTQvBqUMzMGLMgRHBaNDqCrBAUMMcIOGQUMJAaWwXthWAEAwLYbBKJAwDAOBgfGATbDzAVxQI8C4wHOgCOQCIIFZwEmPAgsDaYDYgUwEWUBtwZCwFZAIMwFUwGZEICigCckCaBjAShADBwJ6AS5AGcc7AuFAMVAYRgHRATqAIIgMhAChICqgNyA1iQN0BsQawwgxAgwC1wKZAE7APXA0IBhwbw4gG3A7IBtEAfsBHQO6ApkA2ihLBYUCFAxnA4HAjoDqQBHjAKTCAsKGCg8BHkAarBqIBMPOwFSIDILgmcw"
weigh g300r1 300 0x9b64b64bfefffffff7cb3dff7fe7fffffffffffffffbfffffffffffffff "QAEAMDCGAaMGgkAIzjABJJgBQBgBwJgB2xQAm3AC37AOIgBrcArMB3wgcAIzjwBJLAFAGAdKAObAXyAObAXyACykB7HAE3EAPPAFmIA88AWYwB78BNIBEoAa3AJGgBJEA2yAI2UAKfwG+gAlpAFOkAhCQBwLAHbIAJtwAt+YA4kB3wgwBrcArLAHvoAa3AJHATSARKAEkQDbFAI2gAp/Ab5AIUAJaQBTpADTQAypAKmgAypAKmgPcAx0CogDWMA1iAJtAGyoG0CJAScG0CJASYwAkiARjARhQC1wCYIAtcAmBgDdoAmpAOgLwCakAN2wOgaAMW"
mergeRow d300 300 (mergeSafe g300r0 g300r1)
extendRow d301 301 0x7fffedbffffe77ffffffffffff1ff3fedffffffffffffffffffffffffffff "QAgIC6GALDAsCQPQwCWUDZBgYBGsC6wPZgdsCWgENBIganA9DwJcDYgYGAgoBkx8BkoewEkcMwzB4gNqA2lAnw9GQJMBSIZAvIKMNkA5QeoCrAtigLrARrA9sHZgJcGrAQyBIwJ6AUkZGQ9AkoC9Chg3B7A5FAtwKpQLkDIgMkC4gNcDWwZoGbAkQJEXD9JQ+PAhoCGFguYGqCQZB0FAuwanCQh2MqDMHQ"
extendRow d302 302 universeMask "QBAwLoYB2MAtjBBQZwdmDDBCwcFAmEBQgaQJFQYhcHUG5wZoFEEMCFHMDEIBbCULsPQfwSkBvBrBfCsEMEqBbBMwQlAiQrCUIzMLHBcIBocHsE0FSBnBMQKIHEHsFEOMHkPFCyBQgfpIFELEPBKgrAhwugZzyILQUQUwXIFdRkXIEATIREwUSDwmYeC7iQVgTAghY"
extendRow d303 303 universeMask "QAgMDKDQBLQEsKAunArwK5AE1AowKKBRBRB8FgEtASxwFdB5B4geQeIClApCAbQbQNUH8H6B/B+QDlB1B1BnBZBYgEnASaAkwJJQVwVysPxcWcC6cCvArnATUFEFEH0CjAokA5QWQWIHUHUGcBJwEmUCTAkoFcFcsXFkD7FQK0CtBVArQK0FUKQpBHAiwIqAiwIqNNGsHzB8YE7BOwIEFEFCBRBQOBTBSDgFMFIK00"
extendRow d304 304 universeMask "QEMC4EhIkgkSPKhsYJEmGoK2hMkShkTYoaNGI8KpsZC6xUxwixDPwjLJCZArFIiEFMgnEMamhBCCSECKcah7CkWjzkCMXEMecKTobGJzo9xRBs8ehUJnGsJIkexgQPEtEPYgSkKQ9AhKNqEIZK"
extendRow d305 305 universeMask "QCCA0BswkIDw4ghDokSYPofBSglGQ0hCEBcEbD8ELDKEIfC005QSMJMUhkRCs0UwUkC8MxMxCw6gzDSD2jxJIkKEDTBDCLDCKgpGTRqDsFEItTGD2g/EMJTxkdCkYwnDUESHwnElCHHxU0ZC6C6FDTINoei5BdiCcWwgCBhUezD4WSMCsw"
extendRow d306 306 universeMask "QCCAyhINCRIkLjQwgzEoaJEEC6DUNIKMJxCPDkLig6NC6Fw4hTDFJXDBUgRQRMLo6DDOQNQRIbDcLlIg9EpRSC6DVocKFkDKC0NoJMMToPTwkQMQRINRsNloZDqUNoWhXJDDDUJtVCaDaEoNMShkSxgQFFFsMookoZFoWGyghKhiKxTKCQWhQ"
extendRow d307 307 0x400000002010000493c380102000000e008ec5ece328a90829174befb6fff "QaBwCQw80UmNKhEyM3SLLhcY8paGI2QzMczOxBBcpyrKhcoQkTExbIhJFZDMsUc2xKFiBcs5rJM2Qg"
extendRow d308 308 universeMask "QCDAxBsLhYJMLQRigsQOMPQqwRILoPyyQ2FgkwtBGwaED0VUhAhDCFaDEJkBAhzCaCSC8OxEKFBOhkESBBsbHrIJCxA4w9CrBEgug/LJDaCaCSC8OxEKFBOhkEaBBsbHrIg3DkeYPxSaCaMhSFsg4KIiCNlQgibEjCixAaImxIwoXKCoQ"
extendRow d309 309 universeMask "QEMCkEhASHjx6HxIlGGodFIKxUJI80SKHjB5B6EoLSwsjTSikhsVFoZGRTFISgmgiQUQUxKFWxQtMcQahSCsTCSNPFMVCMSwmIFIUVxMUhTHxUWhkZFM8VOhkZFNIg4WjoQHBIMhI"
extendRow d310 310 universeMask "QAgMC+Gw6JARo8BIIDCKA0iAIEGiAgwLcDagN08HwVA4lA7wPDAswEFAYDPDAkDOwpApQMbFwOrAhQfQL7AzwWwM6ByUCpA7oD8gvB7CqiwYIFhQPEFLAQ0DtAksCcgOyAvwVwMqPASxwEcx0CGgRweVApwEvIQBGwcweIC/BoQLQL8DdArIBJsHJAUDQUoFsCBAqHFiQwZGB3HoUGBUIDzlFRsFIdCwbGA"
extendRow d311 311 0x400141b00375dc1b3fffc007777047feff7dffffe1b6fffd7ffffffbfffff "QZAjBIYJQWMiSIg8s5hKNYWNIUkjI3JYo8SkjddLbPE2Q5SIqoQtjTlKxNlMQTp3Ock7KqEXkOjqqSaPJciOSQS"
extendRow d312 312 universeMask "IAQICsGwiJBoNIgI0GiBMJB+QETBkgYkAmoGUE4WBkUCLCRANUETEQI4gNMYgTIHSAhEBBBdBIQC0geHB+gUwTQzHQ6gkLBscFsG7ApQcRxAjDjD0GyD8TBtCRAVMG7BYgwg9BUh86BLBdKgSQSMPIHkRApsNoYQCLBAPBfDZAswmmFAoGihEEpnHFIGQ4CwLABAIC0GwJQkBWjQMSAJFAWaATQkAnJAFWwGCgGuQBuoBqwbhYBHFAK5AhEAM3A2ME0Akogew+gFGgHIgHmgJSBXAbUBBMC9AKGgG4cAhyAUsBOQGXBVASaB6LAaxwEnASrAeMBewJzcBBwG+wGPAcKAS0NwHOUCowCGsAiyA2IBAwYFAZMBBwMSARMDkhsBCoD7HwCOsD1PD5AHHAdo8BHwE2QC0wKw4JCAfjodATRwKJQiFwigPALAJhwRBoQBDAnhsYJMNIgjFCwmQIMYVQgjQpQVGlCMIkCcLNQqIHsKIUhZKHXCxDywqcYnLPUJNUJRwzFMMQgUSQ0qMgzOQQ0hEciXFxBRkezxJQggyiRBCISmOHlIeaUhxwMmHmCwU"
extendRow d313 313 universeMask "QAgICyGwLwWA0sBFwMooCUcCDAW7AjoCygElAgoCuFANJQMsBFsBCIBCMFEFEBYHB5B4gNUch0DUcCFAWpAeQJkBVwJJgPhAM8EEBEoF4sCUcBbwILAswElAjkAgwK6AWpAIUHiAmEAkwFWgPjARMEBAM6BewELAuQEKgLk0yA5QqgrA5FSAopQKIwcgbIGxQoiXImVkBYIBaUoXIPBZZgWjSgRiA"
extendRow d314 314 universeMask "QIgLAJBY8qNIJIYyEs8kQjyyBU6Ick8qcuYYZxPUsVbJLKjyTtJxBXd22NOinPUQiyxLFVFok1GUyKRMqKzTSMQkiREiPESppjyMtNmR4xOC8pIEu"

theorem fiveB20 (prev : UpTo Descent 300) : UpTo Descent 315 := span% prev d 300 15


end LeapsInBounds.Proofs.K362Lower16
end

-- FiveB21
section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace LeapsInBounds.Proofs.K362Lower16

weigh g315r0 315 0x7f7ffffdffff7fffffffff9ffb9ffffffffffffffffffffffffffffffffff "IAEAgLgJAGUNAcyAJRAIAgFuJAXxANCAV8BOlARMBEoEUBJQHsFQCNoBniACGQK6AXEDlAVJWYB3IBmECMDSwKsCuwFxAI3A7IAoxAG2URAYUBVIDNAacFkBbBUAoMBbQkgHvAasBHkAesBLIGUCdAJAUAkSAekBtMBMIMoD2iwTsD3Ac8NoHkF8BdoBbIBxIBQwKsBGwGEhCGlBCKArsBKQmgRQSwGGOBWDYBkGBHsDoBJEwREBfhkag8AICAtgkAzjQPiA4QGcgUiQEYQGqAvwRFArw6gM0CLGhUBOIBCiAPUFLBjAZ5QeiAM0KRcCFFQNLDUCewEPA7wSoBCkAUxQcQMzAywxAzwZBUBQxroCSQDpB2gcQ/ArFA3oC1AiMCKcNwToChAvxSCEC9AkIC4gcIDNBrDECggIEKw2gckBsJsDMzwWQLAfKCUFpgbB0PKCwCGh8SKDRwZRg4OFDQEQCsCQYNCqCcQgkJCphVlPEosaFjIwgRKizR40yCTCDCNMkdRhpdRyNNDIWGS2gzFwsQbCaFSQicVHMKHMwjxqJUXESpxc0bU6JCUWEjyrcaClmkMECRKWz7QXIjlYEq"
weigh g315r1 315 0x3ef9f317fd3fffffffe23f7bce5ffefffffffffffffffffffffffffffff "QCCAxgkDQ0PoEMNIIiQ4QqCUKlHQogtCENhUPoLiA9GIIR0PFEGEINo01Q2yRjDMPx6BGQEpQtCUfJCcbNGjpwYRrCUKx5A/DTFQSlDSDsNsKIShjExSHQSxiUkEKDaC6D8XGwohNsg0jCujRkJjhANgkY9rFCo8xWCs+SYiZIQg"
mergeRow d315 315 (mergeSafe g315r0 g315r1)
extendRow d316 316 universeMask "QAgIC6GwE2FgJjAQ8DCKAykAtkASbAsIBSoH0F0F0GAUAmQEOwMJQZIGSArICtA+lARJQOMMIMQLcCSgJLATMChAroHqA0sNMCVAlEAjIGKLAtjAMqAtkASZQFLBdAsIFyB9BggK6ATKA0wKEHpQ1AlMCUgIxCoGMC2wQQKUECGQKUYgM8PoPoBEIBEQJMDUgSoPIEosIoCOgI6CSCUKDzCgRDQtCAIDEBEGQKoMAswg"
weigh g317r0 317 0x7ffeffffffdfeffffffffdffffb7fffffffffffffffffffffffffffffffff "KAggKIbHhYNskEYoUQew4QEqBEhcdDEoVD4gH5BEPoMkBKYKRaC8YQMoKECsLINwRtINEBLcKMsQhgkKkDqKUNQ1BggzCBA0QEMExwRIJM0Qx6EQSMLxNMPwmgvBAwTSRwgLjhRFEoMDxYgSxIQFi0OEOyoKgVYBAwK4bAqhYCGwnBSKBuQaw2QCMgNKDkPQtDgVAkwQoMFAxEAzwRoFBA4YFkIIMQQINoFKAgRMagYQI6LBswSICcUMwJrjATECCAlFB9D0WgWw6gkgaIE6AgwWwvCRArDKB4w5DDBHD6BIwbwaQJhBkIQSQow8QGIUBUQLx5oTCTBUGEzjJRzD6QaYMhbDQBAwKAbCwWDrEw2KB6QCGwRkBehyBNBXAlhYDRA2oMFAooFSBBAuohAsYLwcsOJIHCAiQUsEcCsgpB0yoCuRzsCQgaDwWIG5RqBMwXIIIegygnDsNlUFCApHAkQJSBJBkwvAskBohEHDDBAIUDih6Y0UgZIJJQqKOwiQFIsEYMQiBIC4kLDkBCAoBsIhZssIigkcKGCCCMqYVNIceQKQwhBEY0SwhKxaCEW1GtlRBaCVRKOLCRhJTxcUrCSCySNGxGUIoawwxCRQnsWnPCtMVCcQUSUODBZCUYomKbEGYooZIYyFSJg1hG"
weigh g317r1 317 0x3ff9f02ffcffffffffd21ff7da13fffffffffffffffffffffffffffffff "QBAgLYbBaFgSsNQfCgUkDLBOQFaBsgVQzDkPBUH0EqDRQJhAKECggTEBmYGULIkGRATICNCloMQITBwxCBOQIw5BUgQwnBALBSQMoE5QVw5BsgzBUg8gIyaAhQxChREHCBOwQw4wjBBCcFTB7DZQ3BJB4xUHkNw2gmw0UNDAVoqGxqGkFCRIoewVBAPhkSYegVBqDIPg"
mergeRow d317 317 (mergeSafe g317r0 g317r1)
extendRow d318 318 universeMask "QBAgMYMQRsFUCCKBGQcwfwRsEaBKgIMEEPwiFAXoFhwSoiBjBnBUUJwKxQUwIaHIEcFELsVC0FaBLCEFyAqzsCWUsdBmwexMJjASoCecHkFEGyDUKwTsECBMgI0G0JRZARQXoKwaILEFxzBegcwJMFKJBLBBPBdBIQbDkGZAYGCQkE6OQEUXCxBkpx6oSIGlElOCEPkC7CQbYMEIHA"
extendRow d319 319 universeMask "QCCAxAvDCCgQCiDZwQxsMINQtGhUIoKHGwnGoIQlGoEpAXnCloNwnC7C0EUJIfCcJIPTJQRGJCU1wtCcJDARIMnCcMw+jQlCbCEfDKC0Owog68PFzwpLJCsbDDCkIxyPCEWQMMPw7DITDzFs8VKEqGixBHIJEhnTZBB0yTyg9Fg"
extendRow d320 320 universeMask "QEICoCQLDAuQJiB6GRTOQWiI8JRiFR8QYNGCKCoQFRcSjRUShqOQSxcyIcsfck0ITMXFRCHxEYhsShUcJPHIUwjFwkhE8zGIVOYJSx6Nc00UhBBCCHETRaGRUaEBqHx5RkUh4"
extendRow d321 321 universeMask "QAEAMDeEgBZRgBS4wAZsMAGIFACeUBEmAPKwB7LAL8UA8kAiLAHXoA+MAmiALgcAYgYAZsgAnlARIRAGiwHmgBfUAkiAF9QCSFAL7AHEIAaLAeaAIrAGtmAaUAfUgFOgAkzAccAdKgCRoCVAYSAOdAJWgAmvAIGgDlwCTCQB17AL8wB7KALgwDyQCIsA8qAPjAJoYBpIAJrwCBwB0qAJGgAkzAcZQDnQCVwB9SAU6AOXAJMgJUBhMAS3AEgoBtwDzoBiwDzoBisAlEAIQQBxqAEgoBtwB1sAcuQAlA4BtoAUWYAVAQBtiAVDAPhgH8cCmgF8QC4w2UD2MA+GBUwH8PAOCCECAMApDAPZALiAXwoCmYNlApGAgA"
extendRow d322 322 universeMask "QCCAwgkDwwPGDxgTMIsExQ/HMIoPx2IDxg8w8PIgUwhBSgggUwgYVBSggxRiTQnEwXM0JxKDvHsFzHiwiwTMIqg+hzBND6HGIgXIJzRKBcYegnNEoeg6rGxcIVCEXUXCFMJwnCaCEXUJwmQJjmh0cUdHJimMZhxZoVZmxwEyMg"
extendRow d323 323 0x7eff8e3f4df0c1ffffffff7e9277f7ff78ffffffffffdf7ffffffffffffff "QCCAtAkBUMBUUFZxTDLElDEEzDCC8EyY8UEAugVQnDxAUQmUUg8QUcEsIxkXC8JIIRsWxcJwogtCiCcKigWmBahSDMeUMxxyIEkJwUwmwRwmVXBTCTdw9EEGw4xEIoOkD/TEwikxEg8kRGRhRkYJZmC4Vkas7EEaEA"
extendRow d324 324 universeMask "QCDAtg0BTBSKBIcOQ8QEkPQ4iyjgUwUhAHUIQggjCKCMIlDELIIQggvDBx0Ow2gxC6DcOlGRiC8MIXGCgSGBJLKg5DxQ9Dhx0Lwwg3DqDELlGRiDsNoXGHNCUJQpCUJQrCUJQr5QlCUKE5xLEsTNMQQxLETTGRUDNDU"
extendRow d325 325 universeMask "QEMC+EhISFDwshkYJFmGIVIhKFIZFyY0OsdIMDpBs6lHSI0YQbIghGMcjoIRlxiIzRlx8xMYhkwoehSMlExcxBTHwmzRUesJnD0UVLFRPEMTHwmuQXCbEEHzHOJokVnFIh8lNhhj4pCE"
extendRow d326 326 0x2010000000000000000000000000010000000000000002000000013 "QEMCiEih+UgkhByUahTTLIPFobHjxYw6GEGIbFoJkaLZR5TlKhUWLMQaJKhMSmQqO5CoTSCDRShMJmFRSEhUQVEOUQLaaKfKKRhIoxRCkKOkhcyorhZlMzCDCTEKUwfMVkTI"
extendRow d327 327 universeMask "IAgwK4SHBIODw/BgiiQREBOizIPEBAgvCw8ewQQyOBOwtDxRSBTGIWUFCCkJMLoiCfNCkEBAqnCsYRwQIlCgiQF6BNLBBRAuQMEBDBqhiBEcXOwQECbCLDUOUh07DKHI8QgSoPRzPD6FjQsIBATIVhIg0gWCIVhAWEiAsYlAECAwBIEQSB2PBtAloFIkCmQGqJBmhpAWoFsGSjQ0wWwfjgJjBvBSUQgKFIEZQJqBhBcwVEAgobBdBcQEMEkIwYRJQcoZYoUQE6BfDMGsMkBOwQQZkAlwXoWgIEWQqCMSwckBBDyBEwYwQwYI0EsKI6BUg9DiBMgSwbsMw0g6NBVOcG6HISYRFhEogsUcSEwSoh0GgkDAKhSPCYBAgLISOEgaDwSwYoC2JB+QJIbIguQFiBSh8KhAJQNY4MMPwIhWgMcegyUCMgZbBWQHNwVwIECkQGPGyRBCQogZQ+KkDiBlBVDkKHAlQdEAkQshyA4lHINEBCQE0EURBIwIkH8JscUGCBZGsGUsCkhEEE6jQbiAdIMCQuPKLwoYWFToIB8EgJBYwFoI2"
weigh g328r0 328 0x7ffff5ff7dfeffffffffefffffffffff7ffffffffffffffffffffffffffff "YAgMDGDEBEMBBwWCgREAlMDZAlMDegSoBMI0BTjQLjAkQoMCBAEIhUDOUCagUwJxgPSAiwEAwEWgNiBtB9BkwLLFwWQzA2lD0CAkLHIYgmgEagZwFiQCAQBDMBnIHiAgQYQzBCQdAqoCcwfwMLPAjIPsPICqgKkHEDVBfAXxAIsHiBugEBIxEC2gXwQiQNKB8QLlAgI6HnGIsFRwYlYJQ2h6C0SwJIwFDFFDR4kcDYLgECArgxAnsF8GIoFhA8wpBawsQGU8JQKY0CSwKcHowCKgXICNBwYVBKgtAjlBRBEh0NMDYjoFECNUCXGwUsEcHamBqg4LBagUoMIHEagfECjBPDLAnoNoCLBdBBDZQUMrBMQMIHzCcIQUIpAVsTD0PkB43BdDowNIExBjaD6EoMhYLhIKAaUU5wsFxI0Ig"
weigh g328r1 328 0x1401a15b69fefb79b7ff4c069b7de6deffffffffbedbffffffffffffffff "QAEAMCwDEAS4wAjYLAKKQAewwBIEAU2wFMgAkegBxMAkqAKKNACvTADAo0A6CAHRIBUQAiYgBI5QBgYgAzbAHdkAC8SAGWoAYnA7QJkAnkATrAEMMCFAZKANvAFslAJsgIEAUaKAE7IA3KAEcIAKAQGTAIJAE+EAEHsA1UAQ8wD4IAuqAMmgBdxgHKgDYwCloAIAwBNyB1AFnQJxgLjAFUQBNDACnkAxhAAlogB0KADYZQBMqAGNQFYJAEuIA4xAOrD6AMGQBHIAh8AhyAFCHAJqUAjAQA4hoCMcEY4A6gcAJawIYOQGW"
mergeRow d328 328 (mergeSafe g328r0 g328r1)
extendRow d329 329 universeMask "QAgICgEgKYkCmJARA8BOIBEigSmARCAqQKiAyoDMgOyAXwoBEMBOkARA0BPQI8BhIEUEUCOcDigMRAMJAORAMMCZAroOwIsCdHoJQJcHCA0QEHA0IBbICkQICwSoCbATkD+wEwUD0QDCgKiAyQJsCqgI8PQJUeUBbQQoCEwnAqQboDjA+QLjAqwIcCYgKkClAgwJCAiIPQPxQP0PoCG"

theorem fiveB21 (prev : UpTo Descent 315) : UpTo Descent 330 := span% prev d 315 15


end LeapsInBounds.Proofs.K362Lower16
end

-- FiveB22
section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace LeapsInBounds.Proofs.K362Lower16

extendRow d330 330 universeMask "QCEAxBIYEgRBE8KiSmBCghC6CCEMsZFCw2UFsKDAvC0F7CsdIUExDoOFDkEjPBNDrFIQiQzCUKoLxqDMYUTFig6gRwSQgwogojlHw8wnC8PofUYYFkKlGQSRMqDOxskMIdGQ8Qah8LkDcsZCM6HpiTJoQkUdPCh4WCpSGHmMEBBlIJY"
extendRow d331 331 0x241b0dc6c36ff4fbfe361b0d9ed3effffbfffe7bffbfdfffffffffffff "QEICyEiCSiTjw5DAtkEofCKIYVFizsMlDg0QxUTEHFRZRRRLGUxM86CKSHzy7GWXDQkjHFEsTCBQhTExiOhBRy6DMIIqCKxDcXKh8XGIqEdzTSIyEI00RKOFHFAkLlQ+CASQwNSMh4"
extendRow d332 332 0x2ddef537bffd77fffffff7ef70f7fdfebffffffffffffffffffffffffffff "QBAgLYSB2EgIo0IMGyAmCQfkDCAraC7DsC+QGARB9AgDQNsCIQGhQowaMFhg9EMfBZBiwZQWwzDCBfEwcIewUwYFC8OCg4wIsErPBhCpweQJBA9AkIFyDJRyAlEBagXoGqC8RDiBzcG6BFBfDUOwfIagRRyMjQQQ0g6EAvOpQSxkNBw7KHhwgWQSUSZ48EAKgo"
weigh g333r0 333 0x6d4ed35fbeffffffffffeffffdfef7fffffffffffffffffffffffffffffff "YAQDAsgxAtkALsKAbRAEIwCHQFgwVIAvDAjwFeMARZQGdBcMAZSA5sBIwGVAKQQBFwCHoBIMAgkEpgeMBqQFBAaRUgNzATaAJUgJ8BaQWFDkBPigEggCQIBdsBqRkAgaAZhQERA+MAg6AISgO0CpAqQsQHMCgUAhzAvwYIH0BgQKKAhwElAbaAJmgZoD3AabA6wFiwmwFygFwgMwsDmgJBAEkYBSjAXWcDIKA8FDQcAkCSnA4hcC0CEGQgWhYAQDAuAxAKqQArYoAjpAEGwRwJZQDAMLQHFAIeLARJQHuPAhsBxwETAe5QGEgKsPoAwUDUYHjAMvBhAZBACJIFkCGgXQIKAdUBDoAgcKlD8CQKAhoAhpQCSwtAsIAjBQCGQGWwEUgC0oB8wG8cCQh0IICawnDiA2wFxAmoDVAKLBagGpCTAcLAywHTA9wiwWoBpwKEAk6BYLA6IHxAGcYCKIBgQFogCmHBokWYG0wgGKBMgQswXA3mArg2AiBAU"
weigh g333r1 333 0x5b97af5164fe7fffbffff78b4bedd66d2cffdffffffdffff7ffffffffffff "YAQDApA1AfY4HbAWkAxrAYCANSQCYMAIQUBWDQCEIBatwErBKQBcQC9IBMsBURJQFdAX5ACbwF2QBIQZwCeyMAirB1ASCBkEAPqALogEwwF7AzQCFIAhJQEeQBUoAoqAXbAXhAEBAVzAvIBjQE6geQOiBKgPKCMLsAh8BcMBGSMBDQDNkDMLQHYgsNA/GAsmAScD6cGpQEgEQRsHSBCQIhFRxgOZgTsInB6HQSAAQAgJgMQFuwBI0AJcigApCQAbWwCgQCOsAUagBorAO8gAkkLAPqUAPSDQHMgBujAHtwBUcALckAasAJyFADkcAecYA7rAHzwBkMAJGkA/wLJQCdoAX3ACECAFBwBDoQAENIAckUA4iSAFhlACBEAKmsAcogKCAHEwKiAFkFAOygFgwBIjAFRQOiAb8AWUwBycAfYwDcEAGjFAEnoAKtIAu8HcAYBAGBBQAWKYATjAIYUB/jgBPYRAXIaAU4kA+4LwEMEgXCADfDw+FwDEA"
weigh g333r2 333 0x492493f9addefbfffffff7b35dbcfe7feefffffffffffffffffffffffffff "QBAwMIMQ2QGYoFJAaMFcH7DaAusRBzECw2UGY0FCBQwVwVw8QEUCMgRsCNBEYEbB5BNBEQGcOwTaPBognGQtBQYMQ8KBSgLqDbBzERCBoUH8FbBEgeIE0GaDpQUIPQwgaTrBMhkJwsgSwXQSoFxApC6JCkCGQKSQIcLwoNDKFEDDEMMRRRCEkCwgIowgEIIQtEiAQnCJzBA5jg"
mergeRow d333 333 (mergeSafe g333r0 (mergeSafe g333r1 g333r2))
extendRow d334 334 universeMask "QCDAyAkDQ8OIEQoSYLINw2gtw8grFQmMBAgShAKQ9GI0O2YIw4g20jQRGCkMwkglDcexcLxPC0LwqgjOsMDwQzwRITCEawoggcEU8OofERhlCiGwTIIw7C6GwQQiwnLC6DPDJAmQehUdcNkCosKI8RMylGEEEOhIpgrsktixpBIQgyQ"
extendRow d335 335 universeMask "QBAwNAJAJY0PICfAkiwIpAZIFkESBCwlCKBPBtHDg0EQIs6CUMQIxQ2gIECIwdkB4YkH8IIEsPwcIKIFEfDUZCkGSB7BOwbhAFDBZBJBCwTIMCAawXIEsMwbHGwuhkEiAgcMRU8CEwWwQyoLQtBGgWIOIGcIxEEtwYQrGSQTxsbMNBM9Q+xEZOQIlEiWEgkGRKCBw6IFECQ4QDAFIUPO"
extendRow d336 336 0x7dffb5ffbfdeefffffffffbfdeefffffeffffffffffffffffffffffffffff "QAQCAuAxAIIQAlQoC0QBqMAi8DiwFCgHKgFmgOEBAiwCCEAJUOAQKAQKAb6Ab8BgkAvwPTASDAvsD1ASBQFNAW8B1EAIIgEywNECAwHwQAgCAW0BbjALSAcqAUKA4IBZwECgGpAIuwOJQHUgFMgCCQFucBbIAgEBboBMwNDAgQHwUBewFZAXqA/wFZA/oBAlDED3DiAQKA9sOIMCgG+kgeoLsGSB6kQLwZHAlnBMh7BkYOggAlnBkg6JHoEw4GYkGYFoLA"
extendRow d337 337 universeMask "QAQDA0gxEsBlCwFSQCQwE5AbLAxIBCIBVQGCgfjRKAZQ4AqCBkgFZAViAI+QHMAgaAIowCBsHKAIoUBfQLkC2gEOwJMDLATqA3QGagK6AvQGegGRGIBiDAFSgMSAQiAYMBVIH7AbMCQgE4UBfIC2wEPAuQJJBkBnoBiQGQgGbATqA3QMsCuwLyAaEBRQF4gcwcwFEgI0G7AhQcQRwGMgIUG8BjICNBHBwLAyoDkhZAIEGqA5QIEWUGpgQIFBkJAQrDBQEOKQQBQQEDAQqDB0BCAQ49A"
extendRow d338 338 universeMask "QBAwMwMQ2wTwLwoFBAJbAgQILDCBcgZwlD4wCsgiEASIagMMFMaUMRSAjwSoGsNo0CGYF0F0LIXBHBqh0UiRsCQgWoGpAKA8CAgboF8E0KsOoF5wbIIICJBDBnBGQbBSg9CqBlBUg9GwUoJMG0CbB0xsVPHSsIRiBDCEJoHbC0EEICgXmJMjsEjCk+xIsRIUoJs7CBQSnCAEUWViRA"
extendRow d339 339 0x40249f780693ebeef27fe4900fac9249e4fffbbffe4f77ffddfffffffffff "QEICuC8JIIhAIoLCBVo8TFjAmgiECqiRs6GyoVGlGyoVGmEREqHRUjITERKC5AuPqlCEIMJoKHPHTIISaC5AuYtNzykIcchKGRJBZBvExI0jd2QzKZvPFB+6jRLMmBeTQMCCSA"
extendRow d340 340 universeMask "IAICAsAnAkEBqgKrA8kAwICOMAQxANaB0gUwFZAvIJQEqmFAESgO48CSUBhoD6gO/DTA9wWwEwwOqA0GAQEEcOMD1AgQFESgEPBMPAzkAtkAT0CFAyoDfBtAsEAyEAuEAWaASiBIgJKCEUgSICYgVQL6ASsCvAqoBCwYwMTEIHyBygWwJUGEFSHoNoGcEhgMKA5kCxAoikMMBIDFsIlBAEgIANyINACAwLAJwqQDIgswMBAO6BcMAiEARSBQgFNAmQToFUBGwJAVFoBDDwFUisCOgFwgE0gL0GaA5wVwEawESgPpgFvBPHQmgMEIQNZgKcHVwJoVDcF0BOIKQF1AUBAUEA9EAoIBYoCagaWgOEOzEBGwE9BxAQSCkBDwJxQJSCkF8CfGmA2CQKyBEQCAYEASAgGGgsAnnhUUDIIziAQwUsUhQ0Sw4IQBAgLYJxBBKBgwYkBigZDAakBugSoE0CZBMhUCXEBUHyB+PDiFsC7FwLiB9GQtEoHcNwfMHCByYCAgSUgIEPQfmAmRCEjQ2QOEB1BHBygbQQwZkBYQFpAKiApoOIOMIREIINTQ3BIgaQRwcIG8EcHLDaDaDSDMNQvaSDqD5wYoGJAiQJjhpBYNAuUUEgmDc6MYSEjg"
weigh g341r0 341 0x242a1b75b3e3fff9fffffe0daffeeff5fffbffffff7fdfffffffffbffffff "YBAgKYKwyJAgwbDQQkA7oCCgcQNUEIRBkJDkOoHo0E8KoF5QUQJMIwqgggUoUQCYYGMC4hqCcEjDUew9FwToEowCGYCSQCmgzAyoSg2UEbCEEUEUD0QKQRzzQcILsQwSwZwIENoHiCiBCgggTINIcQEcUhQoPiwoQJFOYEI8JCRwZbBAGBSBAQOAvDwJyAIMCeDUHg0IECZA3B8QVCg0SJCTBINJDRwWwZIbFR5BzFwRHAiIagnFEPaC6DqHDAYiQ3GoKwTEBmUcx8VGQ6zo1IdCMILC8LIMSR0EhATxxRqGQnCRAaDQgcMmnGGMUJBUpihIYgqRhIogUGYZohhAdg"
weigh g341r1 341 0x50861fb848e3ffdddfffd8d92ffbc77ffffbfefff3fffffffbbfffbffffff "YAEAIC2DQA0kAOEjQB65AAk6gB2qAOTACsMBcEA1jQDDiQBlbACj40A2MAUPALZAEqsDEgAr5ACE6D6ACBJAF+wGhAGHGA+wAl0gBnKAFYwBFLAIZAHXMASzAKNAFjICmMADcBAD1oAWEgCDQBX8AXSg3AGfEACIxTMChACKyACzZAB4UAk0AuqAJlAGPwBJqLAQsCsgBE8DFAP/ACcCAIQgIsBxwMCBigBn8CJAOaYAJVwDoMAWeJAbZwCCkATBQDcigBBKDwTANzDRAFeGAC8IATeQCUEgHGIANEEwyHgEswC2hcCYAgwJ4bHBAQJDUE4RBagwg1DkPMN4XEoEo0E7FFDUEKFwjDiCqK3BgYdkxqGXCUJGCowEJByCqCCBujQYoUgyUWwzMg+8MxloLoLECKC0ZBGwSIEsKFCpRDEMIihLC4RCxhAWYgWExbFFKE6FEFAgCoSEGI"
weigh g341r2 341 0x553fbd154fffef9dfffd90beff8577ffffbffffe377dfff7bfffffffffff "IAICAqBsFoQBMJAswGyEQHYgEigK0BwzEBMNFCQaMBIjgXx8DOxSAcEBJwhA6xMGSBagODAgwOJwGWgSoDDFoEZA5ARkkFw4BymA0EAzIGMBwIHKARxQLBAaoBzkAvQTEGQMbBiUCVA6IDAgFBAvHDpgM8LIPCg2xQgNoGRwXmCyEBMfBDCgkNBIegJRAnEhEGobCAcBTPJRgQhEoCDApBtBQaULQWjSkBWQEcJEEQQhYIMFY0NwicNwXxUcqOgyxkKnBEhKLBOgtGED8KRyCQwMEGIcg3PBahcEhAXlGFMUPwvEsdEoYh6BJFwxCCBCgRmZjoKtwuJGsPBEpilDgRFzi0EByFlME6HA0VCyKLjTgCAgJobA0hAC0SYBIhEBSoEqAaUBSEB0GgOgQASRQOkD2gPCAQCBWgZMVA4mUDIQBECAOKAdCBsMA2mAjkAU6AhwOSBYgK5QODAtwN8FkDAQPIDGgOiB6gRICOgJcH8DBBKg2gEPBJZBaA7wNkFyB8gN8EowE7BOQHA0ExgJKQWCpikD48CXDZg9B0FQWEDgTDQeBxDI"
weigh g341r3 341 0xe021fb3a067fed3dfffd6213ff8d7e7fffdfeffeb778ffffbbfffbffffff "IAEAgJYbAhhAB6CQKcArg0B1kALegCRID7AbhARwCShYEjAfw4AvKAWjBggCqwHugLxAEigC+MGcDeYHcAgyAUqAaECGgL8AyqAmkAzjgC1GAKkgCilANqJBIwOUCfAV8A5JHA0QWoDpAQ8BXIJwewICAJlAvwEpDSAMEgExAhQaoBFCgGDAIWwWjATCQJUBHnAcBjhULMFgaAuIBqhoCmGyhsCSGgWBtBBCTRo1kCCKhEYVBZMaNMzFPFcqMkNGEE5EdjDEMhCESGIhJRjUsxYnSNEmFCIAEAMCgGwE+FDFAKTACLY0ATsQAL4oAQegAoNAJEUAXNAEtDBwkAkkAKEoAImjQCewDSICiUANHsAUogAhacAT7ACZRgBykAJ/oARqgBNkeQAv7AU0AVEwBZowAESJgB7SAeMAQ9AGlMAKjkACCZQGqQAdPAuQAmAQAcOQDogChoAYPAFpMA40DbAGwQDxIAf0gBq8BOQHMQASigAgnAulAC8EAU7ArCwBSZwflAIYQBBkAOyUB+GAEeGAdw0BjhwBKCgMzAWAkAR2QDKQAq4MQEFBc"
mergeRow d341 341 (mergeSafe g341r0 (mergeSafe g341r1 (mergeSafe g341r2 g341r3)))
extendRow d342 342 universeMask "QCDAxAtCpg8g2cKobCTHkDKDaCcXCyDMIw8KCYwNED4gJoMwiwyQLoIIOQ1EILwrDLBCg0hyFoPoIEFs0UhQsMofDrHkCiCSCsOwuh0NRZg5EoewQRcOsZTGoVIYI8VGQzJCyHx8LRKLCkyJGoNTChCGkGkMQUhIo5hCFJgpEoW0zBUgko"
extendRow d343 343 universeMask "QAAQADAmBsADPOEgADhYGAANewgATInAAKJAgACxjwAPFrAAJIuYABQFoAAo88AEXUANFoABniQATdwACECiQAHyGMAAeaRQAC+jwAEtIYAAsibAAqbwAFtegAC3/lAAQpkABLiMACs7AAWM8ABGwQAEpUgACvBkAAQDMAHkUAA4h5QAemwAC/IGAAihwAEiwQABLlwAJBcACuKgAkWgAL0YgAAuG0AAylRwAH1AQAAu4MAAwRUAAg2pQAEDKUAA0F8ABotsADtOgADMZwAGolAA9AMADKTABF5AA1IsADgZAA0TQAUxwAPnBQAGM/AAX38ABVoIAD7EwEnAAWeaAARNkAGCbAAIn/AAxoEAFcwAHFZAA4AA"
extendRow d344 344 universeMask "QCBAmgrBCg6QEKDUE6mFsjCRA0gZMZDqBjGCgQw0LBDDpQT5gVwwgmwUFDEfDCHoMQnExJBaDkLwWEBHChQmgUkGIKiBaDsGLCRhiDUGTIhhQ4gvGMEaCjFoFKCZAWMKlC8LxkE0iDEMSEPBCgQzokEw"

theorem fiveB22 (prev : UpTo Descent 330) : UpTo Descent 345 := span% prev d 330 15


end LeapsInBounds.Proofs.K362Lower16
end

-- FiveB23
section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace LeapsInBounds.Proofs.K362Lower16

extendRow d345 345 universeMask "QAEAICQGwBJgQAHXoAf+QAeQgB7cA9qAdpgBrZgBWpAAhWgAlYQAewgAnlAErCgAx+MADKZQHFAFGlADY7AT6ACD0ANlHAHiIDCgAiOgB/BABf7ADzkBuQBbqAEaQCgID1AGdFAJHAG4IAR7AIcgCMQBlKAHdIBpiAAmFACfxwBWhAAl5ACeUAYIwCpoAyBAAmggBGrACV8AKHoAQKUAJHEACYSACMjAIkQASpAEaQAkvAKjAEcMARFACL0A/hQBl8DrAP4QAe4"
extendRow d346 346 universeMask "QIgKwbYQOY7JFCTCBSEIyFIR1Qg4w5RUhREQisREGKikKQiKhDIjRBiSIiNJIQogVEHMQVETNdFEIkjEIpCTSSMkzKmiyxTcssVZW220YxjBSpJESCZZp5o"
extendRow d347 347 0x683fdbfaa7fffff7fffff69f7fafd7fffffffffffffffffffffffffffffff "QCCAuAzEIL2apAwQEpAQQ1DqDcdD4VBGgVCg7CiCLDaBAcKwQx6PBBGsTHxcLxEMQggRRyFGCJSiQggwMBFDMNoMQzCxzosNoE0JQTrCkxAyhMbDPGIEMJwTI0JRKUORkNIZVEkEIWYLIdbGEEBAQKEoXFgnMhiTFgTjA"
extendRow d348 348 0x601f6d70925dafdffdfff83ffefa47ffdffffffffffffffffffffffffffff "QEICmC0IEobCogQyMUYUxkLpCRA8JMccMlCbGsxAqkggxsQ8IQixUiChCkH7MxUcYLMaLCcdMRykEosKI0IoRKgggiggmgvIpDo1RuhsShaFoYjUxCNx4gJEMOKLQWQhtjUJEB6"
extendRow d349 349 0x67ffddf7b6fffffffffff3ffffbfdfeffffffffffffffffffffffffffffff "KBDAngxEoIRgscxRAiUXCCCyIFQogkJFoLRLHspkgixMUUYgvOjoNyISYRGMaKCSjAlHQihpyIRTMglCKFIIoQmjHLPEo8zE8LIShLcibKJJbEjUJYo9CDgjPK48gSYLCJCCAIMCoCsEJgRIdDyHmCzChwRFKYF4UIggJEoTBMw2JSBAwugVkBWjILxaOxZg8YZC5wQIEQwIRjDUGUhQ6hEyC0IIN2h6B0gSoUhKIkQLITDqCsfCcEsLos8IMOzoOkDggQQJiBpDBBoggSJEiChAbF1FGIgqKYSKGxIBAgKwKw0Y6ArMcYaxLBWQC8UJwUIPoCtDgUBogEoJCKAkwLTA0iQWICWyQ9ApEC00CRBhBbDyHQMiBEZXBmkhEFxzoQMAqQswjCUKlBWnBqg3CqBXOgYoEQkFMGbAgRcG6DUTBGg8gkweQRoCCgxHQkMBDBiwyJEsWECoQCwKgThFGCSDKDAcDQBAwKwKxJgRoCvBkgsYErBmcCmUdBSgJCBuFQ6gMwk6AqQbsDKJBYgYsfD8CSQFsKwUoGUIIFEEyBkYIoGyCbBacMIPDAKMFcEiCUCBBIUF7BcgUQ2gYQWoFyB6joEyC5Aww/B9Bqw9BPEwJEFMFLFQVsbCksewkJEwUsERAsGmgsiAlBTIgwCQIgqOcWQe"
extendRow d350 350 universeMask "QAEAMDMGwwFgB/rAF2QBKYkAQSKACtCAGpoAIGIAXjAL7AEnwC/GAFLjgHvACqjACAZwAiRAIgwBNrADWxAAjuQAUjAKEgHfAS0BmIAQdAHkEACAUA8MGaAE8QBfKAGzQBMzAXxABMEGMA2MAiiAe6AsQCKGACtSAITACtLGiAAwjA7wBH5AAx9AdJACNQBPCACCTAGmwBGaALYgAmGgCiQBhEAf9IwHXA6MA1yAG9IGkAYYgDQIOQAkPAIFB1AHqoA7SAJTAF2QCXIBMMAjEAr6A2GAIIgCFwJTAE1mA9oEiAyCgGOgG8IaAMAgEcFQEgEAHegIg8o8BFBUArg"
extendRow d351 351 universeMask "QCCAnhsNBAEZgqzQfCQ2IB0gRIJoFaBehMYYEY8H0KoxzwRoGbBGzoGZAQ0iQQkMgQoJxSCqDMFaGyoEZBcdDKF2JB0wRMNiAnEwVsF6GELBWgRxqFQQoJoKsMxccxacMsMoJQohcZCkKQzGQkhbCiGow"
weigh g352r0 352 0x1436dd777fffff5ffffff67fdfffffeffffffffffffffffffffffffffffff "YBAgLAKwRmBKwhAnCRogFxARILoCDBCgbhQHaAniQywbQTIGsCkIFxpANCByw0g/BDD0IxKAlsFpgJSBQmznB6gfDALMCrBqgpCUeUCFDaBKyQZoCegWwrFoXMxTBDBWgckCMFE8PTwWwIsFCBzHFIgqgUoHRh7HsFhAUCkYxVDZxw4EAocPHIMIJzBwJgIICoCsOmkiQuIBKICCBXDwUDKBcKBQg5CCCkPIeLCMlmBZCkKToEcJIeYJx0JoIwuhJwogQjA9DEOosLwRlDDCJBaKgTTQRs6RDRCDqDaHQmjwhGQhCyDMJRLUETMzGEsJsMChAwhBRBDLKQKgiGERChk4SEA3Eg"
weigh g352r1 352 0x6bfff7d9a4da6bffffffeddf7bac977f74fffffffffffffffffffffffffff "YAEAMCqCsAYuYA5rAGWwAjyJAFBiAAr8QAVGgDZIAJPIAIehUAIZoAJmCgA3UgB67ACTcAIdCADDwCmoAQ3AQEAY9AETQBB7AR7ACJsA6sAK5wDOIAIawDYoBKmAFnwDOwHMwB6YkDogApiMACEsAbRACuaAORBtAFYlAGRwBvyAHjMAuEAIXICmgBqMA6kAQGgCpwEoQBzsAZogBKyAHrIAucDugHDAInAHJQDEQBByAIkgHMEAaMA9DAFxDgHYEADcMGwVBIwDLkBcg+JAEblAZIFIBfEAerAiiwgHgEsAgwKgKwgJGQQiQVCAUkC6DyBVLEzBQKoEgoECBVDSDsMIeYfIQIJsIMEsKFDaRhsYQXYgNIGgwJQTSM8ExRkagSMVaMgSTsGRASvoIoFSCbNEw7DcyEwUzkDRgqZsYwsQxjkjBJAm0miBcwwdFiUKEh8UJYfK"
mergeRow d352 352 (mergeSafe g352r0 g352r1)
weigh g353r0 353 0x6a47ebf9eedfff3ddfffe6f7fffed77ffffffffff37fffffffffffbffffff "YAgICmCsCQQEBQGrAXQkE4gBdoBfoBwQEpDZBUE4gHg4EzAWsBcMBaFBLCxQCJkDKBUQFjBQwqnBugGKgKhAbsFEchUETAXUBOoXGiAGTAXYsFKAZ6ASSDEHhwIRANqByQBhQMcBOoDfD0EhgcwPkDzARaEMCtA/IHqAtoCFBZDwgICFDomwjCiDhQ0LKEQnHhwwZA4jAdAxCZWAQICSGwYBAKCQLcCoJGCAEEgJqAkQKsQGwasCpAvsDKUMGASBA6hpDMEUQQFLAzoCiQJMrB/DrPAgixUDocFhA+gLyBXHECJQRsFDDRQLMDWgIczRgKJApGQJEDCioFxCIrBywsEmikElDgoWEi1ZhhDjgSkOGCDARAsBI"
weigh g353r1 353 0x1583e7f37eff7effffffc69bfbf8b7ff7fffffffe7fffdffffffffbffffff "YAEAMCyCsAq5ABK5QAo5ADNYRACRqACJyACo0AexAEslANcIAIMOAEJMAIiQAkewAmAUA55gAl4QAqyAEfkALCgC0xkBIoBmIAQ7AGboAeSgBVpwGbAENIAlsAmiBtACokA+aAlQBRQgAfbAMWcFRgBoyAC2MAS4gDZoAS+YA4rCCAG4MGEAaLACmEAItIB/RUAdOgEYUD5ACgMAbmgBuaAEXQE/AHzIA/iAKCwCeMARGgTQBI8BcIAxIgAnUAspwPAgBaDwQwFoGACQQCOBIBxkAjHAbwRAGUDABLAKgGMcBZwBHZAJwAEAMCkC8A6BQBbkAL+iQCfCAAmQgAz0gAijACoxgBJogAlQRACx0ALSsAETxQBGhgAQBkAMUgC3EsDjAExIAsSAZEAmqAC1yACV5ABDrAJNAUiBXALqwA4hACATAYIgAMOwA5OLAETIAiaACxBQBFJgUoBqQCSoAlJAA3dACisAf6gBpUAThoAkKAXaALRAGNwBP0AIlkAIBADFMAXqgEogDuIAkxgBIcAtsBGBIBeoJoC7AIjAOEEQE1BEER0OGAcwXAQ4YAPAMAEdArBFAUYoC4QAiw"
weigh g353r2 353 0x3ff3f5affe7a3ddfffdf9bfffdffff7fffffffeb7ffdfffffffffffffff "IAEAgJYbAUAQASRANpQCLQDZCQIYgAjiAIygCWQBAA4DAOARbAJ/ARTAN8UCCYB3mAWpAODAiwUoBeIB6sB9oBHEKYBLkAKcgRigCVQC+HATBAaoA3CAMOzoBdFAnwaIBlsBQEAywIkAwERAbiBQYBowfQCWRpACXQGlAIGgFEgPrAusBVMHgTAqoYICogPFBUEwfQKQcCQsBMnBsYDGY5gCCB4EwUDIBAgKIbKEARkDhQK8HgRAsICagPsGJQRwgICA4EzAkwIrAxlDhgKxA+giQFCCaBCgyUC4gekCBAQoFpARwJKJFCANcCONAtoFrBscPxKwmYC5BvAtoFaAgkDiBjBhBTAlFB7BEgUtoPsOoXBWwWCCCjISQg8fEBIOYo7QsczUcKkjQYjA2CwYUPAEDAqhsJhQMFBnBMJDAgCkhSBZAmRDBPBXC4gGY4JMCpBiwIxQ6YKEBIYQgRoESCaBhBGgmg0QLsEMCQwswIEGcwoDdHHBWYH6A6xEMx6D5QTUgZQToSQH8kHtwRxk7GMMRkC7AnqgjBJB2QIMHsCMgQMUMC4keFRUGIoFg+QQOGCwqYIiwcjA+CoKA"
mergeRow d353 353 (mergeSafe g353r0 (mergeSafe g353r1 g353r2))
extendRow d354 354 universeMask "QBAwL4Jw+QPlCJAigbiQUMGhAaEBbGQWoCDGQIIVBugbiAIpAIrBBBqgamBNBIgSIGSBkwSwIEEqBFAgQRIGMPIPCByGQ1HQ0cG6BuMBJDcEiBjDcGJAVkBWgbIHyB8gTIEyBKgq3CtwfIFkbBYgrGwrGxcCRJAkIOyQ6cJIJWYOIOWwUEBQRJBQchyEAmaBYmCIcDJiQTA"
extendRow d355 355 0x100000000000000010400a821 "QEMCQBKFgkFmHMVMcWxsjKxEkRFkKhhDEOhaxCHBUWOGMTMmQ8RpoLokaxMTLIhKFIKIQQdElPHVMJGEihIwzshRTOECMhTuqMVTCxYlEONMNIHh1BQo"
weigh g356r0 356 0x403e125b25ff7f7dffffec377baeb7fbfdfffffffb7ffdff7bfffffffffff "IAQMCgCsLEBMUPQNgkcQGhAYEAhQL0OsIQahUCwgIJwTlDcCUhcFaCgkGUFyFkBfBBCMLICywlBYMFwQQUCgLgwEsCDAoIdCsEjDhQRyIHkIQhD7CEMIECBqgZEBIgdoCRBwUE8CEgbIEyBAQJoUQMiQ8w0QPBahpQ0NEhoaw1FMKDkPsGILQ2AEAwMAKwEeJARUAig0BPEAeBAHdAKDA0MCVAXMCUFAFGgGCcDyUBWQCXIHTAcBgESgH3Avw2gP8BYMBnQSwFTAeaAcLAIBASyBWYxANMBPQaigOIwBIwFDAaSAakBpEAdxQO8C+gxAQsBrwCfsFUDaQBiR0CggXxsDugElAvQEJBWgEUgF4hMGEBYIByQIMAl6BqgsgSQEEMAISwESQHoYIUEBAQwbBMaIB6YSwlATELMHkCsNQSAoArChwJYwG5QRjgyAQICaCsQQaUMQQCQqQCEQHpAaw6UDLBiFB6ByccULQQIZBMgbCAZoFCBJBuUEsDQgTsMwcCANpHBOLBmMAqQvBSgQQKxA2UVDTAkwcQkIBOQKoEyGwawlBkQOoJQ7BWnA0wXmAjwKYwGLD4wOFElCrbByCvCbCkkKIVCaGBcIASRg"
weigh g356r1 356 0x16c716114ec2597ff7ffc3437918927d74ffffffe39d7dfff1fffffffffff "IAQICgCs4kOwIQkcQHZARkAoweQSkBGFQmhhwdFB/BggbsNmBCgL0kYgZwUsGsJoCAgdsD7BAh4oGsCkgkJBWMAuQI8qC0VDrBkZsGsOw0QCcQHcIUh6aD8ECBYgZoPIF0rAiIFBjICgg6JAjMSRGGqgoIRggUEAYNQRBUEAmoEYFoSBAAhAJYKwXCR0Eg0JEBEUbFMITQVhYFIwE0EKHzIIiArGQkw8wRoPRSBM3DaDAWBiEBMEsNiMSxU8aQLoH6C05yQRWwqgRMMQVMO0YGEUwyJEsLCBWx5RoUNKJFGYSypRRQiIKFnEgropTB8eABADAoArACy4kAU5ADb4kBmEACXxAA1+UATeRwBWkBXhYB8HAHHFACS0AI+oBIQBaaAE7mAKIgAqlACXMEqUAi7AEvQAj+gBLqACaDAYMA8QsC1AH+QCniwAtsMAMeQAvkAfsJAEOQH0wBUcAcRACYDAaUAQUQAajAGxQD0ICggBZxABOLAK8gAiGQAcugBlkDFAEsIA48AeWwEmQAdOJAUjAI8IBzAIPATaAK8UFYdAnRIoAhIgASuJAJHAOUQApokAtQXAVgKwKUBBQCIlAEzg"
weigh g356r2 356 0x924126d04daff35dffff012cda4d36bfddfffffef4fedfb7fffffffbffff "YAEAMCkCsDUQAKWlAMJAEJjQCXEADUxQBkBAB5cA2YVAEbIAcmcAY2UAZBAEqIATeJAGssApkAzKAbpABPkAInwBdZgBeEKoAW0KAHkwJqADpokAboMAZ8AQbAG0oAtkAo8AfAwDilAHCwHWgCbwAyUUA+UAu5QMkA+yAGeIATwgBoUGsAbXAHnkAJKgBj6AEEIARnBrAEkoAcYgAoQwEELAJFAEEMBxEAZBQDEMAq4VAJsQBkCQmYBalAVg8ApCAKvAgEAKVBIGQC1GAFDCQNgIgDrmD4IADxABAICqCsAjIkCbBCNATJACIEAWsBqQ2wCgQHpBSFAGGgCqDACJwSoCJDKAQRgChIAi0EmmQAgUE8ClA3oBgQFCgCPQGGgGKYBToOMBIw6KBaNAkwGQgJkAosBLsBSCAE9AqwMEAo5AIyASxgIMBhwGigEhAmEA7oIkAImgEvBfAJugOyA8sAxgwDgwCGjhzBcPGwfFATokQKCYRBXAWqEBwBOmBECkUhEFUMIFDARYVAnA"
weigh g356r3 356 0x1a1000124bd5dfffe09049cd934967feffffe04b05f669bdffebfffff "QAgICmC8BIFB1A0jQbkAdJAFtA1wwwOMCeFwbHA4FAxQTsCIgJ5rDcDKgNsOlA+QEGgowM0BEoEQhoBTQbBcFKA4IMQOkBHMCmUCLKgK8CZAywFIQExAMMFsCKgdIG6Epw4gXwFVA9TQb8CugE/DEDagJKAgsBCCwrBqwTEKIB8FQIAJwLZAmwJQkaUIIYYEBAaGGAqBDBGGE"
weigh g356r4 356 0x2022e210b0da7e01db6fc00248000b7f37526fffe37ddefcebbfffcffffbf "KAAEAAwLAKwAPTgkAAlIAoADgYIAARghAAMQkAAnM5AAEjpABTRAARlQUABkUgACetnAAUhZQALIsAM5IABr0sAAqUBgAKe0AE3UADqKUAB4EEAARCkADGjAAl/IAApCLAAVrMABIJCAaoABCXQAVpQAFN3AAfFsABJyQAHIwJAAIxSMAAorQAMykAAqPKAA7rQAHytAATrjAAR9pQAX8wATaEAARNsABCYkAAmOEAA9LoAHVKAAUzEAFP8ADpoQABlnwAiEgAIbqAAW58ABD3QANFiAAYTiAARSkACyvAAc35ABvzAAaokAEA6AA+/iQAEuKwAFfYQACeWQALNiQAd0hAADSeUADX8PAA/chIAc5AB5mgA3HAA8nIAFY6AAhGhYAD6eKAPeCkAPliQAebGA2CwAJDxAAjcKAAQRgkGYK0RFVBFkSkQXR5Xq5qSRk0uWZOqiUMpLVNC2RK5URUmEI24NZI+5IHGGgUgrGiTDhBCkEzkJEhUQhpzlcctoxmmJEy2itSqLKkJEDRJBYlMShgTFFOQSiISiCCBIGwNDjmQpShoyRyFJaeiiHdJES0issohFMGHMiFMVNXVmSJiFYjKihW0OQTQ5DJopAUviE"
mergeRow d356 356 (mergeSafe g356r0 (mergeSafe g356r1 (mergeSafe g356r2 (mergeSafe g356r3 g356r4))))
weigh g357r0 357 0x4e7fffbfeffffffffffffdfffffffffffffffffffffffffffffffffffffff "KAQICsC8FqB+EQKpAWkBND0LoCPBTAhBUDEgIYk0DQUDTD6FGBKg3D6DsXCTDsHUiC8DHBWglCSDxhZBMCgganAtICcMBTAhwggzAuQ0wygiYJIEEcgeQtB+g2gJaBKgYTMC4gJsJRVxaBDBbDsDKYQiILITPBYYEyIQOEBWJRw2KGoFQhAgCBAiyAQgLILxqCARHEEkHwnSFx0IBVox0hEMFC8UkIGo7HsfHXJJPIxCFGEM0yPEnFo4wLQgyREJMiGxBRMSknPFoQjS2hhBvGI8dCCx0IRqGy2Wm0YQiEZBhiiiCjIwZj28rKyCzAQmAICAmAvA4oCmEQFaQBZkAkQaMDkgEyFQJKAvnBmwGIUB/QUI4gDpCCA8QMkDqwMUBKQdICvAQMFbAuoCuZIrAVqAVBwEGgFYMB9AZpAEDDrAzIFJgxBlBBBegF/ApQFAQBIoFCATBAJkGogDRDTAjQlAgmAjigRoHJAUkDpgVs6BWQGELCkEBAkOhFkCTC4EsFIE0aBDAoAvOh4REkCxSwggrGRIXECgyUTIggKGxCKQRCNSTRZRByvFoccKoaMdRqCEbCrIwgbERaCEschiHkGkGzwuiRUrCcXFLPMKEmaKQogQJY3LI3IIiWElFkIxw2dBhg"
weigh g357r1 357 0x31b75afe37dffffdfffff61f5f2f87fff5fffffffffffffffffffffffffff "YCCAmAvDiBUEQUkBEUJQigaR4WBGg6cyHQIpQKViBaCbCsZZATR0JVBGwwxJikHwTcFJwcIEA0EkagpB2QWgpZRCHwugQoETcGSIg0QGsdBF3GxDDkXBWh9yCBYhoUIFkGjBIwLBUhhA0SSEzgCAwKgLwLCArBEEpATEAqwYQJaDcBEwPIVAQSAxHAyoCxA8lAR8EqDQgFLAiQElA6MG0CugMEIwPcHiARcFwoIIBOwFHCkLnBEgLI0BDwE8gKMBYQNLATqAjwNRQrA6IHaAgwcM6AvoGMFcExQM0BeTwrBDBcwO6B4gcQNkBVEAsoEAoHqA1kAjkCgoeLCqMwN0LTDQ0cghDAUnBK"
mergeRow d357 357 (mergeSafe g357r0 g357r1)
weigh g358r0 358 0x79ffab978cc4dbffffffc0020800100243fffffff399db789f7ffffffffff "YAgQC+C0BaGASCA0HB4gEBAhMGZAToBEIH8E8HKAScFAIgOUHKAlsDbBhAiMBFwK7AgIBBQemGQNMEEGsC9BfBOgI0HkFJAL0COgIsC4gPMH4waQGZBRhAoCLA4oEsHKA7wN8IIVEIHSAvQ+wMkDNA0sFE8DfBagswETBIYG6AtkQwGBA0IB9CDCUEUImC5iIF4bHBEDeQEwwNgQQ9JBKgSoYgkgaiCIWgVgIICiC0EhgggXig+xZAoQLILIJQlBMCENxaBCwzEQSoVDMIsMIKHcbFRkMQjDJA7CiBXwmgtDSPYoahogSSMCRAUIJRMjC6CTCsOQ5PC5ASQTQonCAoJoJGHCBpgmQQrbCYgpjEQLgkMCwdKCYImCaFCGQRQ"
weigh g358r1 358 0x54001212220299ffffffc2080e095f575ffffffffd3fe9ff8feffffffffff "IAEAwLALQK5gCsoApBwCUoBFiAPyAJswEpBygZQHtAnAhAYJgNsBeQCUoAiRQH2gE3AhHA3M0BdwH8gFhApwLEC0gELApwFigJcOIC/AKcKBmYBZkARJAOqApigMsCcgEPAc6AUKB2wFBAKU3AfcB5QjAmwGmQAjUBmsDvBmh8AqaAiHASaAowZQG2KAtmDhAkgMiARiBIwLpzmAmgtBBA3QZMBRsgkCkLBGYCQDIBKGOgL6HscBCAlgtDJh6GiS7DQgRFSIVFQsCEcx5DxKPGytpw0YShqOYRKhkZCqETMaKIhBEIGIJixSHRiC9QwixUSQMMTRAqh3GRbcIoWjChYgSnKcqtSNHYM3FEOMFhtAQwJwLRBg+hQoYcUjoLwiwgCMbHFCNzoQhjoUckJoUxZMqGoKosqDUSKGIKEGCBQwdGMQhUVCSIUTOhKDc5CRcahsnGoZKhhNMUhQrKcYiplVGuzAtcQSzqcSPEA"
mergeRow d358 358 (mergeSafe g358r0 g358r1)
extendRow d359 359 0x630ef3ffbe5ffffffffff7bf6bbfdf7ffffffffffffffffffffffffffffff "QBAgMALQeGB5AriEwYtEB+gTMGMH6BMgTggBYgZwbsFiBnCSBUgIiBuQCIcH8dBSgaw4h0FJCwTQeoGsOIE0HooLoF5AuQPkBeg+JBEgbQVIFkESBsxaB8gVIFiB8gRRpA/BDAiQpGTRkEMCJCkEBKGTRisFByoFUWykoWgVRehYQMigpNDiOhhDocgmQYBLBWhApA"

theorem fiveB23 (prev : UpTo Descent 345) : UpTo Descent 360 := span% prev d 345 15


end LeapsInBounds.Proofs.K362Lower16
end

-- FiveB24
section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace LeapsInBounds.Proofs.K362Lower16

extendRow d360 360 universeMask "QAgIDICsDiYDkQBSiQJYgBGoDigJaARyA3IGcCYYBYmAWATAnwOLAgoCdA5oEhAJ8CogfsCfApFAlICvHQaICNAxwLEdBpAxINoMQZICLAyIMwZiQEUgEnBuwEUYFyASUHDBacBBQMaBVDyAQUDOQLxsGUDfBVBChsGEDkgtARBAO8agEMwO0YiIHqJBXAQpHBawJpmg/BUyEC5AQQVwsKKgmQggJijiwoEAQiwVkCZgoBKMYo"
extendRow d361 361 0x7fff7dffffdfbfffffffffffefbffffff7fffffffffffffffffffffffffff "IAggKYKw0ExggNIEiGocgpOgwYE5gbBMIQ0gWMfDJMUgQQYsqDpQUoJQkgoh8IxqHozDENoaxYkIMEjBQQNIYwtC4kIwTIKQihcE6Iguh8fDsQhERCbD6C6DMK3DaEwxDpAgQJoKEEIIGFoJjAihyKHQkecIBBhGUoAgIC0CsJmAmMF4oC8IDiAjoJIBCoBbQboCaYBwGAvhMFcCwgZsKwcIDegIrAgQEkwYoCwUDIgIcCMgEmhCAhQP8DGgXMNQboDIwMIkD4wRMHxAmgdMBBQJqAuHAhwFogPrCkDsgcoH8OsKwLjDcCdB4gEqgXIE0BLEAUqAioDMgRoEkDzA9QJbDYwLQSsERAdkB7FkiUzQTmDgkCcLCTGBAEhQRiQWASwWAIMDACtGTEijCByDaMhyDcMoJGBSYFITJCiBcyQogsglSBDBc0gQlBGgnHIKoLQnHIOFCMKoLMIiQuwwwuQEKCLDEEKCJx0EyDEah0EyaGSRcVDEaiRcVEoEKHoLw3UJoLwvDdM6EoJoLoSQWYUgjsUQSQI8SFGjGMxw4IpjhouBRg"
extendRow d362 362 0x200203f7dfffe8c00c2d348145ffffffe040041e4e2fbffffffff "QEICmCsxhDNC4kJCB6CSCCGoKzAiFGEEGRcUUbEGFosRNxCNFTTINEyDRyEEHiBAwIIXEMaQYhMZEzsXFIroIxUQiTx0bLbIjyzXOlHCxJzlFWJRlguEEMZkKjEOUUIYxgug"
weigh g363r0 363 0x1f822ffbdeeaffffffffef630ffdf579fffffffffffffdfffffffffffffff "IAggJYKxYoFgkcQIEBmgTIFcFMQQTCAwFwRBYYegSMOkCJAXIOmBFC0IEDkLQ0wRIJo5hsIiw3DzBOYJIMkCRRJRTBCYbBFHx6DUN0zQSsfB4wQobCcJEFlDzRDiTjFDqOogWZGTgmCB5BJjg/EmEhUgBAgKQKwaigNo0JEAQyBKgWwJELEBQNArhEC2YEDCUEcCiQHsFzBCgbGBYwozQOEE8fFQaINIfOgZMDNCosCCKAhIEpAeFBSYGCAkQuguQXApQJbBpBaQFbBHAkwwgYxyBDBmhyBegig8hyEwuLJC4wE0JoJihwwULkEhcIQUIolgRDIbHTlGhM4AQCAngrASAoAmw0CsQAtSAIugLkAhMDuQbAbgwArYRAmGAIUhCAW0Ah5AChQOTAZqCRgI6EwM5AGFAyMBJoBaIAgLAdUD2gClwEGLAVECIwGCYBLoCTAkMAlJQNpQOxgCSEB5AMvA6IDnATMCAwNsAkDAIfApwHkgCGRMCBAXMDagGggaCAO8DYgFBAjiAOECaLA2oBanAki2YBAglGIDUgEsUwRAUYOQanA/g"
weigh g363r1 363 0x749e73976feeffffffffffed0f4facf3ffffffffe77fddfffbfffffffffff "IAEAgK4NQBB4kFBAEKQA9qAWKARMARiUDbArjABHoRANYYBRIFECWgD3EAlQGawNiA/GDiA4kA/QDdwEDAzoCggKyAosHbANNAYgsApsBuMBgmBeiwE0wD0DgIiDJAMsA1sAuKAQMCwQDzAsoChAzQDTwE6gISAQ0C7AN2mwEegQWwXQG5AhIMTiAIMecHhAqgORwoUGDsOGAqmHB8CehyArHBOPCwOQcnDYhElAsDQK4BBAJwKwTkCxgEWEQEQgUIG0CrBWEQIgRAnGDRAawMBAXQJbBKgSCAKUQQGKDyBEgugaQigSwVMEwsGEPsCUYOMKsCAUCcUF8iDLBuQPweQMU0FkCYUEKCcF8E0GSDM0E8CdHEBWckCCwuJUFQssTCSDYIBRQgMECioKQ7ZQsMEA8IiRgAgICiCsHIoB+iQakBUQBsoBFIBLQE9BaUOjAFeEQG+YBAoGSAgwF2QEMDmjwMqBiYE0GEHMSwIkBFQLTAyoH6CLA3Q8gFDB0LAowNbAkGoCvAjsCOUCIUCPCKAusMEAxwP8BEoGEBWwUkAzI8sBeQJqA4oEkChBqhyAwDAbiQUHDZgKSAhBYKjwmMEDgIwsFQEISnBAYCyETDjA"
weigh g363r2 363 0x6180922d041b7dffbbc114fb4d36fbefbeffffe6535dffbbff3ffbfffff "YAQDAoArAKkKALWEQCBIH6AbsCGUAnMD2MAIKEQC4GAXKAxR8BEwCLEAX0CiwHkgCPGAdsBEmAKHB5AyQI8AgpACGQgwLyAJlAI6LAIkKAQ6AskAI8UExQEXAf6B9EpkAQsBnQHcgcwFDAaRAfoBSQZQCvwCUEBAgYoyBKwGHBDAhMBJkAsiQGyxwkDawqFgOLHiAkQjA6hUDogIrOQFAEgCGYEsDWIAwhcDSAEAwK4LwOxgClDQJZAE0gQoBSQCAFAKzAXIwHARAdRgHIUBNEAxEAJOgGscEsBhQPhAFVBzA2mAnwVIE0JIApsBaCwFtAcTBWIAdkAkrAJOUBYiAMMDpA4QowFRAtwCPwNyBtAIFAahAaIDjBVATMBSIDtAR0BQoBwEAYUDpA2xEBcMCFAhQEqw2JAQTAjigIIwBUFA1QJokg8DMUF44FEEEhgcQygXoDUgE0LB4wVBgCuHgKEEY"
mergeRow d363 363 (mergeSafe g363r0 (mergeSafe g363r1 g363r2))
weigh g364r0 364 0x8a08359239fddfffc100480092c10cbffffdf2c56dfaed7fbffffffff "MAEAwK4KwEQJAIFASAkG5AFeQEJACUQCXkcBWB4BtFAvQCikAlwCwkAIygCZMBJQG2cBSwCHMAxDBNA4QEXBEgLkEEB9oCxArsA3QwBeEFiAYIAhowBXmAI0UAicdBrAIagGMYEUCLAU8BLoCMwHKlBEgEhCsAj8OQEYh0FqAR0BgQXCgJwkBEmAswEzCrAyiQUQdDw6GysNMBQkBaUC7BCHSAmAVJAcEDcGZTwsgSCwWDARAiAhg1FjSmGpXKSHjlPTJElOhbPOYkqEIS3IqJNEoTaJMMEkQggkcKIRo9IqMpTpKhEshiKiIsiEimMEFKIM7YYhc4mBGqcSEoEMCUC8IFPGDSECiGksLh9lDEYjzzx5AihDFxhh0QhibMsUj8LoOskwwUIC5hZxpREQUIkLRBbEGCsIIWxCEs5hCGLCIogkhhFyDRg9h5saZMhW0DxElMIUoooSQCEAqA0FQXhGgUIGkFBQgHgUFH0x8cQYcJmDcFcLHCRBSBAUKQgMCZAkICKEHBIYWgqhZRcRD0JRssShMpDoEaC0JcK8NMfGyRzEIKSwTxooKOQhRTQoe0wwEjiRIVFMUyoiCyEkMNKV4kJgiUsIBIbhE4oEgNCSBEiIiSYImUj2kSZnJmWmoggQZCEIo+nRdLeE2JI"
weigh g364r1 364 0x2000000000000000000000004000800008000380000020000001000021b9 "KKBIDQkgmIIiIkgI0Vt6ZpCGeqI9EIFJGQhCCUXb2VbiWYgaB2CtiRUQERSEI0xGCdxMTZ6ExYQxKFkYUZGQiZ2VihEREIhWQlmESHZHNML7iW0WG20GP/KBO+4+COGgeAvlKFzAjMIaJKQqK3EiDGJMQts1sSECEZpyiEiSkckyJ02VGzEcqcxMkoXb1QcQbTRCB1htBRJWKaQKkGweA0EDkQqMyysoJBRhQRLc6PoiVInKEmIMZDWUQ3JR0VS6UiPRJCI3TEiokppTCUMICHiCCCEYcgiogSmYVQ"
mergeRow d364 364 (mergeSafe g364r0 g364r1)
extendRow d365 365 0x10492783c7fffbfdfffe4e1fffdfffffffffffffb7ffffffffffffffffff "QAgMCyC8DSgIoRBsQBqkBogWIBXwEXA6CQNIgCKEAWmBahaAVyApmApoBdwUsIIBeMkHSDsBbIG6SAtwQkAkwITB2cGyBoIBYgFeQBqsBFwOjCCDsBbFAXjBulAkwISJB0wLcEKB2wMkBBoMwJsCtBkwzAmsHLAwwK0GRAMKB8cGaBUQGZhiBUQYULMxQIpQ6YGAkUGgsgIpQYIxA6NCiCoZCIdFBkIg"
extendRow d366 366 0x26939954f24b7fdfffe4876d3cffeffdfffffffbdffdfffffffffffffff "IAIDAlgvAxIBBBEKkA9EAWkGcBdkASIkBbCALI0EqA+QJRQJ8BOQIJQYIDnC5QJUCqwLsBjwcwXGBygcMBTQYoHBgtAziQPwgHaBogFMUDHBAwJqBJAtHFwUIDCgKCBygrBFCaAYkGpBsBQwGuggQGkCiwTMHbA5GAWhgbmEGDTGGBIPARaBgNDQbBtDZQTkEATgLIBAgJ4LwSoCiFQXkJB1AuMKQJokFwgFQ8LQbnBOQPwmgXGBdBEwJ3BUwRkAnIEbGoIQT0YFwkDEQIGAkoEZQNkcwRobBiUPsC8gaFAvQQxsyDRATQWQWTwUQZQwkh8EqCCBPAisGkLw2QOmB0YEwkoQHQgRoEAVINChg2gsUEIXCgVDY4gAgMCiC8C8gKYRAwkAYRBcDTBQwNUBDiQNggBKDwNcLlAkwNcBUFDrDIkCpB/B2QBgoJMBMGA2xhgZiQcEB8QHyA8IBPlAiwPjA8sHIgC+gJMCtAqlA2sBBkB5DUC/AqwETBWwdwKsDpB6gRGBBCMEyEQIMCSYBEDA2gwilGIawiYIkB4gTGBRCCbFBwGZgaCgMoWGjQwFxwIAi"
weigh g367r0 367 0x4008961a411283fd9fdfc00048dd3b5765fffffff00a5d57efffbffffffff "IBDAogvCSFBEJkHEEQnSCckJB44gsUQIoehNoUcloMTzsRFxJRCHkFigggmQeQ5BSFnMxBQhZFNGskJs5REic9SIk5DzMrEIJQjC52jCCogi6H2WUiYXhE5BQgioURhYgMWAQQCeC8CoEwZkAnFBvBigbw5AhB4FCBLBiUOoCSwJ6AvIG5AQGAyxaBJGqx6BogMMEsGCArw+gXTigYIFBAJZBxAdoPnBywmZQILPBnAyIFTBHGQTwUENCqBfB1DQpkFIG8KoC+cPoEggyMxjHxU5QTDFQJbEkBEMHAQRplCrCYBAwKoLxKBiEQoQCmUkEKAgQKUOh4YgIcFYgCAgRw3BghsMCgVQVQSoCHDRGwcoKIpALooDWgsIBMYE4kPwTlBUhcIo8IlHoMxcCBBkwUSwRQhHzwJiC6BjB+jIIoOx0CRCqBMgZHBGmKDikJJCrB2IaEMWjkCoRGBMOEFCgkgfhoPgvBEcSyg"
weigh g367r1 367 0x80c140381d5e9eb80140807130180f9fffaf00c931380a6efffbffff "QCCAlgvCaBqEQyQSUEcLIJwvDgIAQw+VoMsGCHIOwuyGFQQoPFDTDaJCNoSzQcigRoUQKCA2guJDxg9c8IoEEJRTPRJBKSD8LwaIFZQoQOoTIgUVCImIHIeztFGiSGDQKAgQPjCRoPyljmUU"
mergeRow d367 367 (mergeSafe g367r0 g367r1)
weigh g368r0 368 0x40000000501141f6b4ffa0440500000000ffbabedf4d5f7bfefafffffffff "IAggKYPgmQJCB4JBUJMZBHD7CEewXxkiD8PIVBCYdBwgSRUjCKNaFQTMIEBqKGoeQJEHkHiixCHoUhsGJgZoNsInGdxTEwjMU7D0IIPR81IEQo4kjCpQyQ1UhJqCMzMMIY7CQwokSYhCARA65mjCRIAEAMCmBCACH5AG4YAJjgjAD3TAKnANfBagBoaAGTwDwMAr8AcswFsgB5UANwCAEIgBNcAT6wBakAxiAFEIAZOgBKCAG1QBio0BOmAECkAE5EAIKgDwHAEXwCOIBroAXvACgKAGZQNUDnAGIoALUIAXsgAgBAaiAEawCIHAKrAFIIA3kAycOIAzkARcYARfAHzwG9AYUCCwJMAbaFABKLAK+wCjwBHQgBBjgEUJAPcwBNxAF8EQHAQBhQ1AW6AEREApGAL0YBvjQKgRAkB4CmwGpAKKOANWGgIoPGiiCmYIzSSUilIyxSM0dzp2mnXaNVoTrMKKiCCGIJPoUaiCGa23LSUjT0QsuKYmZSbVHlRERhCD+Cw4pg"
weigh g368r1 368 0x1000100020041004000022000c0efc89024000201fa227bbffff "YBAgJwPAIaFDAKiGAjApIHEFEF4poDkw5DxxcHsNoDJBMgygekFMNxaBfBoMBAQEwoFhwcQLCB1GQWNsYwKjBpBYh0GQoOILQdo0G0iBBD8GzC6CEKQdIEooEQ8EcNQwYjKhvVIMoIBQEEeiBMQYOoQhqBAHBwgaCkEwgIDgdA8QpEYJFpVJSVUy9DHKIZihCmRkkivXbTp7JbIJ/1q1pNlYpCU5YIEJQIURAUI"
mergeRow d368 368 (mergeSafe g368r0 g368r1)
extendRow d369 369 universeMask "QaAuhIxjosokwxEEKZoTIxZKSUsQswg6PTKQio1WmjEIQqIKOiEZCIyNTOYS1MooRtI1SvJMnX0UtypfcSkRpaLo3M6VdU16LzrIiSg"
extendRow d370 370 universeMask "QaAuBI5jIwoQMEkSIYQmQQQiKiIqc1GOQyEFJIQstp7ElJYs0hVKQslomnZVOmQzRjSJyIskzJyJyVyWQssxFJIZMi01LpWnJdLclkIi7JTI"
extendRow d371 371 universeMask "QCCA0BIMGDbKJCgwLlDcEBgqxTChQ/DbFIEELiRzCTCxAuhLEwwhssERAsQMoWKDiEECiGMJQughPDyDKEkCyExEEaHI4kJsQwox8NxEQxMLIcg4QIsIw7ETsecM3GkCkIENC08YgugvFRpArCLCiD8LBIeLOcIGCIxCzjDDRZjoSEDoxjAwKRLSIPypGNY"
extendRow d372 372 universeMask "QEMC6EhxhjECRwwWUJRphjMxZQnHFCcKIgoecdEECUZOsWICMQLCUSUTEkDEdKsWgjOURFMUhMUKFMzGIYgnczGwlckZE2xiGoJSTIeah8lJJlFwnLUTPJCUzorNETRYTLhE5jgwIZIoQpmI"
extendRow d373 373 universeMask "QEMDSGxoZCEWKCJwjFkCMIxbVmGtMYUdEtodETSyMYUbEixkSUbOUbEyxFobFFG3PPaHXQgWxLFoUhs8SxMdPERBRSEobExKEmaHRMSmhpTxsRFSsZERSaHszHi2ZyyuaRPNK0jSiUMkSQqKbTYlCWG0"
extendRow d374 374 universeMask "QAQCApBsB8hkAgMB4igCIHAItAIQQAh0AgEAjyA6wOooBWHALVALSQBSwC5wCyIClApQMRwCoQCoiwCmwCuFEzkAecAokAmyAkQJED9AJxAKOIAkwJMDwMAfrAlsB5wHRAcyAbcCJBAwIsCBAa8ESGwFgwCLQE7AIIwCIQbQCCwFEUDhAyoAgqBzA2QOBACKsDTAJ9BhCsC6gIcGMAnMLQfwIhAGlJApwKLAag"

theorem fiveB24 (prev : UpTo Descent 360) : UpTo Descent 375 := span% prev d 360 15


end LeapsInBounds.Proofs.K362Lower16
end

-- FiveB25
section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace LeapsInBounds.Proofs.K362Lower16

extendRow d375 375 universeMask "SCAYhyKkhyNuH42EahSEYWng"
extendRow d376 376 0x623f6c2fdfedb6c27db7f75ff6dfffffdf6df7fbffbffbffffffffbfffffb "QBAgMgSBQYCkwgJBSMBOYNGArsLsFZgqwYoanHigdsCGxBjwUQQRkCKggwJDEjQQFDpiQaQ1GQeIRBCUOkD8Pw3HQISiAUMFbBcgIsGsFqTBPFxqBtBcQF6AnQXQZDAewcMOKhzBRGxqBtBWgIEF7DaFofBlBkYIjxrFmKyGGMWxwwQgzChjNGMgnDYSMwsgw40JILtsPgrK"
extendRow d377 377 0x6024000905d30400ab11941efa171ef7f6a17dbcfbffdf7ff7fffff7ffffb "QEMCgGGwkFTlFHsJs5RpBaPCAkOiAicZGJxsYYJDgpCbGHFxyLHxaCsIMwgwscyMJIJIdFkNHRHMUIIIIbHscICypRMlEPCU6bCaIlLVIIaMmgwECTBEsSRyFMGGobOEm"
extendRow d378 378 0x76effebbfff7ffebffbffd7fbfdfeffffffdfffffffffffffffffffffffff "QCCAshsKhoEYoLiARkBlCE7CMIGFGBkgyIBBNBCwqwZoMjwVTIMCAQxEELCaBVMgsU0PTzoLCQQGBLFQTME9sXHMLx8ETBLFQTsE1igVRUbD0zNsXHsMR8EMFUVGQ/KzJHEDhDGmWIOxzFHOhDKJ0U6yBUIikEk0"
extendRow d379 379 universeMask "QEICgGwiGQtCwoInC8LkDcIwiRGFnC0LHFySRMZGFC8LjgxDCLKcXJJERkYgvC6NMVUneJDTsTExKCkKEESSRUbG0xcTEoJQkgjCIgTEyk5BMkkRGxskTEzCRMJQk"
extendRow d380 380 universeMask "QBAgJQSB2JDwkHY8COgIUPCQ8YCEgI8PIHcPQdoPQ9DwoG7AjEBogogboCGgJyBwQGhAIyCgwGpAKJAIaBugcICcQCiQGrBvCiChQiJDCB9AoQISwYQmwXICkgUoCUwIUGEHyCcChiioKQJDBtBVBowKSBcgJSBSQFUKIGkCRBsgwQo"
extendRow d381 381 universeMask "QBAwMwSC4SCwRBdByJIIBVB0gJcFUFKC7BSJAhICSUE8PMMwXwcMEMFUSgIhQVw6MOUFsGjDkF0GjBLBXSElBfBogcJQjHtCgJaAkwRQUMCGgug5BZBag9C0EsegJUE8ErB4g6IGMLQYQTQUoEyoOw9BagUQtBJHINQYQQwUIFCULkG44QgygiOEoNoeIBAJPGhE0JBIEIgwSMOEoUEBKEg"
weigh g382r0 382 0x5fdfefffffffffffffbffffffffffffffffffffffffffffffffffffffffff "IAgwKISIEgmPBLDKBUJFmDFIFBAQIJx4sMMLFC8IIIRbDEMTkBIUEw0OFBCwzbBBCsWQJlDUNQnEsEEIRY4E7CsbDjFIIIIQwUEjDMVBGLD5AZohA6ggg1BMUqBbPCEQQLkCg8W0QLCxTVCENMICIVCZjEKOODkxyBoUAIDAuBICoJBgJAqDwOMDwgNAkGBgNMBAIDQzwqgbQ9BGKArMD2UBEsCvDLArwOMaQBBFAQY0CiUCkwK8awNUC9DJALxQIqAyTMBCQOsCuOA/sC/DsBYsDjBPAnoC7A2wSkAUrBfAmwEULAnoDGgKEE8CbBiwOMOQJ6A0QMMGCAvoCEgIEH8GsCmjsMRgRAiCBBTlAiD0QMnGFIg2KBkLDxgbEDY4PkBkDUMAlHgEDArBIPiQaiQsPBLBMLAhGB1BYUIQWEA3ChjAglAosC1Iw5CVEB0UHw0NFCjBgUCGrB2UG8F0FEGzHwWjwILDkEMGcWgLUNRyBXBNBGQIkC0CpCIkEsGaFoTBrBbBOwfwYwogUQJ8iDiBsgcIFkNoREIFMEIRBaIKJBEwuNCqKhYSFhECOKFDjkCgNYIZBI"
weigh g382r1 382 0x266f7fb3dbfdbe1b7dffc36fbbd9ef7eff0dbfdff9fffbffffffffbffffff "QAQDAthIMCQPIYAcMAtSAaYkUYBgwDCoHLAKHCKA1oBfDQDHFAJOwL8H7AJhAJPAQ5ADPFALFAQowFRQOMDSgZysBNwGPAvEAjlAmwCNwCwQKLAIHAsQSCwCRsBnsHsBnwFOwCEwLDAWMBLwJxAGGQZAJGKEwGKgGqwHtA3QEGwIMDhAhIDqwJkB1IBKMBSEAwEAuMODgdHFoWJAVQZAVRjGB8EQO5gsSORB4JCBECmyHBsFwWEAUg4FhARIa"
mergeRow d382 382 (mergeSafe g382r0 g382r1)
weigh g383r0 383 0x10dffff5ffffff3fffffe6fffffeffffff7ffffff3fffffffffffffffffff "YAgICyEgNIkHIkHI0CUwEAgL4kFxALzARKAlsHkBHICjB0gUBACLAtEAqQFAwZQM8GZweQEKLBSYF0CmwOMH0DQw5cCHAhGAnw8wN8DkgLA0OMCxA4EAREC8gIUDHB4gOUOwUEAQEErAmwMligeIbBNAWLApMDlAmQwgIcBVQbEB5CMBTMHKAmxrKEBrDaCrBGKKwMiHDx4SBgPBIQExWFQRFAzgUQZgIIC2EggJIJFjQXMNoE4lkDbDqCzGxyCNoJCRBxcJkCMNMIQvDRwlCgsKGFwgQJQ8whEwVHLEoKwlBEgyQQJBMx0LMJkC3BAgS6TCUExBggOlGIQwURaGIIoNohBkTHIfFoaUFSCg0daKiDRjIoVCAhkHBOUSx48rMUJgzEEEhIcMI"
weigh g383r1 383 0x6f3653bb9afcfefbbfbfdf57f1fdffffffbffffffffffffffffffffffffff "IAEAgLQbB+JAkhIBiiQFcQBdsDKgDsMHMAgCMMAaZwGjAejBTAJKQCwg6cDLAQQsAiBgEqQAqMBZQOJAK8CxAJuYBTQRsFcDcgPSA6wJQoEbAJ3ASzApwCcsBEQGBAssGUCuQC9AJewE3A/wNRwITA9IOoF7A5wGygClwPkBsoFCAdEHMBZIBUwUwfMBKwFQUCbAKuEAbIDaUHRQ3CBAQQboCugUiwTEAUrGgiATYgCGJAkjgKooF7AigRAIxAIAEICcEhYkYFhTCyCokSRsWiEEMULMcZFsVCEKNRUpxsKCwgcWxMLRLESREWYfO8THRgQExrCUrLHx7xpAjEMKxQgYzoqCBkgmpCPIU4UTEhIQEZiimhhjDThpgzQlBw6KZBIgCDAwBIJiR4kKjQkwygQCQiQcw0gQsKQ8hYwxxsEDDcNwiyzxpx8EgsImCscw3D8Is88THGDEawhCEXCSMLKwRwyxsEsqDUbCiGRkIEBJD7HwRiBTOhaDLCsiCsfDKER0IIyGINMIyQhOzwkECoUUg0aNMQaYogxBo9EC5SMgSMUJByDUQ"
mergeRow d383 383 (mergeSafe g383r0 g383r1)
weigh g384r0 384 0x51f7e7fbfdffffdffffffffffbfffffffffffffffffffffffffffffffffff "IAIDAtBsCIGQEBATooInAxwFQwKSAhID0xYkEqA/mA0QIyApwESwMMEkOwUIBNmAQEC8LMYCmxcBVMCXBnDgkDKgWINIBTRUIwKYoOIBLkAnQdwaQP6A1QK8DEglARpAEmQDxAkxsBCCBbAqsDlAqQYEA0RcBDICDAsyICTBowJ8NMFjAjwMjBQPBegXSjxaBeIB2g0walMYEJwaixYoDUYMBIwISBsgAgIC0GwJoZAsw+KFnJAsFA3oBAwP6AQosJmBXDiDBAMEGUCjAioQYDVAtC5gEDBegdQeMHsG0XB2IAnQFNAiQeQogEyNDKBWQCvA6wM0CmgMUDrA5oFMC8QEBAL8DQgEsKBTAusDtDMBEIqB7AnwNKAzQeQygPUewK6BnAgoMIBQwmEAdoPoLjgL6BGgVCAKCDbCBThAiDg4GSAwmMgXgkCQQB4AgwJoNAQQThEGEGrDyDqDVjQYGDcSxLDkKwkwUGDkQEQwzwoxMIw1CogTGwshSC8Jx40cQFEJzwVpIMJQ1CLBOQdDKBGKDBA5HQoQEKDyD0OsIQswvBHHMJQkkOFKhByQoKCCEuUIKOQcCZhQJhw"
weigh g384r1 384 0xc0fbbf7ffffff3fffffc76ffff9ffffffbefffffbfffffffffffffffffff "IBDArBswZHQiKFHUSUejR9x4k6OYXOkTHXGohjzCxJhMYYVccJCckJRMcPFoeQdFRMiNGRqxEQxxBEVFQgKCk7xcVTHx0iEyMKmDZSodEjjIiRWJSEKIHBCMEDtR5kEikYIjg5gIICoGxYZGwoEQ7EFSBfCKBqLHmDEYlBKxkLyQmguYfCoRBHFIRCLJBAg8g0YfHwSEBm4oUYGnUEyBXCsIMLkIQFjYgSgpC7PGw0jIKQRx7DENIEUSzQhD8hA3PLHDgihxBgwMoKCiIzs+EihELChAQEBBgIIC6GxwZBPD4oYcEsEDDSCyBJGjQRGCsJI0E7GwihaDxgrCAsIGDcWhMEDGQnJGoImDcdC5AjCE8WKC6BCQLwlCUKIJw9CycJ0w+QMx8IQmIEoPxjGwtCJArDMLJQtKg7EMbCseYZOPOhiEmKIMhSGKYYhGeYwxmYoPmQSY"
weigh g384r2 384 0x2703a190edec7a199ebf85a39048e67a7f5e9fcfe7fffbffffffbfbfeffff "QBAwKgbBMGQIsGYoFJwJMHRRaD8KjQIRgYwQoKwkw3BTB1GoCUYG0HAseYHsIoPwywvBYg8gcmBjBLFoCOwKQwEiByQIwIqAksGcFyJcQwJZAYQXIFAoE8HDD8E0GBQXQZs0FKBfCTBHBPBAcF4RGoOFNFiioOiAVlGFHlMiGGkOULDAZgRRAbCgbiQg"
mergeRow d384 384 (mergeSafe g384r0 (mergeSafe g384r1 g384r2))
extendRow d385 385 universeMask "QAgMC4GwPYWA7MCZAWIoDyQDgwKkBWMCagOyAuMEIQAZyAkIBGwJECEgKMIwJsExwGMgJAoBYmCxAEVAlQJSAtRcCpDcBXGGlAhQ4g1C1igMSAzIDUgPkZBHBegJcGsDowxBawNCA5IDzCcOwXnAgMH0MoEyAgIBUw6gfQcQPLC8EyAiQSoFyBygFZCrAXyZATCwI5AJY4CaQCGeQwKQmQaQKBIKHgoBWLEg"
extendRow d386 386 universeMask "QCDAthswWCLD0FQoxB7DsFLSEIE8iD4kE6BGULw+xENQQsJRTBIULQ+LBBCJQnMxEMwRsIxaDkIFCUS1BFFwQjQRILoEDDkbIgxBRDCHoTCqC6D7DsfZwrHoJQohULGC8FULoehMKR8KobCwkOSDioyCQ5oqCYgSWEmJEjjmYSI"
extendRow d387 387 universeMask "QCCAxBsUGAogsKFGCyCjC9wug1cNDA6gWHCEFUNoIQlC7BYg6EBqHw2YNwlCCC8FUIMehsNlGIyKjCw2gWQlCSC0JSE0ghBBHxaCUJQWIkJQsYJmEwhCkdHx8ItQQMfwhFoKR8THQjCEegkICAwaQcOHEGnxiGEFkjpBbEjiIgITFhK"
extendRow d388 388 0 "g"
extendRow d389 389 universeMask "QAgMDIGwchYCeQDaKBwQCkQDUwJiAjoDREQfQdCQO6AQZAOpQUQL8DQgSoDvD6AQhAPQ4ErAScCWUE0DFAzoEiA7Q+gSsBKwI5ANSBug82KB2gPqApoBHoCRBqgzAwQEAhcCFB6wP6ApIBJoCPBkUKFAuwJKBIgboC/AloMQMUD8hcCHB+gLsCQgRoGiAwwJUGcNsKoFUNDAkQ0CoNCJHArHBY0gmUKDQmULGB8NBMw+giEA+ggDZg"

theorem fiveB25 (prev : UpTo Descent 375) : UpTo Descent 390 := span% prev d 375 15


end LeapsInBounds.Proofs.K362Lower16
end

-- FiveB26
section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace LeapsInBounds.Proofs.K362Lower16

weigh g390r0 390 0x3efffdfcbfdfbfdffffffffffeffdfffffebfffffffffffffffffffffffff "KAQMC0GwaBYGjAhiw6QPMCEQQgYICWw4JBYQCwgKhQI8G8PsEpgIyAsDQdMESGFBXBRBcwZIbBqw8IAqIPQQMWJC6AgqgKUCSjIPQRsEMGiD6BkQFMG6BOKcNMCxBPDaCiCMFcHiJBBFw4gkwWwYwqglB2QcwIQwLGC5CCARkCSHRRRKGkRjsbECCMQwscosLA6QNBgBAgKIbBEFgqwdCwcEBYw8QGyBMgSxEF0CEJAokB+gIRQbQsQDAYGiBqNAolB2UEsHMJsPsDIUNFBPBKwLI4ERAKEEiBegzAhQJbCEaweIKoPwboCKKC8EzCMEMKICegIMFUIsEjcKsPQfQLiBqFAoYFDklDKBMQYYFSnKPTI0Y52UJhYUBYUgEICgDEUxYsJixiSC0YiiQgQWilEwlGMikGoNDRzFHCcXIyMJFElLGo0bECyIIIqNIh6cJRiFyoUiJIMQqjCwkwtM6EwjbCLGxDFTTloqFyDhioQMOZmSMKOLZCBUaRhkgFFAIMCiGxIWFjgREBQwVkCBAlJEQoJBCQEiBuUKwR0zIYQPoOjQoKBTBTHFCYs1RESgTizIF6MgzBOhKBJHQiw7LCSHoLIOQRIQKDeyRUcgog2ioMQpCCLDTCcNwqIDgUHHOdkDBhokIWmPKcWEChJWICYosS"
weigh g390r1 390 0x61100b07e7fffeb6ffffd05d7fbf7fffffdffffffffffffffffffffffffff "YAgICoGxYZAljwiw6QCigN6A5QLSAQokDUQBKICKUCVARUBDsJGAjICUNARbAlI5QfwNrBVA8MBnFA0FAQEE6AyEQkEiAyoCMgYQOqEoZAYsBAoCjGEAzEBJASSBiKAR8FDA/oMoKoNQNEBNoGkGMFSAR8GzAQBAEIwWsWgNccLB6YE0HAiwLKGoCeIAhIFYsWxwUCYwCoSOOEATDARh4JgEDArBsMgknBQRIEbBvAlxgkHBAVoFRQfkLBWgmQFiBMNAvlBUUCAgYMEKBBAtsECD5TwogKkE+hQsCIQXAjoFqBJDELsE0UwdFBEgwKHMOwJSBegZsE0HCBjC0kHkEEG7AgxELoZBGgJxQQjBiFoESZAViB6CpASUUOIEYgKJEFiBIYBWQ4SEhIwJQwCEo"
mergeRow d390 390 (mergeSafe g390r0 g390r1)
extendRow d391 391 universeMask "QCCAxhsWFhzBBBEKGEFMEMPMEyBQgojDAmg6cTCMLIdD8PMLoNjx8jDhhMIQkhcEEESCGsPnBHJHQqMDiDSCyHwxC7DcEEWhkIwqw2gqh8LwwUkxQ/OzQtHxLDMEc6FxsLoOSs8LwnEkCYRMqCbOLaaCuik0xo6ZCTjiRJShIxxkU"
extendRow d392 392 universeMask "QCCAvAvCiC4QHoYcMQzDCDsMw6KDpgQoOsMwlDqGw1ESmBCgSjw9GIJsOQ3C6FQnCBgRQwgiQ5DocJDyDM8PIJxkLMLQzCKPCc0yD0dDCC0VCZhxh8JRyCsKR7DkJQQMMciHQjHIbHwocIIIDQkQeOGkCBDI0JFQSIEUmmPOFo44"
extendRow d393 393 0x4970127fee97ffbfd0d977be5ffffffbfffff9fffffffffffffffffff "QAgQC2DEDmEgOAkBZIOQ4LAmkD6AnwJpQawVkBxDRAVoCxAthEDJAwlBtDxAaQQmA2QN7A4IH08DhHx8H0CgJBuwJ86AnwKECowbQcRKAhwIUGxALDAlwJUCmUpgJCAxICDAswLUC2weQbQ2geQeQcoHyAwICLAoQJ8DMgNZANY0CkgeoLjgaoHiChgYkBicJlCooG7CZQkMBkIBeQFhgQiAVEBaGAwHQXg"
extendRow d394 394 universeMask "QCEA0gvFIaEBiGHHw1BEsLQsKBKQPMMwmwuhaBLEXHEBCwzCQ4sE6PD7C6CqBJGSQgQkEqPDiMUEEiEiQ+gykgrCkMMPwnFoJQlGzIOIqC0LwmUIQRlDsQQkORjDsLxqCEKRNwQTkEw1FkBCmNEJQjEqcpE3Cs5hZBIoyECUcqFGaRCWcglCY"
extendRow d395 395 universeMask "QCDA1gvOjhA6OcEE8ECNjQToFBx0Nwkg3DkPsFCBOPCEShEKGCUPRyBBDMNIKRCEwgcUxcdHihiHxkch8OQsQNMPQvCrHQ3HoMRcegjEoTCRQrLCssfCkJRxAqwnDkECHywlLCsJQlCgookYlEsRcw0lIkZEJkIeQ8WNOxFsaQWdNEKSOkI"
extendRow d396 396 universeMask "QEICoEg0YJoKAiFIXMxxBiOhMTEIJTwkYXKjMXPFIVERDEIRHGC6CRguEyxcahUfFIs8uh88IIfEI8YJFxaEQignLHJSSyoTGRXExsQwjEQkhMTEo6HEHss6FCBZBqGCggh5Bo"
extendRow d397 397 universeMask "QAQDAwBIBFGARjBMJAIEMAdIwDwwE2wEGUAq0B5sB2IAq0BZiQFUwCLsDwgDTIAgiA6MB/wCAoBHGAqMDAYBFhMBtwFDAR8BtoDNAfsBWwL6AnoBiI8BlIH0B6iwNTBYwE2gCcoAgcCpAvMTAJFAwwbQHugWsFaAfEAlcBjkAb8AhBgLMB0oQwEcYBtcDygH9AdcIQaQMpQJ8BXoBtwGbPAjwFqhIQBsMDhgJqFwIDB4YQg1B4xCASIJRIVA1ocYTBELEA"
extendRow d398 398 0x6820001f7d879700000120800807beffff521020bb3f0e3fffffffffdbfeb "QCEAkhIeYLAkDTFsNFDcNFBFC6CpwTmBIg9PBlFFBTFiQVmBMEwUQhJcEEPIVHMcgQMPQUIKiwswQsMoG8bDpQQw4w7BCQiBFEwpC7BHCJwlCwsGEIpToFUaTIxDGgjGEHlRhUaUREwgFyAIBA"
extendRow d399 399 0x7ffffffffffffefffffffffffffffffffffffffffffffffffffffffffffff "IAQMC4GwMQJAdnAjwZEAgwJEHZB5gUmBJApxzLCJTw+YBAIEJgXBMNQcQJ0KINwrBvAjwnKQJzIKQwgtFiQLTDzAmoEKBdAhwgw9DsGsLmCcHUHDBfDsHkGphrBdBUgTnEQIBAvAjwdsKsFLJUCVBkQJDwkFASSSnHRSDUJofEiSMzEyiI4QMFnBajHOUIAwYCCAphsG4KwnBkRQ3GsPR4wPQ1BKwtCTDqBXCJg4gTGD4THQRIcg1HQWxMTChFCiBBTCgkFTDLCUOsESDTJDEKxqkFRcSwYRcRBCYEzEQRJnFkBAglCrJDaEMEELwjCUc2ETldiB8aYWZMazTMxwgHChUgAgQC6GwHgCQE5wOcDuQF8DfA+sCucCIwesGkBHwJjA0wbMGSAywJBgHCgORgNITFwEBAvQkgL0CFA7wN8EkCSQ8FSAiQfoLwWiQPzBkwETArsDFA0QIjB9A1QJcCMgkQCFAkQEEwKcCLAuwOxgeMCtBygJggC0wMMEMDpAvGAhsDDCkD9AmkAs44MtGQgSwatmBTD6B0w/DjF2YFJgThYLjRYgYMDBwg"
extendRow d400 400 universeMask "QAAQAEAzA/AA9pHAAuBwAKTxAAPaUAC4HAApPIABIlQAEWScAAlA5gACUDwAEJXAAQ3CAAbMEABpnFAAbMEABpnCAAH+fAAfAJQAH+fAAfAITAAdl8ACONAAooQAMIcABmhwAGicgAI40ACihAAwhwDYsAD1VAA8ZoABmhwAGicgAPVUADxmKAAf/zAAQVjAAf/0ABT2wAFoUgAEzjAATlxAAEFZAATOMABOXIABfgQAF2OQAHA8ABcpQAFnMgAHyDAAeiCAAXKUABZzCAAHyDAAeiAoAD8jAAj7wAJusABtvQAL3cAC9JAAjjwAI+8ACbrAAbb0AC2xAAwzoAs8A00ACkVAAvdwAL0kACOPALPANNAApFQAEhhAARg5wAsmYALJwCblAByyYAHLLAA10sAL4EABLjABgfAAoxnABadABRmgAS4wAYHwAKMcAFp0AFGYRAA4hQAO2AJgAwfADyA"
extendRow d401 401 universeMask "QAgICYEgZCQJ4kBphEBvigbGAb6D8DmgZQJ8BpsG0DmKAvoGkBRwCGsOQUQIKAUZQN8C+wCGlA8w8JAuDA5A3wPLATyBwgUQL8PQLjARsE0C/AglBxBMKDCBvARMBcoewRIBEwNkFTAZKBmgFzBVAXLAyHARzA5wEQh5QNcNkAZMDIgNaBuYDnDcG7DEEUGaARBB4"
weigh g402r0 402 0x1ec6cd3ffffffefd7fffefe1b5cfffffffbfffdffff7fbfffffffffffffff "YAEAMCsEgAsmJAHYCQAhwEgEsNAE7oAIJQArigHUYAYHAElDgBhhAPEAIuwUIAJIQD4CQBt5QBygoATILAVcAZwwB6cAicAbggB+6AGHIAScgHHAKuwBLsBwlAN1ACJwkCgwAgpAHEIB6oAIosCHAGJsA2cAbnAGbkACM7AFCQHBA7wCrHAGooBNsAVKUAWiwAh5AUTAFtwBr0AekgHgQB5QBPyA7IAJeQCZMAn8AWvAMIFgDgICYgEecAu7AV4wAiJAB86AUxAbh0AIlBMGJQmYEjAOqQCECwBsBgDiJChADsAQgKYSFiRQbMJKQWh0ahzI3HyBAVU0UgpGlFkElCIoJC1GsfHQghZAihcYxkIjxrULkCjLTGTznE8fOYhjFEyIIIQh0S6HIspDSMJREJ0NOJUjlUiaILOQeCMUGCCURgqhohJRY"
weigh g402r1 402 0x277a77d3dbfdbe1bbdbfdf3db7dfffffff7ddefff7bffffffffffffffffff "IAEAwKoSA7iQOIbAcA0BEoBFwOxQEYwGdAf0CsKBIw6wQRqAS6AaEC+UBHwMLAJyUAnooCMLA/wF8wFxAUEBxQIEBmoPoBiQVzIBSoBjwORQEEOAfKAc0B7kAV0BWsBswGXAYhADDsDxAWcApxwLMCyUBMlAQLAXaAJ0gCAQHWwPZAcFA7wFewElAS0BEjgOrKgE0UFgkCKJGITCLA+EAQoIwEqPAjFDI0D4QBHzSgSwXkBSJDACDApBIwkEIkLBIFQmRIOQSIFTFDzsOsbPC8NIFUYUKkBKUMQiJHjAiwjBHBBxKoEkKRJAvCJQgKEsEEiHQRWQOM8KQ3bMwxGQRnBRDpQ2UFDUdDiC4psVGRSDTOEUYNiSjwiQcYJiBwVGBggkcQYCoSh4ZQhEQBAwLASAjCQIAkKBIGQkEpARoCLBCUJsHiPGjAfMIsFqAlwclBGQF5QQQuJBaLUMsF0bCaBigZsdBlBUwTQ8UHko0GCBhHwZNQswfQfwREAhNQZwQnAowshjAhFCMYjw7AgMScECD8EyB6gigJEZDYTCLaCYkKEDhQgYGBAqYLiAiFQTBM4kMorEEDIUIFg4GyCBQ"
weigh g402r2 402 0x46436113fbfdff3d1dbfcf23f9effffeffbdc6dff7fffbfffffffffffffff "YAQCAoBIAkYkAh4kBABsC2QCmgK0ArIgD7AQ0BYDQLrCEDZAcjAKgYBWEAZxQCaQQCQG4MAKMwHHAYsBMEAbyAbUBVQYQFswFaYDcNAV8DqgKcRAKawM8BfMCpCcH0CEwFmwEvAWMBxnAI3Af5QF8UBosAuqA0MBFQJaAnMC9AbxQNkBoGB3A+jAIkJCBMGyHGBXKgK40BIkAVMLwcDAdEAqhEBRjwOYSArAwAUoCDArhIFAkEgkYEgiNHoEcFisawjC8UNCLNNCUegZwuUMEBIUEgoMix8ETDMNw+gohKCsdJFsJSlLjApDqCMJQgxUNMKwhDpATMIR8ExwlC5Q2UPsOyQoglCFoxBJQRRLDUVCATlMJMiymIYIECU9hA4RCIIRxBYLAgdBpA"
mergeRow d402 402 (mergeSafe g402r0 (mergeSafe g402r1 g402r2))
extendRow d403 403 0x6f5e719fffffff3bdffff7e779dfffffbfdfbfdffffffffffffffffffffff "QAAQADArhIAC2GJAAVhgkABLHhAAAkBwsAAh75gACSpwAFekgALLLAAaRMABvPkAAdW4oABUDsAAqjsABLlsAAooBAAC2OlAAaWcAB3pCAAWLwAC1QCAAHDwNAAaX8ABp9QACYNkAAYoMABEWQAN+KAAIU8gAJBqABxpADEEA58ABBSwAP3pQAcJCwAqgwACVqQAHi4gAF8AgAJGsAHkyAAmrwAELRAALICwAVowAMsEABlCMAAoeUABwSsADh3AAUVxQAbSMADvMgAK3MAD2GYADcvAAWdzAAbFUABH9QAOMqADJcABVYwAJ/KAAYZhAACdNwAK4yAASnKAAQ+0ACmJABACgAGIKGAANfwoALPwA9SgAL9IkADAkQAF3CABb4gAeHAjAGjIAPyBoAY2UAFKBAAFTwBFABgIMACNw"
extendRow d404 404 0x10001c8a43218098a4f608049f4fa7bbc8b4fa19048f6fe7d1fbfcff7f "QIgKAbMGhQoYQjJGnNUgoqRHfOyF6MY1iBAwUUQmmQWiUjyD6HE1JOiEJLVohDSRMpSmZi2nGUZM0lzlFJyRI2JoglpDSlRUIhUo8gSRWZAlQIY"

theorem fiveB26 (prev : UpTo Descent 390) : UpTo Descent 405 := span% prev d 390 15


end LeapsInBounds.Proofs.K362Lower16
end

-- FiveB27
section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace LeapsInBounds.Proofs.K362Lower16

extendRow d405 405 universeMask "QBAgLIbAgBkCGLBaQCCwnAlsEKAioEcMwQw6JBqgJJAIkCTDBAIpAZoYcegJJwJI0FiAgoMIF8fBjBCQEyBKg4gJY9oFyBSgJcTBYwIUKwcoPwvAoMMIG6D8MQYQUkBOwWwbIGBjILIHcCLHICEioCbZxkITQvCqBMg2EBxQgJBcqHiASlE0QKBowgKhgLCSzEGGEA"
weigh g406r0 406 0x3fdfbfffedfc7f7d9fffe7ffd9eff6ffffff8feffffffffffffffffffffff "IAQICWGxgaArChBAWMXAvlDjGREOiQKyA0oHJQogXlAiwasGxQQwKAgDJBGMC8HUC4w9UQgdoGhHB7BZBkEAboFhAcIFEGjAjQUEBuwMSBuQEpQQQggLEEiBfBQZMTA2sEcFFMewIEH5g4gLaAhBEERw0hp2gWiJQah0JIggUiAEDAoBsUGQTwIQoFRwwQHqAhEGQfCQJiC6BmwxC7AylBhAqMDGUCjBYIC8gwTAkwSlDsLwmwfIKQVQSQZUEAcoH6CCBHDcFEC0g/B7AnHBsgcMGseUOwRoELByZQUsFkCNAnoJoE6DELkBqQcgZwoQPBA4kExRRA0IByggFQyUUho4cCEWRlHgIMCwDQMQSCgqIFsUhbDCBAJBEgyh7CkLMOFBFDzBWUNw0IDMYMFw7CzzwkgshsEDcIwWxJQgLBMh6EoKoZDKDMZBOx0XCyFoPsEExVCiCcNINQwYaQLwggucSg7CRQWIYPKiISV8SjFOhKCIgQJFjhpMWEDKH0BKIIkQ"
weigh g406r1 406 0x6f6097fbfefdffff93ffffa2efffffffffffcffffffffffffffffffffffff "YAQDArBsIhkBZw8KDxACGsBzQPTaAJawRoDoJAKQgCVoAjTA4IBOIBomBKwFGUKwMggBE0NDEBXMAg8DPD6ASbAsFAI3A4mAYAwBAIBcoAkEHkDjAzMB4wfMBCQE/AooB0oBksCXJBsUBCoD5AXiAa5gCKkAJXAdjAInAWjASEDsQApSBhAmQFKgPMDBAVLBLBEJBiYG6BWQBoiANSMgFeKCxwFOFQEYOAuISEQJxwIpgdwPAAgICoGwJYZUBXihRAEawFVAQpQITBJATooBRIBoIBFsDRDDAplA/RDAslAmwPwgDxA2jAfwEjBCzwLCBVAgICJAsFAVZzCgRIDigLCAsoMQFmgKcDZAQ7DEJMDKgKTA9GBrASSAuwfIFsHRQewJ5AEzBWgLsQh8GBARQSMBZQ/BNBggGgQosUQQJAiFCyBkgN40CaOEDyDASAoEh0EoPyA"
mergeRow d406 406 (mergeSafe g406r0 g406r1)
extendRow d407 407 0x6960900f2f128bb080f93c940a27ffebe7f7517ddffffffffffffffffffff "QEMCqEoMxqGMiOhKCAwRHxDGkCiCxwmgiKDg8VGxSGRtNTIKIXMh8qco0UhURHLPIwih6GoIsJxEehURIYfIhZkYXFzo8ZKyzRSEy0gsEUxRDjmQoiY7EyTHaYhWEzglICxB6RA"
weigh g408r0 408 0x674ef7ffbfdfffff47fffeff7fffffffffffe7fffffefffffffffffffffff "IAEAwLISAfgfAICOASBAF2gFdAayATrATMAqCBKgCdDQHZAJUgE0gCHsAoiAKaJAVYZATMCEwG3Ae0BnkAaCAVqASUCcgFxAWqBbA/DQ+wCIMBoQVwG0wOcB9wMSAUsAgcAn5AEjAwoBEQPkB0lAUCAWkAhbASjBvAUpgCfQCCQKyA6osEUC0QAn6AzMDbCEGaAUcbBrAkB8ELA/oBL0YbC5QFUUFQsEhyBAPwIgWBUwijsDIhaBQBNBYAQMCgEgUh8E44FxAfoHECOgUMHMFq8Fg0CHAnoJQaQJrAjICOJAhiQuEAtBswIkCNCRA8gKTBagdwXsEo0OMRaB5BLAosCjApxKBhPCpAasEMLQVlBugLMCUwckCBgdQ1BSwtB0gkgTIWIBZBIgQwQhkOGDLHxcMHRAohCCLBADgVCggUBJgIMCgEgoHwqODJgSQ8hTCUEaGQzDA0PQgghEQVMFqDokOiQkEAvGQghKBEg8g0nC8dBGggQMDQ8wQMUgSMXCsYwSQREbCUEYgfDDEEBKYEKMhMNQih6SCJQxGwVFMOIIKJDZMWIEFKhzICIUEmQTEbRGBRFkCA"
weigh g408r1 408 0x5c70193ffffffff3f87ffd980f87fffffffff7fffffffffffffffffffffff "QAQDAsBIFQfBqOA+EAYiAIjA+IELARcBiIGEDxAY40Au0BaIBKQOsBesAqqAL8JAU4kBBhAG8BTQLSAZ0AgsB0IBqIAhSAsMCqgEhAaiAhwECNAkMBusB7wIUBmsBnQEwwCQwGzAW5ACHwGcgERAQ0BVlAdaB5ASjAUbFQCEmAf0BDsMwPMBQIAkBACCsEcDlAZcBHM4VBycHcGhQFawggZiAEAwQIDCh0E8RA0jwWBEewRBULEApDAfg"
mergeRow d408 408 (mergeSafe g408r0 g408r1)
extendRow d409 409 0x7bd9b59ffdff9fdba7bffffcdecfffffffefd7fffffffffffffffffffffff "YEICYGwmCQIEGsVCjCyFIelEiTo6GoJI0YhsIiAsQJiAiPEz0joWgxIqOhxBqwsMKioIITExsYh8KRaO0giQajQkQ0JsWxDEx5SRULs6E0VpoZYYYRECSszEkICMwVMJIAQICyGwIwKAXsE8Dqw2gcICAgQigigcKgqhECMgXw0IBgQCwIAxjw7BNB6gWoNwnD8QgbwRsKwSIKQcIEY0PICEgZIOQ7BPCqBwgfIGKBiwWkAhoHUExARwTMEjTBLDxQKsH8LsE0fFw9CZmQMsF6LDQ8PikYWx6CBzMHhw8LILMmIIwXOJDISCAOCBkWJSK"
extendRow d410 410 0x76db8dffffdfaffba9f7ffee7e9fffffffeff7dffffffffffffffffffffff "QAgICoGwEYFgYjgEGQGjAjwE2wOSAkIC5D6AkiQIKAfCA9oCFAvIC0wLMDGgIxwNiAcxwKYQA7wMDC8D23AzMKwKEHKD8DigaMHYwCSgOpAIMDegEogEPBbAioCCwwgIZAfwOyA9lAYCA+MBWFAwFAQMBQQE8UMwRMGkDNB5D8OEAzoKBgYg8giUEhQRQRmBInBegZEBQimCwfCAUEiQiFo"
weigh g411r0 411 0x777fbf5fffdffffdf3fffdffffeffffffffffffffffffffffffffffffffff "KAICArAxAhBIPsCNBmwLqAxoBLQEtB2MARyBIgF5AjQIzAuoDacBSoBriQfwfBAMQMSApwJcBNIBGQREA6oCegOsC6ghAkDQXoCog2gOcCXBxBog3AoQFygIcC3BUwEMjIIwOcCMUOwIyAlMCFA4IEEBAHARDAiwcQewdQEiQBKQemATKFXD8MigIyFigajAI0YJB7AliQ8HwVEMVCRQQFASh4CCApA/C5BDCMKNpkDIwNo6DEEkKsPINnBegTiQhBSPGRsNIFUfGrGkCcJQmgTkCY0FSBAQLxkIwggzCcIIqFMEyEIIQRRBTwQoFMJoKTMKmD0FhSoItoKmCBQUihJIjFoQyEseMEFDKFCwoQ9GONSKMKBAYEMCiDEUFXGMejIfNCow5STMKoecehwoIj3EwijoIGEMSj0jTjRSImhiHMXUehcRCrDqKiSSmFIbHoJM0xhsdKhUaS2WhjCERECjkaKaZGKxJCMoVGhg5RISREIEKFiGhMgIgKAMThIQSWj3YwqSNEysyGHIhQoSETI8kqERD5HbFjSJJIZJJo1SostsSjN0UsUypTJWYkRMjTiCbaIiIXQogjsw5WdNHILKdDZUNiTA"
weigh g411r1 411 0x4d80c1ffbdfffff793ffd6d259bfffeffffff9fffffdfffffffffffffffff "QAEAQCuDEBTjgBB5ABpLAZkALJMB1oATUgBCEAdNAFtDABaRABxMAI4wBXDAE7IALdnAHroAIyigAjMEABp0Ab6gHnAGCQBdSAF5FACOMA68AXsgOEAQ+wBnA0AUggBnyAP6gB0sATxAa0CEgC9IAQUgBRMAcxAFzsAhaAZ7AQsAPLlACPMAXYgDHQC9IAZOQCMYBgQD0QAhOghACX5ABupACRsAr6AJdACRjACQMAXKLAcKAJ8QFzAbbAJeIB2QA07AZBQH2UAU7AIswEDAV6AUpAmEgRiQBAwkEAIgFsCYAnYPwKg"
mergeRow d411 411 (mergeSafe g411r0 g411r1)
extendRow d412 412 universeMask "QAEAMDSBBAG/IAYIcAUZAErQBZKANTAEpQBIIoARGgBAMAeZAEuIBOQBpcBcnACEKACN0ASYYAfagBxxgAxkPAHUwBa0AcUgBR0AWFAEaEAFLIAisA3sAVrALmYA9kAnKALNAOyJAG3oAVhAH4wBqCAUMAf7AwMATZANpAFLIASZAEKQBmjAH2wBE0AYegDJQBCcA+LAEmoA68AIDiQZQBcqAE0MASHAKNAHLsARIgCEQI6AM+wCRQCqwCpMA4EAZDAKBAM8gDNCwFEgWQJ8H6AmIDAwKqBegLZQJkA2cCGwC8MAiJAFyYCHALtA7oDjAEeQKwSDwwBuIF4QGIEARARJACAA"
extendRow d413 413 0x80413fffffff97c8ffd2f96bbfffffffcfe7fffffffffffffffffffffff "QEMCsDEgSC4gfGoZGRgoQwnGI00JFBEhMQkRoXCAXEsJR8QhKCNxMtwickSiCQqiRFIXHykHMRJGkFyI0VFIeQIiBaFxhApcYjyxKGxFoYyoiFsXGTDWVMYJIqMQxBJ2UweYaORjI"
extendRow d414 414 universeMask "QBAgMQMQUhAESBmcFqDaAgxMGAoCOgeEBvBXBAUHLDcFRQJbBnB0UZAyDwfINICNEQTTQ9BYhKB1BFDJhiFwWCgISBVEwQIHEEUEjB2gXoCZNBPGIFyDaDUEkFaBzCKDUCCIEwQIF0NMF8EcEaCcFEZBHKgcnB/EEBHMgUDA4QXbx+ckGU5hTU5REQQUg+EQRDhgQDgkwNU"
extendRow d415 415 universeMask "QEIDIC8qOEByHHExU6PETjBEIRCHxkUwqgqcKoKmHbHjxEfEIfCEeQQxMROkQg1sWxUfHMRCEQghGRjcXaGxMWgpKjQoUTKixBxbGxkalFSxXMqFJoTURECk73IS0pCNySDSss0otJJ/g"
weigh g416r0 416 0x41aff3fdffffffbfffffc0dff9ffffffff9fffffe77ffffffffffffffffff "IAICAthsKBQxQOUFwkFIgCagSIBRQFmQBVwsJAQcCiJHoHk8BFIFcGyBOIDA8CkwJEBKsCHASUYgKIgC0gEhBwgfQIqAmwSwIcMwUCAIpAOhAOBDQNUBkICNBvCTA8lApigcQIrAvVA+sCRA9oBFwTwFbAjoFBALaEIBCQbQO8F2QGkKQcigQwVsCQEQWFIQEsZAQgMAiQHKGEY0GkEYoFEEoLQSBZogCDAnAvlBrBQJCZBBAwgkgbQ9CTG0JBDCQsMQRwqglCgoEQ8PsJyMbBgwvFnDCEQigtc8NIiKIFwkciHoKxkPkBAwWFBMKsk8EsPmC0IwRQVJCQ/CxGPCzOQQIMOG3OGDlOGWER2LCgMQ1RChgrEgEDAqBsKhkG0LjQ2QCIgaICXAkkAnignBaJBKQF6BxSHiAwPBmwdwYIJQSQRwcIMCAXoCWwjBlBTGwZQbi0wI5AcI6BFBTBKgJEOSMLFBNFCQxsEMEsOIE6BCgSoFcHCGICegwgeIHMcgXQ7DzEDAUQQMgRCwkKw3BWKCQI2cEaGhEPi0C0JBcNkYkc"
weigh g416r1 416 0x3c5f6eb3cbfefe797fbfff0ff1e9ffffff7dffffe39ffdf7ffffffbffffff "IAEAwJwbAvhQBmlAa0AvokBIkAfZADlIBWoAqkArQ4AoMAiokBHoAkUBPQDToH0GQoEoSAhQNSFwGxAckBdoDOLBAg2QXAJMgOIgGZAGqQB4oAk7AKtANKgXQK5ACcFAIRAvigeoEcB0QtAQyAYiA6IAi6AdcCIgaoBWoBOwlAbyAfkKsCaQFwwBAwocOBIOlB/ArhMOghB4EwLUCGKAXkBVBcHwWDIWAwoSAIDApAvARxQKUBbDQOBAugP6A3xcIkAkQNwgDXA6iQPKARkKwLKHQIYoD6PB6xcFqDEBWwVwFSgYiBxQLUEyBtBDA7wSwEAIBzASzAQhARkAqkAY6AQjASZQWCjwYFoBIwjCCCjARKBSg4gIKDyUCLAcsTA+FAbwJSlAjwLoSDBgeBwIoC0EQjDooEESCsGJsIixxgdoFk4AgICgGwXhQDMUD5DwkEhAJhAO6AaaASkBmQPrcFQkGsBACQ0gKqAgoLwkgKYgC2PAosGsBdoDRAQcC3AmoCWpgfIXAisHjA4ixUBMsBCEBaUCHARiAR5RhcCAJAtwPCJAQ0FEBLkCaAwwXwOsHCAlEAxIFaA4iAXsCYJAgBoHBREFDDbHBJBwDGgKoRJBCKAjAtZQRhICMQMA"
weigh g416r2 416 0x201208000d47200048e0003b718cf76ff049ecffb15d97ebaffff9ebffff "QCCAqgvGlDuNIRIPofDJRsGwjCgkECDEJQyh8OigsPDLNHo8KkBVMcNIKzMsWg8LUIsYQIILIPQ5DTDUJMhR8NiQpCDD88PITPEIPQlBCxCFIGEfCyFoXMQeNCYVQk0VDbFjyxJSiShMajBEMTChwLCTRAWY"
mergeRow d416 416 (mergeSafe g416r0 (mergeSafe g416r1 g416r2))
extendRow d417 417 0x6effb1fbf7ffff1bff97f6fff9ddffffff85ffdff7fffffffffffffffffff "IAggKobCwVBKQEQsETDBAqQKx8egncEZwXoGowZCEagrCsNBQEsPoMHHRkWgRQxCSBbCCCh0iwQWJOhkKMERAQED6DKHIfCjBQQFJBSGmcLoKoMIKsEdwyhlwnLERETCyDnBCjkihBhhBJijDCBqHgvEhIw0IAtQaQoSBCAoBsKBU5BYscwiQJiAhEWcPIKDBkRSHoKBQZKhRxVxiaCaERCIY6OywhMcciRrHkCpHFRTCN5ykGpmFTRbFxUW0h6LUsLoJR0QxVmDQYaQgQZEMmhJ5SIgIThIjQoSCpABAICiGwCQBUAgBACQiwH0wMhAGSQKIBZoAkkdAVpwC5IAyQ0BrQEsgERARcBSBQB5sCEIAwwFYgJcDpAaSATEBKoHpwK8GMfAXUCdBlATRwGqgHXAdbAbIgB+IAtyB1B1ATECkwEMQAvRAEsgMZwDGwIkBJIBUQJMCgwQQLrAQbAIGgfQEPAJ8gHZAeUBIijDAEKQDsFgQEA6ICWMARwkPhoCpGBEDCwIaCIgBNgUQTg"
weigh g418r0 418 0xaa0820ffe52013f9a0800d048a6ff6d84bbc980bf7ff6ffffffdffffff "IAQQCmC8H5hAkC0KGsHxAKiIIB3AtMGokHUHKC6BgwbhMEiBQYGKArWzQqgKhAIBAzBAwbwihUMiQasICQ8wZQZQRsHBg2MJBahTBhCqwTwIMpAZx0GyMqD0G8MUwJUEcF6FhANBIpgiQLwocOhI4VCQSC7CBHGGBICmwRFBwyjx5mjFHQoAEAwJwbAfwaALoEwChoA2iATI0AzsBqMArAoApqCSA+MAuQTAKEgCWmA5wIUBkwGeQBtoBYEBiYBLoCXA0ICNAZAgAicHDAUQgBJIBgoDygMMBsIBuGB2LAZ6CsF8BBMDxASDAWMBbQEwgGkgigMhANiAITAsMC5EwGYgGnBdFjAfkDQSARjB2wEOQ0GwwC0NAuhUCswEcEiig8CsFDAqEBMEgEGwyKBjAhAIMCkC9mBSEwwgTFPBUJDFDyIsOoEISMwZCAVw4YJ7IQzLBaMDgwIVTGIPoE5hrECAjFIIQizRKGcIRqHQlEXD0Zo6DEXCzCqUE4sh2UKjQyYIFFnlHnElY8pBLCtoQqGCzowwpignCJDlYZaDI"
weigh g418r1 418 0x20008001000110000000100040009a41900008040000060208b3f828a43b "OAgwKQNQwNZgUsExDoFQhQwwQigVoOBfCaIJIw7KzMGRDMqBaMDjBOYasZCCGx0RCQwQdxkPc7FwwlCFMZD6CKFQggihM0LMK0gTiiCAyQeOZggQWhJGYKjo0pRLPMEQqnEZBhShgoVCIXORiHDIkFwEhtmQhU2JWkkHqeSmREuqQnTZkRJUCBdv05J9BKSOiqkg7gXowGYNSCZEZp2VCSEQpHIEyJG9USkSIeCAhpJyN0b03rSpJpkQ2eW4qZAzuBKQJ4wGYbhRGYTInZkJIyCPSStBNKIRyEQjY8hq9NqLiKXRGKI2kRlQuIhKZBC4Mrg3QJ44GgL5ijZiIspeIdsohUUrKE0IVGKkHEamR0qRkLIqkI2munkogqEISu0DaHOJhGEWEwZg1YTaNKV2IcjMJI0i6KE0jGek1KkQoU7ZmjmbZmyyCUYQs5kkY4aRoxNBWPg5YSYSKCS"
mergeRow d418 418 (mergeSafe g418r0 g418r1)
weigh g419r0 419 0x57aeedf9ffffef37fbfd85f7e9fffffff5dffffe3ffddffffffffbffffff "IAQICqGzBkEApiA4gPiAxwKUFrEoSJA+sFwgGsMQWIHMJBUCWgI8JHB1BYgMqBAwIbHICyQJQgxKAmChhAOhAUoEiHEDUE0CswKBSsECDUCYYHKB/EMegTsIwdToCsgbzQbnBGQTD0C8guJISQKigwwsUZBgnoEbqUYCQSZoIj2zizArEQiIIHBACDAoBsJBkGgoQIHoFiBZUYw7CVCQWMKiDIHqBFGoQEw4g1nOh8EKBehUEDMg8UNMMxAsFscwyQNECKEoVHwXMMFIxzBgIDsNQmgmhjCULQXIJsIMKqwgxyCMKjwmEQmYWiRaMU4UIQQOQg4SIimFmQLSlKEyAAQAgKANAAjAKAFCEARRAAoGgAnwgArhACfUBksAm0BgQB7okAPjsAbWIAEjIALhoAaXAHwIBphMAQEgAoHAFCnANNAO+gArCgBUqAFQwAg6wCUoAeQQBBQCNMAIZwCIsHYgAK5wGgwA+KQAJ+oBRoAaCgEagBQqACZrAFmFAbhQCFwB7hgIUPwCMoAv6ANKgAx2g3AFLQBDMAJioB6oBskAHuIATjMgOEAYoQAVzAErCwQEAJeEQDXGAIawDJoA/woD0DsAyg4AjILQWhYAQfBagEk"
weigh g419r1 419 0x5a929695affb7e915fbff59df5affffffffcffffe33dddfffbffffbffffff "MAQICkG4ZA0ihJATEAxIDwgENAjwZliQIjApCAeywIzBiFwaiAdwlHQ+kgUwLScLiWgSsGggEMGTA0EBugXsJQygogNrFlBowZsERgJEMweREEyCJQQwIEHCBRBNBEgXIE6D8MGNC0EyDgkgQGFFlUYxqGCgkCFIKyFKxw8LkBCQKGCgkIgRxAAQCAlhsDEFALhQCRCgCXkCJAF+gC+IAy8AxUIDgCGsCuIA5wKMByIBkwNyAyBMAlaAaMCGcBqQCLoBIIBIsAkrAIogGEIAcowAzJADcEARKAxoBVwFdAgoFSAIIwGoUDMwGcgP8Ag5wGRAhQvAahAHuQBoQCcGAeyAhFASZgFZASI4F5AO5gOJwQFByYHpQQENBKIDYUB4USwWhcOiAFKYDUCsCWmGQXoeDSFKhCNhqLlh2OuLhWEYCCAmhtBkFISCqHIG8RCLBHYoFLYgQgSoOwuFQToF0YcWgjByqGwdoIzopUsIxcUgQCBZAQkBSYWgURsErBKIOiQSmH3NDbaDpARsFaBShyGlJGQyxgwaQKhEeYcUQUJFKExw4rFFLKBJMIQTFCxYeQkEAL2UoqKOROLMNI0GInOH0yEkqmk2VtJUeOTsiiLK"
weigh g419r2 419 0x601a0404016b338062dab83d308f45f7fbc47ebb35ff5d7bbbffffbabffff "IBCAiAvCBQRChJDkCSDCDJ2JCLCgoKoaCArCZMcxKOFBEcwmQUUZEotQ+xBSsaix5xEfGRSGEEQlHxSCZBqGrIIMiCSjCEjmmWCESNNaYpFIqFEGGiWOTgIMCMC8KFByOCBA8gQoHcEZB+NCIgqBUGAQoGk5wjDMkESC6CEPo2hhDIsdCiCgfDhQ6wRoEsEBh2glByYKwtCsJIFhRcECD5B0jDoxWJC5hqMJFsgLRqIhiaKxbYUKDAzKLCQTFACAwJgNAEeKZBJB6AayAWUBDQFEWJAfbAsiAMkEsCkgEPB2FQEQgExAhHAywOyAUiBugJcBasiAuEHwUokCZHiwEdAzsBuEA5kA2kASSAQDATRQeMGaAUsBSGAtsGUC+QDQhsHMBQwEIgSobCDBKgWCQL6AjBEPig+wbFCUEjEo5QVnC4TAghcCYPEMZGiguCtg"
mergeRow d419 419 (mergeSafe g419r0 (mergeSafe g419r1 g419r2))

theorem fiveB27 (prev : UpTo Descent 405) : UpTo Descent 420 := span% prev d 405 15


end LeapsInBounds.Proofs.K362Lower16
end

-- FiveB28
section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace LeapsInBounds.Proofs.K362Lower16

extendRow d420 420 universeMask "QAEAICyC8AeUgAmOEQAmOQAeUQAWzAF2wBdqAGZwBbMAJJnAFHIAbAKABG6gAybAEWQAnWgLEAU5A2GABG6EgBNsB5IAoDAFOQAnXAEWICxADJsDYcB5IAoEATagWQ9D0AvsAIawWQDmQC+mACvCACVBABJxABU6AXyAWUANRQJzAD1RABU6AEnQF8KAHnoAKEsCLAHiQEtAacATHAFYQBKLAD1UCdADUTAWRABWEBLQB4iAExwIsASjAacBaEAexAHsYBuICAQDcQLDQsgNxwDNwDZwDZsAzcCGBODRA0"
extendRow d421 421 0x8d91c77fffe87fdd7c05dfd7f7fffffbffffff13eff7ffffffffffffff "YAQCArgxAUoRAJEQBNkAbMBsQPqAIFAa8BxnA1IBnCgGSwEBBigF1BXHwECQDmFFAYZQO0DJAuwCEQEFAlFAzoYwMsHJAFHAnwFlAT5wJqB2IAYSAT6ALRAWRQCAwXFASAgB9IAupgFtAc6A+wJ0BCMBesAnMCbA8wGggHsgCJwbIDxAtoH0DhBTCkBPiwFaKBSgSkFoMRRAHCimB4UGaAYoJwjRwFYKAliAGsEQbCQSgiB2QUBDApgxCARMQhAtFR6PEUcehIhoYyMI2hRB4UFwoUZHxMiFFCasIRJS8VGGCKMQUQamhkZScXCUxDxIgSghFsUjoYiyPFoJoVEoyLEIxXEoIziziCjRoorEIUHCizCBYSaIWDhBJg"
weigh g422r0 422 0x7effffffbffffffbfffffaffffdfffffff9ffffffffffffffffffffffffff "IAIDAtgvAnoCiEQESQBAkAkQOMCGgO0DnA9nAXaAXxAcEBYgECgOMJwOaBlCkGgUBWgLxAOZALkFcDAgMsEMDIgIiArkAsICcgZIGaB0gbHASSASRAMpAMaASCAzwYQNaBDBdBXSA2IDwYBLICyQC4QZAnWgMMCzAysBMQrARcG8NxMFDBIgUILo6BgQPjCEFEC6TDZB5wIpgQIcgaoFoVEIMhgMiQqJAhgIICWC8EKBSEQRiATQ4w4gkcGaBeQERASIMoOR0EqMiBQMoEhBJAXSQ4g3JHoECMQSgiRoWghDxgUoPkBCYehMUzobD6Bkg+YOoERARFCs6DUVGsECBIjkZQigXINsVCgUiQkcYKFyR4XFM4Jzg8KaKQBAgKoLw6gZhEHBANxQIkEqBtAhwVHAmoCEQJECKB6glUGCBBHIKBMLGBmQ1wL6BlD8CYgRIYYMQpBBPBCQLHAooG5ARkBigJiDFw+gQwIiD6BIgIJgIyCBBTDsEEK0grBZBYwIcChDyH3BUzQZQYMEZwJYwaMCkMiBDDhhiHIECDwMAQiAmJCCHjyA"
weigh g422r1 422 0xd37f7fdfffffe9bffbfc79bfdffffffff2ffedffffffffffffffffffffff "YEICaC8JIYETkMQVJGsMQmcKILiBaCqEoJoVCVBQ6CBBBAojoah6CBjoIIkaxrMYIoKECRDoIIdGRjNGsaimHo5AgxTIhE8zaC6JCkzCNkMVIUGULKdSIYjjbZd0CoUDeDRAIMCmC8JoEARBOQPEBZC8PIsKQQnBsgSkHkCaD6BBDkaiQlEhYFJAVkDckFCoFqD6Rg0QIobxkImBGg2QERBiDyHkFwzGQqgyhxgVIxAowjPCLBHLCLD0E0NIWmiMKMKwqhTHIUw8YqhgeYRJFIYgiDA4RGg3Sg"
mergeRow d422 422 (mergeSafe g422r0 g422r1)
weigh g423r0 423 0xa7ff97f4ffffb7fffffffdffffffbfffffbffffff1ffffffffffffffffff "IAQMCeC8CigfhEYQDcQLRcMIDjBoKAQYgHJAXwLkCGQzFhEXBMUC3BGQsBFsGsNMCAKC5geGD6BmQLGAlEAgoFEEcE0GiHIFUCaUDrFlB3BGU8CChMFzDsC9C0XD0sawiYFcOwKZArBGg4cPGCxh7QokKlCKGkFDREggLBNiQsEBiCgJg0AEBALILwCZoByBEBfEAZxAGLAdUEiAMVA3wwJALSIBCQHMA7BAOqBKgE+EQYwdlAQcAgbASkBNwC1sCWwUQCQlAsQEwgKTApQPqAQogBgIH5AdmALogC4QbQCbIEMBxwXwTFALKUAyUBKmAcrCnAdEFiA9QeMBowCXQRoCnAIzAS6BkgGvAllAaEYUBnIBFHA9oFQgCggPwgcUCvA2FAUEImHjhw0EhhAgCOgIpAbMGYRMcIhECWOB2AggKALw4guEQuQMEBRULIEyCwkHQgOEDcGEcyIShgRCUIFBbDbEQlBZDDGoEsLFGQsggylBYYqChBZDoEyCkJQ+gkmyIKQSFBbDhQkehsNMEEFiCdptGDUKwRMyDokeYaYWNCkxRKEFOIQUIPGEgThQbKcpI"
weigh g423r1 423 0x7d8614f937f7fbd9dfffc433f96fffffff9eefffff3ffffffffffffffffff "YAEAICeC8AbwgD5BEAZOQAJkkAEHEAHlQAidAIQJADLQgDaUAZaQA4qACAiACBARAEEmAEGwBpxABmcAeTANSgERAkoBiwByBgA2ggBiiAWpgAiIYAp6ADKhABPRAKCACe6AHtQBCEAIZsAJ6mAf0AJHFACkcAeuUATXACMhAPsAp8GqAE0FAFwQBXSAENwAgQUCIYAIXoASSwB1UAeqgJxwDWGAE6iAEeLAMJAXRQLUB+IB9igKMARAUC6QGhQJ6AiICQPAdsC+gGYQC+wBBY8ApwAEAICmC8ALUIAUGEQCYEACQpABE0BxMANKwBUUAxwkAOliAEYUAEK0ARmQAnkAUcgEoEQC/QBnJQAuvACNJADqQARQQBE6AZ8HiAESwA1iUAUbACgKAKggEHAN/AEPCgBDKAEhkAElEAkoAOPIAVSgAQssAdAQBMIA1cANbFADHMAohQBcUAa8QB+wEzALIYAbrADmEAm7AHHkAEEwCwQcMVAIZAQEC4UAcBYgAxyAQRACKmALUNAW8ATsUASFBCgFawsGhTAmiQCMsBFsDQFgcICWBpDI"
mergeRow d423 423 (mergeSafe g423r0 g423r1)
extendRow d424 424 0x6822001f26c28a00000024010007f6e9e50000001f5dad3bffffffffbffbb "QEICEDwUhUzCRDkEzRSNEznCiChAsQLkCiCgoKGCyCQQFxcShUdKiISQcwhEoosJoIQgwgQLIUgvHQkjxUQYdaKwtcKiRMhgwgkYJg1IZJbKzTRBiCG"
weigh g425r0 425 0x7b3f517fbedfef3bff3dffffef2ffffffffffff7dffffffffffffffffffff "YAEAICkCsGxgBEgsA1zAE2MBwEAMqgBIDAK5AHRoAZ1AEFQH6cAIjIAMaEACmxAAjyQAMWoAcQJADJBgAjywEWEQAjBAPVAN8gB38AIiIBUwDlwdQDuoAz0AQDFIAWRAG3MA6QoAcWgB08AawwBd5ADYoAmaAH1wBjcASGgBTcAiUAWYUAVqgBHcAJkMAdIgBR7AHuIAREgAj0QA1ZwBEaACv6AVpAB2iAGVlAyQFwgBKbAdEAJtQD0BECqgH4cDkLAZhgG+gBmpACOIAWAwMAsBssDoCwDKLAYQEICaCs5jizMjGkCiTGzECZwogkQLkCpAyguJFmHMSEwkixjGkHTsTGMooJo8ax5CoaglNOx8eVoTHsII0iHIIIYQcJHVJFdQwm8SrE3EIgaixZmYSjshWJEhOFyjUBfY"
weigh g425r1 425 0x4452457fbedfffd35f3dfcd36dbfffffffffffffdffffffffffffffffffff "QAEAMC6CsA2xgDciwCRMAQ6wCKkAG7IA6LAEIwBv6AOWgC+nACWqACk5AAlwQAfWQAKRoAfIJACfZgAnswCiBEAVVAfEATMgB0MAfGgHZAE9IA0SAGXQJkBTIAc5AHvoCfATwoAI5oAbpAFpMAI8EAKEgC2oAbtAFxwCiIAtMAyMAIIFAF+oARrACejAF7IARiwB9iAFLIAJ8EAFEnBFGwAmUgF+gHjDEAJlIAZ+wcwGHAL9AXqAd0HkBmQC9QBk0AtQoHZwL6BKwVwLSBdATIsASeIAPeQASqgD4MBiFAaRgGowmEAJIcBCLAMW"
mergeRow d425 425 (mergeSafe g425r0 g425r1)
extendRow d426 426 0x7ae82cdfef76dfd96e9b7df51e6fffffffefbefbbffffffffffffffffffff "QAAQACArBsABzogjAAIpQIAAUk6AAL9OgACJ1IABRoIAAwH6AHknAAZIKAAITdAAIGgwAGBOYAWcgACADwACFGMAI7CAACijGAAKOSQAAueA4ADvSgAGgXAA7PQAIfiABFfAAnnQAGZbAA/bQAIDsABUQkAA/SwAFdcgASTwAKxKAA8TQAFhQJAAJgogAE23AAt8sAAmPZAAPgyAAt8oABN3wALZ8ABEnoAChAgACyFQAJthAAEpHAAXfDAAS7iAASp8ABYcIABOQoABLjoABaKwAYXIABQtMABVqQAYnlAAJh+gACApwAupAA/AwAJTjAAIfxAGnwAPrEABU5lAA1OQAJP5QAM14kAFcRgAXYEABROYAGkZAGuIAAdCwsA1MAByCjQGCYBNAgAAkEmAAhkmAHVAUQBrA"
extendRow d427 427 0x769b496fffdfffdf6df7dffd3effffffffefb7fffffffffffffffffffffff "QAgMDAGwPwQAjGAkDQLwgGqA9oCygXoBEMCEYDSwN7A4kA4I7A4QNiEHA+GA9MH6ARI4FqBfBvBjAzIDFBtB3BaQegK8DYgL0KICoJA4oCPAR7A6kAlEAkwEXAoOgckBpApIBWsGkCkQBeSIPQFSUPFA0oOwFPCEWgjD8BWRUDSgYwsgXRKHQygUwNYSCRgmQPiAtBe2QOoF6CkGLBYQIEDxg4Fg2YLGCxgwYLjAk"
extendRow d428 428 universeMask "QAgMC6CsHpgeDQMQgFKA+oDQgWoDvBRAkHASqASpAEmQBOkASyAUIkHMBFlBvAR6AghAC4gK0LQIsH8GCArQzAiQIKAkwbQ0gewYIHEMigESgKEErARJANKAgoClBDA2oHsCPAQ5QL0DqgLsCSgLED0QGsLwYIC7AkoLQXGA4oF6BpGoH0FaBoYDjFoH7A3QLAsEYwEg0HggHSBEgcEBCzlExZQjIEATsFJEMYHUe"
weigh g429r0 429 0x1b080000180000000000084402503d24900100810070a22bbff7f92dfefd "EgECAiAvCAXDJAI8Pw+QZA8CAJ8DYxBgmgIsawMBQK4cBLAlwMJQICBk2UOMCiMFwZMKEBKQEkELAuIErAkiA8gTwalFIFDAmnAhQfkBVB8IA6oCKwUIKsMDAgNCYkTC5QQkJDxAoEDkGBYKsQHMPoeCkZlBCFBoyKBMG2FIXaZERidtiGRlQl4Ra5CW2kIYxZ0mRkTmaVpFZSCCMgSBuG2FEPiCEKpHII2JadMpSiUEmspGRkI03KLc50QqImnpmRWQxkIPKmPkYJohPYieWFiAggxhRgIIEwbBiFAdjwyIAgIegbIeUGIgCeKDKHkBsOBsHQTkDJgdjBRAdkDKFMsGyHoEQkpBUFhAYxTBigoJBigTkHkBYQHYgeAggUBsEIIwSjARwhCpAcCQewfMFggNkBEUE4kEsEASEQ7DxQxCinCrCEHwsowKwvBGgQoE7BoYLIEbAunJBmIFIEcGw4EoIwdhsQFCBcUhJBBGJGSiSixIk4UNFiCkFBIRnKjIQmmiyCCtmExKsQYiUQqcTEoyI5CSNhYg0wxJXnMCIwlhc4lghQZrQIgeBs4MBco4QyiBMzMUopBNmVkI2hDETjBjZDESMQrFCjWRTMSiCBJjTkcqNKRkMGUPIQyTRCBqIkKEmSRGKEaKKQ8wXh+AggUBsEoIwqICCBGQEJQcCARwbMGhhTCzKUC6JBGFAQwRlBmiQugqgSnBOLDsPME5BBgfIHougQIEsFhAxCg0ETB8ggYNsKg"
weigh g429r1 429 0x80000000000000000000001000000000000000000000000100002011 "QBAgWBsCICsDigJCAUENQRFAjiQEMxRgugVwixxQE2JBoEwL8DIYHyAjQQoKFMwXwVDwckApoCygawKEHiCQ0DFBjCcCQUjDqA+jgkwVIC2QEpQKg"
mergeRow d429 429 (mergeSafe g429r0 g429r1)
extendRow d430 430 0x40105a6cee2285031042b012eef7bfcddfa3fdf7dd5ffffffffffbffff "IAIDAmgQgoQCugPiA1QNJAGHYkBFkApkA0kAXiA5nAyiAEDDqAnhEBSwFPBgYECBQiwXQHUgLJAQjB8D2wfEAtlA3wFegFAg0wZFA/sDrAwmA6oDVD7D5gECgfQGAwrAhobBFBSgEWwYICDApsGEBVQwJwKrAqhEYUFECAQPQkJCMDwCIVC6MzGGDR7DgoIQSgECAhgrAzhcxA+QGkcUBNiQJxAJhAYEEoDEcDuJAwoPhFICwiMGjMgLiAjIDeEAckBAYEaAswJkIIRBRBCwmUEcESCMbLHsE8OlBRAumBfB7AuQ6g+g2gSoHpQLJhyD4oEowrCMo4NnMgxBCCYEMIiSjxAE4YGgfgvFBcSkpRtiRhEQ5hY8ZqEBMtHkF9o1ONTIRIrUzLbKUTIiu8y6Uh3FSELJZjvMjtikyCSOD9BjikJY"
extendRow d431 431 0x140aaa79068af527d7c01450afdfffffffaefbf75fff3ffffffffffffff "IAQMCiBCBQIBlAmQUIKwIMNHCqAhCBKKYCAgTwVFBeKBghAwCTB6gygS7PUFhQKZQM0IJQRiAuQCeQEiIgVwIsOoEcHEKMHok8HkEKBVD0JGAsxZQXQlA1oCYUNmAnsKw9HMG0OnBGgWiBZhh2g2bDhAlCkKCBYogXKYFjEBEJhgJA3Rg0AQUCuBCBIQHJArCkHaDkGEEBwTGMQagVmC6BDBiUCuKB+gK40CjAiRKAjEC0EkFqCEFaCZQKrBLGmAjoYQFxAIyAgEMwJZAqgI0NmAnwUQIyNHQWmEwTIcwKyBvTAksPoGiCMkewjC7AmoJwQGDyBUQJCAwJHoSYTURGiAToiDwfLOY8goLgiHB0hyCjgiAiAQiEFEGSRTzjSkOjGs5SCmhQwyPEoQRyFVFvCQgQSSTERLERDEI5yENPFmEmNkEFKxpRHIiyyHOmRBGkYpYlCYXpmYUID2FI"
extendRow d432 432 0 "g"
extendRow d433 433 0x100189b385eea3799f3e4e5ca3d5f5fe7fbabfdff7ffffffffffffffffff "QEICcDEeEQ0Q5BSOhMkInCyGChZB7CcIlLCAgIssJjAqvIUyCiGxiOUICjoSIEoESCCEoUcTCpQpChNyGFoIzN3HIWhqExc5TXHUQKIRMIkQkQIImZ5DCyiBgWJYQMJIDhkQ"
extendRow d434 434 0x8808f56c7fa101516001b1587fdffffa82edff90fdb7bffffffdffffff "YCDAqAQikDJAkg+gRwURRwqg+Io7DRAqg6KBAjEGjcZD6DSEIpwRIEQgQYLoEJDECSaDkJw2hkNwoxiDhzVDSDkKQ2g0hYgfHQqw3GI3DJhSDNxyD6ChxZguQeosIo8JGJbEqFTETOFBSFDypkOFAkhowSAQMCgBCAkkAnEBnAjQTINICgcGKB6QKkDSCDD5AJqApCgL6BMQSNB/FwsgXcC+QjAuEAvoSYPGBcgIhARGCyAxwZQKSBTDEIME4kH8FrB0gKiRg6QNwKUFiDUKsQwkwLCEIEyB2hE0OnIggRECyCos6BxDxioiJPOcMog6GwwPDqO"

theorem fiveB28 (prev : UpTo Descent 420) : UpTo Descent 435 := span% prev d 420 15


end LeapsInBounds.Proofs.K362Lower16
end

-- FiveB29
section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace LeapsInBounds.Proofs.K362Lower16

extendRow d435 435 0x8200c45a7c2004012001b0d85ff7fff7c4eaf9115f5fbffffff9fbffff "YBAgJQLwkEwcECJAQQaQIrAtSCQQEAnGDiAjFAywowRCQJ5SDRkCTAksVAhFBYQCZBScFQgHiBWQ5AeIHKArQMkGrEkB8g/EFAisMjAtB4w/FoHkF5ANbCSDjBEzIDCyQJxgVoNijDRYkKoFKBERIKoWKGBceUpBo8NmRykEAQjgIMCoC8EATBMILBTDLcIjQyYKINlBDGMKiAUQQGEDARREXFMqNCETIU0FI4KIEBA+YJIKQUQwwhCUWg2glDRQxLMQLRiDkYJBBCbCsQRociQVlCULwQoTLIYUhwQEFoK4hoSjGaECHIKDg4tIShBBqEBMSC8w"
extendRow d436 436 0x7fffffffffffffeffffffffffffffffffffffffffffffffffffffffffffff "IAQMCoC8CwgaBEJEBAQkCCwIM8CGcHiB8QDCQCeQDEgLxwSIEsDAUH8ESBGEAhBawRQIE7DMYwVw/BMgdkBSKAsIHJAUEC5AVQXwTIE8G0CKwmgnBwUCPMhKB0gWIE7CsGRgMsEzGx8OsIHApQwgRWgVQfQsJFigyORRiCDMgydxRBqBUJGDjkKUeBkGACAgKILwKyAQYRARpALhQfsBAQE5B4cDKgLhAEQQBOEARCAVxwN6AmwPhQGfAhIGISArICBNApMDLDkCUgLiAXCApsPwbCgIqAbRANBAPSAvIDlA1QPiA6QMRAZIHkBElAXzBggIUFUGbApsDGcEcBNIDBVMFBwEXDEFzwfwL8CMc48NixQoHKDZgjw/GsC4GQgxxgagZihkJgCAgLgLwEAgOARAjkAqECsNRiA/wYwOxwPyAThAFiQBSkAV6AUJwKKAzQEaUDlBugJQQCkDjCMbDkDVBQQEkFaA5RsDMgE/BSwXCgE6gFAQDsQDqgKqA8QMsDqgjA9QyweIE0BLlATcKQ1GICdCUCOgUToIwLhgO8CHA6MCCQyDpQEqhEE8PwrAoQTQKpwyMKOFFBoUNoGRAyx8NEBWgUBcHhCFBCBkFg"
weigh g437r0 437 0x7ff79f5848049e0800007ebbbe7fff9fff0082e37ffffffffffffffffffff "YAgMCuDwFSAvCCBEBRoBDQZMCAQCaQCdAWUEyBZAQcCAEAO6A5GAY4kDpB8gbwfoBCx0GKFwYQWwUIFcCrCcPIDoIAS6AzwcMD2QCegJaASMG8BDJQawNJgLcD0gJLA2QL8DQgJMDjA0MH6B7KYfAkEA+yoEog0HsHqBGQFQTBcLB1BcQCcxAkE7BNDY8GUG0FzDbHyxEKIG4QBCBIEgCAwLYPA4YCYQGpAIo0FCBzARzA5kA5ICKgEfAoQL7A3RwQAUKAVRgOIkHBAKKA5wvATyBVDpQJSPAtQmIAwIDXAtMBOkA+ICQgN8FcCSgfwLEHhgPEDkgJDB1A1QIKAhQTQJbA9oH0C6YNQIsGjBvGIH6CUaweRaAQDBYgchsHKDhAcwRsMzoGRh0ESAijQWQxCkGkpB7kaDbCBnDQLxhAYg"
weigh g437r1 437 0x73cbdf5a38069e0100b2eba15fffff9fff2282ebfffffffffffffffffffff "QBAwN4PA2goQIkDRAyhosESDkFDBEQEqBAgSwVQQINQdQoEAJiAvGAriQIkaiQggJUEMCGjx80yGQzDyPBLHHBIgcw2wakBagWIE0OwZIGEFEFhgTwcIETBHD0GyBRBlBSwXoEsFxgQwWQhUPw9GoIzQpGsJsE8MpjR1MIkKjoTcUheQXBBEsMMIiQRDTsZEIQgo6GKiIIVFsahZkGhgxA"
mergeRow d437 437 (mergeSafe g437r0 g437r1)
extendRow d438 438 0 "g"
extendRow d439 439 0x4020020a2cb0d7c000000c921105f2cb6deed81c76fffffffffffff "QCDAoA8CqCpAyQeQKoIDQwMDBVBwOBgzQRFNBEIEwUoIRyUFiCyCloLR8aQfHSCjHDqDDGQuggcdBCgrDiCsPEDiFIKQ6iwgICEPMRFQlDxB0IINo0VCSDcIwkczCQlsKNRJCkJDBSMYQLh6JFmGAYhI"
extendRow d440 440 0 "g"
weigh g441r0 441 0x538416ff7c6ffeb9ff7fb55fbf7fd7ffffff7ffffffffffffffffffffffff "IAQIDKDwOoOkDxA8QE6BOEQdkB2QsCRKgUQJEFAsGUGCBgYFME6BPAmmDaDcLFPDaDaAoICgQLsEkLwSHBmgZkBQQFCB4gXQRwXIF8EcF7BkgZQflC0OQzDiC0MwsgTkDJgcwcQcwrJBxIwtDELMMIFMIIWhEfFx4oKCRiqIBInUElIeULoLoSQJD0kVRyawrcKsIoIwgAgwJ4Pg0IkBsgSBEMkGEEQZPJBmLBFGCA/aEwTGEMNFFwUGBgQjDEXFnaGEBAQ6DTDsFjCMEbBIh8LlFxCSCUOwqg9BAhUJGCUFKC8EEI0QQxsLwiQIkCk4k0KhVoiCrKUMphYTTMICBww0Yw8g4wCDAqg8CSChA2QJmIEQsQLFH2gpDAwGcECDgQHoLmKsNoFqCaDMMWzRMJnDaCRA+QOoEKGxsKo8TTBAgTGw4gmgugshxCmHx8LxcbCcOos0MNQ5CHCyCDCEWLCAtSvOUINwiIIjoUQKhcaQJGMwmFgiFZW"
weigh g441r1 441 0x7d50fd7f366ffef3dd7ffe3fcf7fdfefffea3ffffffffffffffffffffffff "IAIDAug8AgIEhALYgCCgYBEDUQBEFATLAzwMsHYsD1A0ICKYDDBQgeQFWYC2gewVmBggbIBLQJUBMICSgILAriQNKAhEAqkApIBMIBDwIkCwgfQKEHzAlIDzA3lAoQJcPwJCBUgKKAjMFMERgJ0DfB1AroDjBQgsgZkDSA4QcISgbwIUJUKBSJChxUJEAqpIHcLIIlBeg4jQswqEQwQjGkCsEsCAwigYQTIwAEAICyDwATQgBs5ACQkAH/GAGJBEAKQkACUBQAiuwBXcALJwBAwsAUvAFKoAJHmACOUAWQgHrAEYmAZiAFRiQBgSAHmwDXQBMBgBz0AmaACAhwBySAHOCABgiACVqAHJwCtwBXKACDsAc7AdLAERoAXFAJmYAyMDHAGlIAtKAHIIBUwcoASxANqYB3xcAb9AFRwBfUAm8A96AGZQBGMATgYAUrAFuoBElAKCKAeTA+mCJgKJQFZAEZIDQgBKRAGYQAriBQgHKQBFjwHfAzwUGAowOUAozAb8FMAgTAuMAQ2FwiGgIYEIhCEKihEQQSU7cSMzIpj0nEGOjzmLLMlIIpHSkREhCPJI2QqNMUsqOZinPTEtlShBKEEkRvQhJhOaqkQFukPg"
weigh g441r2 441 0x109004804130383fff7c0125f2e178fdfb7fffffffffffffffffffffffff "YaBSDwahRBYgQEzkFlEM0SMcUIO3OJmKYSShM9iBakIYydNoa0xpnKUiFkIYxijSFYBAwLQPASoODA6gIoVHEJcE6BnBRGiwIMFyBsYJQTIE0DEICUGBQbFAux0COgmgyzwzApnBGgWkCZAWIFKCCFIEcTB6wVIG8HpTR8CJCiAkQxKgZEBuYHMHkFcKIFMQQRsCNBAQCJDkfB5DcNChQkJMOsIQ+QJR5AIjRQihbFhIESIaKGwTRMpSFjG"
mergeRow d441 441 (mergeSafe g441r0 (mergeSafe g441r1 g441r2))
extendRow d442 442 0 "g"
extendRow d443 443 universeMask "Q4CaEimaIKKMZCCCJkIRkKiii0kRWl00uZ7VUiqS1SR6WVUkE0RIqa5Vp3TXKT0Ia21VPbVWRaV0ltg"
extendRow d444 444 0 "g"
extendRow d445 445 0x5a68048a0080006100116db69a4da69040a490087efbfff6fffffffffff7b "QEQC0GxoaCQoUICZBiCQoQzsTGxLGRroXFmFRcaxUXGRJhTGRiFHKhcSUZGIWEwiYdGRCEwjIQ0fKhhAjFRCER8sdEiDx90QhRcfIhaEwhLRxjY0omy24lCTtLMINrK7OakNQxgkYEJA"
extendRow d446 446 0 "g"
extendRow d447 447 0 "g"
extendRow d448 448 0x210210000e381100043f61462db18b2b00e3c03ddffeffff7f73fffffffff "RQYhKEo9YR0aEeqtKI75+5JkppIZ5JL+TkiuS5L+qqWS"
extendRow d449 449 0 "g"

theorem fiveB29 (prev : UpTo Descent 435) : UpTo Descent 450 := span% prev d 435 15


end LeapsInBounds.Proofs.K362Lower16
end

-- FiveB30
section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace LeapsInBounds.Proofs.K362Lower16

extendRow d450 450 0x30010000400400000012180400410000000400001dbfdb3ff6df25b3c17db "QaAjBsoJCjyjCoSqLIiss6ZRKo0iIUyKyFZizpkI6YVIjELVyosQSQpC1JKIKns0pSRJybLKYoTR5pUMK0S7mSkuYgE1DE"
extendRow d451 451 0x5bc5b4d168140b4d029b7ff2dffcb6cb25ffc97fffffffffff7ffffffffff "QCDAsg0C0FoRC0FrHBIECGIFMMQkwogmcECGIFMMQkagWwsgrFsImCiCZgrFsIhYOIOECULQQRSD0fGoIwnEsOECULQQRRQohEQj0h8Lw/kD0fGoIwnEo9IfC8P5BjCI0JEOIGQkJOPKVGGQkYpUYQUQQYCKLMEjHKC0hY"
extendRow d452 452 universeMask "QBAwMoLwRoMhAMoEYsFSBUKBogXwbQToPQXQgcFKBzBggTwXQXoIQbQ8wXIF0G4kLwaIFpwcoFMGBQvBagaBMGyBRBZBAg/BfCrBdHwfoLwzCDBBBfBQgrBZD6CpATmGQXwtJBHBXBSwfwzBcghHwuwtBXGSQUwXwRmAgRaFx4kULCcLR7CowPkGFIgiQxB8KwmwsyIxAichDIIoIg"
extendRow d453 453 0x27f77ff0f86d2fff5fbffef9fffeff7fd7ffedfffffffffffffffffffffff "YAgMC2DECGEgoJAlIH8BUiwL7AT2wawE2UBGIDfApIJsBGw6gJ8DJAqIBPMCpAuCgNsF5gF+gOkDqYJIRByFAbMC9EIDJAxwIxAfsFsCLBxAhJwMkOIEsBDwOyAzEA3FA4IDOgPEH8D1DhAJkFCAxIDTBtAQ6BzBlBnB1BnAwnGsCAJHEB8hJQVmFzoOiEQCEYNQuIAvmFMXDzCaCgoEyBqFQSAwYCCAugQ4kyD8QLMwRxKDURDpQyiQwh7DjCUNw2guQEohIVCpgugSQshxBSBLDIUFosdDSCEOQQECLCyEQmgpBJEIJIYhzCkIFoLREIxqBSREHwtBVIg8gjFzRxxMShokSLFxMSQpQkYSJkEIbMx4gfNSMlEElsJhFkg+FA"
extendRow d454 454 universeMask "QAEAMDGC8AW4gHAEAAj2gBSYkAUIwAlJAIuKACT6AEgIA6iACJ0AQbAPKUAKesARNAGZMASwgCvIAeBAFPwD7IAO1wPLC4gBfQBvKANdAH7FACbLAFfwDolAwwBXiAJXAHZBMAVWgBmcAVrAIKgB+0Ac5AELsAIPoAR8gCTQH9AHGw4gBnMAUdAJygB6EAa/AEZoAa2wGwYA8kAnKALLDkAvsAVRAJcwB9KAEVIAVHAEKwBe8BPwDDwC5IAqSAExwDowCklAKdACEbASYoHJAfEBgQAT5AWQ0BGoCwQATucAszARJgBIkGIgFDB2JFsAnLAMYCQCOEBYRA5A"
extendRow d455 455 0x7fef710bd9ecd101343ffffffffffffff4fffd7ddffffffffffffffffffff "YBAwMALzhI4kOoJBAdBywXQeQJLAxICocbAlsHkF0HaAgNwflBJHIfBEYC8gKBgSRyFwTBYHDBHFoH0FUFjBhBzDaD0EsFxAZSoE8HkFCCcGjCpRkRCCBFD8EsKMF8GEMIEkPQeIOTQ2iwSQ/C6BwQG4040Y6EihZBZw4wxBDCRQinSKwkwQQtDhGVlFhUgIyhlgQgKYMRwSCAkSETsJwhEMyCIgQwjCcSh2jR5VOiSmEIJGNOj0GRbCcIzkPGoVHRBBLCUIxabFSFaERMktRJBEUh8bOQTLJJERKOQw2LIc4opCHFFEMhzMQUUMFhNlYfRYtEQMI"
extendRow d456 456 0x22484049000b208000209029249e4f2482c82093fff757fffbb7fbfcffff "OAQICcGyBANCgyJOKAuILwcjgLECuwYmDaB3BWw8LDqBUgkUCVBIwwgSmApQISBkYFRAJoUBZBowLxAWIEiPHQYICUjMUUDCwQIdGkDFwXwbxyBgw7BAwJ0GUCgQEkCEwoQCyYZMFxaBIzzsxRZAtIPDBDCQTGBMRBEKDxTD4oooNARyhoHwbKEESYQJQwRjjziyys5SmaNVyELsiEGdopkGCiDELsyMxJVKUhhCxOQhCxASKEJGHWSIREamRjEDON2PnRYbgIMCYGwqGgUiTkBEYEyCcKDgRwRiQggUQ6w2UJGOnDyBkQLwVMEKOYZCqBKYUQMBUKM5AYoPIKocgSIKMSUdoELCZhiFoaw7oLoXDRAxDMMxWiILslpwShMphxIkKDhQkzIZmC5DCAsGyglOGIREIKBIE4bQQIEyijIREDhEQMMEDohii3QgpChghBCaoypM5XMJoyZjkJZSWkipHIGgUhs4QIKECRAwRCA4RMymKhJDiyNzRBCRDSEHOiGOGDSnOQ/CBEyFPaPIJU8QUSjhoFIbEBAgTOKEIIRA40QJIjkIUpis1xBBEjOJEo5kQQFCzMhDps407OiBHPCBUj1EEEg"
extendRow d457 457 0x11bea015d0000001040018fff37bdc82010586413fffffffffffbffffffff "KAICApAvAwoBBh8BKnAioD8QC2QFKAhGAkIEcGKAtsGZgL0CgQCNBqYDFAXCDxgWQWoCyJB0EANKAT5ALBAaIBEoD3AnwO7GQYwKyApoDzATZQVwYQVMHcC3B8wVQdxjAQJAK8C2wnA/kDiDiAisOFAZEEYkIpjAoUMDAgUEiBkQFAg0C+QNMOyoC4MGINkAksrAlgvBKQaYcOBiAggIwEIFpARCBCChwSoEQgcgQmC6ExCFoOyGIgRMJWJDxg3DaHnD6GQUDw+gUkBcQKIOIIoKMF5A+gycGCCCUTCxwyVwSw1EIKQsUOMVECgUhR3DQpFHnEKhJBRBgVDJKcgRFiAiFBAdQAgMCSDEDGFQmIATIkBMoBckAURAE6geGAkIVA2oGTB4YBFQMcCsgaQF8cBUQKCBkYCfATyASAkG1DwEEgfEArkApI6A2QMsDigMUCdMwFKgfwEIcVASKAWZR8IEGwesMwtAUUUgFiUDARoBDlB6FioGZQlBSwuNEGCJAKBQsQGZAPyD5SiQYgUwRg1EhsCCBCMQ4gyOciMQhCqYiPaOnRjyWiSUPLMiHaUo8QjEMQQjIlmYtmYwtMvMzXKlizhRpCWJpqkmKhCHWDdCI+JIa"
weigh g458r0 458 0x6192fb3cb2592ed753a5d0c964ba592ed65ba590f97dbfdfafb7efe5fffff "YAQDAngxAI2EQTEAThgCxID/AVQgHSAMiIBwgFSQBfIA0cAiCB+QNQDSlAKigEBASCAjwP8BYnAI3AoGANKwCTmB2wMyAUQ8AhyAbxAcECiAxkA+sApJAEShkBclAarAZaA1IAiBAEfCMBiIBeQJ5QP0VAcSAhoAhLAcyAroBVCB6AdJhRgORgIaDhgRMMCSkBwUD3BUIAlwTiAM5wIQgC0MB4C4DEGgTwE+EQUgAQAgIYMQFoEQA58QAceYAN0IAIcQAhaIANiYAU0QAwCAHRkAGzoAJdQAlSgC2kAEaGACYyAODAFCIAQ9ALGYMoAJgwD2mACvaAEmwBs5g6UB/DwBopgD/kAHLoAJOkAGPMAYsgDGigC+MAU6gB8ZAA3mgB9cG6AEnmACYkD2gB3JgCJwAqSgN0AZsgLQkAKpiAGwMAPAMAaAwAduQB1lAK6wFgJBGEgBAYkAnQRBegHwCAA6wVAfTAIQ"
weigh g458r1 458 0x32eb6030102482020980c879f07b3b8e072981c0ffffff3fefffefb7fffff "IAggJIMQoGw8gZwqIBMg4QLEMYOIMQamFQXHCUaQFpw9HGD6UJmDyEsEI8GqBSQMmGsELER0EDSCcNlCzBaIBZEx6CEFBBkJcPQpGoKuQJQSGFRaHhIaokwk5Qm0hZEQEmdRQSQgXFgsEKAIDAoAxA2BEHQwBuw6IAnoBdkA0kSAsEA7ICvA2oG5QGYUBGoE7AlQKsC+UiBrBCYBJIHpwggZMCGPASaARJAemATLB3AsoH8GkIwZIawGqUIQVQNUDQgKZgE5ApQIDBkQBbsGaAxlAtEA5HFwMCBoFAIYsaYkxQZEB0UFZRJAYkAgIaQCIYxBSJMIC4gGQkQGwJwgcFigzD4EICGBCCBBogeJCiCRBBgociKUICyQsc0eYiHxRhSGsJDwuhwgYhTCJTRaOhUeUfEQmyoQQehTEkCTJFRJSEGxZClGBQSitDUhpkVSUxhYQbK4RGCShsw1hEo"
weigh g458r2 458 0x1c040f118104937198dcee36d3edc47b7df8dfefff7bfdfeffffffffffff "IAEAwJgMQEqEQKBAGyYG6AM/AKcIBmgCpkAnkAtIBpkAMcgKsDqYBrwDclAM8wsglAc8BrnA3QqYGjAUAgApLAfo8BfIBpEA4EDaBMwJcE6AWMD1DUAlhAEjASBQFWgCSMAsSAZSAgkAILA9QGlAThACewDikAJygmwCVkAMJBUJARpg0YKkBAgMCARhQTGBEcCAJAVIkDkJByEg9AzCDCAJYJAUoNhsUAEAwKgEIAjBACEGAfqAUsAyogFiAaJA+QBLoB9kAebAbpgYwFGUBmsBFoBEQPEBciAPxgH8wH2YBoIB6sEA8DSgGMIAioBeMG8MMBVwNUBWEAsQflAIrAZJQtAIMgFEwGrASiAd0CCQBnQHhAfqBTAJ8gdIBRQEeQBNQCIGARLAVJgKZgyYMIBJwcCDokC6YFiBIgIRgKSA3GC5gkNCqHmATMLBIE6BoUJIBOBIWYLAvC4EICgDESEQwQSYcwmKMQhhxBjFJENGlCLOx0NFIJMhEKmaMEkh4gahzyIVEISjodFlCCCbEJoqHXU8shRsTaHIyNHMZElaFsWYSMIIlVDzmOy0MMITMxEUEBJJ4VKESj4SK"
weigh g458r3 458 0x8440002410000000000006400080010000080004150191d8e80af82cbecf "OAQQCWBCBmQ4gDJECAbIDEQFJAyhJAJKBwwSFAmFCaB+wJyDo4FiC5w8wQoPDwNqChAfmBIylDUCugYoPQVmBtDMKEBmUChBCgVTECaPBfGwIKoLMNICZYkHAQCpAaCQipzoLsLysJlDZBBQ6YooNmRSjA2JHBoVDw0JhcLAtDIkOgQiEmIiCyEmIRpCCFI2LicgtBEhIkrlIJIRj1SZ0QgwHQEJkRmiYgiZEZG0CN0LY+kRGb0tnRuVEaV+T3+kbn6hTikabjIbhGJioiePhIGwMUFWYjIKOQhKZGiSJEchTJkdHJmKyCWE2IRSEL2RyFIbKiJ3ILdBGIQykFkWEmeVYF+C4g6EgcgxQRIKaU4hIgohGlIiEyHTR0iHIyGabKPaKRiXZFpNhAqJRn3IiEtDChSEU6q0Jj0MiISQP24CCBQDEC0EQMhA4JDogHSBEQWRoERAswJCZFBIUEKCEcgogdCJgXMKGB4zhcIGAmnDkKFD0HxQIUJRY0TCogGkFogXD4"
mergeRow d458 458 (mergeSafe g458r0 (mergeSafe g458r1 (mergeSafe g458r2 g458r3)))
extendRow d459 459 0x6e825b8fa881005500203f930ddffc22b3bda6421ffffffffffffffffffff "IAQICWC8PoEIRDBAIJQfEByIAvoCQQNkBQgbMFhANaDqAtICMYG0EiC6BsgJKBIh5A8UCqQNMF6GmB6PAnoD2IBEgWoGcDHDSCEFhAogsdwVQRoCrBJBAgSIE5AWw6wVoDEgTR0PoF0D2gUIQigiMIHih4gFNIzCaFjQiUIIKokIEKGgIgEIpClIQ4gShBGRpspBCIioQfVIlRCMmJMQrqQiY8qOQxCIQi1EJWSkYtpIiIdorPJOiSys1SNOIKFCKJWVnRihwgCDAigvDqCARBcQGxQQjASoF4oETDpiIEiCZgWoUwUIEaKYJFBWQGjGogVBkgakDZAyQbVsEZByMYKsyDyBawhD86BDHUwY3BwhKHMEE8FSPMzCAXBIhBiPE0OO7IQKBNixoUCbhdA"
weigh g460r0 460 0x5f77d3bda7ff4bf55ffffffbfbfff7ff7dffeffffffffffffffffffffffff "IAQMCmC8CGgM4RAgEKQHhQawN4kEBAREOgNiA6lC0HDDaBTAQJQEKgSED7LCxQ1bBIUDvBagQQiUfEhAC0ggQMEKUHZAN0MwVILoLwYlCKC0egSTwEGgS3AuQanA3VBtBAg7FoIwTwhAkEPBHBIYeIBQKCKME5wmQYwmEAogRjDMfFA1QuFDmMAQICUC8YgIARAiEBOQGxQeQPIkJECpA6gNqB8UCXZQUQKpiCAeGB1BqwI5QewXIGMEpg4EAZoD6QKGBwgvBjAisHkFpRkCKIFoFsEpAQwIqAlopAUQcwKrCcNMJRkHLDyAjwVQ4VBoFhRIgESExyCKCo6g+GAzGGOxARC4JigpMAEAgKQLwEggDRhEAspAEUQDmUFUAookDKQBlkAUSANogDOFAZsD+wFIgFJAOeUA+iA3wO5A4gEBBQUDdAQDAahQDjwMiAQUDQYBBBAB6IAlBAO5AGGgE6gO8Ap0ETAJtCEGaASSA3QE2Y0BpwHkgFzAhQCVkAMQgMKBNAjsAt8sAl8GqAUEIsBJoAl5AtAhQEOYCCIAaQ4QgdMNBMFBw2YFrDkSQEBAVCAMpAOBgIQ"
weigh g460r1 460 0x6f877abfeec3da775dfffff7effdfe737fffcfeffffffffffffffffffffff "IAEAgJ4LwFUgCchEAy5AGqQAp5QEBAK8JBsQAn5AbIAwaAPCUDHAJswGIgKsA8hQCBQO0BMQHIwGHA8MGxQJRAEyUAnEDOgscKhAAxCAhkAvkARKAayBNAU5ACxwJ8BSkPATxgawEawEcgDkoBfzQCxwVQE8gEqQAkcBEQGLAnMAiaBVAtQIsA1xRsAg44BEimFQicHJwFGJDECqYC2g0MBEwnAyiQiDIUGRQCDAlgvDSBmEQuQEYkdBUJBWQOmBsgTlBKYEMF5QvEwrGMEMIoVC5QlTCZQUR6cSUgRBAgQkEmBQw/BCwWqhKCUEhToTHIJx8FRAYkGEDkkN0UNQ8gUkKhpwUnGBI445mQQJCjFnSEiBZGyhRggY0QPKAIDAqAvBMgKQRAY5ANRDlAqQGMJAvkAuEIgCRoBQFATEFTB0gEBAaxQG3ByhzCLAnGAuwfMDYUBbweIH0DaYCGEAEGgF6QFpARIDkgLkBMRzA/IQgdIGkCIUEcEMCvArIDogFCQDxcMICXGMBLQIkBETICwQFiAXzAlIJwxBsYJnB2OSB4hAgUUeccxEFTBQYMsNCQyIAgCByFgXgq"
mergeRow d460 460 (mergeSafe g460r0 g460r1)
extendRow d461 461 0x7eebfffaa2aa37555dd7ebef7ff800020b0082cb7ffffffffffffffffffff "QCDAvA8BGg0QEZAQkDyBMLDaDsETDZA8iIOwQQ6jQ3ZgjDqDjCsPQiglDsMMLoMQ8Ewih8cUVHoYcJIdDLCpBSoZDkqPBBGMbHwhFQhCUJI0Jx0clFRSCsaj2JEkCaGXCKCUkIM0IxEcgsFBJjIQQRMxDKJGCgiiGYGcQYyHA"
weigh g462r0 462 0x6cfb4bf8794e36170cb7ffedfefbdf64f769a7cafffffffffffffffffffff "YAQDArA8A9GAKmQCSEQFkwGmwCWkBegODA0MIwChwCAlAVqAa8BsMAhKBZAoIBZIAsiAgMMQFEEQHSwdoAg5gG5AbQgDkgvAJawEoQAjCAhIBRwCewJKAViAVBAJMBKMAnEFzAc0CwwCeoAtyB/AQSA/xIgAhCBDCCAd0BNsBTIGMCFDcDqwJjApoAj4kHowEqAWZwJUGowCMQBZDQMqCkCwgWxAg0Dig3CwkBImC4EIUYSBLCYAEAMCyDwAVYYARmQBamAKwLACSzAFWMAZkQFqAQbAGRQB4LAGuQAwsUAjiAHAwBwjAfCAGDsAJ/IAI3oAe4QAYYEQAt0wC7IAU+QAV6wDiCALCAFlwAoywBlZABDaALQgG3ACcsAKqIA7CAFCkAM/AEKQApHMgBN6ACREAS+gMhACGIAXjAGpMAeKIAEOIARMwBI8AUmgbsA0UAQ5AFwQBL0B9kA9wBLCAM+cG6AWYgBuIegIRAXFAyQJUCQwBwBBiAIugLggEAkAj6ASiA4oARcJAPZAKYwFYgCVmAUpgCiAUAL4"
weigh g462r1 462 0x13c0f834823586d04db6f2f9beb81804c759e49bfffffffffffffffffffff "IAQICkDwC+YaQUYPiwQsGbFGAoMJwIKBJD8EZwIUDuwigzEIHSD6AnkAghEC8wsgTkFoPwuIB+gZwLRykBxBJC6AjQcZHBrBWlAnIF0NQtB0QHKBAw5B8IMIApQSIEULQdoJIFqC8OwZipCkBMQJlZQohJQqKDQoPEccwkYjEmBAaYEIFAwCDApA8DhgVkCZhAsSzMNkBUUEzDUXGlDqCcNsWgvFoFiBGgWEGBEKlCpghiCMKMKkBAg+gjBCRwyRwxHcGGglCKEIP8KpR7DQoKMFcKsECFJwpCzBJEChAQCDEkchRDFiBMqYocxDFidIjIYcBLC+ggAEAwKYPACwmYoAsYsBdsOsBuCQGxDyAbsAoMBzFA9oB9wCpFAIDAtIBboBCoB/MNwCIBEBTMBiIAk5AGqwJQgBVoBywEowIxgFewHwwFvAYsCCQDZAqs0BWIBQwRoAmaArIFqA/QP7ANcKASUCmgN8B+IHrA6MBvMB+oBgQLiA+CQIAgBWo4sDzAQ92UE8E0IlBwhQQAksPIH5ASICVApmKYCCYDuDkLjwbIEY"
weigh g462r2 462 0x6086c9700000442081c1f2ed7eb822b8914125dafffffffffffffffffffff "IAICApA8BGKA6GA/iwPhgEGJAtQKiB/AQUBjlAlIBAwFGwkgOUMIDOgKaAUJAOARAssBGGBygMEHQgCOwHAcGKAQCAxQfQFmgboE5AUwM8DKgIcDagPkDmgRkAuoBIwRsGQgDSwIywUoSwF4QJICcgghUDsJBXKwVEBSQooPIImUYxKBWw0KDCBow6ghCZgyxMCeEQTg0DQXFFQaAggQmQxihExEmztSRAhFUxBCKQgTIzmE2IMlIzEo7LFNzGc0hBJhCUziKUqJOXKrLLTIJjIpkiGRjW24lC9hdmgAQAwJQPAAraYAI6BgALFMAe6YHTAGTFACehwAgSJAERQBW0AKnFAEXQB4YRAGCIAbywBdhADGoBmwBZogA/CAEpwBbbBWQAuxAEjAG7MANooAUGQAU9AE5wBaiAE+wDyIDLACnEAKzMAQygF+gFRANSwDUCABZhQBaxABVLAK9Ae8AJtwBfZAIMAucAQBACbYkDeQNkAJyYBrsC2QBHlAGnigGsgBGhACTCQDDMBLMAgwkASoMAXyFkBUgD1mAN4JAVIEIAu4"
mergeRow d462 462 (mergeSafe g462r0 (mergeSafe g462r1 g462r2))
weigh g463r0 463 0x512496f8e42f4a26d267759e7ff8164967145beffffffffffffffffffffff "IAQICmD4KjANyA0DQiIBMQJIGyAlwIkEpR0GqAtQI6DMEiCyB96AqwXsEwRBUwRwKJQUsTDZwkgJ5AVEBEhrAssFUIwblAgQXoLMCHC0XAgIZwigIUNMGIgFkFSAnkB2QFMyERkFxQaWcYxTKQehTdEGkBKMDKCYQDTD7HkEo4spBpgoBFYAQDAnA+AQAgBcEAKUgGGFQG6gDYoBcIAriAasBenAWSAL9AcCA6QHsg2gCjwVsBOwFssBghECIwfwCWlAa0KMB9nAYCAOmQB8mAeSAdUAqjAlwGRBEUCbAQaCMagC4sAtaAxEA3EAL0JAyIDUQAvpAPcDnAQECUgdMLQMUAmYsNDAflBaQBFMGcC2UjDqDCB8MAqwIEDqYDDDgsNnCwIAcAxHg2CIBAgKAPjjAWoGI0cIB4g2hiBAgM8FsExgJ6DECAgvBQQDHcEqA0Q2guEgcEGmBWwLRwIqCsG7FGBqgOsE0MMXByUCMxbCkDbLCaBWgJ6bAvCgKKAiQVoP0QCZBEgawuwtCLGHsInBCiMKiQWsdBK5hIQGEcIoMZBJB6DKmZgm"
weigh g463r1 463 0x90098581102884520436c92f9f8160937e2cbeffffffffffffffffffffff "YAgICoD4EggBKEBMgPIVBUgEQQIoBFQJMGhgMiAmsFEHSCyARCAlIBkQkwVBED8wEcYCxAloLwEUcCYwKrA1GA5oHMC9B2gWQN5gE+wOzBDAx3ASKA3oCSwJrAgCAXQLjA/ICbBCQHiAvQXoCIgXwZQMosCFC4sGRQRSkBCxkIlBcUKoEwoJEB4zSRsEgkGZR7GoIQWFDcIBkGQLwUgCBAK4PgMYwBCoKjQLIoBHoHyBygTwLsCoUDNB4gOsCCwEagSIDkgToCfATKBDAkhEBCEAhGBSgLECCJAxwL7ApkAvIHKAiQEWwVICOUG0BTlApQVQZMDLASjAuMGkBMiAJECcgaQNDAQBAOMCJBcgYMGUCJA4oSKBIdlC8CSgpGQkQC6QHpRNIPywiiDguwzDMFkYwtDhQgQeZIFZAag"
weigh g463r2 463 0x45cc92782010090f01cfe6f3fdf8510926926bf6fffffffffffffffffffff "YAEAQCuD4AdaIAEiEALGPAH5iABWSAHgkAMKgBzsAb2cAaigBtcAI8IAIBMA9KACAyA3oAJDwAh6wAhIEQAm8wDAnAF8IAVFRwBOzAC3ZwcICmgDeoALoIA4kB1wBYxQAkigCfwAqywBF8AfRARTAHvwGfAC+yAwsA50AjwgBKwBSCAO2wBH0A0JAAl/AhQBbcAR1ACEcAZQgEewFPAEAigFgwD5kAcJAawDEMC/PAJuQA9qBxARZAK5QEIQAoIwArkARtDZgGKYHbAc8BBoKIBrMGKArHALiBGAVIAQCApA+AJ8IDBgVBUCIgG2gF8gMKAMHAJxBeUAmcBQIB6QCkICbA4kAW6AJEgPzAwhIAmIkDBAS6C0GBwGEgCzwGgwGcQLoOIFMBFQRoC1AWMAp7AtIBUoBzQEjSAsIAgjAI9AdMCsgFxBkgXwGsIAnwLDHlASKAhQCHoBBwP0DiwHZHICCcHJgMJAOBQSCQLAQAW0E7AkCAXlAWKAtoG4gF7AkQ6NAog2A/BAW"
weigh g463r3 463 0x300025828061205040340a059781a4105000b47f7d7ffffffffffffeffbf "QAgICkD4D8IAvkBQgcjQKIgGiA5oLoOoDxAQUGpQaQIyAQ7cIoNoB3XAloCRAYzB+EQswLcDIUClAuoClA2nAmoDjAusHBAPKAkoDZAqEAtQJ5QxAdsGUEMCUgEtAtkB/DMG6EkBYODEBKkATECDAj0UBDQJkIwIhwuwSsICQcwJYgEJwZMSYGBBogCCisHjBqJMjGBIGgUg"
weigh g463r4 463 0x2000025000826a80000724c34df8b011b7194127ff7fffffffbfffffeffff "YAAQAEAuA+AAVzogAB//EAAVLyAAhuBUABXCoAAwTaAAebiAC5CAAZm8ABn6QBXxgJqAA2gwAE+ogAE8jAAZXKAB/mgANH6AAKQGUABAzBIABiSiQAv+wAHL5AAIqMcADUqgAECrAAuTMABj/EAATaKAAQNiAAsxwAG0rAC7aAAVM8ABJjwAFAYwDcMADDnAAmPQAG/tAAgyoABPYQAMriADK6AAdBiAAaB6AAQRJAAFXAIAAbu8ADe2gA/NAEqIADEjAAJZkQACD3AAU7cABiIoABNSwAEOUgAEzJAAmSwAOE8ADubACkpwAJ4jAB4IMABc3AB+uIAAtKQAQwMAE15gAXMGAA1CEAARpBgFugDtQAJHTADtEACZswAEgawAUoGADrYgAFG6AAyNwAKdAXAAvsFAC7LAFKjAAMJAsAOShgAFoQEMCSBGHGGjSCAigimgkh8hiyoKwmjTo6D1yoKQolMERLcxSRQoSx7FkMhDGRKOVIZHoIMbCBAoQeMGRyEMZHIahLcQUos8gs0xCiCGRUaYrKQyKYhBAtATDJg"
weigh g463r5 463 0x11000002000000000000000020008000000000000000020000000002001 "KNBWBKEqNQgiKpCVmokqVJJkKQgRKJ0ogjK0I7UhElSborIQhCiCj06jAYA+YymNYiiKQlHSbTpEdMgRbnp2dNtCHt2ZqNbQpptlZU2kKiI5FkhWMhIHYPkMY8ghIqImi2ZyomnMXSbWFUZpZypkKIZFLIcsuQhSItMoxjEaKjIlCko5OWZLuoCLhFGhsHgEoajDTDiI6Zjj7EhpEEHKjbZmlLTNMyNGNIxBFInKIzIkqcpiSEEKJTnIrQlEIZEjqYqFSqECCIINNA"
mergeRow d463 463 (mergeSafe g463r0 (mergeSafe g463r1 (mergeSafe g463r2 (mergeSafe g463r3 (mergeSafe g463r4 g463r5)))))
weigh g464r0 464 0xc968bc575516c300c3eb7478dfce8f17e184e07fffffffffffffffffffff "KAIDArg+B8QBPEAxEBKgPYRATRgHCwIMCUwFFBswUlAXMagEpAow7AoMHsYzJQLY4NUYC6gL8CKUC/AxCQP8CsyEAgIBCoHEDLBigEBBrGMCHAWxBcC8UDCgLyAQ6A9sDJOLAlw4gJ8HEDbAlsDqwnB3AtQvKwicEA4HIoSwflAgECqDSRAeiAXFAiIpDiQ0g2wRsCGC4xAsHBaBUBAYEICUD4aQJiAihI0JkCRjI8OEUNMJlE0lCabGEoTGDhMYVMQYQLCjKIUZEoVFxbCUJVEISULsIJIjUJDBxRDLCkRCMdESkKcQKIESTiHEUY4jMQolZSnKJOCooJzgiAjg+KIGEIjjSEOYazzM0ogXMjy9s+0nEjiyCBMhSzCTRB0jEEoTEkSEslFFoqTIPImhREpUjTnZoh4jI0VkpDUkKYlCCAV0E2GWNYEQCMD4JDB6CQ0SQYYaw3EM8IsSUK0xKRhEQhMODh8KFEwkIGSiRUIuQSUdFoYgowhLGQkEgkYSXOJoVCHEtxhxJpEOKQzE0khCIospimViEcwJoMTsgOBA"
weigh g464r1 464 0xa06539d00e3e830042e77178dffc2fdff1a4e6fffdffffffffffffffffff "YAgMCoD4DYQBCkAUZgEsNBoQDOQEqAbCBXAT8PsDLBKwKZQEGwEbAlQRwM5gayMDwOAnwKRQ5BWgJZgJcBPCQEFBscC0gEugKcBMwKKA3oFbApwE9GMDXAzkAhQFigE8QHpAUCwUwQoFEBNQT0wJUGPA1wOU0HlpiAYhgPsPzGEIMoGLBIwbHBVDMIECw8FcaYFECeFxQOQiDMQAggKQPgREHCAwgVjQ8SIUEMpAVsEJQ0QIzCwchQNsK0UKwsJFwicUgih8IwwgxCkNsIRcLQigrBCQ+g0g6gyw3CZpTvGQUkFRMOoEsJI6PGHCAoaERBB0IEPF0NNLZB4hnKYJHHs6ONQbEjTjSEOmdA"
mergeRow d464 464 (mergeSafe g464r0 g464r1)

theorem fiveB30 (prev : UpTo Descent 450) : UpTo Descent 465 := span% prev d 450 15


end LeapsInBounds.Proofs.K362Lower16
end

-- FiveB31
section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace LeapsInBounds.Proofs.K362Lower16

weigh g465r0 465 0x4c205fc654079a91787ff73b0fff06d1fbfa6f7ffffffffffffffffffffff "YBAgKYEIEhAIpBiBSEQKpATFBxCiBhAkweMCOgeQiUIIbAooFaBWgcwbBECLBEgRmBlBewsKBQgaEC5AXoJsCGwfQIMMMLw3CqCkF0EyEQxBhaAkQTQYoCcQGJgRoCpCZQ7AylDEOIMMCGgmJCaCcokcMBIQIUcsYbDZwhIghLEnSIUQQEpgTgAQAwKgEIALEEAE8kBYgShEAJiEACxxQAmywBzcArsAeIwAjCgewAj0UAZUgC7sAJHQCzQBkgUBjAEEoAQ0YAXlAHqIAeJACBQoA16AFMEAIkYAaogBUMATpAGPIAdNAGkwG+wFHACnMBoIA7MAcoQDzAOPAfyAHeIAbqwNLAHTmACI6AHPQBHhQD6wFhAP3AVSANJAHqwBe7AJnAK1AosAdhMcByoApMAS2EQgQCMQB4GAZRACCIAJCEAOeIC8CnAMSgdCQNZwE0gC2MCogD8QbAyEA"
weigh g465r1 465 0x41b09f7025838742597ff49ffffe4201eff27efffffffffffffffffffffff "YAEAMCmBCACAQgALFoAILBEAJbkAGVlACQbAMTACKkAIoMAliACN5gC3wBhkA+jAFiIAo6ACGsAd0gCnwBwY4AJpQECgBoxgBHECqwCaCgSoAhBABiZAdIARSwAp7ACIqAKPAG6wBRzACDUAeEgC4wDUwDwMGCA8QCiIAJ4wB0sAnqAGEsAp8AZOYATkwBpZQBKcAjpABjsA1MAfMwD+QDzQCVIA/0AlUARicAgyAPtAIgJAgDADMkALgYC0iIAVcUJiQC1oAtcHEHggAtwgBDID8UBeQBLQAQDAsgQgJhAGKQDygCHhEDwQAy5QHhCqALPAUcQwCRIBTQEMUCBETwICAKfJAIYgCNMBpwKQ4ByQE+gIxgJLA2QG2KAI+gNBARkDSD6AcKB0gHrAMJARrGwGJAcUDEgGVKgKqAY8DegOcBWQDUIDbASDAbhgKiAb0BwlBUgEhAfiAdKATbAV8GpAfQwJBxAR7AmiQJQkDMJBAcC1DAkE0EyCiAiQKjBYcGZQZsFLDzAqMErBi"
weigh g465r2 465 0x422c3e410622e2201676771e4fec224beb047d7ffffffffffffffffffffff "IAQMC0BCDxAuQDMgyEQQkBeQsCTDSDMOQIDBYhsUYFJASoC0gZwWoFA8DxBIIJCKFwRDBpAJpgwgrBg8FcDewIkGKBlLC+QNQLCGQfwQoPzMPmCqcF5SwVQSQSokfAgMbBGwN8LiAyxokWchQi8LCATTMEzcghIkKQWipCIacbD8JxwLDHFhsQAgwLAEYSYNBEFBAREUWwnBdDjHIHkNFFQjDEShUXHoLkGDhAkNQUIRBkKMgTiEQfBDGoFMRBCwpDkclLCbMhaBTGQmgbMVCJgQIJQsUTDkRCKCkEhTECYg6LGsQSFVKQtwqi02cKRKESMRZj5hJXMjIpIAQDAqAQgFKQAjRACUoEQRAeJACekAwwCcsBpwCZQEUwDIICpAwFARSAUkBsIB2QJ0DowFIwMgXTAJbAJkKAURgFkQSgF0gHlAUUDKgN8B/QH+wjAIbDSAe8Ao8DAcHkOwCooHcErAepgE8lAZhSQHzAIDAcyAhwLUDqUBFsCWIAXKA8QcBlkCqAjoCVDbAZrChw1GTMJQMRZQLpgLaHlEQIwMgLpAwBTDI"
weigh g465r3 465 0x70611ef0201a9204004ff5e90ffc8a01bf81017fffeffffffffffffffffff "MAggKgEYYYEgRCRA2QMTQgg7C8MMYgzHCA4g/UErHILjwYRyCZis0IChiGEFEDBcIIGUE0IkFwnDyD8yHoFzDM8UkQERg0hscUIMKpxsIpoPSoIxcKChwkSLyEFSuYIoOjTQmkcjOhRjNwo2GCBnGAkFgRAIAEIJCA0EwmQMFCcUhE8LMcx4oPSRSDLCg8Js5wgwmMDAg6FosJRaC1ZHCiccxEP5RRZzMLGckSgwdsEkxyosQFRJCtHIiEKdSpK0UoCJYEICYBCC5AgQwTCxAyQRCDFRsIsaxRkQMxsejTIVEDwkjnIh0WKEo5BZBKEo09oMSxbUMTVFxuxMeyxUJKQcY4g1kMiofElCEcJJEBhIwsIOJxEiKEDnJQMrWAQICsBCAhEAkkCaBAEQK5AKggCBAswILBegIMGhR6BfCCBzBLAjILEEjhc6BaYCLB6g5BwKBSgUiAWoG6BhApwsgjCMF5AZwhOgL8IoTBaQOR0GJQRwKZgWIPwWFD0XDMGqAmIhAVQowSRJx6Hw+POYJkMTNoIkBsQMmOzQtUNBIax6zgyLjgdgQkRmQRIRlI1ZK2dUlVpUlQ7SZmGGm1IiFdLVtdNU00JRm6YU4Rnjoq0OTibgS5o"
weigh g465r4 465 0x40a2d84000020008000032cb4efe1b25af00002edffffffffffffffffffff "YIQTgQhhAoQoTChEUYUKMQhEQUto6SFIURBEUYUQUMFChQtRDER7PKQZLKxAwaKFI7PFFQBAgKoEIaQEJA6gfhECEQCiUEMKIClApQ6w8gIRhcNoEqAjIH6BVIhcIjgdsFAkNwTigTIHxATkBug4gYwtCSAswVwVkBlDc0G0HECAgsglFIPQYwYIHJAUmoEkFhQ9BJBBBAgkQVBBFQbscIacMjCiTiQuxaCCBJCQkcyQ9FiwQMhQywTMeDMNA"
mergeRow d465 465 (mergeSafe g465r0 (mergeSafe g465r1 (mergeSafe g465r2 (mergeSafe g465r3 g465r4))))
extendRow d466 466 0x792375bf2ceeb72060122bff5f7f9721457ac8abbffffffffffffffffffff "YCCAlg8BCgWkMQPkDKBOLBMgqQFJAoQFyBSIBJNSCMPlEIRDMGiDsrCBjoNQkUMw2h4UHoEhAgQFiFo8FEcgYoJMVPC0PoYxcNoNmDQsEUMobBCQEUIMQjoMxiPCYWIIK3GnMUMqhpAgYoQGuBzYAAQADAmg8AAt8IADIiQABs4EAAtokAAbmCAAq7iwACOkIAArKBAADMbkAAK52QAAxnqAAIpyIAATjbAAdX0ABJTQAEP0QABF0sAB1IQAELXAAJJigAERPAASzyAAeckABzKCQAGVQYABCroABrCBQAB87oADlvAAZK7AAUDhAAP0iAASwqAAScEABbGQAHxOgBusABruwAFRQwAG6ZAASLxAAGTIwAGqUUAAjDyAAe4KAAQsRAACC1mAAf+MAEvkABUqQAOapQAHtPAArSoAD7UgAFSsgAGxugA0YQABb4jQAXYhAAFtpgASwQAJd6ADd5AAKmiAAlJmADGo0AVegAWAIADFcQAYwUACKuwASAMACh1AAtqwAIboOAAmC"
extendRow d467 467 universeMask "QAgQBHgYAJyAowKhQbQIaAiHApoCnApMG5AZICYgKUCPAoICLAgQJRgYwIKAisCfAgwLKAlwIcCUwJ6ApQKgkD5DqD8CIgIEPQICBlBHBVBWg7ArQQwvBTA2QWMH8FUCIgRw7BbBlAQSDRARICPBBBpBDBggdQ1B8w5A2Q9BPBJApQRoPwVwRwWoH0FMHiB9BigYQJYkFceh06BWg+gjcXOwX2hMGVMECBMhXGxcEZkhUdGREWhMRTJBklLBpOh0XETJRUiHxSFYwxB5BpAkh4gaQcFhiCZiA"
extendRow d468 468 0xbafff72299afc000a29e7dffffefb7fffffffffffffffffffffff "YBAgLIF4HaC0FhgdMCEIBVMgRMGxAyyIFENIJoCyUIoCZAvFAnMCAgLqApEAkCgTMOsPsGMKQawRsFcsG0EsH0YQNQmx8HUPwkYSwnBVBJOQFRAZQ1DMPQZQ8gZRkMQboSgIaB/CbAqiQ6xUJIECBCcKzCBCBEyoVBCIHTo7CMaQfQITFZymlEmGBMCGBjKYsgglq2YlqyXYJUaiW6dS5NJ3IkiEpXaSRiJSURWUqWyiUSkKiEpoVml0ZCZpIKaRYm7g"
extendRow d469 469 universeMask "QAQEA0gXQPBAEMgH4wCCkAZxQEMQDwgH5AcqBMQEyAqwnAQCARyAb6AIsQBnEAIKwnARyAQCAIsgG+gOUB4IB4DgOqAdcDZAdaA1xUC6wEDA6wOaAeMBWwHiwHXFQHWgLsDZA1kA1kA1oBewK8DDArsBcQK8BAMDnAVsBAoB4wOsB4oCugK8DCgEBArwFwgGKQDAKAkICRBegI6AjpIe3D0IwJaB0QCOgI6HpIBRiAKpgIKBKwjB1cCWg8IBKgIKAxkBCcJECRAsgsEAsgs"
weigh g470r0 470 0xa279a10e0f15024544f2697f9e0f6733cbe4feffffffffffffffffffffff "YCCAqgXARlNBOxRQWw8wRmEIECOQJIEMEck0NtkGlBHCSFIJwuYIwkhUFgwSw3DENsagmh0VC0LoFkjDKC7BBDiIYYgugjBOwSIrFwhNGosJlDCBAQKkBOJFkKhCOIEMxWh6EkYgKGKYIMkaxBxKkIC6PKYho84AQDAtAXAF4UFECGIAKrAaDAJsYAiRBBgCLQHRAnQEnBywSwFowEIUApcBGoB1QPpQdQ4gOhAHAPBNAnwEiwCHwF1A1oB8QCXwFSwP0CIwErATUBhMBtQPECXAsoBCEBQgEQwYQN7BjAXrAJHAW0BZwNyAUZQPEcgCmzwPycBDIC9AXgkBFEASqAzigODD5wMqBiQDoIAvEAiIGZgyQH7AmnFIFJAOw4jAwQXnCYVBcJB2EgJgkEoK4"
weigh g470r1 470 0x80000325420825dcf1b59ecfbffffffffffffffffffffff "QAgQC6BcARRRcEQgQQF5QXwfIHJgLyBuwK8HTYkBBQKbAvQUwLDGQITAQKAhwKY8CPAuQM7B9BnDyC0BCw7ApoFUD0wMkCbARrBCgJkiZA2gIcagQQPCA1oGbBnARcCJAroDzBkgJSAwQSIFsHcDwYCIJAoEBIQLIHIksHBAIggEAgCfBYcF5wdk0QIkB0QNGHlBmVILFBkh/RASlEkCBg4CQE4"
mergeRow d470 470 (mergeSafe g470r0 g470r1)
extendRow d471 471 universeMask "RQI4+pu5q7kkqSaSqrk5IipJKqrlkjKmr5KiJKqa+viKqSqkmrlqTuSSqkg"
extendRow d472 472 universeMask "QwCiEXZXa4h2dEd0/ldld5FReLdnRHdP54yZEd0RVRkT00d2V3k5VRXdE9GRFVNE/5P00ZE4"
extendRow d473 473 universeMask "QZAhj0MjBY0VFUJRzTTtTTRAkWExUVTQYnNNOJU00Q0MRzTRDU004o00QJU007RsVFUQVFU4pUOdhHl4L+XhF2"
extendRow d474 474 universeMask "QRAphKaMIIIQiIt2YjbIqJVNyVVCyCCEIiLdiIyKoiJVIhmiVSaQgjbIqJVNyVVFoiJVIhmiVSaRt3T3ZE00EkEpoMJoSQ"
extendRow d475 475 universeMask "QoCgPaZkSZpjFVL0ZESfpUT00kZpjF0lWFIrVPSilVKpkRLVvTVbpJelTikktb16Sr6+"
extendRow d476 476 universeMask "QCCAxjx7HmCbCZhzHMUJFINQzDSDJguwuxSDkLQ4gszx0JIJRxxzHMUJFINQzDSDLMEhAkagxC0MILMYcOw7CiDKDIgLsLsUg5C0OILM8dCSCUcQagxC0MILMYcOw7CiDKDJTwhGobCCDUNQsg2g2GDkOOOQ6FxbSQKjkOhcW0kMGRjIiAZu"
extendRow d477 477 universeMask "QEMDGPCIlseYIDxiGTRkadMIsUhs8ZGkFxkZJNRwgPGoXPFxgVFihaGTRccxYgVcSjzx8QdMexiGTxkYQVGxty2Qahc0ZHMUIF8WjSxsSQbGxUk9oVcUjzx0QVBJPKOb2hJECOJbUiEkQ45G"
extendRow d478 478 universeMask "QwCsGG2Fd2nZ2292nZP/4V3adhR2K3adp2I/652292nZP/73adp2I/65P///rkY"
extendRow d479 479 universeMask "KJAkgvVUlVDFVJVT+vhVVSVUHlVJVQz6+MVUlVP6+1VJVQz6+/r7+vgBAIC4EgCYhIAhAkLIBwQFhAWiAWUBYwFhD4sBnQGPAZiAS0D5AQEC+gETAmQ0gGfAswPAoAiQkGKA8wKMBEIAgUBOQGVIJAghQBCQFDARqApQGrATsCSLAkQHLAyoBEQGbARAwBUQGZAbCAYUBYQMDBjAQ0MIAlcBpQGgwGNAW0BjID5AZ8BYyDAG1DiA2QHHAVxAGAwHPAnQOJAFfBqwGvAcYVAiBICGgkcG6A/BIPhkBNiQUoDeEgOQJBgQBODkFgEMCwEmEjiQggwmhMkTCIsahCPFwpSES2hkRFChQkShMJ2yQsKIFB8IRiNPCVDAmySxIwscQdCmsQxs0IMK8iCXHwkLCFss5DoUhcbEsTC7HXSM1aHDS1ECUEVQKyc4koJBYEgwBAgKoSBYEgyJBQwlBOgIUChERwsKTwfoCtBtFR7MwRQIosCEJEILwzAnoHSD8CGJCAUEQcQeoDAhQ0Jwug1BqNBLNApICBJB1AjkAosbAjkBtBSgJsEMPyDAesGiBqQTDaJAvQfsFcCBMgQw2QJQcIGY8cJDgkPoUQrCKCYQGBsLBsJIcxg0cEh4Sg"

theorem fiveB31 (prev : UpTo Descent 465) : UpTo Descent 480 := span% prev d 465 15


end LeapsInBounds.Proofs.K362Lower16
end

-- FiveB32
section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace LeapsInBounds.Proofs.K362Lower16

extendRow d480 480 universeMask "QCCA1hIMiRwkICA0wrCkIsPxcYJGIMwpC7D0ZEoIwrEIKQkLDYgLsMQvCzBFERQgJhIWwlDEKMNRsaICDCsIxcJoJiwgg3C0LMEM86CEKxCCcNECMLRzDUZGiB7CsbNC6CiEIbC0QgpCkQwtHxcJIMnFRQ4iKhQ4UhaIYRPYJGY6MmY1xIQERkwLmGmHGIQpA"
weigh g481r0 481 0x47fffffffffffffffffffffffffffffffffffffffffffffffffffffffffff "IAQQDEEg+EgTiQQsJMNwUwSQTiRbDLBHBTBfD6BnBHBcgUQVQTCgTiQQsIsOQVQSQTiR4VDrBDBLBXBMKBagVoFsFEGEFgoYwywRwUwXw+gZQRwXoFEFUExA6wQQSQWQTCgWoFiBbBPBfBYwVwQQfoFkE0FSBigeIEcFkFEFxijwwgyIECA1NCqIQPED1ApDU0KohA8QO0ND5AzhFygIEDUC0YwqwrCsKxwwKsKwrCscgtC8LILwvC4TGMKsKwrCscJGBUKsKwrCscKBEhaBFFxcWNCrCsKwrHILQvCyC8LwuQKsKwrCscKBEhaBFFxcWwtC8LILwvC6BEhaBFFxcWFQhUIJVQwIVCCVUiJIlVQJwhUIJVSIkiVVCyJIlVQBAwJoMA0wbweQLQ1MMQVwUMCSgboKxcPhYEbBzBzAoChoVEsGUCVAqiwKSBIgQwawhFDTtwXwZsHMXAjoIxMNkBAwbQbQJwsCqgToPQXSQ2wICAgGAlkAhBkFDCENjQkgoYSjIIzxo4NBoKoImMh6CksowURA0GsTID0Mg"
weigh g481r1 481 0x3a4721b1c9fdfe1b7fbfcf67f7f9ffffff7fffffe3f7fbfdffffffbffffff "YCEAshIUEhQkKsJNwvC0PjAk3C8LQ+gUwQsZceKFiQmwoxUIQrD4kJhUKMVCEKw+KCiSBBDMIwuNCjEQtCkOoFcPsVEwmQKMRC0KQ6KCiIgQw9CMIsFcPsVEwmgoiIEMPQjCIVMhgkhzIYYUQeESBJnaHGGkHjhpB44gSIFSghQsGoJIm72mMkab2kMibvaQIdpimk4+RpvaQnaYppObaRGk4IImMj4bjIJISj4J4"
mergeRow d481 481 (mergeSafe g481r0 g481r1)
extendRow d482 482 universeMask "YIgJASMJKJMcpTzstSiSsREM1SLU6NSiSnMUREMlTHMEilPOy1KcrMj1qkJMxEQy3KQyMYREMtynMzoVIIJFI5DIwxDihIowwKjDChIoAEAICqEgCnCQBE4kAvJwDAlAEzQBWzAE0wB3UA5QkB+sA18AQqwBX8AILwBdaACHMAbZAF8oA3iAPUKAEAnANuUAWXAFJsAxsAeXAEfnAMgEgBFRQBFkA/LAFOwAgvAFWnAe7AEDIAUTAEmwAhQwBBYoAScwBMUASMwDLwAgBAETIAadALhAHVIAScgBMhABPUASawBKMAfdALmcASiwBDKAHjwDkwBuLAFBsAcHAEEwBPKAGBIAS4gBdiAFlwBZ8AbkwBDgVAJwQASIOAbxABBpADZEAIACoAghAC6kAPqQBzDgBD5ACaA"
extendRow d483 483 universeMask "QBAgLQbDgUBtBvBcgawcQXCgRoHECBAgIF0G8F7CkEMFCBBBLBYFQaQZQISBvBVBaGA4YHMHECAgZQfQVmBGYNwUwsgTQlBiKDqBhB9B+gawUQXMFsOQTIEsEUEDBjB3BWgbwewWGDpgRQxCaBbBbBIwTw9DqD0PwXMKQ7BKgUwrBegiExASHVHMxRILRQgSUNDzg"
extendRow d484 484 universeMask "IAQICyGwfDQXiAjCCBvAiQRigWsMw4gcweQZME0EMKMGEPDgQiA/BkgcQTw8UGYaBpBAgIsFEEQsPIF6BfBLDkG4oHrDUGqBPAgw+wKUHcESCaBuQFkLoHsH8eWYKINIFsGUHUErB7BZHsHMGKHIFyBhAhQ3DxIRCxY0EwgKIJoKAqElKwohqFsKiwmQLMWLEhJAIICyGwQDRogJw0gQQlECgkwzBCgzDMcwrcyHw7Do4YICsNoEEJTlDYSCQgLwwgxD0LFFmBAg8zoJCgmwzBEg1DMewvcqGw9D5AtDCDUOwsUWYESDzPwgxkfIgVwzEoMIa1EwmgQbIPEEjgkKGoYzghmCQoYhrKPMxQ9ABAIC4Gw6NAY4gCjAcaAJDA8wCYigUMC/AQ6AI5Ab8BTMAn0BksBpwP0DGOAISIAekCYgHhAR8AgJQE2EgN4gB6QJiAc0BdQE2UCiYBQEAJjBNAUAszAVMHaAInAiQCCMDJA9MB/mAUsBNoAhvAJEUImAIchyAxwMSAIewGRAdUDqgOMHcCqgEKQAkUHsDRAoICNATZQESgGMLARZQK40MFAjsqA7FEgnAjlBowXoGpzCQYICIgIrBiHRIYA1DA8Egi"
weigh g485r0 485 0x3df3f9ffffffffffffbff7fffffffffffffffffffffffbfffffffffffffff "QAEAMDQEgBiwkBqiQBZpABYBwBNSAENoAfDAH4IARWLAPygBSSACCcAIeoA4aAFLQDuRqAGXQBtMAQXBgJAFmEAFYnAE6oARAgB8sAfqgBFRABNoSAbBwBJiAGIIAIHQAgGgBIxAFwYARHAFhsA38AUFAP2gSiwBAyAFGoAILwAiCgDhoAaDAPOwBk8AbDAELQToARygBg6ACB0AIBoASQQBgmAERQBCTAN7AFGwBAqBQgBFMAWywD3QBUkASNB7ANVAFjsAXBAEtQBQiAV8eQCqPAUEAiBQPowCpAdBQCRIBuQH8wF6EAIZQUBUH8B1lAJKgHJAdTAYo4BeSsB/DgLpAPAIgIZQUA"
weigh g485r1 485 0x677ffffeffdffeb7fffffbff7fffdffffffffffffbffffffffffffbffffff "YAEAMDAEgBSISAFpEALycAUwgBaqACGEAf0gBBIsAZ4gBlSAHQwBzyAWKAY8AYfANsgBiMAYfAfgoASaQAVgcASUgBfSACQUAISoA1ZABpISAZZwBZiANugAibAG9IBbEAXpgBR8AYgwBt6AEJDQBdKAG5IAI8QB7KA4oAINQBZLAGDQBjUAViwBESAGRoAIWwBcqAEOEOYAZeQAVfAJvAEQkAKzALvAI4gBi8AUXAPrA8QBNsAdOgFHAObAIbAM2UAYgYAvwsBRQCQlAMaJCzAXUBdFALUgNxAEyEALBQP4VAQMAnxQCpIBLkAmjgCMwEmwI4WFBIBTA2AVoBAwJ4SBOEgyQEBwREDkG6B2LBwQEkCIgTMDAU0EYkNkDpwRkDsG6BuQLhkE5AIkG6BoKAlQbMIxMGiCosGpARQIaBOwMhXBKgRkAgwbIHQoCVBqwsgZoLIC7B0QMw+hpgZoP0cGwwhhJQsITFoJoJysPBEJhqxaCyCczDw4MkIEgmEhgRCoJRo"
mergeRow d485 485 (mergeSafe g485r0 g485r1)
extendRow d486 486 universeMask "QEMCuPHIdCRR0JIJHGoaQcQcQIIICjyIkQjVMlVR7OiRs8aceh5B5B5BiGAiFxcWglFwkhaCRAkxUJIJCjEMj1OhlRlok8kVLPKxcVFoJRUJIWgkQJMXCSCRzzzs7OUqLLOQsqK"
extendRow d487 487 0x208128fffffffedb6db7ffffffffffffffefbfffedb6db7fbefffff7dfffb "QEICsPCowKmFMQxBjMU0JOyMiCiHR1M8XFxMKCBDFMUZMQzAjNESoyLMYITIQwiJIzs6CiFxcSyR0dUKHLNMhCNEGCMqMwgYNRpBqGkCKdsanaCIIRBCoplTEAmKQQhAoqVCTIxDCDA"
extendRow d488 488 0 "g"
extendRow d489 489 universeMask "IBDArhI5h4TDExQhGihDCDCEIRiIURFySRscEQrElCMLAjHQighKghKU7CUIsgocxjFwjFtWx0kyCUSUfCKCEiCM5bCEelFiBdRGhLFRcSwhGxVRDLFRYpso6dozKKICdomjCkOMyAWIBAwMASAwmAkBMOwKBQfwZCgITBuwcweQdIIIjAjxsSgZwfBEOwKBQfwZAjBpBygzB6gRQelCUEiB5BkghKKAhMG7B1B7B2ggiMCPGxKBlB6UGkHCDUHyBDB4UJQSIHkGaCEokLwvUPQeoEUCIgogVoKIbCCDSC8JAgFxSCCJCaRyx4JhcUh6NCgkkeLNoeyiRAIBANhACDAyBIFZgVBMMw0UOwsKD7DbBHBBDqExJAQRMqD0EIRCkEBQ7CwIw1CiBBCKCMOlCEWglBChkIig+w6wRQQQ6hMxA9LGoPQQlD0cgQwgglDpR0IIIQRodGiFUNoTDkqDMpctQ0yIoIRic/dCBSQJhKEXcSJLKLPaWlEiFhmaDCa"
extendRow d490 490 0x400000008840020a0000182000040000000004003f5 "QwGIKiohCkKot8rkIrWECpkKSH2irWJ05KILXZGyIqlJVIlZ6WdjikQgiQ"
weigh g491r0 491 0x7fffffffffffffbdfffffffffffffffffffffffffbfdeffffffffffffffff "YAQDAwhIE4kDyJAXggAmsBbIAmJQHJAQIoBJoBAQCBQGmgETBrA+sBDwC4QCDMD4LAb4gAmkBSIAixQHHAQwkHYVAILFwFqwC1wtAmFAJ0wPEE6BiUB/CwEugExAKFAdCArQIcBDsBOwCpwCEsDqQB5TwFkwDAwUwdFAJcwO0KIFpQHUQAtM0CigDTwMpAgxcBbQLsC+QD7BPA0EDwWAiILFCCEICmUkFkCwJC0wIQkhqBmYFECxiA5HmB5AtoFgKRoNgmAIDArBsH4kBNiAEjAhIBMlBjA6igigLMDbAVCwEEgNiAzwE1AQDBmLA+CAZQZIDUUCRA7CWFQPkBDQmwKUCDKUGjBRAnIaUBNwPIoMoFMDlARSNASsEMC2gIUBTQMDAlEAQsCPB6wFLBNBEUCewIDAsFA8wYMXBCwFbCENmAqFGoNQ5ARQcBMZwQIJmUaCsF0kHIgFkNhFQWigNIHYGw"
weigh g491r1 491 0xd0623bbe9feff7f9fbfefa7fbffffff7fdffffff7fbfbff7ffffffffffff "QBAwMwbKJB2IB7BggalD0FwoKIEEHkGiBLBZLoE8ChBgwU4oHogHsGaBqUEMFQkIhUGUFkNsCDCEcUGrD8MoOFB7BCKCSBBAgwaIEkFdsFMCbBmwVEBlBZDTAhQjHFBww7DKDpQdwRMFsXBKgKUERwSw/UWQLXBKGhSCpRiaGGCEJGEMUCIcmhhh8ImIxeYRwQxAkKggZIMmSHBA"
mergeRow d491 491 (mergeSafe g491r0 g491r1)
extendRow d492 492 0x466271b3da7dfe9f7dbfcf69f7fffffffffff7ffe9f7dbffffbfffbfdffff "IAQICcEgfiQfiQVGBJD6DrDRQUQ6MB9DiCsZBMw5CrBfBrGCgVGD8EiDrBQUNQ6JGBUEjB5BTAgnBxAllAklB0NBNDiGQrB8w5GMGsF8KkAgsFMHkEhwJcHBQdFAksKQjCiCMIwigJZAJZQJZAJY8EIsEJwwgwYKEOJDYIQwgwY5AoUNiQQEBAAIDAlhsCaJAhGAmQM6AnsDQUHsDANAsoCmUKQqwFnAmwfigEOYCHAhIF7AkFBbA+h4BRsE0DNHwXmAhwLpQEoUBUjQ3ApIOwJEEbAokAQUBaFA/sC3AuQNhwN0HxQFCUDqwugbIE8CQwLpAMRAYQFuQBSDwOZkwUoNnBQg6w4wYguDyBYQWYF44OEAwixgVB2QIg2CgIwcBJBI5jRCKxRRI0XayRTOEDmETIjElFB8S1ETHEzBcVaJxbOKEMRU5zRI06ZhhBgYixC5iAuQggYZGCmRBdBtEg"
weigh g493r0 493 0x2be66bf5fedf7ebfdbefffff7ffffffffffffffffbfdbffffefffffffffff "YAQCAshsBLiQM5ACbMBoIMnAdEBuigFqwFcwCQTwKUBAoDLAmQCSMBqwI8CoJAIcQAgjAJeJwGKIAsBcBbQCKMBeoCuQCMwCTMByHBcKASrAZMBAIFcDTAQkBwoCHAW0AnZAPJAPEAhjAQEE8B+EA9MBBoBQQCOmDUBusD7AhQGmgEFApoGbAjoAjcBooBZICDAZ8B3lA/DAO40DEUBkkHGBsgcnCogNhsDmQHRhKBocDCgWiQEyGzBIGphoeEAECAoBI4kCQJAhEAqsC2JDkHo0XCCBogRwXIC9AmwXEDooEpAYMHQkHsF4gNhcEMGDBhBGIaDsMGAnQ2OCiB1C0IwICAvQJsFpBMUwVQIDDsFYgPME5gfQIjBPBDApkAhICocFMGSCEZBAEGNGlEEMICwkUKCQXChCCAYiRZwVIEAYiB6EJBMUCEJIg"
weigh g493r1 493 0x580b9191fbffff7b3fbfc7cbf9ffffffbfffffffe7fbf7ffffffffffdffff "IAEAgKwbARgkBnEAsMAkYkG8B3igasBkQLqARqAckBboB3QF7AwMNQG2KAyEAtsDGgF2cBzQbB8BgwJRAFbAIAQBOMCagG3AJMYAo0FooF7AZ7AVjARSATUCrATTAU0EEDgwGTA2EAa8BBHAIIgJ0AlJgPpAL0B8wEagugHXD7AlwHtAIFAzID+wHdATyCY8CsNAXxwJyA5kA/Cwwg6CEBXIFZgI5AEGJElAlkARo4MgnDhwQmDAdMQCoAgwJYSCYkeNDbBAJGQRjQw1BPBAw5CEODgmQFjD4kNw6IC4XPBIQEcSSwwwaHDIozBFDqCiBTEILQ1C5AiTC7CENxJBTCLBqYZCTDERBMUMRaDiDZxqBOQOCzjQkUbEMMCJyo4IQjsQInKpaGgnFgEEApBIcJDokH5AUMOIHpwQxAorAjw4gqgvDaBhAn7LBGKBWQEDBMgSnBPBSIIFx0DMQClAgkBeUPQZHBwKCDBLHoHcVBLBOgWwJMPEBOQLQNZAKUH5AgUTBecCUwLUCHOgUERAKcGpR0LoPDwgiCw6UJkkBKQeJBAFUYxgwQIkBCQpUQKBcMhJg"
weigh g493r2 493 0xc1265fffadffe37dbbff7eb7fffffffbfffffffe375bbffffffffffd7fff "QAgMCwEgwJATwkC8QBMMBjCQLECMNA4wSoBMIDJAmoBFwM8DAQCWKAtEAS7AWwkDFAjCAgFwNkBFsEMDfAykCbDqBfA/mAoQNg0DXBcgEWgNUC2gElAxwLxAfkA5wEOw9A2wLZAgwTIF0DqYC3A4MG8DFAYSCaMgRoEUMwMcFKOwhAqIHxAaCwiNBGUGZA6QhA4cYh4IQcEC5BZA8cehJWQCEOBAHyg2M"
mergeRow d493 493 (mergeSafe g493r0 (mergeSafe g493r1 g493r2))
extendRow d494 494 universeMask "QIQKYSQlDRjETMYU0QKKhKaKizpyxLKjjRjETMYU0QIVBUqKzzykcSyoTZSiyoSmios6csSyo6Kis88pHEsqE2UpHLaKTvFSOhXsg2MmIyAzIyBaS"

theorem fiveB32 (prev : UpTo Descent 480) : UpTo Descent 495 := span% prev d 480 15


end LeapsInBounds.Proofs.K362Lower16
end

-- FiveB33
section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace LeapsInBounds.Proofs.K362Lower16

extendRow d495 495 0x6c60000f2c536bf52affbcb54eafffebffffffffff52affbffefffffbffff "QAgMCSCoDqgE4wGGgGwEAEHA2wPbARxB0BOQRIFsCCEQEygNbAcqAVIIgP0HsD8g/A2QIZgElA3oCmwgEgOMDHARDASZAUwJrBHARsPsDXAQUBHoHsFUPmATcCcgNrCwkBdoBpoPoHxAQEBEgP8DkQKwEKgMQoHYSBCx5AmgRM40PAgBIYPMWQwkPlChASBAe"
weigh g496r0 496 0x71e8597ffe5fff97fbbffff97ebf5feff7fbfffffd7fbbfffffffffffafff "KAEAwLASDwWAKAgF3Ab5gFKEQMUDEgEvA0wEPCiHIBYoB3QCHQGGOAKYgFtAaJgF2JA8hoBWQGEgELAMJAUJwELARDAuMCZAICEAEBAyIBSwEZAR86BGgPaAc8AjMBjEAWkBqoDrALPAS5wN0D2wOTAzQCEGAQ0C5A4IB0QMkCCgF0QEzAuoAnkBUwflByKApID3BYUwoSgM0MlAniQQEAThQWh4BERRQWiRzGQEgUHxAQBQFYGACowcAIMCsEgsFgYIPxoUsKQsiR8ETCEGGgxGRo4PoF8aYJCQkGlCCBNBNIUYg1CzBAQEo1MM6EQQwpHIdBFHIECDZAxFoEaHCBTBYwbHCEUwUVHywXIMoMCQ+wQjBw6QJZFwhIpUQ5Sh4JWU9izSEPIjnECygQEAIDArhIC8FgEigEzB6YDQOIwXsIwN0CxAjoDPAvQRIDygMQ4BcoDjC5gJIkCuGgJ0DMgFPCcD4cCNBowOjB9B4NIwawTIIwTwPcCWgNEDvBGgJ6AjEAkwJKAS0CJAyHAswIzAtsCLArmA5wPDAmCAGihRATMCagKVDAVDgmiIFggiBCJBOUKCATBZHKwUFFEBCUHiCKHFB0LBaEgqGAUMQGxAcBGhgKIIKheCmCSOnjY+e"
weigh g496r1 496 0xa05000100220001000a040088065f4c978204e2e01000a30c13dbcb825bf "MwsCrheWSWEOCzjJIQlkln4ySZAEDAnhIHIWApoOwfmDw4ewYkDcCDHIHkCNCTGwIY4CwgSQdGBSJBCGgUQ2gcQMUNnBVB2w2wvAijQuwQsdC8CFHoGsCbGMLwdkBpDqBRAuQgcPwcsNsLQJJgNEhCwXkBUUHKDITHDWxqDBA6YcJFFFh4PECJhokzSHhQJkDQcQLDijDRwIgUhIwWSHRJmOOxxKIhZTx4QGzGECQqGhdskWUrOx4ROxhhCHFJHEGzPFlIxTGCjiDGLYaAgBJhgREmKOEshXIjkNMDsxTBwzMTI1dpyyEJIiySHJK2RmRCWU5T/VLPNjISYSILYbTrIqIeWmRDpIXkhoHwSYLTM7ptVacsoQERJigjLIjXZ3OyEQ0SyFciOQ0pTFMFUQkhTlP1WsTJQyFE6yKiDIeYSIIZEEoI2CqS"
mergeRow d496 496 (mergeSafe g496r0 g496r1)
weigh g497r0 497 0x2f1b1093600eaa591e9fcd0832bdffbbff6ed6dfe590e9fc3a5b77d643fff "KAQICaEgJIkCQJBwQLkB6wMRAJI4IISgIEIxkE6LDpQfwUCQZEBCQCUwNxAJIIALyCKAmIFECGIBY2QEw5o6B3LCkEyHw8UH0GSAwoKoCSgQwIwgFjCJATFBmgmwKcZDBQkgNJQEcExYwpgyYNCRQwhiCRAwMmCokwVBEGBQkUMOYWGxwlBKJgIICOEgWCQZjQWkDzBuQIDgqgsgzC8IwghUzDCCg4OkBIwSEGggB8haEMhFBEKBwOBWQEUJcIMEcehJQogkiMFxBkFTHGBAc0EyGoTGwXRLEFCuwiwIgfERbYwcCczQwaxxhIgKBk4viEDY4aB8EiCTCSEEHMQoQOkXVJtiURnKQwIEjI7Y4kgykiISyoqSIiUiIyMxBJ0xByWiDRaLIDEoyYhENiW1QidJjbhRA8QCDAkBIJCQaCQiQPkBEw+EgyhKBHNCcOILQm0jR4kLkBAQF7BQCQEaBIQMwYEFw2xbCRAgOFkBYhkcgsZMEiD5ASQsUawRDA9GECKCkGMpQYFGglOYaU5CsSighEnMJO0hZJUEXYWQsSExjEhUqFA"
weigh g497r1 497 0x40e400002a000043000080a000010d08010080408400000802010210c0915 "KAhAJASDoSBWQExAqcEI4JISgjDFxCHIWgsMBSQFBA8cEgIgQoLoPSkNBGw0xJAoOEoIoNRyEIKoqGHBEg2g6XD7BMxZAsUMoEaGRyCESQEaSFBQk4gJCTynOJOcSGh5D2cokScqD4LxIfCgXEBIcJBOEmJYmRHZCDpNq9EYqQpyEggIbZWGql3lRCphdZKchZlVjAVhJCSCUQxGzEQykVUR2ViUQhGyEYIGiFYhGY+V5HZFSSITYiZmZdCyHQEIFgbGCQuQLkBGx5Cjh6iBkLoeh4oOkCpA6wiQLggCKFoYjFCMcYQyRI4IoJiSoSgix6GoMIxXMYYQNlBAgwPEEI"
mergeRow d497 497 (mergeSafe g497r0 g497r1)
extendRow d498 498 0x7f7fbfffbfdfeff7fbbffeff7fbfffffffffffffff7fbbfffffffffffffff "YAAQADArBIABhwiQAGMwJAAY8hAACnnsAAik5gACy0IABvTDgACcZkAAYsUANSwAGkdAARmyAAI6nAAUobAAodQAEksgAEAcJAAb3pAACtYMAAhmJgACnkoAAjwpwAFYoGQACLWIAEdaAAeJcAAmdaAAeApAAzzAAIZwgAF7swACmqMAIroABS6jAARkIAAliBAAFY9AFNwAGWXAATtSAAItnAAdqzAGkQAE76gAPgSAAI7GgAQKIABqvwACsLIABwDkACfkAAllSAAWUjAAJZewAjYgAF96UADDHAAbUUADIEgAWwQAGu9ABOOgAHsTAAhHIABF0IAFvhABT6AFnQANGEABlXIAIrjgAJxI4ACt6wFUJAhmABDGwAQhwAZOmAOuHQBSI8AF7rABNWIADppAAL1YMQDCAIICiEh4SBEQEjFGBggQjg0gggtGoegQQ7aHyookEJARscYG6D5wkGQQkBfCqCJQWoELBeUcODyEINzIegQw7SE0haDSEIFcYgyUFqDzBiUaUKoPoyBHwjTopDITBEQOjDjgm1IImCJBA1hcoiYIEMcRQOxAcg"
extendRow d499 499 universeMask "IAgwL4SCoWBWwSwmwSIJDgug4gggQIKSpwjDaDENwgOBQwXQiwRoJCQqGR6Ig3BJChg0h8NIPxKCEIDQygQIYgTcdIjwhDaCUNQmwkioLQRwqXDiHQ4g6wnCZgRw1GJQ/EUggQPsZCCBGiRCINEtixLceRSHZjgjPGkyDWzkEmYQEgQgKALBjCCGBASQ0ZGyI8VofCkaEhjCKGAiFoizR5RkKFExCGxg2hJDRkbIhEWx8KRjFIjNHlGQo6EzobGnHWhyCEchp3GkJCCINJaOPFvKtlKCoW8y2Uw0hjiWAEAwLoSAVQWAKawCmwGSwE+gGSOAZaAJIgPqAKKg/DyArQIsBuIBSQH3AyDgCmsApsBksBPoBkiQFUGQIqDyAZcAosBSGAfaA+wG4gCSQKyD8DINAZaAJIgPqAKKg/DyArQIsBuIBSQH3AyMCKg8gGXAKLAUhgH2gPsBuIAkkCsg/AyGAIfAITAYDB9AusFCCCB9CCAYEFCAIegvAuoLjQIw4DswcwMRQQDQcsEAIAcwMRQQDQcsEBAIwWA7AViCSog"
extendRow d500 500 universeMask "YAgMCoCECuwQsBjmC7CTBHAbEBdnBKgEvAWjCZAJiBqgMMCrAQqARl2cBpMcwMRg8w+whAbsBkAiCUCcgZsEhQFJAUUDygEwgMECiJHIDfAosEBAEIgEwgFHAVcCKgeTQkcEMDygEYx5QKsCrBkgcIBAQFvDceUBqQF8xSAa0BeEPbCUPIMQggTghDEMlBtAggvBxB0UPR4GIwCCAkghBYysFYk7FweQXHOgrD7EEDKBGgTQjD6DcaIBQxbBYJsZBdB2CIkOoMMSUOQ9DiCaDcEaFnoNQRuQLoPIEyDSG4g0NoLuUFcPwRkBJCKZQcwZlBrBiZApEzGHAvNGFHAkhNBRGIJg"
weigh g501r0 501 0x245beaf7ffffff7fffffc6fff5fefffffffffffffbfffffffffffffffffff "IAIDAuBsNCQNhwoUC5AgEAswEeYBBICTAiMBBEA3oMoIQaQLCB+gZCgEecOFA4QJpAawK4ZA0mArsDOgNcHRgSQIqAQyAkyQYMF8CoYBDIGcCmwIRAJ6sCPAyID7AlmCLAzIC5BAcGqA+oH6DpAVsHcPwewIqFsH8DFAQxAJ8LoCEwO0OoBGDQREBQQFApICqYGsTBkC4CczoXAqIPBIFRh5xRiAsEjwfig8xIBAgJ4bBQJBScDAYGjEQgcCEhxAWEHoFqDpAIqFxokCgcGhgKrCcYGgemAqMFSCUHRgXQVIFKMgXEBeYGCJOwJBAJ6Bmg+gcoCRDZgLTBGgQQWHRAtHwSsGkHTBfDcMQmgKyEIMxBAawXQOJA5Kg0JGhYISQQRBQTiQkJFjRg8KIPGBqCUEwAgMCSGwyEAOpQKsBGsDJByJAvQEIJAuICDD8BEIDrAwhIDAYBZMBBwbAgAxMIMBQmAQ0DSgfIC9cETAiiQYCg+gakAsQUoBFEASLA3MBBGBLA7ICwwQwNJAMzAXcDxKgXSoCMwJBAEAgXwNLAmMBAnBwYCeFAINlAlyh4JBECoxbAgwoGAOgwIgjBMKMwIgNg2"
weigh g501r1 501 0xba6f7b9befdfebbdfbff7fbffffffffffffffffe7b7fbfd7ffffffffffff "KAICArhsOCQJRwPZQGJAhkAvwLhgNqDJAFsQD+gF0w/AQSEoEYoHZwKpQPkETB7GQK4ZAuiRqAhwIhgYweoF6BTCkD2wewEIYBKoGRAIRAWID0hURA5oDlAgweFDjB4gUQEsZwNKAxIBHwIUErAyQ2UTA5QH1CMyAT0CyULQigJTBxA/ICwJBCMBOLHwNZhaDYQGhwRwKRRkCagehIHYYBIAICApBsBMiQMxwOBQJ0DCwI8TEmAioBSwUMDaQD6g8gEtCkCmwxA8igeHAplAgQIzAzhsDyYDiwMrATYkCIgJZQVQamAyIDEQD0QC6gJyAzQIcGbAkQEcUDKwYIDZARJgcsGqA5INMCyQPwN8CsgdQNKDMGZwE1ASDBXGQXBkLiAIKBZDBQbIFoLAToCFDpQKMkEAoQFSGB0cICxoNggKBUCSeXi2ZmmzCyHZXISCBFdHZGmKSZERkaYlu2JiDNK06RE00CRGQCCAlBsOCQRHD5QQQRMIIWYPIMzsNCAxGysNQQCgucE5Q3BGw6G2YLlC0OmC8EpA1DUE7ChwgzMJkCRSxrC0FxQ0x6BFDJglHocg7CMJMLELCsqBDIgnECA7IGSGQgLGDKMEI0g8cgmYcBICA0eChDh4"
weigh g501r2 501 0x5000000000000000000008000000004002000000000000000000000002001 "ILBSCQh5VtUdIhCEkImOR5SbVBogm0cqZGKIiERGQiiU2KakKIVFVIgaBKGxwkpxZhBCnKhYpIQQQExBSxZCggKVSnFkEIQMEEKYQhZEcpREpxBEhZyosUUsUEwIwbiZyFUhHRki00YiJTIMYxgQmnTRGRXREVunZlpJ1tykdUmnfRFIm1IJmjZaRkDCpKk+RCEZBJjU"
mergeRow d501 501 (mergeSafe g501r0 (mergeSafe g501r1 g501r2))
extendRow d502 502 universeMask "QEICuGxhgogkMFxcWhsXGHFIVCbCRAmQVFxKLEynCSCgwXFxaGRcaGBgkJxSFMJIJnFxUSixMpxSFQmwmQJEExMUixcpgnFIUwmgkcTExaLFSskkkTydVEREQiREiGBoguWxAL+YQHyA"
extendRow d503 503 0xae8825f6ffe937dffc97dbfff6ffffffdffffe937dffff7ffffbefffff "QCDArBtmIyMNCQ9HIJIdCRgRIYQQYIIFsToJRkEBysrDAkOxyCaHQmGGcYUErMwgQFqEQ9GkCpgSoYQxgggWxDCsbDxRhQRMQwgQFqEwQRjwkQEUch0ESCcJwWwwhKDESQQQQEQRjioeh7LKEihwiHIcyyh4EY4wcMGig"
extendRow d504 504 0x10020c24176f0600c130b05dfc1fdfbfd7fdfdfbe10cd30be7fbefb6bbf9b "YAgMCUGxpgEoPBfGoBTwELHHBIgPkBOsDCQCSQBKwFUw/AjCAEYPCECggFTA1QVggAaqAkEAUDAQZgJqIhNoF5wcID3AXjAhkBuQBOQEawIcCKYBYIKEAWjASJgLaBUgWQVCAPbAzIegEGwGUQMkAVCA/BIFqD4wSgbMWwIpgRDDBwMIcYCWYHYRDgTBkEhALiCBYIgehsphI8kQhkwgQzsggTLM1eYQPOyxIIzEFMSY6NE4pszKRlEzIQcikEMUNGCBCsWxggVhMiQRTKEmPj27mYRnIFShVj0LI"
weigh g505r0 505 0x12400c37ffee1adfff823f7fffdfffffffffffe84fff7fffffffbffffff "QAAQADAsAvAAjOoAApKKAAdskAB1EiAAN9CAAb5cAFSzAAX+RAAFYOgAKRLAAJIfA/IABiOwBlEAArMIVAB+GQABa8QACT2IAB/Uh8AHD8ABqQoABU1MABT3FAAYPxAACWWEAAK+jAAl8wAFN4IAAdraAAYQUACt2wAFTOQADQWgANm6AAIXZAD5kAA2trABS0gAggUABIwoAByEMABz7sADZogAGpsUAAhGpQATQoAAwgpAAHdpAA3cwAEGfAAQ60AC4RAAojQAE4YgALWsABhxIAlbAAVTMABAWQAeCQAPJSACqTAAUCRwAK/CADYRAALYpAAaJDQAERagAsYgAozABM2gAY/wHrAA7hoAIZFAVoJgAErMcAEu6AAxrQA4kQAEv6AB1mOAAj0IAFDbABiuwAI2CADEY"
weigh g505r1 505 0x104000865f7e14ffb7e051fd1ddfffff5fffffe1a4fbfffbffffbffffff "QBBAKgLxxAYQLyBuYCAgfwQsMkD6OgICA3M4WBQgZoGkCMCIEKCzB+wJqBYUC2pQEIYKoFZBxAIaCqwJjAiRkCYUF0HSBIwbMPIEBAIlMCrFQkkQFksEkGcGUNw4gWwggswYw/CsEBRpw6mQOkFKLDpxKBJGPaFgmBAhMNFCcQhATIgwIGA"
mergeRow d505 505 (mergeSafe g505r0 g505r1)
extendRow d506 506 0x1123011a877ff651fdff4a1dffdfebffffffffffe10ffff7ffffffbefffff "YCDAohsUFAQw3HIEFxZw4g3DbDZDEDUbGofCkJBUEENxiBDJGBQULDRDsOQ2g0cIRcIoMwpGHBGgQwQMLkRBsIQihkNRJAsRsEEEiBCcZHzobDEIsERA+gRsOIEiBAKBKEhCCotIKJMggeCehxnZGgmLCZhQaBYGxYUEIiJznHIsxyGMy0FTI6EdhQUPIzxqIJTLMcUjznRjMwmzxSOMPKIxRRT4"
extendRow d507 507 0x6180000000000000000000000000008020000000000000000000000002001 "KEgZAjMRipCikJIRs9CTEYpkMHiCSi1K0KIJKRMtNCSC3O0UkiJIVkIEGKjopBGeFOJj2NhxBZBSMgjBoCMxBQkbMOEiRDJIhIsxBwkVQIhIkggciSjhIkjJKhxRIkQIEokggRMYQhE6EBKKMPQ1jyjI4glEQuNMFEKj0MhEoqBCAhgjHkHiMLRBAwJFkHiBqONCJBokNRRAuHhRisREHFSIbGjBxBggWhZxRmx0px0iFzmCKFTFLHoaFISLKYomkEhIoWEpqjTjRA3IZHVBIWKFDJkmV0BCAhgjHkHiQtEEDGIcUyGHkFIdOiCAiQaJDUUQLgkHkFihZRQg0SxBjkHITGoggUQeKMUaQWzIIkGIrHjzChBIsxk4QbWRmQQluHJSkKUWNFBLKRGQwSNFg"
extendRow d508 508 0x3d37511d40c51793d819761d115ffffdf57aeaebf315a315ebabafffbffbb "QIgIoIRaGkFkGEGIWLoTOxJJRU6JFUcWhRBhBhBiGglFxBRFRDE0xDIKEMWcQiITEUxFGPoSxU8UiJOhJyyyrL8yv6N/q"
extendRow d509 509 0x6000002fbecb6ff6c971bedb6ebfffefffffffffff7c865bffffffffffffb "QAgMCmCED0YDiQDQYBHiwKCAsQEsxRAOiAtoCrA6QPSAqJHA5GA8EAR5gNASARYSAxMDKwO6AksDwgQoD+QF4oWgK0DqwJ5APSAqICvAS0DmgLaRQOqAkwPjAyKwPCBegNBAQiAE5AQ7AuoBOQEUYFMHCAtMFUHEKxYkTQsZYkFyCyHxLBsJDhgfsocBcgarDjC4gbEmB+PBICoo"

theorem fiveB33 (prev : UpTo Descent 495) : UpTo Descent 510 := span% prev d 495 15


end LeapsInBounds.Proofs.K362Lower16
end

-- FiveB34
section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace LeapsInBounds.Proofs.K362Lower16

weigh g510r0 510 0x2ff24b5fb6df7e9b5fffdefb6dfeffefffffffffedf7fbfffffffffffffff "IAIDAoBsBKhABOICAQBAoBDiQEQgNxAK5APpAI8BN0g5A6BIBVIDcQD8gFuEAEwEgEJA0oCwwbwfEAuMCBA7sCGgWCQEigKcDGwIJgWoBBQnA6MBkGAQUCugOrAWkCqQYwYwVsLoGJwO0LsFECXAqlHxMBJwKCAmwL0LQMaAgjgiEQUsEjCsGqDIkEuEhYRA7tsYQF4ggSCjHB6AICAlhsC0EAOyA/EA8oBbCwEXA+sBBmB0gMkBPxDIgI4QA+oDwQD0gF2EAK4SGwPKATDA3QEwgVIDtApLAmlAhCRKARkD8wECYHiA0QEtOzoCMQdA6IBKsDfASyBUgNsCsjQJBQdiQNTBZCcEBAFkgE+gKKEkAU6KYNoPBUCOgfTDh0MgkAioHg8fDoaHgU2BCAnhsYECoLkCCiRCExTCRCEKUEISDCGECSIEAkEgjEpsIxqsqExRRgk6CEaxBCoSjzxiNFGGxSHsbCCo8QgjCZUcc8ZNPGkSHkCCFRUYIEDpJSNTji2ohBMph5iDFMLiSA"
weigh g510r1 510 0x201afdf6ba5ffed769ffdac97fbfffeffffff7ffe9759f7fffdfffb7bbfff "YBAgJAbBWEAcoDYQC8g2JB8gWQWsGJBRAJsEEFaBFB+g4EAYoCQQCmgKgQAlhICdBEgITCECEQH9MEJQmJDiBBAhsH5AZEAiQYxqBlBGYCHB6g0QHhAKEEDB8UKiAIJAfQeoQw+UawMMsCwHCsFxRMySCIkwIwTGBAgqiCFONIABAEAmhsAfWEAAvwgB+pAAkCgAtiJAFVoB9QB0jAEVEAEFIAUwgAmDAHbwCaMDaEgBLSAClZAAwcgB1QQAFGBMAIZoAX8wAn/AE6IB4oAJ8wGAwAicUATgJACD6AWkATqwBvpACeEAF1wBncDiwBdyAKUUAVYUAKnQBNaANagAmUQAK6sBVIAaEcAYVANcQByQCSQE2gCCoAc2gA5rAeSAYUAIHIA8RAGGIBMMAIMJAG2FAKfA1QbhoFIRAkkAKUgGOwCRwGmwC1hUB5oBBA3ALW"
mergeRow d510 510 (mergeSafe g510r0 g510r1)
weigh g511r0 511 0x30702dbcd6efb797cfffd2f9ffdf7fbffffffffff84c3fefb7dffbefffff "IAQICcGxggDCQCEYGaAgwIg8OtEBagSoHMLQeINIPwIYgEJAYGBsgJECMEQuEguYGqB/FwQQXEAlMKsCOMBfBM0QCOQsF0GiAhoXBoiCAJkFaBEQGMyBUwMBgWQNEkSwSFDaA2ICCgJiEQSkRxgTDZgSylHFCgSMGQVQqhYgKTSCw4NIC4gCDAngjDZA2Y6CsEw8FDDZBZBU8QiIF0QICxAYiDwShEoSBmIGwqh5ArGMqCQwEkUcSg8ghGMESCkqDZg4g45DQeIFrHmGQRTSIyDUFjBGYQgvC6BMhJxIqY7CJgpYobZlIKKGRDFiMY5AgUYMJCIUMAQMCeGwTCAfEAvGAwICJAgjgIMKHAkIUgtC8EiAmoFcYICpAKRgIqAkwYBEFASBsYGCAswTIOkHQUIrBCMDcCAxxAUkNFwUEAlwygaGBQgawXoF5AdQVlAlHA/wSGCiLAjIKIGqCaBjFiwgEBDDRg8xo8wsoZBFGIYMIUIkBANOJFBsRiGGkHQo"
weigh g511r1 511 0x808200763fafed8dd9ec11103cdf3f3ff3e9e2fe488e9a6f2ffff9a2ffff "KAIDAmhsCGIApEA8mDiARMCWOA2QZsJkBCgEAgEkgMyAsIDUJA2EOYC0gIMB1BEEISAvmAooBZMKEAgQF0gKECAgdDQLDAoEAThAIpgHOwLIgHcZAuQYkAsMmgMBgETB9DELIHyAwQFSh0CUwkUCbAwIBliQThMGBgVsCOIAhkBYMGhsHUHAgSgWEIJBcMLB6C4MB4xQSjQwAggJQbCAgEBA0YyDkFI4IQRiyXD6FIOQRiAREEmD6BfBmERASHGMgygQRpA9DCPCaBINHHaFIQg6g0gWwgg2YNpRpwqg5FiQXoNINMLsLCB6CUOIKHCAoJD3oSxzosoKg7QpBkVFjoNhhjiBeCICECMWMyhpJEECRRBBjITEhEYEjiCMaQzIxA1NEOmhHIio0gg6NOjEORISY3cyPMiNmFJaOzGYoglleLRDFQkoTmJimNhGCRgRYIgIQbFCBBEINIOLsxBKpkoVMIGkGGIjzhFBIhiISnORWjsSNFOQUipoUmoSGkFCCspBkQyISYlzYlhC2VSCy4KkPTRkNIEUCJBE4WQ"
weigh g511r2 511 0x260483114960fa38169e6f258bedf673fb6e8e3ff7d0c1fffe7affbfcf7ff "YAEAUCkGwBuQgAcmQAS6YAdygAqFACpQ8AeacAJXIBboAXNA6wB/CAWqAHvQBAQgAL8kAKcYAWigBi8ASEEQAqiEgCJGACDqARsAT4gDSkACaBABtCAP+MAFRQEUwAnCQA/pACtoAixAAqFACBiAHTGMUAcCQALDGAHYnANvA5sAbQgBgcDEgAmiQATC7AEIwHVoGxwBz4oFg8KGASDAIUgFWEAFMYHoVAPjEFAMOUBWEGsBYoCaQASUDIAgBwFkg4NASxgNjHoBFDALQkBvkAEqlAjAAQAgJ4bAQ4gAZQQAYEYAJLIAgkAZEOAS0BcnACt6AErMASpAPOgBH6AM2JAC1hAAzkYAIGoAUZACGoRAPYEgBlIgAIpwBzCAFWkANGYAaMMAJXANcwgQAXGgBK6AW0B4QAksgAwYgBELAGViAEtAFNQDYQAgKQARtACfiAFaQDUIBVGAbMAIfwTkAHCQGxAF4IBBQDtIAXQgBCqACPhwAzQGgBFRQF1AJtALwgLgwAzg4AVUEwIRgDeMAtwwC8JAIsNAI+JANgFwfFAcYIgHYyBEFxAEQ"
weigh g511r3 511 0x1012b1414ffa5e009ffd65cbedf7f3ffed9ffff72549fffafbffbacbfff "EAAQAwKgbAb4gAaYQAuRgBOKAEMwAiKOA7QBZbACGBAAs0gHwgXkACUKACf4kAKEkACgpgB8aACdEAcoEQBJYSANoIAN8gBT0AJTkALAwBNzACNIwD7AKWcAItoAeEgHTAEPQAuGgAmOgC5MBtmALIgB1sARugEsQAZjAEWMAIPIAYyYA6sAc3AMRAEOsA/sA2ECOgJEAXcgB8KAFMoAdNAImgD0EAFcnAOcEwDelAwwDywDjoBPMBqCQCfDoZAOcwGSIAvQVmRgPIw0AUcOAKUwgwiDADGHQEAwUGBAG0IZGauPi6SuIREZJYI4htCo2LpJFiE2dCmErgiBMG4gSSYYwmOcx0hhAihosKkDhiAxGhc5yGFIqUIohmh1pkFkFIecJSRSsSiFCBUOBsG0IkZkEiCWESkIYjIEUGEm0R2EXnZdppaZrSZHbSnIkm2tJKWmJhOZj0eCCPiY2CCRDgbBtCCkIYjIOedl2mliJGZBRBJmtJkdtKNIJYRSbRHYwiSba0kpaYmE5o+Cdj0eo2BWkQSBiG4gwppRI9HEEREjUIKMIDkgxUchCIiaM0IdmdsohNPEETtsyS2ZGhNAQSEiUNQ4g1BeEgYgjMQSZJhBMohkadiCiiBSEkZJshDSFIFCDUIVGNRRBhBV1VoyalWKQTRkBBkIJQUh6JIE0"
weigh g511r4 511 0x48a0040140028000081a00840845e2306900000b000005a000202c0a0b079 "KABACAmBsARsIACJpAAliYAfGgAlXACNI4ARGQAYGQAxiDaAPbAORAI0gHygAhcJADJ5AB6ZgBVyACBEAL1hEAIFhIAXwYBboAelAFDoAJLEAXkAjyAKmwBnIwBcEALWQAkyAOAgBiMBuwBHiAZyAF3MAcEYAkaACwsAQIgBsxQHcgKrAE0mADaTAI6UAIGoKHAFDMARugDVCQiKAOkYCEwPxgBLLBQPA5iwBEgTAOAYA1osB+nAvmAIINASoWAT4YAPCJBcKAO8LAJSFUwDJAQgUgnCIgIw8Ggig8NBKQMGCKCMMBE4SFCARMIkFNsIjGIFIIkGoIoVOgwYahSCMMEPGlDBg22UajsUgiQIsKBsHgbIIKQQY7KOJK5EiEKiswg5BRiswRQYoyVkEhJTORpkMiswgiMtEEjiM6KRoaEo5iyY+4I3hJFhYhUEkWH6hBkhsCAGzCDkEmMjhApxCIQ5CCRQeIHZBISJI0Q5EpCSIhqV3KQkhSCOlzySJox87OePZJmPhuLWZFZGWSNiWUg6IgjYaQ"
weigh g511r5 511 0x2030a1751ebfa185dbed107abcffff7ff3cbf7fe005c9edf27fffbacfeff "IAIFAkgnA+mAuoDDASoSEEASyA4rAwwPSA/sCwMASpgMKAuwPoKwP8CxAwwPRaA4xCASwQCpAEggNLAtQPyA+sC6KA+wLsC1A/HA0wqgEgOBMUBvkAb5QTCRqGhEEUhQKszBmVkDJZB7BGw2GgKrNBmWQeVkDKGnGmBEyBENoEYUBIwyHQygSACAgIYbASQgBUkAaJgPwSAssFpAO5QXwEQgcIH8DgIApEAQ5gECwECCMDCYGiASiDkFJAO8KsBDoBWDAOUErBgQH6AlEA+IB6sSNARpQEeMAZkEcYwMcCjAQjBkgWoBKFBWgPgkg4EAkNQnDjHjAIZAyCMC+wfjQSCA2NAliWCFMphARBukLDQBAwKAbB6IAiEDZgVoCFB0OBXDJwLSGoF8ZBcgVICbC4gC8QMmBshcCOEQoEg+YcgQILzEBDBIgXwIiBENCZwIiGoCMgVIOICfBogiYERAVxhAfwYoJwRCDwMBQ3AswVILQQIPSsMMDcQFRwUhBMhgUNMaUNEOCcFDIwUFiBBQkNCjixQNgwNCY"
mergeRow d511 511 (mergeSafe g511r0 (mergeSafe g511r1 (mergeSafe g511r2 (mergeSafe g511r3 (mergeSafe g511r4 g511r5)))))
extendRow d512 512 universeMask "Q0CWPrRVpHrTRET6LVGVK9aXK0kLaZCkIQqIIIQoxiiIpmFladpJtK1WpHVF0pKJZUiNapNlIknrI"
extendRow d513 513 0x7aaeebbbbee596bbe5b7fffffffffffffffffffffdb6db7db6fb6fb7dbffb "OAEBQNo8BNMBEGARDAURgFCwEMwE+UBawOjAQ6AW8DdAW6A4GARTATrARSAWsDdAWyA2sBNQFqgOYkBNMBPsBNmB8wE8wfmAUBgIIwH4kBMsHpgfBUBBsBBMBAoDOgGlAacCEwEDAZkBqQIsC+UBAoDGgGtAaUHqAumASiAasBpwISATKAS5QEFAaEBoQI0DMwGdAZcCcgEwgE0wMTASgSAjDQIJQIRgIZDBUCIMAjFMYaQYggQCwgTQUsegWQSICqxpAKyBNBYwKxmgTwTiQggUQSoCuwSwUNqwK7IBDAhjxwwaJKw2UKUwiioYhBggw2yoZEQokQgsczsQYcxok5gkFTiQkGBbFoaiSQoccc6CEexBgghUcVmHxSEMfHtoIM4eLKIKCsgdJKYjMEiIrINKUzIJMEDCwZj0MZiNNFRiJKZCGd0olO4xGhJCU4I2dpVn922I9JJmdjk2FYMIZiIcjJZIajgcDytGYlGZWZjSFImrJaiU05rTmh5mQd8lldiSGYTJ1e9Umm0yAn4uCtDEWJiq5IOo4HA8gxGIPafYttpdlLIOtCU0ZBKJtGhUgiIXch0OdsghdW3I2WthXhKDieLRu4QhCE44G4SZmymIYhVlfILZ2VWLTtGtD0MQmChyFdqrIqXaRiJdoiYljCAQ5eFEaSC2XliIO4"
extendRow d514 514 0x134fb4b3efe7974b65f36bfeffffffdffffffffffefa5d7e967ffff7dbffb "YAgICgPAvsC+YFYkBAMDowM5QUmAywLcBGQEscPmCiAQkCJATUBPFA/QPwoBImARZQMZgFgcC8UDWMASgwBLmAWYWBiwFiwTIDtC6AoEA6wbwdRMClApkD6AnMGjBYYCwwOMETAR0NlAyQVQI8OwfwPLC8C8wFFBWwI0DCgEKBaFmCJSQTsJsQwWMEJTwXiwgKBWYLDw0EihIKGAlgIMCePGscYICbFMcUIwww+wnDQgImBCx8PGD4sMGDZQ4YacFBQ8MCIwImEBYErEMUQL8EDDkIIKwwUKECskMsQYFCDkUQNQwQMQmg1DUzD0eQJwug4FRQ0eUYKEhUYMEjhrEEMUzLZZCmFCJWQzJlECTECY"
extendRow d515 515 0 "g"
extendRow d516 516 0x3d33171d454262390a9fafb7dbfffffb7f9ffffff381e9f0733d9fde87bff "YBAwJ4SDAkDyJCphKBJD6AkQrA0ML4oIoFsC5AjsFkK2gblBLB0KBMIAqRiAuFBoKGRwUAllAqwfiQiEzIH0CnKwIUIyMCnApMSQCRCkHbAmoGBQIUWwWIdOID8GcPsHpDQxB7AsFAmnAhhkWUKFQoIBASGQRoQIOJKcqJCYkGphKFhcoIgIQSKJYkSYQiaERsQQlCRCE3GEMzFPEBMQhhTRIkXOETMQV2HhEsQkis09MUQTEMvmPEo5CREyOQRNOeIEBhgshkiZk4RQaYgig"
extendRow d517 517 0x6e161f8006c26192dbfdfefffd845ff5fafefffe1b0dbfc001b0f96dffff "YAgIC0EhgWARqAQ8DaUDewEfA3wEeKGMCsw7ArQ7DqARsDaUBDigEcYCHBIUD6UDhA+mA4QPqA+hIjBIUCGHwTyIFEGkGzC0GjAQkDNDhAM0LIOQaQEIUCyUCTB6gQoC5AqQQwKjJBowbQTwUEArMEECtBBAyoCycCSLDcEhQ4UWcWHQ2g5BIFh6HmBCQEJSCSBICKJBCQEJQWkApDwZoGZgiQPApCJA8GgIQKDo84Xbd3IjzlOKIYsqbZWd2FylLYkQFT2nc7MLMJYQds89oqSJVU2H3ZWVgwSQ+SWSOqv4tEQI54RRE"
extendRow d518 518 0x28000bd2246201000604014188f46e3f1f0647e10000b057331f880013b "KAgwJ4SDgkLCR5KDMUYaw/dCQowSxrBBUSgblDsEAocQFDBIinHwTiBqFhAICQ3BMIDIXDkKIiBLCyBHCkogblDQRcNJQtBAxEENMFMOQqwRoXDASKNGlIkmQQQaUgJT2yj4seKHEOhCHlEAgIEBxgkQUNBWEiBKRpu3bpiUyiCGKKIQxUd0VtqECiih9NlclkIVqnZikpe1okoIQUgxEhJHCZSxAoKkGtCjFCbEhIgoogIhQrEzIar0QdPbEMQhAsQhCHmLESEF3EI6GFOYwaB4G0JOQyPIU9Nog0hxBTziiETYk0xRDOoQIJU4ICiCRDLZHIic40RJKzMyY8thJGgrRJ4QmIociJ2dkQZtKDNA"
extendRow d519 519 0x3f7e9b5fabdc6f2d1befeffffdffff7f7fdfdfdff7f5fdffffbffffffffff "IAQICUEgdiQwJByQGLEQXsHCAoMMQ4KAgoC2gRsIkBoUClCo4CowNkETB0YDKUCuwJ0MBEJQfsCoUFEEYgKhYCogogexKIgaQRwdtIDMgbIPoEzBeUCahLBlCiBIUC0wfwbMFEXDEEM6CjBdBEgXzlDY4KgkCIVBePDwdEiRoQMguOGACAwK4SA4iQNgkCcQCoxcCKwNqDzBrB4KA0oBEIDiwVQmwOhQLAsCuQGjAvwswEcUHkC4UD+wMMCCFQKJgPYgBLQGCFQKyAlIGECbDkBdsBbwOrDSOgEchqARUJwVQRlA1IMxiCULoOwXIBWQEowLkCFAmsNwTwF5DsCigLECwQGkBBmCwIBhwXFBYYjBgEgVGBohZxEMhIEECcUCpGDCiRIXMAICAihIEAkBDiQESQDGzwKTAZqAapAK8DcLAcKAYJAYwEcgXlAojwNLAUUG7AYxQNsD0UBkMBBQPYSDrASJQXQEmHAEMgEIgIKArobA3IEsC7AZJQ8gE6QBCICnCJQEYgFDBAgXwZoEhwTQELASBTlEkBhA7nAZQZODMIiQRMEAkFYfHCwTnBMQaBSFtA"
extendRow d520 520 0x40000000402224000812030000d0003b120428080172c29c37f "QoGwKqtSa9DPSVW6hRojaILImPmImKhYq1uqaSq/tKUx0Qm0mqkI9NA"
extendRow d521 521 0x20000800000000000020000000000400000000000000000000000000011 "YSAiAoachoReiVK6IEiIlmiSJUGEJQaJSySNJiWJYRTJJpJpV2lbYc5NBKVOeFJljEWE7lqSOkjYTkjpIaAkAoKjSFPaU0g5HSKEip0YgkqLOPYlAkYhMs1ELSNUxSGaKiVcjaMPJK2P2VOdKH1WJYzlWKRIWjGJk6kRp1kgykQ"
extendRow d522 522 0 "g"
extendRow d523 523 0 "g"
extendRow d524 524 0x3038b0462c9801040021aafa7f3e9f2b47fbd1f7fe7cbfbf6f07e3fbfcff7 "QBAwJYSAphICqQCAwqQFyBagIyCYwFSBSgIyDLAloPhICEwfQaMGaBmJAoMCDBqOGQIhgbIHYkbAkBYFKBQgeoFkEUMkAtQZIHMEpAWoFCBRDcEhgUFBmUfBVCLEwKcF6AkwSsGJRkPQgg4QCOEAmOWwsc04ZjA4QOhwNhIYEgmmGYeBa"

theorem fiveB34 (prev : UpTo Descent 510) : UpTo Descent 525 := span% prev d 510 15


end LeapsInBounds.Proofs.K362Lower16
end

-- FiveB35
section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace LeapsInBounds.Proofs.K362Lower16

extendRow d525 525 0 "g"
extendRow d526 526 0 "g"
weigh g527r0 527 0x77ffffb4d6ff7fb7ffffffffffffffffffffffffff7fffffbfffffbffffff "IAEBALYITMBlMAkBAGIUBgwwgG3AKBUcYBoIA1IwOQFRDyAMhAeMCucA3I8DjA7oBwQGbAIEOAKIJAYSBvAWpgF4PAZjA0QFyKA1oHsBqsBTkAJ4QCxAK3BCwcwCSwZEAwoBRwMCAK9AkIBdwJiAXcBBQLaAY5ADIMFJB0Ay0CYgEdAd6ARkBWoDmYBowEBAxIBABAaQKoCCgmMA4mA3hISIBaYMwyNBQg+gZRSAgQORhQYC4QBmUewEQEhABAwKYbFGDjBgwNhAelD0GLA4xk5gYoDsMCkCNC6A4IF5wIg8bFoLQcQK44CSJBqxxguPA3sbMKIgtDzBsQDmQfA3Q2gWoFxwQsBEQ+gnMgpBQwYozC6BOQfAQ86BBDyBBAwoEhwXsLMMCQiKEjjGHBVGHhMag8haLGFCyhgFY4IoQICDhJgkYBAgKIbDBgWMHzAzkBCUMRSUDTD0pgbICgMBVAusCmgZHAkDwtMgJ8FcCOOBoJDaB7BAYEo8GJAuKBMgUwZsERAaEAqQLhQSlOgRsDJMgKkETFwXIOILx0CEzSMahaDsQg/AkCQQlBoEg0ECmIhYQGoswgYEzFDMUYIhEhwkxZhRQVHBEFw2D8Kg"
weigh g527r1 527 0x2ef0b2b77f2e55ff97e9ffffffdfffffcffffff21ffb7ce7ffefbffffff "QAgICeGzmAisBAsBMkFGBOgNcBqTHApoB5jAMUDQwG1B/AznAZ48DPGIChGwGQOASIkcgURZgKo8B7MDxigJiAiQMbAjEAQRAewGzAzLBXAylB+gUMBmMGkD8lBzAmkDSAyIEBgFJAlwcoD+gErAWSAhnA6sHQQBCQFSGhAOEAiiIKA+gYMFhwThE5RyBm0YERCMIA"
mergeRow d527 527 (mergeSafe g527r0 g527r1)
weigh g528r0 528 0x10d2001027002491d830fbffbadfefe6deeffefe0077914037f0782efebf "YAQCAlAtAIwgCDIDEgE7AVUCJAepgNqAccAoDAzCAfIAg6AZKATQkAwAwBeGAdEBHhcBlMYYBvhIB6wKAkB1IFMAqTAZBgEwgKqAfrAIHFwiQAgcCcgGvAb7AJeYAt8GBAEYwEkQCcgEZAcMFjAY6AhwGMcDTAcsAq4wFRhBAFUUDOIAyCRoaAmMCGEA2IA2FAtEDYwDAYCaQbAWJAQCQFGEgyBMDwCCAiBswggoEaB0g2ixkLiQvDzCAhwXQ8QfDAgFowEZh4XCRCmBOPbB2MLCbGiAkisE0bBIQMUg3BQgnBiYE5wQFBKg+hzC6CEKMEpAygsMDAoLjxzTiYLQuisYY40SyFCREIERoSYVI"
weigh g528r1 528 0xcbe280080002012d834d7ffb799eff7fa7ffffe2047b14837f0782dfeff "YAEAMCWC0AKEIAyZAGxACOkAc9AXIgAJ+QAjEwB2IgBpIAIvIAO5IAQ6JAC9o4ARIgBgKAE3wAokFgBWMALNsAQMYAsA8AIzEAK6JAHToBGwBnrAFKiABWUA3MAqpAPUAIVEALHAHyoAVFAG5lAgoAf+gBSEAc7ACQjAqsAeGYAJXQBC0Ag7AFhIAWxAH/sDsUAXGYOHA6mAVJACzkCcAqogAtqAZZgLbAS4YARMOIGAYAFnsA7AVAnHAdEBljQBtAcAJcLArg3AcICCAngtBOhaDKC0LTQuIBRGMFokNRiHoFQkLjAwjEDgYC4kJBIOQwJCaEEDZgkiQ/CiMgQw8QMRiD0EKNBMgiqCkPKnHiBsfBAwog5TFEBVC+hTGHFCgiVCAgj4Ix4UNGsYjRQVEEMQaQaIPCAo7IEW"
weigh g528r2 528 0x3310085e053805915181dec9a0bf6ff683effe800490000bd03a09beff "YAEAMCUC0AMDIAbOgAmogBgkAQkgCGiABFkASUwAzIIAFgQCwQBIqAH2IAJkhcAfAgAgywCcBY8AZsJAEbhIBDwBmYkBeMASmwBZxgDSMAecYAKSEAUrADZ0AYqgFNACAaAHcIAdkgCEQCFQBQcAZogBE5QMKARaAELwAnjAG9MBoIAxMA/jANyQALtoAyEAQ8LAEcoAnwgApgkBDEAIMUBMMBDAuAXBQCqsAWBIgNhADghUApjAQzAsigHvAFaHAKoYBuDwEaAIDAkhsBACAJwoC6gLSAtsDzA4RogRA8MBYCAOECZARCA5oHgkBfDANSAqoBcoDoGymAX48DcQBFiQLSA1EARgkBQEATsHJQJTDLGHAnQKEIxKNAioF5gLqHIKwG8gK4gFkFSApCw+YWQE48HEEEUHwsyhUOMFAgUEBLAhwwwpB6wRigIIJAwwXBAHJQyCIGg"
weigh g528r3 528 0x1408200259090201fd9b4015da0d16fe7f20ffddf41f7d3703fff7927feff "MAEAwJwIwSCgboAk5gELC4gG8BgMBHiAE3cBeIBfoC/AdIgAmgwCigFUgHWgCJhgHTAIAYAmY8BIsBmwPwkBGoB9wCEsBEmARiA0QGvAtIBPw5GlAnwF6hMBUMAhBA+gCNQM0BaMAh7AsnAILApsBnoAqMBksBnFAxoCZAXAUAWxQEqQ5AKSA2oD8cCWlBUYowCmGwowEkGDMHbEIBEsC6JBhAeoJwSAIMCWCMUKCyFINoE1oNCHsFok8EKHIfCAYBohEEYXMJBQPHMFMJCQwibCgoJIXC6ChBzEmBMgZMJoaLFx8NMELBEx5A1BJUJFC4kxxBCCRKOmUhZDjgixgVEmCsQFxz5g8iCHMcSFQ2VGRGAgwJoIwoKCiBChKFoFEIiBcMsEAgTPBUg0gkJDgwPEHoPQmFziQRDw2w/HiQRjAgiQmVwycPwSrBeYsLwowTMejEHQQwuggwRRjOU8JQgQKwsYUyHC5RIo6IJYWCQYCLEIoWKyEGww3OJCIcEURGGjyDgbA/I0JzIosgxqk0Foog9uKohEamklSZCaZGqTW6n1SUiVtEVhdDYmVBWG5YaQ1UOBwG0EiJoi6RkibQkpoggxJIq4WRCAiZiGuQiRGyW2SieaLI0H0P4I542SCCNue+SKiYPo"
weigh g528r4 528 0xa00080e00000020000000040000000004000000000000000000000002001 "OOBwCNDGmNyMgoiaIJQwhGkGIkg+8glopEIqJJlUqQQS077IQlKFZYqpZYMIi42e+KQI54mEgbAtIkm8tiHIyCNzkJQggxmIF1bmKPbIMQXJaJbIYly4slkIjWdWadCkWEIM0ti4VISCZDYSB0G2EkRIotzMwhciILIMSabICAw9slCWyNiVYlmsiIOSVbKsrRDOFUNTqSI4JpkGEfqK4cQ9C4SB0G0EjJptdCDWyCCGKJMMakLhYkjRkHtNGaRTGUqJInZlJZpGJIFkKlWLkhWJQUkQf41DpkKqD6GweBsgSOiqjNDDCM0iKF2miokwaEBVskgkaMotESIQxiTpFE0xGmijGxBDIw5CCDUthiUgqFC4XR1jSallQ9BoHQbMIMKEoQQwkydsUIP6MjiRQxEKhEgXIJEhLQkQs7Qg84syzMpCJYsxzokQH0PTTiYxBuZuGLmbmQeiWG4"
weigh g528r5 528 0x16000004402011783083ffaf99fffff76ffffe007ffd4077b0f92fbeff "YAEAQCmGwCLhIAJGIAJaoAZigD1QBhCAE3CAAmDAF+sAZeIAV0AIQQC+IAbEwEOIAFdDAEAgCnIAM1oAVjA3hYA8xAAhSYAJijwEIwD2wDniQA0MgDiwJLAFwmAERsAuxAAjtACPZQAgWwAmtAHBMARkgCNIApqAF1wB78AR5AQQkCMgBOEBkQGYwBwKAF0QBpDAM6QAyUAcXAQkAVdAHeCgbigBdRQCwigP0A1ggC6EA4gQtMDNBggHwEAESgN5gBiogCNBoEwC1MA/sB6jQBjQUCAgApgkNgiB+C0YjpkPMFEYokYOaIjWFiRDMGDjDEIZpIjMpFOizo8QY00pVRGJJZ6JytTBAhTCihkpZilhCyUH0RiSiCGIaMMeDdg"
mergeRow d528 528 (mergeSafe g528r0 (mergeSafe g528r1 (mergeSafe g528r2 (mergeSafe g528r3 (mergeSafe g528r4 g528r5)))))
weigh g529r0 529 0x2816d5002481c6717feffedfffff9fffbffaffffe127fff805ae7bafbffff "KAEAgJobAIGIALgIASSAIygCBoBAsAl8GJwE8wEkwCGCAC4wOEBVICJB8gIoUFkAXsB3oDkNAfYkXATqAKeYBZjwFwwugCmiQE4gElBqcB0FAYkBpoDogGfHkAgwG4gjAcbAjIB9oBTsAvUApsB0CQToBpsAkaAJdAJGgCHwLaBKRwECwHSKAkMF7ARRgiOBcCMFQQB8wNcF0DCwJsBdEhoDqOAph4LAQAkAQMCkGwRiAfiAMiApoCKgIiBjBwhYkCYwbCAKUFUHSBGwmFAoQGMHijQIIkKwWoJmBgPD7DiCgkE7BUcYRQIcEDApwvZAbQL6cGiApQRocg7Ig5BjBqzRxR6BinBCgIcCCgYMCCQIwUsFaDogahJAwC8JhhMUwRI0GBATRoWkEjMM2UMhqAggJIbDAgNCgogRoSsIQSxxhDGsGggFaCKCkE4WGoKoIQ2hg0FAkLw0IGDwuUSJMjkBCQagRINIW1BwUIwggezsMECbDMEBQpIQFTFoSwVsEokZEwTiQmKEBFEQWECGEBTLNKx4cFsUQeLEFEIJBcUEgTBtiBAoqSpTCCtsQIIRzhYxEyjSChCZjjzFIJKO2ynKQQ0QxDkZjIhUxAsg"
weigh g529r1 529 0x200000000000000080000000004000000000000000000000002001 "QCCBOGw0IDAoCWgeEEiQWsOsKCARwQsEjIFBKC6BKwXjQXCgdiAWDweFiQogLJAUCAxBGwoIHmBYQFg4egtJCLCkCIwTCgbA"
mergeRow d529 529 (mergeSafe g529r0 g529r1)
extendRow d530 530 0x3002e016000000000000040349e8000020000000010119900000000002819 "IAEAwI4bAyCAFcIAuoBkIC7AZEBXMBFQEVAZwgBFwCUHAukAuoBFoAlAsBtiACjkAKOgG2wPEDxHhABiQNCA0QGIUBZwFmJBuOBuNAMjAJcJA9MD1AMigCXFAIQIA3wN6AIQUAmbAJmKD0PAiASATAlQJRQtCwaA+wPoTA+jAPo0GY0GY4CawKcCmkcCaJRAUkCEIQoGQ/D4XAQg0BCBIGYbQQKityDdnZCEcqIIKIZGmyJBCyD3KPIii2cybLSQ0gTImUxGYjSQlhlYIUH2NQ2G0GEE0omEgZhtCCCmiyj2chGqaLIIYhkaKQlBEjjiDy2yiVQkqNbY4gSbbVEIQhzCWGdAgQUYZjUOQJEEri0"
weigh g531r0 531 0x221be130105612515595ffbfffff7ffffffbfffffb1ffbfc21ff2fa2bfffb "YBAwJIbHiQKzAhkAkEBugN6C8EkKHApoIDQYaAyoGoWAgQ8gcRowDAJOgYhkCowuLBYYDAQERQZwQIEMDHBDGHDqARvBSgdoGcEkMoVA8oLocUEUG8H7BHGIdBwgJ5ylC8JCTCmIFMajhkLjwyMFoEpB5x6BoCYUxpBxg6AEAgKQbAuiQCPsDQQCmQB+wMkBroBBQFRD5wC3oAs4wB4QGtAtIBvwM0AkgVAQMBlsAiUBYQCGhYLkAbIIwGKgEfAKWxBAHmQBVQdQGKgPyAZRAoYBJwNED5FMAg8DPARbA+oCigMqAeEBroB3wE/ARqAuoAjaAvQHGgPwkAgU4QAV5AEUPAjHhoSEwSIDMYF0JytjQGegwIAmkAmIE4sGyFwcHHMBWBoCIHAQg"
weigh g531r1 531 0x84b87f161405714ddd7cafffffeeffffffeffffe48ffbfc2dffff8bfffff "IABADAqAkADTrAmEAE7EACJUAd/AxIByQD7wC3HAFFIAK0DACWoASsgAoRACDcAewFQGhACHEAhCACL0ASXAH5iwAscJAEUIAb4QATwFQCjQBRo0A0KAJnAGgsAIWkAE/kAEIkAIqgAhxAIuJAEhIAdNAF6wDIoA9kAs8AKzlACmiAHCoAb1AKygBiEB8QIKAFMIAVCgIkAX+gDbGARcA08B4wFsgC6QRiAEUYATYQAUYkLAb6AUobBgYBNlAVQ4BZIA3TCRgFSHQEogQiwCHwCBoAkxBRgBYQRAEogEDArgkAssPCAcwjBqg3CMKHAhIC8MHQTwaoCPBhAlhcPoEkFEFYsEY8LhUDBB4PBRBcxxBRA1CENoGKB1B4xpA6hsRBEhyBtBLAhoMQ5Ew6gTIfaC0G0CIgIcEEFaAkQJqBEcyGwkh8w0EhAWo4tIIAhYTBpw2QQUyDo0qCxAmQiOgkjiggODINhoCEAkhsOiQ8w0QYQEsIQuwSiBKB+MGoOILxkFAVCU8IsNwwLBYLZAQBUOwRIJCyofBSwqQKkFIJMLwREEmBCjISw9BWQYVMJINIXCMeg9Big6Gh4RIhgsQGxo4IpoaJCajUOIcrxJRgg4RLgkEiSA"
weigh g531r2 531 0x11800806004000a04014181f9ff203ebffc87fffe04fd352a1baefa2bffff "EAEDAmAkC5xJAaQQQJCFoNQ6YHSByMAhwI8EKAiBdwdRqAgIFIsCYJAgoPhkGUFqMLDaDpAZCDwWMChBpAgECpAghkFcPwRQaoHqB2gmwToFRQJ8DDBEgUwRSsHSBAJDLAijgiQHyHHRBqRAuCAcxw8ELJEMKIQFwZhEcIGSlJBqGgIYbMJO0INESCxSjD9IRyBVy0iogsos4ZPaOLbbIIPJokxYgt6EHSUWQttISj6EmlYTajUNhtjiDULmpCGLjY+0oIoEMCYCQazihzDQgiCYwsLscFxyEoUgiLDImhBBAVH2goLa2wgQeQch6CKHTMSYIREUh6EIUzEFoZHIyCaEwnGI0JIpxSdCiGZBKYsSLqIQTEc4xxNtop0EohpilINOJBKG0JI2IaaQmmObVhVqnWLIJRkCMrR4lUK9EXII5U3RWCIFQbEiRrRBRRMIjQmMPGyJzBYcioTFDAqJoQGVEpDhDOQIlzIYYSJUyGjnPFoVOyRqILKBCBMCQSw6JcNsLiAyg8NDUjEQ0FQyXBMLCgkWjBkNsNDRQgEQ4LmDyGILnCpTx5BUOsfEITDyZxhWAggUAnBoQJFD0IIKQ3HHAiIHg4LIJwahcOQTIE0VBoLB0JBogkHAmLFIF8E7AmChqDEOCwQkBoxUGBWgVsEpBKBVHGB+"
mergeRow d531 531 (mergeSafe g531r0 (mergeSafe g531r1 g531r2))
extendRow d532 532 0x5219ac984153180917920d7ffbe8fafbff94ffffb50fcdf663ffbe9ebffff "KAICAkgjA1EAimARCCcCjAhsDdAXIkBGQGYw8IAUiAooBJiwEOQLiAUwlA6EA/w2EwKMNGAuMoSA4RaB4MApQYMBAiAK6ATKB5HoDsgLBQFuwlARMCzCpArCBAVwE2gdkAkoBQwGYxzAmQaspyIGTAUJgYA6AnMKBEDIogNoEY0CYYJGFQII4Go0E8FocAphoCMCchm0Us4gsrYgkpdiBBBAkRkEDDCDHbMEnKmMczIY6NcyVSNFNTEGESzshzRHRCtMpsludCkPViueESDEZOZD2aCJ4BAgJYJwUmBCgKqBsQH0wlsMCBsCtDCBixwgHZAOgjA0wUkAwjAQiALkxgTMLBMECA5DASQRMaYFCBegK6BpBIgkgZmFIHMHUXAuChJAYoCRJCuwfME0GLAvEArMSLIhIgFoQChAQGKEg/DbOco62Gw8YlECworDpUGAoLMCICMCcUYUmhDHinEtiHIxKJOIZBQhxEWR2FDhtY6SY6Uk6U6EnUUhiLGEZSHdyELOjSMxCVJyyiWkIZIlsgOIogtDNDjNijD7g"
weigh g533r0 533 0x503fbbd100e270309d1f1f1fffec03ffffb27ffff7ffffff21fcff3ebffff "YAQDAqgjBeQAlJALJQGFAkkAckBABQB1QCPMDfLCgkB8jQP0NMA2sDiLAU8AowgAn8DAUBkwTBQPwHogLcAkIwDrAQbAeRACJkAUsDDA0oAj0BCICUgSlAJ/AS6AS0BxwJ0HxAEAgFwyQCTsKwFEgHVALhARsCggrAYaATkCagCxCBMFyAaQkBBDAMA0B2RAoOiQmYQyMHpAbEARAoFrC6AVogEiAzo4Yjgywiw4cDQABADAqhsAUkIAEiEACZZABU5ABGUASLAFqMASxAFZQDmiADjjAAsPAFtsA68FAoAS+NAH4QDfsAysAX0LAEbwAiiIACFMAQ2UGMAZuwOIUAFKwAi2MAP5AGZMAIXEAEBEACIMB4QAiGgC0wAgeQAaiUA/8AJlIA6EA1sA6MAcywCYQOBQH1AE6kAE0oA2kAQUgBmhQB2EAVEg2YA8bARKAEXQBaogAUQGAHNAKVCYoCUEgGQwFyYAjcAQVALSOAIsUEZAEUgDVQIsAVyLYbAFVMBLMDUcB0BEagF+JARI"
weigh g533r1 533 0x1199881048301d4ddbfd49fffef57ffffd9ffffe80feff457bffe3fbffff "IAggKIbHCAWEBWRkCsF8IsK0JGDBkkehkIQRiSjBcE0cPC8EQgIwgUGBAgEQnDKGQoNCjCZDmGIREwhCiCJQxBAg1Ck8FJDtxCBWQMoEUEyEIErERyBAYyBHFoEwkaMGjSSCjBIYdo8IDx8eqchRckJAsMcQAICAnhsEgwBDkA/kBnAQMDuwQigNQwBDwJjA3QJoXAsQVEAgiwLMD+IAkHBmFAHBAkIC7BwNCDA4EAulDkagKsBqoEaDxQhBygLMGqAzGBJBfA4oBQmA6QE9AgEAmoD5AyIBgCAjLDMDyJBQhAoH4gKFBDD6CiEhgFDKIAjjQQwRwZkIYCEgXiwkYGxwWhQEBwyEhNBoKkFAEDAnhsE4gCcIEkBKgasLRokHow5AjAowJ4kCkNHxTBxAjCwUiSxxQeEB+EQaEApjQVscQCeUEcGqBZCcGDKUGsGSCECQUCDBCUkCKxULoMoDnD6BrDbAuIaIAqMGKEnDhjkoowGlCwmJHmshA9Mh6CA8EcQZsPIKDQwNCxwgKEChwYM"
weigh g533r2 533 0x67f92d302dff000bd9f845ffbf802ff7f147fffe00ffffc81ffbe8bbffff "IAQMCcGwsMAhCA7B/KwI8E0JCALQwF0GTBMgXCQIowbB1DLHQLAsCFBeIAgwYFB7FMFASBCwejAnBYwfkAoFUFKB0gfQdIGpQewYMCJBXDDDUOmB0QUgTwfIELGIJSiALLBTEQUCQWBkbCZB5ihYU2gQQRjgjBIJCYcGDhakHGC0gRgQRYAgICoGwXCAIhA6QDmQCTASULsCQKA0jALMBMsFcDzAnCQajAQQtAsMCZASYsCRBuIAxwIRQPcDqwEqEQfSsHgwNQXHAYBAMKAnICXBRCkDSh5QJUBDIHMHEDEJB9BBDhAE8wF/BTSAvQYoHYrBfAVUC3BQJAzjBQ0E8HooGAWBEYJQVjQQIYUExQJQ0NDQUBEEoksGA8PEElD4eBQHAkh4BAwIYbAgiAZkAriA7ARFMTBSJAvDArLB8gJiB0JAvjQjArsDJDAsOCh5QREYRFwESw6MHQMrAsEHEBvD8egclBMUCEQH0JlBCgWszApEBFD0dAtMYgMjB2IEMC+FWNBCMQWkEwUD5yEBeExJwIDECwSB4ocGg"
weigh g533r3 533 0x188593b121d27a01178b0cb7fbfc3aff7d003f77f00fedfc4fbdbe8baffbf "IAQICgGwRCAbCA2QDPAmjg6MDiCiDMDLDwkDCNAowITD0CILAqwsJChQKcQw8EQTQQsHI0FjAkEAnkBEgIKD3BpnBQwxD0EZB0CCUJyMPQIqAqsEqBDBKgpBEgoYKNICkgucNmkaHjQVQkKHhIxAq2gQIaNCcos40aNDg4iCwsMBENCxI8QLKAgwIYbYgOEBAQ5gowWILCBw0IwugRw9CAkEI4ETBlBOLDIkNh4QNLDDDpA2YLoJMOCARoSg/BExsNFDZQVvDzBnZRYgErKhZwsOiR8bJQphZRhCD0iihA2NQ4cjEMQrBEPRBgIxgAEAMCcGwApIIACCZAgQAhBADgwtACcxAAhjALWIAFuDAB7EA6sAz6AGLIA0AkALFjAL0AX5ALYwK8AKFiwMcAIuCAFZAKyUA/MAXiwDEhEATVAPOwB8AwAYpAC2jAG2EAuEAG5oAIcIA8kAUkJANTAZTAFXwHDAEWsAIyQAgSQAVygAgWYAT7ALpACCsALLICfAcjACBYwCKgB/QgDmYBohIAbdAVIsDoFgDsFAIlAOqOJAOcYBxsB2oA+kBCjABVAeAfpg0QBOBwBZA2Aaw"
weigh g533r4 533 0x16e69450c02c049d89c41ff9f8027f39006fe7e00df8f800361e01bffbf "MCIEobOMEkOUIRg0UMLPaLGigsNUIMUMFxggocGscNFMeQ5kh40rGhA88syEsk6FCxgIgShtCBhAsKHMaKFjRTCCKJEjTys8ICxQ8pDhEa3GDR7FEOYYh4o5jM448VGokqEsotDgYhuIIREIRzF0IYyRSUJQ2RyC1IEkEXbY0hyEJZXqZtmYzImk2LYyGYJISQtDUCiGoOIAQCArhsDaIAcJACFkA6kBhA/QOjAJJNBcIAJgMCsBUQHGgGbAJLAT4kAjY4AhLAWsApQsBsiQCSQCdFB5AYbARYRBzAhMGowH0B0MFhAG8YBioByQNCAc6A0FAsQEwQCdBowCowMDA0QIUHUCuQCswF1AItA1oBrsDhKKAa6B5A3IDQcHgYAnwI0GwoBADxEhwOBBcMjgI0CHBIICKAzhhyDwJaAjCgIsDqEwRFARIVAoCQKYcCgaAkAjEEMQpCy2ySCUNciLJYkw5MsULETiC5UQ4RETJ0EGRFEOyoohUjEZMkSRqlSF0iyCmhDR2MQyMj5plj1QioK4bQtYUYVjI"
weigh g533r5 533 0x10001220070589ddfc4138960027b79047f6fa00f6d94013dbe8e2ff3f "QAQCAnhsBwCAO5AIQgDbAdMDewMkBqCQCUDAPpACQw9AKgJAIwMBpAI7AssBiwEmLAJ5AbQgH5gHBASbASwRAJfAKEgF/AjjQH+wMRATCQHuJA6wdsD2gfMBIwDZoC0gDPoCoYAjEBfQPkBKoCNApoBjQEWgCpiASoDxAXc4gMGAwkAxIwwMwG4LCg8ELFkAilAjQwEAGSUIFATI1mKcDcERIbBeLAosYEgLA"
mergeRow d533 533 (mergeSafe g533r0 (mergeSafe g533r1 (mergeSafe g533r2 (mergeSafe g533r3 (mergeSafe g533r4 g533r5)))))
extendRow d534 534 0 "g"
extendRow d535 535 0 "g"
extendRow d536 536 0 "g"
extendRow d537 537 0x820000000000000000010000000000004000000000000000000000002001 "YwGgbiEIRGmsimQ90kE0ZpBOPRk4UaYztSGelSdCUtUWiY4gUQNZoxHgg7hKWeF4wGgbiGIapJMiiW0RJBlpEQbiUZOFu2ZJlIZ00nl1VUJlIyYWQNYSmQThTiYyWeHY"
extendRow d538 538 0x4410000000000100180120014104824004020020480000100000000003821 "QkFoI0ISSSSVUciRCCEPIIZCJhK0ZCVRVShRNNGtPRlSVJUREVC000JQ"
extendRow d539 539 0 "g"

theorem fiveB35 (prev : UpTo Descent 525) : UpTo Descent 540 := span% prev d 525 15


end LeapsInBounds.Proofs.K362Lower16
end

-- FiveB36
section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace LeapsInBounds.Proofs.K362Lower16

extendRow d540 540 0x88000000000000000020000000000020000000000000000000000002001 "YwGgI5EZNbJQlEZCGjUSQhmPVGaYSuFtOYhElQxLTpktmTZkmEo6MhyWFIQglQURobuMBoCORGTW1IJkYgiQ1kiCJD1RmmKiYYVOJJpJNGtYjZW1aQSYqKj4dkhaLgtQhBmEom"
extendRow d541 541 0x802001000400000062401094480013108000c0101002000002a000363b "QCCB2GwWDAoQcU8F7B7YkF5AoY6HFcHo0FhDkOUKQoLB7aBeYcKBeIcHphwSB+QFZEgqlCsH5QVoajRQoH5QMdIacH8VMhphrAxpD4accGWhwZHR2GmGm"
weigh g542r0 542 0x22aaa2ae02e200804db6720b8007fffeffffffffe804f977ffffffbdbffdf "YAQDAshICuYAkqDQIgGGgNkBXMBkkAbhAYQFFAXaAW0BiQeB4BjIAwxgHYEwENAcUBtoBcQMEEqATaAVpAECwEdBSgEOLAY6ASMBXMBcEATxAdQEvAXKAX0BewI7AoQE3AbSATsBBwEQgHigEyQDewE7DSAQBwHcwUQcCgOJAGcgGGKArmAnIF6MFAbwyw4QJoCzBVAyFBRAwDBgTlBpAnMFpAeoGsGkCCUEsCiEAIKBSYHQVCgVBGDkBggBAMC0EgHmYB1oA14IgPKArwEiwMJAGMgFmgM0CTAUSAR8BNwHyHgHogEaYCmEwFPASzA0QHNAbiSAzkAXTATcB6IDILAgoBIQECwXEASKAYqA8wFrAU6AVcDxAZ7AZkBjsDBASsBqoE6AhEAVzAVUBSIBriAVsD0gFeQBDmAuIBooFiBuIAoGByjBIcgMMGSCUBLIInDqB9BSCQDogXwJjBugMZAmwISCcPBQF6AjGB+ERCBGDQJIGwaAXI"
weigh g542r1 542 0x802080000000000000000000004416000100421400000016010850003135 "QIgJASKajAimOQQhKE8jFWHhaMYUE88SiySIUjEbU6KLpEEkOhCOjMTK3PEo0mjo5DNToowkYOaKIJlREFOMTJnQe0MstBGiAqg/Y"
mergeRow d542 542 (mergeSafe g542r0 g542r1)
weigh g543r0 543 0x208208269ecba499cb2dd25d65ffff7ffffffffe597cd3fffff7dfffffff "YCEAphoPwsJIMCAwESLDTDhkgzLOQHMQIDgwEgkFMeGiIfBSyQvDUWYKMLToMCQSMEEcgSFFkExkMRrGQ4ghC8SgumiohgghkEQkRPBChrFQQoawxBNGyoXD0ZCIkxgtCoxmEsKiTtlICVsYMHFyjBxQuYUAgwK4aFwXiQoMCwwEKLTBGQIINIJRsKocwsIYwIiRUFYaD0E5QzFTxxg4yMJCQswzGoYURGMVGwpCJAQJTR6CSCkIQ4mYNIEEPsJHEIFcewvGQ/EkCMMRzFwhCqC0pQpRQmhwQaFMQyGbbYI0QaJGsQzGjAqQaYJA"
weigh g543r1 543 0xe49a680ebbe936d65c24ffffffffffffff5d7492ffffffffffffff "QAAQACAwBoABAlwAPwAVAB0IMAAWcCAAVdEABRosAB/YEAA9xIAE+SAApcQAxVAA1dIABogsABUtCAAOO4wAScJAATOcABHkBoABR+QAU9QAEUxAArhsACgPAA0fwAYowAONJgACE+sADKFAA4/IAB/eCQACEFEAAw9IADk0UADHhAAXjjAA/JwAOHkADPrAAQnbAAU+TAAQ8sABWqQAOsxAAPekABNmwAEJkgAE+IYAB6noABasEAAIHMUACj9ABS7AAU7kABKtQAEXhAAW7SABQDAATuEADxpAARIpAAEsjAAYNMADDnAAdFrAA3RwAL80ABc6CAATUQAM+5QAM9MAG6cABa6DAAdpkAAg5IAIvMAGa4wAG1MCsgAqWQADtgHwALsRAA6ahsAFahgAjswAJQwgADKvABQWUAIYlAiIABjwEAOLAA8FlAAvZQAvY"
mergeRow d543 543 (mergeSafe g543r0 g543r1)
extendRow d544 544 0x3fffdf5ff7bf77f5ddd7abeffffbffdfffffffffefff7fffdf5ffffffffff "RAVhKaoqMkiKkkkqFKmiqkkkqKmqE5KqIkkqaImqSSIqpI"
extendRow d545 545 0 "g"
extendRow d546 546 0 "g"
extendRow d547 547 0 "g"
extendRow d548 548 0 "g"
extendRow d549 549 0 "g"
extendRow d550 550 0x880022000000000102a01870460605070142b6124814120512514095f1 "IBCAmBgchgWEESEmGoaQSShLCZjixyGBAahxjoJnEISSMEoQRBYLQhEoqMywhMgshLDEfOiI4sQxxBs6JHzoMI6OsaQdEDiiDtnQg7YkyEDkOM4oolC3OZDMwQc4sQYwIgQBgcjhY5hZgkhwRFjQyjhA6HDBbFocFhwYCpCMhBaCTCqIjijs5haIQ7PFhEgIgQBgJIcGjiByOQ5hZxY06HBAMo4wWJHDBaHBoKoiOc5BZQqQgg40hBaCSOYWiHI"
weigh g551r0 551 0x6ffffff3ffffbffffffffffffffffffffffffffffffffffffffffffffffff "IAQICgGAwgEOKArjAwQCMg0YCMgRQ6wEOQERgK6DUOoEhQEaEQfCAfMEMIQZIBGjAQoDrBYYIIFkDsYGQTB9HFBcgLQgCRAgoE3AiMC1Ag7FQJ6B8YMMcgTMPQKlRDxUMQKiCxAIkCelC0C6cQwIYsKxzZR1BpgkMUrNFsUGBRmLKNbKAIDApBgMIBzCgCKjBxAUoD0YPIE8DcwHcQFRgFygpDqBwUBnBEFAgGcJoZAlwKqAcQ4BsQKpgIqA6QHuYHoTAQkFSBowKiARogBxMCdAowL7AR8BIQOzwLSApIFxAUlApQRMBdwRkBYwFugNCCiAgMHMBMwHGcFM6FDAlBMgomwiJYhhwMiAWkBEYEwgTMwsUOFCw4HhBogNgsCoEICgGBCDooLjDEEJGKmQNkOYEaHxxwqETiRCNLaDgwUg7FGMjw2ZhMeY6DogOR1RdQiwtLMQ1x6RxCHkDUWYTDKNLaExycZDJ4wzIVuJRoogtiSBIkpLZCBZIhmLkR0VA"
weigh g551r1 551 0x35f2c23eb6e86fd7fff3ffffffbfdfffd7ffffffeffffe7ffffffffffffff "QBAgJwYBOgPooDaMBQQEiDxg0gTwIjA+kHGA0oFcERwEgEQsJEIOQJsFCAR4wFaAuzGB6h8C2YLhME0KINMFaA0CAI0HCBfDcErApQRQSoFaCyBwJCaB6QCyUJIZAvoCCQCbBig1BtAniAXIwsRMxPEMMiRIgSHCGEBQ0ex5xwRIZmYVKDkS"
mergeRow d551 551 (mergeSafe g551r0 g551r1)
extendRow d552 552 universeMask "RwLY+uXqeu5Kr6+bq/r7riq7kqvr5JKiqkk+vqpL6iur+vuub6+qkvqeuXq"
extendRow d553 553 0x6ffffffbffffffffffffeffffffffffffffffffffffffffffffffffffffff "KAggIA87IYwkSxzAnmbFINoCFBGcLGCaCUPQVQ8UKwZCgILGCA3EsUgnCEH0KEElD0FQsNQ8JBAhCBUQEJgTIMQQMYKCRgkgSQ/D8EZQ/DRzIEdR0GLHRRwYQwwgIAkRpQcQyAggII8UwyYgkHLCggE0SxKHx8CBFnGGCSBTBJCMLlBFDYoIMJsCMXEFDSAgQSEGlBDBULD0PCRSDqCcEzCEeUSgTQRsUKDpiobC8GEJlCEHBw8hiBFTCxgXoPQ6wiIAiQmUHkPgCAgeDwG+JDQkCywOYgBWwKDAsIBHQPCB4NAwoiAIFAmFAfMDoNC7AQ5QN0BKsBDICDNBHAUpAG4UEgwCMYBEmAQUBHQGtAQrAzQSnAIPAnDQFcYHKB0gG1AsFAdkCKJAzwfQCAQKDAgwPBQTIBaQPjAkiA1A2FBJAUjASIAgIH48BvhIBPsLMUUDhBewWoKwlAbMBRHDxgFwgpBvBPAXZQH/ATI0BasC2UG8rBQgFnPAIVGkA3lAXkWLASsBDiQLKAQUBfwUEA1QUlATSAZxAZCgMZisBcwF1AQZQeQFAcBTIF8FEAiJAGhA+FIgtCjA4iAEuYBPEBI"
extendRow d554 554 universeMask "QCCAkhIG5g0MBUcIRxAYQQQugnCRwUGBRCcOoVFlDkODQqcEEJkBjCsECBFCYgJwQix0IFC0KEBXDsIILQRoLwqUKQqhUYgpCgoGBg1DMLIIQ4ULQocEUKwwg/CqDUNFCkJoIQwgpCQgbHlBJDSCMJg"

theorem fiveB36 (prev : UpTo Descent 540) : UpTo Descent 555 := span% prev d 540 15


end LeapsInBounds.Proofs.K362Lower16
end

-- FiveB37
section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace LeapsInBounds.Proofs.K362Lower16

extendRow d555 555 0 "g"
extendRow d556 556 0 "g"
extendRow d557 557 universeMask "QAgMC8EgUCQTiQTkA4MDPBwwKiAsIDWgOEGIkE6AuoCugLyA2QNKA7wMjAhDAXkA/sDZArMDIgMyA6IC5AqEA6sDfAijgUQWMDIwIaAloDkgN0HJAQwcsDawRsFcDGMBegJ6AooDugNMFyA4wOTAhFA4IDMgLyA7wJhAUQRMC2wUMFEC8UD5A2MCgUEzBpA1hUCWwiNDJQ6EASjxzCgTJEhAYGxYkFQk4kLjCMIME4SEiQyJFhIS"
extendRow d558 558 0 "g"
extendRow d559 559 0 "g"
extendRow d560 560 0 "g"
weigh g561r0 561 0x429baaf757f96ad5d5d78f57edab65a75bb966dbef54556ae49b4ffabbfbb "OAQICCCEEbAgMHpBhQUQ+gJ0E0EZwJ6AzkAmEHkA7ICCLAgsCYJBcwKME7C0PhArBKYCRAqGCCBLApMFCAgsHaBigfkAlCgJyAhEBAIAvoHokFLBMUOMEEKwIqCRAeCAlBaUEUKoDKHgZhYKA1H4XKcMgqGDwkhQkEhzAEDAighCLAsMG5BKCrAksFMIwgcyA0EArkAokAnjQfsHjC5AwgIbAhzMKwVDmgqwKRwLBmg/FsFyGsFKBqg2wjAnigJaA4kArEAjEAyoYJDyB1B6wVoJsGk0CGgIpAfCAdQ4YGaArgkB4JPHh0YEDiRoaQoNlHiQ8ExQBAwIgIQZME7BOSgRsCnB4wUQdnAgIDKQCaQC+QCigKIsNsOsFxAUIMMF2gdQfwQjgmUCiYEkDAYrHMagRlBgg8QCKKBWgNpAbEAkEA5oCQLB9BmwJBQISB4gIpAbiAvBAUTBagIIUZjhQImIC5wxHGHh4KDgTHEDDgTBwCDB4CEErD7ChCoETChAtHCQeCAVkBemLMwWMFBAwUEBA9CwRCyChwRGGoIwiwuUHhAXkHCgSoF5ASEBKQGqFCUjxpQ8UFiCDDUMCARwkUGEeCYJihZkFCBQ4gwaECggJEiSAyOEzCQSAkZ2UuLoghkai27Zk5FQRmsgh7SRakIMIIREiDEMQxmdigUAhI0MW3R0mRiGkOYxaYSQlBpCkmRCCqJtOm0krdCHQJkBLgii0Ng"
weigh g561r1 561 0x4000000000000000000000000000c30002000000000000000100000002001 "IEQTAhY96ESiCIQQxCEOkLEhBpzzAicjM0YpCDCEFEIQyQmsQ00ZkOIJYgQEQTAkbZKEHKIMjkIREEIgREkaZzzAgMyldEIiDhSMIRCIglNutEOhASJaEBoFAMWLFIYMFo4sQzsSQQINE0OMLFSmIIO8kYjkOKaFEEkRBiKLNGMzZikOIdFPoS"
mergeRow d561 561 (mergeSafe g561r0 g561r1)
weigh g562r0 562 0x3fefffdff9ffffdffdf7fbbdffffbe9ffffffffffdffdf7ffbffffbffffff "KAQICaCMEQgCIgQEGIDqgYnCiBzA2MGhgUoCXB2wTCwwKA6IHCAyoEyBXDo0H7AhwkUKRrB+UHcDCwwgeQWoGaCqBPC6AmNQmJBKgfQVMEBgcIGMCmxBw/BWwWIIwO6BWgogmYZBgIB3BIUEsG7AohJBMSQcjsJNCQ+CewgMQEIKsUMCYkWAQICOCMLiAKCB8gaIEyBWgZQRmCyA5QKjDxgigfwJjBYLBIIBmgZINIFqAxIClDQ0FDBTBKUGlMCqUF0CQwRoHsC6geoSwVIGxAYiwIECQJAioF8CQ4gDCwUIHcCIcKoMMOxYkExQYkAuhIJmCQpCQ6IIcWB4Dxg0JHjB5ji52BCAkgjYhIKoKoIIehcWYSsrIYiCUcxgswoSQegmh0QNCTLOUfseU0JMiEwkiopWxMUJMhscxZhKCUMsQcbCjHIVFoIIyFxyHEIICMSUVFsKhJijBRhkezBMpRDLQLCAEDAlBtiAdCAMiCqHoEyARqD0HpgeIHcC8x5gVoH0LsICwkISAokBAgSIHcEg0PsMw0UFUjAuFGwNzGnIgzB8UHooFCA7QLzBOIBrAgMHhwN0MsMJwMiB6gSIKw+gLIwLQXFFQXsCIBMCwkICmhpgtOIBQPFhUWJDkwdICoIDSg"
weigh g562r1 562 0x7fff24da6f5cffff7fffc5e7527bdd1e4f32f3efeff7fff4ffffbfbfffeff "OAgwJwbMICIgOoPISgUoFyGwuYyBxBCw2YJoEMEY4WIBCgTIegygXIIR40ETCUWURKwflD8FrGIE0EaCpCxiCbGwuJCaC8EQkegnTOcOwVMYg1BsYMQohTKZMRHiQaBIzYwgoQ20G0JMMnEASjM5SnDwJBA5AEDAjgjHiDoGJAI6AjoOwaGDyA2QMLBoYYgJcGzBSLHiAYoCgjoHiAsIEcGo0JMRCBQWEAyFBZAgtoLQsgJKBkwVoCkwRigRoCvBaw+YiAgQJrBwcCXAhFcNEGIFkLIIsCEJBVAhmB2wIYKTCAdxwbIEg0JMFwTA5DpgsCccEIEMCGCsIIPDxqCcLuYiExDHCxwgKIIEOgqhUWNOynHMMlCEIsWgjDSHIqcw8YgvCTFmFoLwsKCkIsQh0WhaIhc6MziSRBQjFMMgiO0RtjnU0QJQ8wqiAqiQTBtBBoiKkWFEPIISRKIEGJRIlpWkVFYzTII051KVnu+VCVhIFIbIIYoiaEELYg8jIYqIPYghCGOOOzCmJaJKZhAicrIZosgo8xiKQsiIMIZyAiBQCMggiFkOggiCRcICwhCA4aIGkEoJhUZZVKxQmGTokQxJhKPEM5xUzrCCIQ0yEkEiB4"
mergeRow d562 562 (mergeSafe g562r0 g562r1)
weigh g563r0 563 0x61d3ff63be5befb3cbb7c2ed6f1a4da6d7eaaffae9749b7baeafffb79bfbf "KAgwIobCwgFQgSjoKI6BLBMh4kUwkQF6BOwUwSDQ2IC6EIJoJoNwsgWDQkx0FpgdoKGDsNoFjwbEBOQFRWJHGCJByCDJDqCRxkEaCDsMoQwVwZjAugmQNMFKHBIYhgXKIOERQJSgRxsKiCCWJiTAIICOGwgICAgqDaBQhyCkIIGJgowQsMkFmBgg2LOKMgkh6D0PoE40OPBYYGAgOw6g+YehTMYaJBiwaCQiQOIhyQTIGbCcJIiEsMQTMMIInEIWYE8KoE4cCBDBE4TChZBAaDCRSAtG6iTCRIkQG4BAwJYbBMIDQgEaCSCSBegIMIoCwYGjMwIxAZoCEwYQWoWLBOIEIFKOgwgbQygJ40GjB5BYYDIIC8GaAhEBWQF7BTA3FBGJB2wQsCuQHKDTBtB+g0cFUCMgXEAlkBYxkDGyCQXoERAXoNQMCFBQGQiNGFDLGCjiQRB0cYVHopwkDMgwYCEQAQMCOGwXCAgKAmIC4ggwICCZgLRgZkHoGjA5MJCwIwgG5AcIHyBfMgKI0E7EwMJQhBugUGBHAgIDAx8CuQZIgewNxQ4JC7BSwMZAXIHRAWoLiATIDOxUCAQKMZCxQNxwUoIED6D0BKIPBQIDGjEOU8EJRLQLhQE4FqYcY4c"
weigh g563r1 563 0x65d75df0fa5b6e974bffc7d86dfb9e6cbf4babe7fb7cfffd2abfffb7dffbf "OAQICSGwI4gCEIBegugI5AIECIg6YErBwcHKCLBVCiHiwJIgECBcgJCBYgSwZoFI0EBALJgKaBuYCLBagWsPQKJAgwJ8E7DCEjAcsFpAIxQIECEgscFcCqgYsF0CMh6BowlAllBqJGkBYwIaA1hIUgiQJiiBAoSHMOmIICIwaDMgTcUIDwOxIAgICKGwKIgD+IAlICsQDIgKMDIgECYBYMDGwLxgEywVQEIiCwOIgC8gEKgYoDWgIEDcgMY0PMGkBQlDcBGIDMYGUBWoBcMBBwFmjoOMFsDoUCSJA9MBIsCuQD2gwQEaATxx0DigFOwSQESgdoDIQBHlAQBwJ5gJ7AIUgsCAD4LPDhwRhEPhIgwWBOAmBIwEICEGxogJCCIWgujoKxqiQicLoWwnINCggqFoLoWgjFD2Q4gNmERxQzCxBrUxRgwIuQNIQwxECREaUKwsQIPElFHCYsPhIqQSRSiYQK0GiiYcI2EWFmCAgXQuU4CDAkhseIBKICqBCgREGxSBQYYxLBAQMILsFA4EYgJIEiBAQdGoFIQHSDyIrCcERApaPBMUNCTsUw+QLoKsFItFCsEJAvEI8E5Q0JBOQJoYwQgiBAJOJIEBzbhdiTBIYJw0JeQh2FR7O4UnQXsNCQShsghiCEIquYg9Y0oxEePQnSRtjijrbZEXQlWpCEiZ0ZtCQShsgggiqaIWJTISE0KaKWPT0IQkr2Fm7kRXQohVZL4xmTQ"
weigh g563r2 563 0x2000000001a00000000000028000200004000000000000000000000002001 "OJBIG4hCGmiHRiO5JU0LQhIiIeCBpvIS49GRJW0IabyEhBCTCwThtiGIpoiS0LIdldjSCGRqVhDZVaQljCDimZEk9CmiEIdZUdmIGgThsSIEiDkOmU5hbsQRorzjTiGjoYiJyhMQUsqOcQhJBJz2Uow5xJRMwwQMEjDmGBIGQbIIKMpIrKY7K4nY0ooyOqVpBcoh0jEKpS2yDiNicyKIKE4lmIyhxBVuSMgQuClCISYShZBIGoI2KImQloxkZEKikKii2ISImqJSMETmOpiSJtyk222LK7KZmQJCGIF4yLmhNAcUMQmSkMQ2aEgagjYiiJpIlIximKZO2LYoiZCWjBE5jqCNGRCopCop3KmySE222LIYgXjIKUMQyaC2ZEiEKQOZo"
mergeRow d563 563 (mergeSafe g563r0 (mergeSafe g563r1 g563r2))
extendRow d564 564 0 "g"
extendRow d565 565 0 "g"
extendRow d566 566 0 "g"
extendRow d567 567 0 "g"
weigh g568r0 568 0x40009fdd747bfbe690f7a0504faa10513fe8293ff86a057e4c68ffeaaffff "IAQMCaCcIEAulB/BSgOk0LHIiCAMRAECgfhEHJA8QFM8IIJQLcDQMB0g2YEUeg5BWIBhBYUfCcCbKgIqAnIJMJQRDAwQCCQxAKSAqHDSCcLFDMERAIcFcCygIEewoYKoEsCUUFcSgZhQPokMhoYFhpQzFD2WGgYAgER4XDTIghFmDAAgICCCcHhAJ5ATQJDBJAtQFicDwgFiQC+QBVkARKAfYRAqkA7kBhDLARUBrwPowESAsGAkEA5mAroCbA/FDqA7sBZwI8D0gZQM6BhArCgGUgFgQDSQDYQBpoCuJCpwPBgFeUCjAnmBYgXQKRQEDCIZEsoSAhziwUIKgQQMwOBIwEI0CAUVBCAQICSCcCAQCOUG0C4gaJHAiIGRAIJAJhBCAhhEExAWmDaB7BFDwsCJOgwYLMNwyYFyBTCJgugQoD2gyggxUEQoPIFxAREBgYFokGcEJRbCCA2wpAtMF4kYgKEHhQLEGaDAXCIVHFFhMJBQQYFbDcwYDcOw8Dw0JpiApGx6K0"
weigh g568r1 568 0x5100321b0643dac5507730100e1f75215fba705dcedc0512b02cfffaabfff "YAgMCMCcBRiAdwIsKkAQBwKCA0kATpAOpAPiAcYRCxACJkBnA8QTIBUoCOLCcBHIHpgTaBzA0GATrASxQWTwXMBwoCagEHCY0BbIDyQDuQGRAHmJBOgdQQFC8HBAEWgHQgOIoDOgNkDuUBfMDyFwZhExQmhEcERrAsiY8QgsUOBgCYNCsYDAw0MDARgAQAgIAJwA00QA8xABd6AfqAJhAHsQAnUcAL2IAKMEAGOkAHhEAFIIAOGhEAWgQAO2FADG8AYmgAuZCUCuFABPjAMZACAhgA3YgCuwDgFBJAGAIG6ADd8AVbAOSgIrBVAEoigAm4gA9qQAl5ACEEADv6ACcYkAJPweFATqALFAH6oAJGIANYsAR8LANFAGaFADIsAdmgBIgXAKgFQH0xIsBJigCsg2A6wBt0DmBSAsg"
weigh g568r2 568 0x4108d01a0703cafdd0f3a0941d2c99095787fdffe649253a00a473ebaffff "IABADAkgnACa5AAjqYAuSAFdwAq/AHvHAF5oAIGiAGeQAZKgAzoFQFcQAoyAFEoA5EAL7QCPjgAiYcAVswAogIAFDQBLZQDssAjSALtAFkQA22YAUKKAG2oAJCEAP8QAJQkAFPoAKfHAFUoAejAGGmJAEeQG2gAtrARMALDoAICQCfsBPmAFKIAcJACP5QArvAEjIBlBcAWIwH8JBQUFbBgJBwFwIQsBZIA2cH4gDpAE8lHnA9oBGiwBVIdAKOQUIArmA+gCAgIIJwGYQBJEAvwywIkBiQFOcBNIBgEARJAFUQDigEkEQOgkBsQIyGwdQuLBfB4gKZwOCAswE6YD8wEoUGTCiAYED0QKIFsBGigMqAIgQhAEcQCUgKZwJqBbAvFBMgjA3oBxoCGgP5BpgXIBhGAjwHqCgYCEJB8EgoWKBXAiA+UQLGsFYEMCGCcQREEQ4wqkcIohDkHkC6DARC5DEJChDwuLFSIIGFskOGGoZHFFojCdR6CBDikiECAgegRHEsIGEkNESMjKYasJFCESiBYkhzBIUCUQEoUKDtSISZDWOFg"
weigh g568r3 568 0x40091ff88c83ca800057a23aaf6840075f80003fff4d57ff81b4ffeabffff "HAAQAgIoJwGcQApZQAgBAKWwAQawCbHAUJgBg5ACjEADI6ACqgRACTpABvxAFdADDsBbIAIlQBbIwALswCxIBpGAL9AGkIG0AElQgAdEYBcwCaoCKgAudAKTABDSgAhQwCsiwAkIgBN5AAo8QANIEACYqADSxwBySAFMwTFAIzPAGYsALhwBfsAIHoAgTAe0AauYASQwAq0UA60ATcgDjhQBNoA5UAy4aAfwZAEmoBuMHwYAJQDEFDCUCMUPAnYzWemImhVlT4VkQhBKLSjEonn70uFJQ8CtlTqdqSIhNiZFhSRGQSjaQyke5u1u4QiAUgv3pUIRmRkqGdbdBhGaWKSbpYqpGRkqdJ4pJtLmSQgEoJ0Rl0n52mSRBeRFkINSmhJpBVKRiGkJ2K9pUJSRrYkEgK2IIkdJEZGQiQRZEV0t4wiikasgrWZCmikh4iYymemIBOCeRFdL0dJkYiE5GTTVYvQt4lG0VJEQoikQhjJkZqSZiQSAnIRFdLedopIfYgiQwiikEyJhBJEZGQiR6yCtZkamemIBOCeRFRGIakRJGkEWRF0n0MpGjWK9pUotIhJEFWkEaRukOBMCtlJaLYhIQQhGQihUxbNJQIHQo2zkiiIhCiDJCcoinbRCCDGbY4EwK2VkNZ2iEMREIEzEZTEdi3YtzGSVi1IntjDCCESKcgRdizUUljgTAnMRlMR2JMIIRIoVZWQ1i3YtzGIEXY1ohDERCCUlYtSJ7Yg1FJYaBYCcYFRZjkKYSESkGFMxljHSOYY0c7OfKjU3EsooiECDkEoQcyNOYvoxCNnokpRUo"
weigh g568r4 568 0x42821e5a04478e85f255a1910b6c01615f8209bfee1d877280c8fff2abfff "MGgWArMTGaPKIFoggYQyMFWZIsZOLGSJmZBRjMhVZBKEI+ijRAVMj4gSQSlKymOjyiChoFgJzCMuxk5yIWQYIMjBFiFGM6KLGWiGZBQg0hU2hCEo8qixAXOjZhJBJEyymOjymKEgcAvyacmciIQhCEMjBFERSNyWFazGIiSGyaJJIutCmmMKiioSZklQcrTREBdIBASQRREISQBAgYAnA6kAtEBVBDEICDAQ8LnAWCBmQHggCGEwKBAOZArATc7CsCgLUIiATEBcYDagKBsFsKkCUHqGsBOCwKCAWAgGZgI5wZoDSYGCCjAjw/DjAtsCQYOCAE2AggIIJw8QOECMENIGEMxpwZIHhAVkCRAZIOBEOEDxFD0IoJQ5BWMCaCZxqGw+IBBCRRsdTDkIwZIJxqUIigeIGRAkQFZA4gZHBAwkUagjHIGVQ4gnSGwiYJIJGD8IoIhcSBkBA"
mergeRow d568 568 (mergeSafe g568r0 (mergeSafe g568r1 (mergeSafe g568r2 (mergeSafe g568r3 g568r4))))
weigh g569r0 569 0x192c090f0cc46877b00d0de6040096440c3ffcab97fb9fde7bb0df7fffff "IBCAhhgWgiKHjBBDoYIFxTCAqh8Yh5QwEgqZzkFxqCYkiChDQmQKxcUjRaCjHCSoJxZysIDgmxRTmMcoRJOhRBiCEYFhRHjaGmQqJYkoI2BBNILKQqkY0QY04AEAMCgGADSoBoigBZ4wAn5ABgaAO6YAubAFXsDAQAWyIARcCYgRFAGHhEG8Af4YALqQBqUAtZAB5CAHkCwHiwBucAUvACIRADnQAhNAxwBY8Ak7AGGsAgwkAciKADDUBvoAL7lAGkCQAnagF3AELlAGPwGkgJyAMbACWkAMCIAI2EANQYAY2gB58AauIAEvQDaoAT0QAj6ACpcAeCFAGmgCSQC+sAQXAJ5AbBAF6GgNAkA3YkDocCHAL2QCEwDjjAHgIANODEAw5wH4UBLQEeMBABFBqAQICYGgQigfBAyAhmIgKcOMNkAnmAgoCTCiAiFArBEVAnmFx7HwKEIIMiQ8gfwZoEckYQDegWQkgcIHDOJBagXSnBLC6B2UYJFoHkDeIB0hsF0CqgKJAWmFIEkJIGpAK6EHGIRB8EJg7BbEHBWJOgWmMD8NBkLDBI840MDRANAy4"
weigh g569r1 569 0x80000000008000000000000000200020004000000000000010000000001 "INBUGEjBZmZmlI2RmItqUoRdmdshEJItqmS6MjDLnJRyCUmPMMQlnKmEQTBhISKKMIYpip7ZCCCyHKGCzlYWInJciEhY7IUgsTYksiSEkKLRCuYqQSBkGKIFimQjIdmadIoWVDmJZnOJSIMI2cjY4qJIJLMjIxItkTSkSNYWZKQ5hyaEyA2SiUEI"
mergeRow d569 569 (mergeSafe g569r0 g569r1)

theorem fiveB37 (prev : UpTo Descent 555) : UpTo Descent 570 := span% prev d 555 15


end LeapsInBounds.Proofs.K362Lower16
end

-- Obstructions
section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace LeapsInBounds.Proofs.K362Lower16

theorem closed0 : Closed s0 := (exact0b0 upZero)

theorem closed1 : Closed s1 := (exact1b0 upZero)

theorem closed2 : Closed s2 := (exact2b0 upZero)

theorem closed3 : Closed s3 := (exact3b1 (exact3b0 upZero))

theorem closed4 : Closed s4 := (exact4b14 (exact4b13 (exact4b12 (exact4b11 (exact4b10 (exact4b9 (exact4b8 (exact4b7 (exact4b6 (exact4b5 (exact4b4 (exact4b3 (exact4b2 (exact4b1 (exact4b0 upZero)))))))))))))))

theorem descent4 : UpTo Descent 570 := (fiveB37 (fiveB36 (fiveB35 (fiveB34 (fiveB33 (fiveB32 (fiveB31 (fiveB30 (fiveB29 (fiveB28 (fiveB27 (fiveB26 (fiveB25 (fiveB24 (fiveB23 (fiveB22 (fiveB21 (fiveB20 (fiveB19 (fiveB18 (fiveB17 (fiveB16 (fiveB15 (fiveB14 (fiveB13 (fiveB12 (fiveB11 (fiveB10 (fiveB9 (fiveB8 (fiveB7 (fiveB6 (fiveB5 (fiveB4 (fiveB3 (fiveB2 (fiveB1 (fiveB0 upZero))))))))))))))))))))))))))))))))))))))


end LeapsInBounds.Proofs.K362Lower16
end

-- K362Lower16
/-! Every ternary radius-two covering of length six has at least sixteen words.
In the least populated parallel layer there are at most five centers under the
contrary assumption. For five centers we choose a four-element sublist of
least distance-histogram rank and certify whole sets of remaining positions
at once by integer weights. The statement uses Mathlib's Hamming distance. -/

section

set_option maxRecDepth 12000
set_option maxHeartbeats 0
set_option Elab.async false

namespace LeapsInBounds.Proofs.K362Lower16

abbrev Six := Fin 6 → Fin 3

def split (x : Six) : Word6 := (⟨x 0, x 1, x 2, x 3, x 4⟩, x 5)

def join (w : Word6) : Six := fun i =>
  match i.val with
  | 0 => w.1.a | 1 => w.1.b | 2 => w.1.c | 3 => w.1.d | 4 => w.1.e | _ => w.2

theorem split_join (w : Word6) : split (join w) = w := rfl

private theorem sixSum (x y : Six) : hammingDist x y = dist6 (split y) (split x) := by
  calc
    hammingDist x y = ∑ i : Fin 6, delta (y i) (x i) := by
      simp only [hammingDist, Finset.card_eq_sum_ones, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : x i = y i
      · simp [h, delta]
      · simp [h, Ne.symm h, delta]
    _ = dist6 (split y) (split x) := by
      simp [Fin.sum_univ_succ, dist6, dist5, split, Nat.add_assoc]

theorem standard_bound (no : ∀ A : List Point, A.length ≤ 5 → ¬ Possible A) :
    LeapsInBounds.CoveringCode.LowerBound 3 6 2 16 := by
  classical
  intro C cov
  apply Nat.le_of_not_gt
  intro small
  let D := C.toList.map split
  have h : Covers D := by
    intro w
    obtain ⟨c,hc,hd⟩ := cov (join w)
    refine ⟨split c, List.mem_map_of_mem (Finset.mem_toList.mpr hc), ?_⟩
    simpa only [sixSum,split_join] using hd
  obtain ⟨A,sz,ha⟩ := small_slice (C := D.map asCenter) (by
    simp only [D, List.length_map, Finset.length_toList]
    omega) (encoded_covered h)
  exact no A sz ha

theorem no_small_layer (A : List Point) (h : A.length ≤ 5) : ¬ Possible A := by
  have r1 := represents_step base leads0
  have r2 := represents_step r1 leads1
  have r3 := represents_step r2 leads2
  have r4 := represents_step r3 leads3
  have lens : A.length = 0 ∨ A.length = 1 ∨ A.length = 2 ∨ A.length = 3 ∨ A.length = 4 ∨ A.length = 5 := by omega
  rcases lens with e | e | e | e | e | e
  · exact no_slice base closed0 e
  · exact no_slice r1 closed1 e
  · exact no_slice r2 closed2 e
  · exact no_slice r3 closed3 e
  · exact no_slice r4 closed4 e
  · exact no_five r4 descent4 A e

/-- Fifteen ternary words of length six cannot cover at radius two. -/
theorem lower_6_2 : LeapsInBounds.CoveringCode.LowerBound 3 6 2 16 :=
  standard_bound no_small_layer

end LeapsInBounds.Proofs.K362Lower16
end
