module

public import LeapsInBounds.Proofs.TernaryCoveringSphere
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic

/-! Lower bound for the radius-two covering number in five ternary coordinates.
Seven rows would have to cover every word by matching at least three positions.
A state records the rows with at least one match and with at least two matches.
For a fixed prefix, the sum of the remaining Hamming-ball volumes must cover
its whole slice. This gives cutoffs on the possible column partitions. -/

namespace LeapsInBounds.Proofs.TernaryCoveringFiveTwo

open Finset CoveringCode TernaryCoveringSphere

private abbrev Row := Fin 7
private abbrev Digit := Fin 3
private abbrev Family (k : ℕ) := Row → Fin k → Digit
private abbrev State := ℕ × ℕ
private abbrev Part := ℕ × ℕ × ℕ
private def digits (p : Part) := [p.1, p.2.1, p.2.2]
private def bit (m : ℕ) (i : Row) := m.testBit i
private def bits (m : ℕ) : ℕ :=
  (m.testBit 0).toNat + (m.testBit 1).toNat + (m.testBit 2).toNat +
  (m.testBit 3).toNat + (m.testBit 4).toNat + (m.testBit 5).toNat + (m.testBit 6).toNat
private theorem bits_eq (m : ℕ) : bits m = ∑ i : Row, (bit m i).toNat := by
  simp [bits, bit, Fin.sum_univ_succ, Nat.add_assoc]

private def score (s : State) (i : Row) := (bit s.1 i).toNat + (bit s.2 i).toNat
private def Ordered (s : State) := ∀ i : Row, bit s.2 i = true → bit s.1 i = true
private def Covers {k : ℕ} (s : State) (f : Family k) :=
  ∀ y : Fin k → Digit, ∃ i : Row, 3 + hammingDist y (f i) ≤ k + score s i
private def next (s : State) (m : ℕ) : Option State :=
  if s.2 &&& m != 0 then none else some (s.1 ||| m, s.2 ||| (s.1 &&& m))
private def extend (ss : List State) (p : Part) : List State :=
  ss.flatMap fun s => (digits p).filterMap (next s)

private theorem next_spec {s t : State} {m : ℕ} (hs : Ordered s)
    (h : next s m = some t) : Ordered t ∧
      ∀ i : Row, score t i = score s i + (bit m i).toNat := by
  unfold next at h
  split at h
  · contradiction
  rename_i hzero
  have hz : s.2 &&& m = 0 := by simpa using hzero
  injection h with he
  subst t
  have dis (i : Row) : (bit s.2 i && bit m i) = false := by
    simpa [bit, Nat.testBit_and] using congrArg (fun v : ℕ => v.testBit i) hz
  constructor
  · intro i
    specialize hs i
    simp only [bit, Nat.testBit_or, Nat.testBit_and] at *
    grind
  · intro i
    specialize hs i
    have hh := dis i
    unfold score bit at *
    simp only [Nat.testBit_or, Nat.testBit_and]
    cases h₁ : s.1.testBit i <;> cases h₂ : s.2.testBit i <;> cases h₃ : m.testBit i <;> simp_all

private def Models (p : Part) (c : Row → Digit) :=
  ∀ m ∈ digits p, ∃ a : Digit, ∀ i : Row, bit m i = decide (c i = a)

private def Good {k : ℕ} (ss : List State) (f : Family k) :=
  ∀ s ∈ ss, Ordered s ∧ Covers s f

private theorem good_tail {k : ℕ} {ss : List State} {p : Part} {f : Family (k+1)}
    (hg : Good ss f) (hp : Models p (fun i => f i 0)) :
    Good (extend ss p) (fun i => Fin.tail (f i)) := by
  intro t ht
  obtain ⟨s, hs, ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨m, hm, he⟩ := List.mem_filterMap.mp ht
  obtain ⟨ho, hc⟩ := hg s hs
  obtain ⟨ot, scores⟩ := next_spec ho he
  obtain ⟨a, ha⟩ := hp m hm
  refine ⟨ot, fun y => ?_⟩
  obtain ⟨i, hi⟩ := hc (Fin.cons a y)
  refine ⟨i, ?_⟩
  rw [hammingDist_eq_tail, Fin.cons_zero, Fin.tail_cons] at hi
  rw [scores i, ha i]
  by_cases h : f i 0 = a <;> simp [h, Ne.symm, eq_comm] at * <;> omega

-- The three coefficients give the volume from zero matches and the increments
-- for the first and second match. The suffix has at most four coordinates.
private def base (k : ℕ) := [0,0,0,1,9][k]?.getD 0
private def first (k : ℕ) := [0,0,1,6,24][k]?.getD 0
private def second (k : ℕ) := [0,1,4,12,32][k]?.getD 0
private def enough (k : ℕ) (s : State) : Bool :=
  3^k ≤ 7 * base k + bits s.1 * first k + bits s.2 * second k

private theorem volume_cases (k : Fin 5) (a b : Bool) (h : b = true → a = true) :
    (if 3 ≤ k.val + (a.toNat + b.toNat) then
      volume k.val (k.val + (a.toNat+b.toNat) - 3) else 0) =
      base k.val + a.toNat * first k.val + b.toNat * second k.val := by
  revert h
  fin_cases k <;> cases a <;> cases b <;> decide

private theorem enough_of_covers {k : ℕ} (hk : k < 5) {s : State} {f : Family k}
    (ho : Ordered s) (hc : Covers s f) : enough k s = true := by
  classical
  let balls (i : Row) : Finset (Fin k → Digit) :=
    if 3 ≤ k + score s i then ball (f i) (k + score s i - 3) else ∅
  have cover : (univ : Finset (Fin k → Digit)) ⊆ univ.biUnion balls := by
    intro y _
    obtain ⟨i, hi⟩ := hc y
    have h : 3 ≤ k + score s i := by omega
    exact mem_biUnion.mpr ⟨i,mem_univ _,by simpa [balls, h, mem_ball] using
      (show hammingDist y (f i) ≤ k + score s i - 3 by omega)⟩
  have size (i : Row) : (balls i).card =
      base k + (bit s.1 i).toNat * first k + (bit s.2 i).toNat * second k := by
    have hv := volume_cases ⟨k,hk⟩ (bit s.1 i) (bit s.2 i) (ho i)
    change (if 3 ≤ k + score s i then volume k (k + score s i - 3) else 0) = _ at hv
    by_cases h : 3 ≤ k + score s i <;> simpa [balls,h,card_ball] using hv
  have bound := (card_le_card cover).trans (card_biUnion_le : (univ.biUnion balls).card ≤ _)
  simp only [size, sum_add_distrib, ← sum_mul] at bound
  simpa [enough, bits_eq] using bound

private def marker (b : Bool) (k : ℕ) := if b then 2^k else 0
private def mask (f : Row → Bool) : ℕ :=
  marker (f 0) 0 ||| marker (f 1) 1 ||| marker (f 2) 2 ||| marker (f 3) 3 |||
  marker (f 4) 4 ||| marker (f 5) 5 ||| marker (f 6) 6
private theorem bit_marker (b : Bool) (k i : ℕ) :
    (marker b k).testBit i = (b && decide (k = i)) := by
  cases b <;> simp [marker, Nat.testBit_two_pow]
private theorem bit_mask (f : Row → Bool) (i : Row) : bit (mask f) i = f i := by
  fin_cases i <;> simp only [bit, mask, Nat.testBit_or, bit_marker] <;> norm_num
private def raw (f : Row → Digit) : Part :=
  (mask (fun i => decide (f i = 0)),mask (fun i => decide (f i = 1)),
   mask (fun i => decide (f i = 2)))
private theorem models_raw (f : Row → Digit) : Models (raw f) f := by
  intro m hm
  simp [digits,raw] at hm
  rcases hm with rfl | rfl | rfl
  · exact ⟨0,fun _ => bit_mask _ _⟩
  · exact ⟨1,fun _ => bit_mask _ _⟩
  · exact ⟨2,fun _ => bit_mask _ _⟩

private def sortedPart (p : Part) : Part :=
  let a := p.1; let b := p.2.1; let c := p.2.2
  if a ≤ b then
    if b ≤ c then (a,b,c) else if a ≤ c then (a,c,b) else (c,a,b)
  else
    if a ≤ c then (b,a,c) else if b ≤ c then (b,c,a) else (c,b,a)
private theorem models_sorted {p : Part} {f : Row → Digit} (h : Models p f) :
    Models (sortedPart p) f := by
  intro m hm
  apply h
  dsimp only [sortedPart] at hm
  split_ifs at hm <;> simp_all [digits, or_comm, or_left_comm]

-- The three masks form a partition of the seven rows. Sorting them factors
-- out the independent choice of symbol names in each coordinate.
private def admissible (p : Part) : Bool :=
  p.1 < 128 && p.2.1 < 128 && p.1 ≤ p.2.1 && p.2.1 ≤ p.2.2 &&
  p.1 &&& p.2.1 == 0 && p.2.2 == (127 ^^^ p.1 ^^^ p.2.1)
private def parts : List Part := (List.range 128).flatMap fun a =>
  ((List.range 128).filter fun b => a ≤ b && b ≤ (127 ^^^ a ^^^ b) && a &&& b == 0).map
    fun b => (a,b,127 ^^^ a ^^^ b)
private theorem mem_parts {p : Part} (h : admissible p = true) : p ∈ parts := by
  obtain ⟨a,b,c⟩ := p
  simp [admissible, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨ha,hb⟩,hab⟩,hbc⟩,hdis⟩,rfl⟩ := h
  apply List.mem_flatMap.mpr
  refine ⟨a,List.mem_range.mpr ha,List.mem_map.mpr ⟨b,?_,rfl⟩⟩
  simp [hb,hab,hbc,hdis]
private theorem models_exists (f : Row → Digit) : ∃ p ∈ parts, Models p f := by
  refine ⟨sortedPart (raw f),mem_parts ?_,models_sorted (models_raw _)⟩
  have check : ∀ a b c d e g h : Digit,
      admissible (sortedPart (raw (![a,b,c,d,e,g,h]))) = true := by decide +kernel
  have hc := check (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6)
  have he : ![f 0,f 1,f 2,f 3,f 4,f 5,f 6] = f := by funext i; fin_cases i <;> rfl
  rwa [he] at hc

private def test (k : ℕ) (ss : List State) (p : Part) : Bool :=
  ss.all fun s => (digits p).all fun d =>
    match next s d with
    | none => true
    | some t => enough k t
private theorem test_of_good {k : ℕ} (hk : k < 5) {ss : List State} {p : Part}
    {f : Family (k+1)} (hg : Good ss f) (hp : Models p (fun i => f i 0)) :
    test k ss p = true := by
  apply List.all_eq_true.mpr
  intro s hs
  apply List.all_eq_true.mpr
  intro d hd
  cases h : next s d with
  | none => rfl
  | some t =>
    have ht : t ∈ extend ss p :=
      List.mem_flatMap.mpr ⟨s,hs,List.mem_filterMap.mpr ⟨d,hd,h⟩⟩
    obtain ⟨ho,hc⟩ := good_tail hg hp t ht
    exact enough_of_covers hk ho hc

private theorem good_perm {k : ℕ} {ss : List State} {f : Family k}
    (h : Good ss f) (e : Equiv.Perm (Fin k)) : Good ss (fun i j => f i (e j)) := by
  intro s hs
  obtain ⟨ho,hc⟩ := h s hs
  refine ⟨ho,fun y => ?_⟩
  obtain ⟨i,hi⟩ := hc (fun j => y (e.symm j))
  refine ⟨i, ?_⟩
  have hd : hammingDist y (fun j => f i (e j)) = hammingDist (fun j => y (e.symm j)) (f i) := by
    unfold hammingDist
    apply Finset.card_bij (fun j _ => e j)
    · intro j hj; simpa using hj
    · intro a _ b _ hab; exact e.injective hab
    · intro b hb; exact ⟨e.symm b,by simpa using hb,e.apply_symm_apply _⟩
  rwa [hd]
-- Each of the last three columns must pass the two-coordinate cutoff.
-- Whichever is taken first, both of the others must then pass the
-- one-coordinate cutoff. A surviving triple must cover every complete word.
private def failsFrom (ss : List State) : Bool :=
  let cs := parts.filter (test 2 ss)
  cs.all fun c =>
    let sc := extend ss c
    let ds := cs.filter (test 1 sc)
    ds.all fun d => ds.all fun e => !(test 0 (extend sc d) e)

private theorem test_coord {k : ℕ} (hk : k < 5) {ss : List State}
    {f : Family (k+1)} (hg : Good ss f) (j : Fin (k+1))
    {p : Part} (hp : Models p (fun i => f i j)) : test k ss p = true := by
  apply test_of_good hk (good_perm hg (Equiv.swap 0 j))
  simpa using hp

private theorem failsFrom_sound {ss : List State} {f : Family 3} (hg : Good ss f) :
    failsFrom ss ≠ true := by
  intro h
  obtain ⟨c,hc,mc⟩ := models_exists (fun i => f i 0)
  obtain ⟨d,hd,md⟩ := models_exists (fun i => f i 1)
  obtain ⟨e,he,me⟩ := models_exists (fun i => f i 2)
  let cs := parts.filter (test 2 ss)
  have hc' : c ∈ cs := List.mem_filter.mpr ⟨hc,test_coord (by decide) hg 0 mc⟩
  have hd' : d ∈ cs := List.mem_filter.mpr ⟨hd,test_coord (by decide) hg 1 md⟩
  have he' : e ∈ cs := List.mem_filter.mpr ⟨he,test_coord (by decide) hg 2 me⟩
  have sc := good_tail hg mc
  have md' : Models d (fun i => Fin.tail (f i) 0) := md
  have me' : Models e (fun i => Fin.tail (f i) 1) := me
  let ds := cs.filter (test 1 (extend ss c))
  have hd'' : d ∈ ds := List.mem_filter.mpr ⟨hd',test_coord (by decide) sc 0 md'⟩
  have he'' : e ∈ ds := List.mem_filter.mpr ⟨he',test_coord (by decide) sc 1 me'⟩
  have sd := good_tail sc md'
  have last : test 0 (extend (extend ss c) d) e = true := test_of_good (by decide) sd me
  have h₁ := List.all_eq_true.mp h c hc'
  have h₂ := List.all_eq_true.mp h₁ d hd''
  have h₃ := List.all_eq_true.mp h₂ e he''
  simp [last] at h₃

private def start : List State := [(0,0)]
private def excludePair (a b : Part) := failsFrom (extend (extend start a) b)
private theorem excludePair_sound {f : Family 5} (hg : Good start f) {a b : Part}
    (ma : Models a (fun i => f i 0)) (mb : Models b (fun i => f i 1)) :
    excludePair a b ≠ true := by
  exact failsFrom_sound (good_tail (good_tail hg ma) mb)

-- Prefixes are recorded as 3*a+b for the two starting coordinates, in row order.
private def unpack (second : Bool) (x : ℕ) : Digit := Fin.ofNat 3 (if second then x else x / 3)
private def column (key : List ℕ) (second : Bool) (i : Row) : Digit :=
  unpack second (key[i.val]?.getD 0)
private def possible (key : List ℕ) :=
  test 3 (extend start (raw (column key false))) (raw (column key true))
private def keys (bottom : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | k+1 => ((List.range 9).filter (bottom ≤ ·)).flatMap fun a =>
      (keys a k).map (a :: ·)
private theorem mem_keys {l : List ℕ} {bottom : ℕ}
    (hs : l.Pairwise (· ≤ ·)) (hb : ∀ a ∈ l, bottom ≤ a ∧ a < 9) :
    l ∈ keys bottom l.length := by
  induction l generalizing bottom with
  | nil => simp [keys]
  | cons a xs ih =>
    obtain ⟨hax,hs⟩ := List.pairwise_cons.mp hs
    have ha := hb a (by simp)
    exact List.mem_flatMap.mpr ⟨a,by simpa using ha.symm, List.mem_map.mpr
      ⟨xs,ih hs (fun b h => ⟨hax b h,(hb b (by simp [h])).2⟩),rfl⟩⟩

-- Representatives of the surviving two-coordinate projections, up to row
-- order, transposition, and renaming the symbols in either coordinate.
private def shapes : List (List ℕ) := [
  [2, 2, 4, 5, 6, 6, 7],
  [2, 2, 4, 4, 6, 6, 8],
  [2, 2, 4, 4, 6, 6, 6],
  [2, 2, 3, 4, 6, 7, 8],
  [2, 2, 3, 4, 6, 7, 7],
  [2, 2, 2, 3, 4, 6, 7],
  [1, 2, 3, 5, 6, 7, 8],
  [1, 2, 3, 5, 6, 7, 7]]
private def permutations : List (List ℕ) :=
  [[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]]

private structure Entry where
  key : List ℕ
  order : List ℕ
  shape : List ℕ
  flip : Bool

private def entry (shape a b : List ℕ) (flip : Bool) : Entry := Id.run do
  let vals := shape.map fun v =>
    let x := a[v/3]?.getD 0
    let y := b[v%3]?.getD 0
    if flip then 3*y+x else 3*x+y
  let order := (List.range 7).map fun i =>
    ((List.range 7).filter fun j =>
      vals[j]?.getD 0 < vals[i]?.getD 0 ||
      (vals[j]?.getD 0 == vals[i]?.getD 0 && j < i)).length
  let key := (List.range 9).flatMap fun k => List.replicate (vals.count k) k
  return ⟨key, order, shape, flip⟩
private def entries : List Entry :=
  shapes.flatMap fun sh => permutations.flatMap fun a =>
    permutations.flatMap fun b => [entry sh a b false, entry sh a b true]
private def row (e : Entry) (i : Row) : Row := Fin.ofNat 7 (e.order[i.val]?.getD 0)
private def Entry.Valid (e : Entry) : Prop :=
  (∀ i : Row, ∃ j : Row, row e j = i) ∧ e.shape ∈ shapes ∧
  Models (raw (column e.shape false)) (fun i => column e.key e.flip (row e i)) ∧
  Models (raw (column e.shape true)) (fun i => column e.key (!e.flip) (row e i))
private instance (p : Part) (c : Row → Digit) : Decidable (Models p c) := by
  unfold Models; infer_instance
private instance (e : Entry) : Decidable e.Valid := by
  unfold Entry.Valid; infer_instance

-- The three kernel checks certify the row maps, exhaust all sorted lists
-- of seven prefixes from the nine possible pairs, and exclude all remaining
-- triples of coordinate partitions for the eight representatives.
private def recognized (key : List ℕ) :=
  !(possible key) || entries.any (fun e => e.key == key)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem entries_valid : entries.all (fun e => decide e.Valid) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem classification : (keys 0 7).all recognized = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem shapes_fail : shapes.all (fun sh => excludePair
    (raw (column sh false)) (raw (column sh true))) = true := by decide +kernel

private theorem good_rows {f : Family 5} (h : Good start f)
    (r : Row → Row) (onto : Function.Surjective r) : Good start (fun i => f (r i)) := by
  intro s hs
  have he : s = (0,0) := by simpa [start] using hs
  subst s
  obtain ⟨ho,hc⟩ := h (0,0) (by simp [start])
  refine ⟨ho,fun y => ?_⟩
  obtain ⟨i,hi⟩ := hc y
  obtain ⟨j,rfl⟩ := onto i
  exact ⟨j,by simpa [score,bit] using hi⟩

private theorem affine_digit (a b : Digit) :
    unpack false (3*a.val+b.val) = a ∧ unpack true (3*a.val+b.val) = b := by
  revert a b; decide

private theorem no_seven (vcheck : entries.all (fun e => decide e.Valid) = true)
    (kcheck : (keys 0 7).all recognized = true)
    (scheck : shapes.all (fun sh => excludePair
      (raw (column sh false)) (raw (column sh true))) = true)
    (f : Family 5) (hg : Good start f) : False := by
  let code (r : Row) := 3 * (f r 0).val + (f r 1).val
  let perm := Tuple.sort code
  let g (i : Row) := f (perm i)
  let key := List.ofFn (code ∘ perm)
  have hlen : key.length = 7 := List.length_ofFn
  have hsort : key.SortedLE := (Tuple.monotone_sort code).sortedLE_ofFn
  have hkey : key ∈ keys 0 7 := by
    rw [← hlen]
    apply mem_keys hsort.pairwise
    intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    have hu := (f (perm i) 0).isLt
    have hv := (f (perm i) 1).isLt
    dsimp [code]
    omega
  have col₀ (i : Row) : column key false i = g i 0 := by
    have hi := (affine_digit (g i 0) (g i 1)).1
    fin_cases i <;> exact hi
  have col₁ (i : Row) : column key true i = g i 1 := by
    have hi := (affine_digit (g i 0) (g i 1)).2
    fin_cases i <;> exact hi
  have hg' := good_rows hg perm perm.surjective
  change Good start g at hg'
  have m₀ : Models (raw (column key false)) (fun i => g i 0) := by
    simpa only [show (fun i => g i 0) = column key false from (funext col₀).symm] using
      models_raw (column key false)
  have m₁ : Models (raw (column key true)) (fun i => Fin.tail (g i) 0) := by
    change Models _ (fun i => g i 1)
    rw [← funext col₁]
    exact models_raw _
  have ok : possible key = true := test_of_good (by decide) (good_tail hg' m₀) m₁
  have hrec :=  List.all_eq_true.mp kcheck key hkey
  simp only [recognized,ok,Bool.not_true,Bool.false_or] at hrec
  obtain ⟨e,he,hkey'⟩ := List.any_eq_true.mp hrec
  have hkey' : e.key = key := beq_iff_eq.mp hkey'
  have hv : e.Valid := of_decide_eq_true (List.all_eq_true.mp vcheck e he)
  obtain ⟨onto,hm,ha,hb⟩ := hv
  have hx := List.all_eq_true.mp scheck e.shape hm
  let gr (i : Row) := g (row e i)
  have hgr : Good start gr := good_rows hg' (row e) onto
  cases hflip : e.flip with
  | false =>
    apply excludePair_sound hgr (a := raw (column e.shape false))
      (b := raw (column e.shape true)) _ _ hx
    · simpa only [hkey',hflip,col₀] using ha
    · simpa only [hkey',hflip,Bool.not_false,col₁] using hb
  | true =>
    have hswap := good_perm hgr (Equiv.swap (0 : Fin 5) 1)
    apply excludePair_sound hswap (a := raw (column e.shape false))
      (b := raw (column e.shape true)) _ _ hx
    · simpa [hkey',hflip,col₁,gr] using ha
    · simpa [hkey',hflip,col₀,gr] using hb

/-- Seven ternary words of length five leave a word outside their radius-two balls.
The eight-word construction, separately certified in the registry, is optimal. -/
public theorem lower : LowerBound 3 5 2 8 := by
  classical
  intro C hC
  by_contra! hsmall
  obtain ⟨c₀,h₀,_⟩ := hC (fun _ => 0)
  let e := Fintype.equivFin ↥C
  let centers (r : Row) : ↥C :=
    if h : r.val < Fintype.card ↥C then e.symm ⟨r.val,h⟩ else ⟨c₀,h₀⟩
  have onto : Function.Surjective centers := by
    intro c
    have hi := (e c).isLt
    have hc : Fintype.card ↥C ≤ 7 := by simpa using (show C.card ≤ 7 by omega)
    refine ⟨⟨(e c).val,by omega⟩,?_⟩
    change (if h : (e c).val < Fintype.card ↥C then e.symm ⟨(e c).val,h⟩ else ⟨c₀,h₀⟩) = c
    rw [dite_eq_left hi]
    exact e.symm_apply_apply c
  apply no_seven entries_valid classification shapes_fail (fun i => (centers i).val)
  intro s hs
  have he : s = (0,0) := by simpa [start] using hs
  subst s
  refine ⟨by simp [Ordered,bit],fun y => ?_⟩
  obtain ⟨c,hc,hd⟩ := hC y
  obtain ⟨i,hi⟩ := onto ⟨c,hc⟩
  refine ⟨i,?_⟩
  simp [hi,score,bit]
  omega

end LeapsInBounds.Proofs.TernaryCoveringFiveTwo
