module

public import LeapsInBounds.Proofs.TernaryCoveringSphere
import Mathlib.Tactic

/-! A finite obstruction for the partition game of Haas, Halupczok and
Schlage-Puchta, "Lower bounds for q-ary codes with large covering radius",
Electronic Journal of Combinatorics 16 (2009), R133, Theorem 9 and Table 1.
A profile counts rows by the number of further matches needed. A row that
needs more matches than there are remaining columns is omitted. The number
of rows and the number of match tiers are parameters of the verifier. -/

namespace LeapsInBounds.Proofs.TernaryCoveringGame
open Finset CoveringCode TernaryCoveringSphere

private abbrev Digit := Fin 3
variable {M : ℕ}
private abbrev Row (M : ℕ) := Fin M
private abbrev Family (M t : ℕ) := Row M → Fin t → Digit
variable {topTier : ℕ}
private abbrev Profile (topTier : ℕ) := Fin (topTier+1) → ℕ
private abbrev tab (g : Fin (topTier+1) → ℕ) : Profile topTier := g
private abbrev atTier (p : Profile topTier) (i : Fin (topTier+1)) := p i
private theorem at_tab (g : Fin (topTier+1) → ℕ) (i : Fin (topTier+1)) :
    atTier (tab g) i = g i := rfl
private def total (p : Profile topTier) := ∑ i, p i
private def dot (p q : Profile topTier) := ∑ i, p i * q i
private theorem total_eq (p : Profile topTier) : total p = ∑ j, atTier p j := rfl
private theorem dot_eq (p q : Profile topTier) : dot p q = ∑ j, atTier p j * atTier q j := rfl

private def ballWeight (t j : ℕ) := if j < t then volume t (t-(j+1)) else 0
private def weights (t : ℕ) : Profile topTier := tab (fun j => ballWeight t j.val)

private noncomputable def count (p : Row M → Prop) : ℕ := by
  classical exact ∑ i, if p i then 1 else 0
private theorem count_mono {p q : Row M → Prop} (h : ∀ i, p i → q i) : count p ≤ count q := by
  classical
  apply sum_le_sum
  intro i _
  by_cases hp : p i <;> simp [hp, h i]
private noncomputable def tally (t : ℕ) (need : Row M → ℕ) (keep : Row M → Prop) : Profile topTier :=
  tab fun j => count (fun i => need i = j.val+1 ∧ j.val<t ∧ keep i)
private def Covers {t : ℕ} (f : Family M t) (need : Row M → ℕ) :=
  ∀ y : Fin t → Digit, ∃ i, hammingDist y (f i) + need i ≤ t
private def Balanced {t : ℕ} (m : ℕ) (f : Family M t) :=
  ∀ j z, m ≤ count (fun i => f i j = z)
private def Realizes (M topTier t m : ℕ) (s : Profile topTier) := ∃ (f : Family M t) (need : Row M → ℕ),
  (∀ i, 1 ≤ need i ∧ need i ≤ topTier+1) ∧ Balanced m f ∧ Covers f need ∧ tally (topTier := topTier) t need (fun _ => True) = s

private theorem covers_volume {t : ℕ} {f : Family M t} {need : Row M → ℕ}
    (hn : ∀ i, 1 ≤ need i ∧ need i ≤ topTier+1) (hc : Covers f need) :
    3^t ≤ dot (tally (topTier := topTier) t need (fun _ => True)) (weights (topTier := topTier) t) := by
  classical
  let balls (i : Row M) : Finset (Fin t → Digit) :=
    if need i ≤ t then ball (f i) (t-need i) else ∅
  have cov : (univ : Finset (Fin t → Digit)) ⊆ univ.biUnion balls := by
    intro w _
    obtain ⟨i,hi⟩ := hc w
    have H : need i ≤ t := by omega
    exact mem_biUnion.mpr ⟨i,mem_univ _,by simpa [balls,H,mem_ball] using
      (show hammingDist w (f i) ≤ t-need i by omega)⟩
  have hb := (card_le_card cov).trans (card_biUnion_le : (univ.biUnion balls).card ≤ _)
  rw [dot_eq]
  simp only [tally, weights, at_tab, count, sum_mul]
  rw [sum_comm]
  calc
    3^t ≤ ∑ i, (balls i).card := by simpa using hb
    _ = _ := by
      apply sum_congr rfl
      intro i _
      let j : Fin (topTier+1) := ⟨need i - 1, by have := hn i; omega⟩
      have hj : need i = j.val+1 := by dsimp [j]; have := hn i; omega
      rw [sum_eq_single j]
      · by_cases H : need i ≤ t
        · have hjt : j.val<t := by omega
          simp [balls,card_ball,hj,hjt,ballWeight]
        · have hjt : ¬ j.val<t := by omega
          simp [balls,H,hjt]
      · intro b _ hbj
        have hne : need i ≠ b.val+1 := by
          intro h; apply hbj; apply Fin.ext; omega
        simp [hne]
      · simp

private theorem total_tally (t : ℕ) (need : Row M → ℕ) (keep : Row M → Prop)
    (hn : ∀ i, 1 ≤ need i ∧ need i ≤ topTier+1) :
    total (tally (topTier := topTier) t need keep) = count (fun i => need i ≤ t ∧ keep i) := by
  classical
  rw [total_eq]
  simp only [tally, at_tab, count]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  let j : Fin (topTier+1) := ⟨need i - 1, by have := hn i; omega⟩
  have hj : need i = j.val+1 := by dsimp [j]; have := hn i; omega
  rw [sum_eq_single j]
  · simp [hj]
  · intro b _ hbj
    have hne : need i ≠ b.val+1 := by intro h; apply hbj; apply Fin.ext; omega
    simp [hne]
  · simp

private theorem color_split (p : Row M → Prop) (col : Row M → Digit) :
    count (fun i => p i ∧ col i = 0) + count (fun i => p i ∧ col i = 1) +
    count (fun i => p i ∧ col i = 2) = count p := by
  classical
  simp only [count, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rcases (show col i = 0 ∨ col i = 1 ∨ col i = 2 from (show ∀ z : Digit, z = 0 ∨ z = 1 ∨ z = 2 by decide) (col i)) with h|h|h <;> simp [h]

private def child (t : ℕ) (s p : Profile topTier) := tab fun j =>
  if j.val<t then atTier s j - atTier p j +
    (if h : j.val+1<topTier+1 then atTier p ⟨j.val+1,h⟩ else 0) else 0
private def tailNeed (need : Row M → ℕ) (col : Row M → Digit) (z : Digit) (i : Row M) :=
  if col i = z then need i-1 else need i

private theorem child_spec (t : ℕ) (need : Row M → ℕ) (col : Row M → Digit) (z : Digit)
    (hn : ∀ i, need i ≤ topTier+1) :
    tally (topTier := topTier) t (tailNeed need col z) (fun _ => True) =
      child t (tally (topTier := topTier) (t+1) need (fun _ => True)) (tally (topTier := topTier) (t+1) need (fun i => col i = z)) := by
  classical
  funext j
  simp only [child,tally,at_tab]
  split_ifs with hj hk
  · have h₀ : j.val < t+1 := by omega
    have h₁ : j.val+1 < t+1 := by omega
    simp only [h₀,h₁,and_true,true_and]
    have hsub := count_mono (p := fun i => need i = j.val+1 ∧ col i=z)
      (q := fun i => need i=j.val+1) (fun _ h => h.1)
    suffices H : count (fun i => tailNeed need col z i = j.val+1) +
        count (fun i => need i = j.val+1 ∧ col i = z) =
        count (fun i => need i = j.val+1) + count (fun i => need i = j.val+1+1 ∧ col i = z) by
      simp only [hj,and_true]
      omega
    simp only [count, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases h : col i=z <;> simp [h,tailNeed]; split_ifs <;> omega
  · have h₀ : j.val<t+1 := by omega
    simp only [hj,h₀,and_true,true_and,add_zero]
    have hsub := count_mono (p := fun i => need i = j.val+1 ∧ col i=z)
      (q := fun i => need i=j.val+1) (fun _ h => h.1)
    suffices H : count (fun i => tailNeed need col z i = j.val+1) +
        count (fun i => need i = j.val+1 ∧ col i=z) = count (fun i => need i=j.val+1) by omega
    simp only [count, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    have := hn i
    have := j.isLt
    by_cases h : col i=z <;> simp [h,tailNeed]; split_ifs <;> omega
  · simp [hj,count]

private theorem covers_tail {t : ℕ} {f : Family M (t+1)} {need : Row M → ℕ}
    (hc : Covers f need) (hn : ∀ i, 1 ≤ need i) (z : Digit) :
    Covers (fun i => Fin.tail (f i)) (tailNeed need (fun i => f i 0) z) := by
  intro w
  obtain ⟨i,hi⟩ := hc (Fin.cons z w)
  refine ⟨i,?_⟩
  rw [hammingDist_eq_tail,Fin.cons_zero,Fin.tail_cons] at hi
  have := hn i
  by_cases h : f i 0 = z <;> simp [tailNeed,h,Ne.symm] at * <;> omega

private theorem count_pos {p : Row M → Prop} {i : Row M} (h : p i) : 0 < count p := by
  classical
  calc 0 < (if p i then 1 else 0 : ℕ) := by simp [h]
       _ ≤ ∑ j : Row M, (if p j then 1 else 0 : ℕ) :=
         single_le_sum (f := fun j : Row M => (if p j then 1 else 0 : ℕ)) (fun _ _ => Nat.zero_le _) (mem_univ i)

private theorem child_real {t m : ℕ} (f : Family M (t+1)) (need : Row M → ℕ)
    (hn : ∀ i, 1 ≤ need i ∧ need i ≤ topTier+1) (hb : Balanced m f) (hc : Covers f need)
    (z : Digit) (hz : (tally (topTier := topTier) (t+1) need (fun i => f i 0 = z)) 0 = 0) :
    Realizes M topTier t m (child t (tally (topTier := topTier) (t+1) need (fun _ => True)) (tally (topTier := topTier) (t+1) need (fun i => f i 0=z))) := by
  classical
  refine ⟨fun i => Fin.tail (f i),tailNeed need (fun i => f i 0) z,?_,
    fun j a => hb j.succ a,covers_tail hc (fun i => (hn i).1) z,child_spec _ _ _ _ (fun i => (hn i).2)⟩
  intro i
  have hi := hn i
  simp only [tailNeed]
  split_ifs with h
  · have H : need i ≠ 1 := by
      intro he
      change count (fun i => need i = 1 ∧ 0 < t+1 ∧ f i 0 = z) = 0 at hz
      exact (Nat.not_lt_zero _) (hz ▸ count_pos (p := fun r => need r = 1 ∧ 0 < t+1 ∧ f r 0 = z)
        (i := i) ⟨he,by omega,h⟩)
    omega
  · exact hi

private theorem total_true : count (fun _ : Row M => True) = M := by simp [count,Row]
private theorem class_small {t m : ℕ} {f : Family M t} (hb : Balanced m f)
    (j : Fin t) (z : Digit) : count (fun i => f i j=z) + 2*m ≤ M := by
  have H := color_split (fun _ => True) (fun i => f i j)
  simp only [true_and,total_true] at H
  have h₀ := hb j 0
  have h₁ := hb j 1
  have h₂ := hb j 2
  rcases (show ∀ z : Digit, z=0 ∨ z=1 ∨ z=2 by decide) z with rfl|rfl|rfl <;> omega
private theorem class_pad (t : ℕ) (need : Row M → ℕ) (p : Row M → Prop) :
    count p + count (fun i => need i ≤ t ∧ True) ≤
      count (fun i => need i ≤ t ∧ p i) + M := by
  classical
  conv_rhs => rhs; rw [← total_true (M := M)]
  simp only [count, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases h : need i ≤ t <;> by_cases k : p i <;> simp [h,k]

private def bounds : {k : ℕ} → (Fin k → ℕ) → List (Fin k → ℕ)
  | 0, _ => [Fin.elim0]
  | _+1, s => (List.range (s 0+1)).flatMap fun a =>
      (bounds (Fin.tail s)).map (Fin.cons a)
private theorem mem_bounds {k : ℕ} (p s : Fin k → ℕ) (h : ∀ i, p i ≤ s i) : p ∈ bounds s := by
  induction k with
  | zero =>
    simp only [bounds,List.mem_singleton]
    funext j; exact j.elim0
  | succ k ih =>
    apply List.mem_flatMap.mpr
    refine ⟨p 0,List.mem_range.mpr (Nat.lt_succ_of_le (h 0)),List.mem_map.mpr ?_⟩
    exact ⟨Fin.tail p,ih _ _ (fun j => h j.succ),Fin.cons_self_tail p⟩

-- Encoding is additive on partitions; decoding this expression is unnecessary.
private def packed (p : Profile topTier) : ℕ := ∑ j, p j * 64^(topTier-j.val)
private theorem pack_split (t : ℕ) (need : Row M → ℕ) (col : Row M → Digit) :
    let P := fun z => tally (topTier := topTier) t need (fun i => col i = z)
    packed (P 0)+packed (P 1)+packed (P 2)=packed (tally (topTier := topTier) t need (fun _ => True)) := by
  simp only [packed, tally, tab, and_true, ← sum_add_distrib, ← Nat.add_mul]
  apply sum_congr rfl
  intro j _
  rw [← color_split (fun i => need i=j.val+1 ∧ j.val<t) col]
  simp only [and_assoc]
-- A color class has size between m and M−2m. An omitted row may fill
-- a class without contributing an active match. When no row has finished,
-- the child must pass the volume bound and avoid every excluded profile.
private def qualified (M t m : ℕ) (s p : Profile topTier) (bad : List (Profile topTier)) (wts : Profile topTier) : Bool :=
  total p+2*m ≤ M && m+total s ≤ total p+M &&
  (p 0 != 0 || (let q := child t s p; 3^t ≤ dot q wts && !(bad.any (fun v => decide (∀ j, q j=v j)))))
private def possible (M t m : ℕ) (s : Profile topTier) (bad : List (Profile topTier)) : List ℕ :=
  let wts := weights (topTier := topTier) t
  ((bounds s).filter fun p => qualified M t m s p bad wts).map packed
private theorem pick_mem {t m : ℕ} (f : Family M (t+1)) (need : Row M → ℕ)
    (hn : ∀ i, 1 ≤ need i ∧ need i ≤ topTier+1) (hb : Balanced m f) (hc : Covers f need)
    (bad : List (Profile topTier)) (ih : ∀ q ∈ bad, ¬Realizes M topTier t m q) (z : Digit) :
    packed (tally (topTier := topTier) (t+1) need (fun i => f i 0=z)) ∈
      possible M t m (tally (topTier := topTier) (t+1) need (fun _ => True)) bad := by
  classical
  let s := tally (topTier := topTier) (t+1) need (fun _ => True)
  let p := tally (topTier := topTier) (t+1) need (fun i => f i 0=z)
  have hm : p ∈ bounds s := mem_bounds _ _ (fun j => by
    simp only [p,s,tally,at_tab]; apply count_mono; tauto)
  have hmax : total p+2*m ≤ M := by
    have H := class_small hb 0 z
    rw [total_tally _ _ _ hn]
    exact (Nat.add_le_add_right (count_mono (fun _ h => h.2)) _).trans H
  have hmin : m+total s ≤ total p+M := by
    simp only [s,p,total_tally _ _ _ hn]
    exact (Nat.add_le_add_right (hb 0 z) _).trans (class_pad _ _ _)
  apply List.mem_map.mpr
  refine ⟨p,List.mem_filter.mpr ⟨hm,?_⟩,rfl⟩
  simp only [qualified,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true]
  refine ⟨⟨hmax,hmin⟩,?_⟩
  by_cases hz : p 0=0
  · have H := child_real f need hn hb hc z hz
    obtain ⟨g,b,hb',_,hc',he⟩ := H
    have vol := covers_volume hb' hc'
    rw [he] at vol
    right
    refine ⟨vol,?_⟩
    simp only [Bool.not_eq_true', List.any_eq_false]
    intro v hv heq
    exact ih _ hv (funext (of_decide_eq_true heq) ▸ child_real f need hn hb hc z hz)
  · left; simpa using hz

-- Two pointers test pair sums in an ascending and a descending list.
private def noPair : ℕ → ℕ → List ℕ → List ℕ → Bool
  | 0, _, _, _ => false
  | _+1, _, [], _ => true
  | _+1, _, _, [] => true
  | k+1, v, a::as, b::bs =>
    if a+b < v then noPair k v as (b::bs)
    else if v < a+b then noPair k v (a::as) bs else false

private theorem noPair_sound {k v : ℕ} {a b : List ℕ}
    (ha : a.Pairwise (· ≤ ·)) (hb : b.Pairwise (· ≥ ·))
    (h : noPair k v a b = true) : ∀ x ∈ a, ∀ y ∈ b, x+y ≠ v := by
  induction k generalizing a b with
  | zero => simp [noPair] at h
  | succ k ih =>
    cases a with
    | nil => simp
    | cons a as =>
      cases b with
      | nil => simp
      | cons b bs =>
        simp only [noPair] at h
        obtain ⟨ha₀,ha₁⟩ := List.pairwise_cons.mp ha
        obtain ⟨hb₀,hb₁⟩ := List.pairwise_cons.mp hb
        split at h
        · intro x hx y hy
          rcases List.mem_cons.mp hx with rfl|hx
          · rcases List.mem_cons.mp hy with rfl|hy
            · omega
            · have := hb₀ y hy; omega
          · exact ih ha₁ (List.pairwise_cons.mpr ⟨hb₀,hb₁⟩) h x hx y hy
        · split at h
          · intro x hx y hy
            rcases List.mem_cons.mp hy with rfl|hy
            · rcases List.mem_cons.mp hx with rfl|hx
              · omega
              · have := ha₀ x hx; omega
            · exact ih (List.pairwise_cons.mpr ⟨ha₀,ha₁⟩) hb₁ h x hx y hy
          · contradiction

private def noTriple (xs : List ℕ) (v : ℕ) :=
  xs.all fun x => v < 3*x || noPair (2*xs.length+1) (v-x) xs xs.reverse
private theorem not_real {t m : ℕ} {s : Profile topTier} (bad : List (Profile topTier))
    (ih : ∀ q ∈ bad, ¬Realizes M topTier t m q) {xs : List ℕ} (entries : possible M t m s bad = xs)
    (ordered : xs.Pairwise (· ≤ ·)) (chk : noTriple xs (packed s) = true) :
    ¬Realizes M topTier (t+1) m s := by
  rintro ⟨f,need,hn,hb,hc,rfl⟩
  let val (z : Digit) := packed (tally (topTier := topTier) (t+1) need (fun i => f i 0=z))
  have mem (z : Digit) : val z ∈ xs := entries ▸ pick_mem f need hn hb hc bad ih z
  let target := packed (tally (topTier := topTier) (t+1) need (fun _ => True))
  have he : val 0+val 1+val 2 = target := pack_split (t+1) need (fun i => f i 0)
  have least (a b c : Digit) (hs : val a+val b+val c=target) : target<3*val a := by
    have H := List.all_eq_true.mp chk (val a) (mem a)
    simp only [Bool.or_eq_true] at H
    rcases H with H|H
    · exact of_decide_eq_true H
    · have hnot := noPair_sound ordered (List.pairwise_reverse.mpr ordered) H
        (val b) (mem b) (val c) (List.mem_reverse.mpr (mem c))
      change val b+val c ≠ target-val a at hnot
      omega
  have h₀ := least 0 1 2 he
  have h₁ := least 1 2 0 (by omega)
  have h₂ := least 2 0 1 (by omega)
  omega

private abbrev Layer (topTier : ℕ) := List ((Profile topTier) × List (Profile topTier))
private def profiles (layer : Layer topTier) := layer.map Prod.fst

private def verifies (M t m : ℕ) (previous : List (Profile topTier)) (entry : Profile topTier × List (Profile topTier)) : Bool :=
  let xs := possible M t m entry.1 entry.2
  entry.2.all (fun q => previous.any (fun v => decide (∀ j, q j=v j))) && decide (xs.IsChain (· ≤ ·)) &&
    noTriple xs (packed entry.1)

private theorem verify_layer {t m : ℕ} {previous : List (Profile topTier)} {layer : Layer topTier}
    (ih : ∀ q ∈ previous, ¬ Realizes M topTier t m q) (chk : layer.all (verifies M t m previous) = true) :
    ∀ q ∈ profiles layer, ¬ Realizes M topTier (t+1) m q := by
  intro q hq
  obtain ⟨⟨s,bad⟩,he,rfl⟩ := List.mem_map.mp hq
  have H := List.all_eq_true.mp chk (s,bad) he
  simp only [verifies,Bool.and_eq_true,decide_eq_true_eq] at H
  apply not_real bad _ rfl (List.isChain_iff_pairwise.mp H.1.2) H.2
  intro q hq
  obtain ⟨v,hv,heq⟩ := List.any_eq_true.mp (List.all_eq_true.mp H.1.1 q hq)
  exact (funext (of_decide_eq_true heq)) ▸ ih v hv

-- Each hexadecimal digit is the population of one tier, in order from
-- one required match to the maximum. Leading zero digits may be omitted.
private def decodeProfile (topTier code : ℕ) : Profile topTier :=
  fun j => code / 16^(topTier-j.val) % 16
private def decodeLayer (topTier : ℕ) (rows : List (ℕ × List ℕ)) : Layer topTier :=
  rows.map fun row => (decodeProfile topTier row.1, row.2.map (decodeProfile topTier))

section
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000
private def layer_10_4_2 := decodeLayer 5 [
  (0x200000, [])]

private theorem layer_10_4_2_sound : ∀ q ∈ profiles layer_10_4_2, ¬Realizes 16 5 2 4 q :=
  verify_layer (t := 1) (previous := ([] : List (Profile 5))) (by simp) (by decide +kernel)

private def layer_10_4_3 := decodeLayer 5 [
  (0x040000, []),
  (0x111000, []),
  (0x112000, []),
  (0x113000, [0x200000])]

private theorem layer_10_4_3_sound : ∀ q ∈ profiles layer_10_4_3, ¬Realizes 16 5 3 4 q :=
  verify_layer (t := 2) (previous := (profiles layer_10_4_2)) layer_10_4_2_sound (by decide +kernel)

private def layer_10_4_4 := decodeLayer 5 [
  (0x015300, []),
  (0x015400, []),
  (0x021600, [0x111000]),
  (0x021700, [0x111000]),
  (0x021800, [0x112000, 0x113000]),
  (0x022100, [0x112000]),
  (0x022200, [0x112000, 0x113000]),
  (0x022300, [0x112000, 0x113000]),
  (0x022400, [0x040000, 0x112000, 0x113000]),
  (0x101700, []),
  (0x101800, [0x111000]),
  (0x101900, [0x111000, 0x112000]),
  (0x102200, [0x111000, 0x112000]),
  (0x102300, [0x111000, 0x112000]),
  (0x102400, [0x111000, 0x112000, 0x113000]),
  (0x102500, [0x111000, 0x112000, 0x113000]),
  (0x103100, [0x112000, 0x113000])]

private theorem layer_10_4_4_sound : ∀ q ∈ profiles layer_10_4_4, ¬Realizes 16 5 4 4 q :=
  verify_layer (t := 3) (previous := (profiles layer_10_4_3)) layer_10_4_3_sound (by decide +kernel)

private def layer_10_4_5 := decodeLayer 5 [
  (0x004360, []),
  (0x004370, []),
  (0x004440, [0x015300, 0x022400]),
  (0x010a20, []),
  (0x010a30, []),
  (0x011560, [0x101700]),
  (0x011570, [0x101700, 0x101800]),
  (0x011580, [0x015300, 0x101700, 0x101800]),
  (0x011620, [0x015300, 0x101700]),
  (0x011630, [0x015300, 0x021600, 0x101700]),
  (0x011660, [0x015300, 0x015400, 0x021600, 0x021700, 0x021800, 0x022400, 0x101700, 0x101800]),
  (0x012180, [0x021600, 0x021700, 0x021800]),
  (0x012190, [0x021600, 0x021700, 0x021800]),
  (0x012260, [0x021600, 0x021700, 0x021800, 0x022100, 0x022200, 0x022300, 0x022400]),
  (0x1002d0, []),
  (0x100390, [0x101700, 0x101800, 0x101900]),
  (0x1003a0, [0x101700, 0x101800, 0x101900]),
  (0x100470, [0x101700, 0x101800, 0x101900, 0x102200, 0x102300, 0x102400, 0x102500, 0x103100])]

private theorem layer_10_4_5_sound : ∀ q ∈ profiles layer_10_4_5, ¬Realizes 16 5 5 4 q :=
  verify_layer (t := 4) (previous := (profiles layer_10_4_4)) layer_10_4_4_sound (by decide +kernel)

private def layer_10_4_6 := decodeLayer 5 [
  (0x001654, [0x004360, 0x004370, 0x004440, 0x011570]),
  (0x002293, [0x011560, 0x011570]),
  (0x002347, []),
  (0x002356, [0x004360, 0x004370, 0x011560, 0x011570, 0x011580]),
  (0x010294, [0x011560]),
  (0x0102a3, [0x010a20, 0x011560, 0x011570, 0x1002d0]),
  (0x0102b2, [0x010a30, 0x011570, 0x011580, 0x011660]),
  (0x010366, [0x011560, 0x011570, 0x011620, 0x011630, 0x012180, 0x012190, 0x012260, 0x100390, 0x1003a0, 0x100470])]

private theorem layer_10_4_6_sound : ∀ q ∈ profiles layer_10_4_6, ¬Realizes 16 5 6 4 q :=
  verify_layer (t := 5) (previous := (profiles layer_10_4_5)) layer_10_4_5_sound (by decide +kernel)

private def layer_10_4_7 := decodeLayer 5 [
  (0x000466, [0x002293]),
  (0x000529, [0x002347]),
  (0x001186, []),
  (0x001195, [0x001654, 0x002293, 0x0102a3, 0x0102b2]),
  (0x001258, [0x001654, 0x002293, 0x002347, 0x002356, 0x010294, 0x0102a3, 0x0102b2, 0x010366])]

private theorem layer_10_4_7_sound : ∀ q ∈ profiles layer_10_4_7, ¬Realizes 16 5 7 4 q :=
  verify_layer (t := 6) (previous := (profiles layer_10_4_6)) layer_10_4_6_sound (by decide +kernel)

private def layer_10_4_8 := decodeLayer 5 [
  (0x000178, [0x000466, 0x001186]),
  (0x00024a, [0x000466, 0x000529, 0x001186, 0x001195, 0x001258])]

private theorem layer_10_4_8_sound : ∀ q ∈ profiles layer_10_4_8, ¬Realizes 16 5 8 4 q :=
  verify_layer (t := 7) (previous := (profiles layer_10_4_7)) layer_10_4_7_sound (by decide +kernel)

private def layer_10_4_9 := decodeLayer 5 [
  (0x00004c, [0x000178, 0x00024a])]

private theorem layer_10_4_9_sound : ∀ q ∈ profiles layer_10_4_9, ¬Realizes 16 5 9 4 q :=
  verify_layer (t := 8) (previous := (profiles layer_10_4_8)) layer_10_4_8_sound (by decide +kernel)

private theorem excluded_10_4 : ¬ Realizes 16 5 9 4 (decodeProfile 5 0x00004c) :=
  layer_10_4_9_sound _ (by simp [layer_10_4_9, profiles, decodeLayer])

private def layer_10_5_4 := decodeLayer 5 [
  (0x015300, []),
  (0x015400, []),
  (0x015500, []),
  (0x021700, []),
  (0x021800, []),
  (0x021900, []),
  (0x021a00, []),
  (0x101900, []),
  (0x101a00, []),
  (0x101b00, []),
  (0x101c00, []),
  (0x101d00, [])]

private theorem layer_10_5_4_sound : ∀ q ∈ profiles layer_10_5_4, ¬Realizes 16 5 4 5 q :=
  verify_layer (t := 3) (previous := ([] : List (Profile 5))) (by simp) (by decide +kernel)

private def layer_10_5_5 := decodeLayer 5 [
  (0x003820, []),
  (0x003840, []),
  (0x004370, []),
  (0x004380, []),
  (0x004390, []),
  (0x004460, [0x015300, 0x015400]),
  (0x004470, [0x015300, 0x015400]),
  (0x004480, [0x015400]),
  (0x010a30, []),
  (0x010a40, []),
  (0x010a50, []),
  (0x010b30, [0x101c00, 0x101d00]),
  (0x011580, [0x015300]),
  (0x011590, [0x015300]),
  (0x011670, [0x015300, 0x015400, 0x021700, 0x021800, 0x021900]),
  (0x011680, [0x015300, 0x015400, 0x021800, 0x021900]),
  (0x011750, [0x015300, 0x015400, 0x015500, 0x021700, 0x021800, 0x021900, 0x021a00, 0x101900, 0x101a00, 0x101b00, 0x101c00]),
  (0x011760, [0x015300, 0x015400, 0x015500, 0x021800, 0x021900, 0x021a00, 0x101a00, 0x101b00, 0x101c00]),
  (0x011770, [0x015400, 0x015500, 0x021900, 0x021a00, 0x101b00, 0x101c00])]

private theorem layer_10_5_5_sound : ∀ q ∈ profiles layer_10_5_5, ¬Realizes 16 5 5 5 q :=
  verify_layer (t := 4) (previous := (profiles layer_10_5_4)) layer_10_5_4_sound (by decide +kernel)

private def layer_10_5_6 := decodeLayer 5 [
  (0x000a24, [0x003820]),
  (0x001654, [0x004370]),
  (0x001663, [0x003820, 0x004380, 0x004390, 0x004460]),
  (0x001672, [0x004390, 0x004470, 0x010a30, 0x011680]),
  (0x001681, [0x003840, 0x010a40, 0x010a50, 0x010b30]),
  (0x0022a2, [0x004370, 0x011580]),
  (0x0022b1, [0x004380, 0x004390, 0x011590]),
  (0x0022c0, [0x004390, 0x011680]),
  (0x002392, [0x004380, 0x004390, 0x004460, 0x011590, 0x011670, 0x011680, 0x011750]),
  (0x0023a1, [0x004390, 0x004470, 0x011680, 0x011760]),
  (0x0023b0, [0x004480, 0x011770]),
  (0x0102d0, [0x011590]),
  (0x0103c0, [0x011680, 0x011770])]

private theorem layer_10_5_6_sound : ∀ q ∈ profiles layer_10_5_6, ¬Realizes 16 5 6 5 q :=
  verify_layer (t := 5) (previous := (profiles layer_10_5_5)) layer_10_5_5_sound (by decide +kernel)

private def layer_10_5_7 := decodeLayer 5 [
  (0x0003b2, []),
  (0x000475, [0x001654, 0x0022a2]),
  (0x000484, [0x000a24, 0x001663, 0x0022b1, 0x0022c0, 0x002392]),
  (0x000493, [0x001672, 0x001681, 0x0022c0, 0x0023a1, 0x0023b0]),
  (0x0010d2, []),
  (0x0010e1, []),
  (0x0011b3, [0x001663, 0x001672, 0x0022b1, 0x002392, 0x0102d0]),
  (0x0011c2, [0x001672, 0x001681, 0x0022c0, 0x0023a1, 0x0103c0])]

private theorem layer_10_5_7_sound : ∀ q ∈ profiles layer_10_5_7, ¬Realizes 16 5 7 5 q :=
  verify_layer (t := 6) (previous := (profiles layer_10_5_6)) layer_10_5_6_sound (by decide +kernel)

private def layer_10_5_8 := decodeLayer 5 [
  (0x0000b5, [0x0003b2]),
  (0x000187, [0x000475, 0x000484, 0x0010d2]),
  (0x000196, [0x0003b2, 0x000484, 0x000493, 0x0010d2, 0x0010e1, 0x0011b3, 0x0011c2])]

private theorem layer_10_5_8_sound : ∀ q ∈ profiles layer_10_5_8, ¬Realizes 16 5 8 5 q :=
  verify_layer (t := 7) (previous := (profiles layer_10_5_7)) layer_10_5_7_sound (by decide +kernel)

private def layer_10_5_9 := decodeLayer 5 [
  (0x00005b, [0x0000b5, 0x000187, 0x000196])]

private theorem layer_10_5_9_sound : ∀ q ∈ profiles layer_10_5_9, ¬Realizes 16 5 9 5 q :=
  verify_layer (t := 8) (previous := (profiles layer_10_5_8)) layer_10_5_8_sound (by decide +kernel)

private theorem excluded_10_5 : ¬ Realizes 16 5 9 5 (decodeProfile 5 0x00005b) :=
  layer_10_5_9_sound _ (by simp [layer_10_5_9, profiles, decodeLayer])

private def layer_11_2_6 := decodeLayer 5 [
  (0x002341, [])]

private theorem layer_11_2_6_sound : ∀ q ∈ profiles layer_11_2_6, ¬Realizes 10 5 6 2 q :=
  verify_layer (t := 5) (previous := ([] : List (Profile 5))) (by simp) (by decide +kernel)

private def layer_11_2_7 := decodeLayer 5 [
  (0x000532, [0x002341])]

private theorem layer_11_2_7_sound : ∀ q ∈ profiles layer_11_2_7, ¬Realizes 10 5 7 2 q :=
  verify_layer (t := 6) (previous := (profiles layer_11_2_6)) layer_11_2_6_sound (by decide +kernel)

private def layer_11_2_8 := decodeLayer 5 [
  (0x000253, [0x000532])]

private theorem layer_11_2_8_sound : ∀ q ∈ profiles layer_11_2_8, ¬Realizes 10 5 8 2 q :=
  verify_layer (t := 7) (previous := (profiles layer_11_2_7)) layer_11_2_7_sound (by decide +kernel)

private def layer_11_2_9 := decodeLayer 5 [
  (0x000064, [0x000253])]

private theorem layer_11_2_9_sound : ∀ q ∈ profiles layer_11_2_9, ¬Realizes 10 5 9 2 q :=
  verify_layer (t := 8) (previous := (profiles layer_11_2_8)) layer_11_2_8_sound (by decide +kernel)

private def layer_11_2_10 := decodeLayer 5 [
  (0x000028, [0x000064])]

private theorem layer_11_2_10_sound : ∀ q ∈ profiles layer_11_2_10, ¬Realizes 10 5 10 2 q :=
  verify_layer (t := 9) (previous := (profiles layer_11_2_9)) layer_11_2_9_sound (by decide +kernel)

private theorem excluded_11_2 : ¬ Realizes 10 5 10 2 (decodeProfile 5 0x000028) :=
  layer_11_2_10_sound _ (by simp [layer_11_2_10, profiles, decodeLayer])

private def layer_11_3_2 := decodeLayer 5 [
  (0x200000, [])]

private theorem layer_11_3_2_sound : ∀ q ∈ profiles layer_11_3_2, ¬Realizes 10 5 2 3 q :=
  verify_layer (t := 1) (previous := ([] : List (Profile 5))) (by simp) (by decide +kernel)

private def layer_11_3_3 := decodeLayer 5 [
  (0x041000, []),
  (0x111000, []),
  (0x112000, []),
  (0x113000, [0x200000])]

private theorem layer_11_3_3_sound : ∀ q ∈ profiles layer_11_3_3, ¬Realizes 10 5 3 3 q :=
  verify_layer (t := 2) (previous := (profiles layer_11_3_2)) layer_11_3_2_sound (by decide +kernel)

private def layer_11_3_4 := decodeLayer 5 [
  (0x022100, [0x112000]),
  (0x022200, [0x112000, 0x113000]),
  (0x022300, [0x112000, 0x113000]),
  (0x023100, [0x041000, 0x113000]),
  (0x102300, [0x111000, 0x112000, 0x113000])]

private theorem layer_11_3_4_sound : ∀ q ∈ profiles layer_11_3_4, ¬Realizes 10 5 4 3 q :=
  verify_layer (t := 3) (previous := (profiles layer_11_3_3)) layer_11_3_3_sound (by decide +kernel)

private def layer_11_3_5 := decodeLayer 5 [
  (0x012240, [0x022100, 0x022200]),
  (0x012320, [0x022200, 0x022300, 0x023100]),
  (0x100450, [0x102300])]

private theorem layer_11_3_5_sound : ∀ q ∈ profiles layer_11_3_5, ¬Realizes 10 5 5 3 q :=
  verify_layer (t := 4) (previous := (profiles layer_11_3_4)) layer_11_3_4_sound (by decide +kernel)

private def layer_11_3_6 := decodeLayer 5 [
  (0x002341, []),
  (0x002413, []),
  (0x010351, []),
  (0x010432, [0x012240, 0x012320, 0x100450])]

private theorem layer_11_3_6_sound : ∀ q ∈ profiles layer_11_3_6, ¬Realizes 10 5 6 3 q :=
  verify_layer (t := 5) (previous := (profiles layer_11_3_5)) layer_11_3_5_sound (by decide +kernel)

private def layer_11_3_7 := decodeLayer 5 [
  (0x000532, [0x002341]),
  (0x001252, []),
  (0x001261, [0x002341]),
  (0x001333, [0x002341, 0x002413, 0x010351, 0x010432])]

private theorem layer_11_3_7_sound : ∀ q ∈ profiles layer_11_3_7, ¬Realizes 10 5 7 3 q :=
  verify_layer (t := 6) (previous := (profiles layer_11_3_6)) layer_11_3_6_sound (by decide +kernel)

private def layer_11_3_8 := decodeLayer 5 [
  (0x000253, [0x000532]),
  (0x000334, [0x000532, 0x001252, 0x001261, 0x001333]),
  (0x001063, [0x001252, 0x001333])]

private theorem layer_11_3_8_sound : ∀ q ∈ profiles layer_11_3_8, ¬Realizes 10 5 8 3 q :=
  verify_layer (t := 7) (previous := (profiles layer_11_3_7)) layer_11_3_7_sound (by decide +kernel)

private def layer_11_3_9 := decodeLayer 5 [
  (0x000064, [0x000253]),
  (0x000145, [0x000253, 0x000334, 0x001063])]

private theorem layer_11_3_9_sound : ∀ q ∈ profiles layer_11_3_9, ¬Realizes 10 5 9 3 q :=
  verify_layer (t := 8) (previous := (profiles layer_11_3_8)) layer_11_3_8_sound (by decide +kernel)

private def layer_11_3_10 := decodeLayer 5 [
  (0x000037, [0x000064, 0x000145])]

private theorem layer_11_3_10_sound : ∀ q ∈ profiles layer_11_3_10, ¬Realizes 10 5 10 3 q :=
  verify_layer (t := 9) (previous := (profiles layer_11_3_9)) layer_11_3_9_sound (by decide +kernel)

private theorem excluded_11_3 : ¬ Realizes 10 5 10 3 (decodeProfile 5 0x000037) :=
  layer_11_3_10_sound _ (by simp [layer_11_3_10, profiles, decodeLayer])

private def layer_13_2_12 := decodeLayer 6 [
  (0x000002a, [])]

private theorem layer_13_2_12_sound : ∀ q ∈ profiles layer_13_2_12, ¬Realizes 12 6 12 2 q :=
  verify_layer (t := 11) (previous := ([] : List (Profile 6))) (by simp) (by decide +kernel)

private theorem excluded_13_2 : ¬ Realizes 12 6 12 2 (decodeProfile 6 0x000002a) :=
  layer_13_2_12_sound _ (by simp [layer_13_2_12, profiles, decodeLayer])

private def layer_13_3_2 := decodeLayer 6 [
  (0x2000000, [])]

private theorem layer_13_3_2_sound : ∀ q ∈ profiles layer_13_3_2, ¬Realizes 12 6 2 3 q :=
  verify_layer (t := 1) (previous := ([] : List (Profile 6))) (by simp) (by decide +kernel)

private def layer_13_3_3 := decodeLayer 6 [
  (0x0400000, []),
  (0x0410000, []),
  (0x1110000, []),
  (0x1120000, []),
  (0x1130000, [0x2000000]),
  (0x2000000, [0x2000000])]

private theorem layer_13_3_3_sound : ∀ q ∈ profiles layer_13_3_3, ¬Realizes 12 6 3 3 q :=
  verify_layer (t := 2) (previous := (profiles layer_13_3_2)) layer_13_3_2_sound (by decide +kernel)

private def layer_13_3_4 := decodeLayer 6 [
  (0x0153000, []),
  (0x0154000, []),
  (0x0160000, []),
  (0x0216000, []),
  (0x0217000, []),
  (0x0218000, []),
  (0x0220000, [0x0400000]),
  (0x0221000, [0x0400000, 0x1120000]),
  (0x0222000, [0x0400000, 0x1120000]),
  (0x0223000, [0x1120000, 0x1130000]),
  (0x0224000, [0x0400000, 0x1120000, 0x1130000]),
  (0x0225000, [0x0400000, 0x0410000, 0x1120000, 0x1130000]),
  (0x0230000, [0x1130000]),
  (0x0231000, [0x0410000, 0x1130000]),
  (0x1017000, []),
  (0x1018000, []),
  (0x1020000, [0x1110000]),
  (0x1021000, [0x1110000]),
  (0x1022000, [0x1110000, 0x1120000]),
  (0x1023000, [0x1110000, 0x1120000]),
  (0x1024000, [0x1110000, 0x1120000, 0x1130000]),
  (0x1025000, [0x1110000, 0x1120000, 0x1130000]),
  (0x1030000, [0x1120000]),
  (0x1031000, [0x1120000, 0x1130000]),
  (0x1102000, [0x1110000, 0x1120000]),
  (0x1103000, [0x1110000, 0x1120000, 0x1130000]),
  (0x1104000, [0x1110000, 0x1120000, 0x1130000, 0x2000000])]

private theorem layer_13_3_4_sound : ∀ q ∈ profiles layer_13_3_4, ¬Realizes 12 6 4 3 q :=
  verify_layer (t := 3) (previous := (profiles layer_13_3_3)) layer_13_3_3_sound (by decide +kernel)

private def layer_13_3_5 := decodeLayer 6 [
  (0x0044100, []),
  (0x0044200, [0x0153000]),
  (0x0044300, [0x0153000]),
  (0x0044400, [0x0153000]),
  (0x0045100, [0x0153000, 0x0225000]),
  (0x0050200, []),
  (0x0050300, []),
  (0x0051300, [0x0153000]),
  (0x0051400, [0x0231000]),
  (0x0052000, [0x0160000]),
  (0x0116000, []),
  (0x0116100, []),
  (0x0116200, [0x0153000, 0x1017000]),
  (0x0116300, [0x0153000, 0x0216000, 0x1017000]),
  (0x0116400, [0x0153000, 0x0216000, 0x1018000]),
  (0x0117100, [0x0153000, 0x0216000, 0x0217000, 0x0225000, 0x1017000]),
  (0x0117200, [0x0153000, 0x0154000, 0x0216000, 0x0217000, 0x0218000, 0x0225000, 0x1018000]),
  (0x0121200, []),
  (0x0121300, []),
  (0x0121400, []),
  (0x0121500, [0x0220000]),
  (0x0121600, [0x0216000]),
  (0x0121700, [0x0216000]),
  (0x0121800, [0x0221000]),
  (0x0122100, [0x0221000]),
  (0x0122200, [0x0221000, 0x0222000]),
  (0x0122300, [0x0221000, 0x0222000]),
  (0x0122400, [0x0216000, 0x0221000, 0x0222000, 0x0223000]),
  (0x0122500, [0x0216000, 0x0217000, 0x0221000, 0x0222000, 0x0223000]),
  (0x0122600, [0x0216000, 0x0221000, 0x0222000, 0x0223000, 0x1023000]),
  (0x0122700, [0x0216000, 0x0222000, 0x1024000, 0x1025000]),
  (0x0123000, [0x0222000]),
  (0x0123100, [0x0222000, 0x1023000]),
  (0x0123200, [0x0222000, 0x0223000, 0x0231000]),
  (0x0123300, [0x0216000, 0x0222000, 0x0223000, 0x0231000, 0x1023000]),
  (0x0123400, [0x0153000, 0x0216000, 0x0222000, 0x0223000, 0x0224000, 0x0231000, 0x1023000]),
  (0x0123500, [0x0153000, 0x0216000, 0x0217000, 0x0222000, 0x0223000, 0x0224000, 0x0225000, 0x0231000]),
  (0x0124000, [0x0223000, 0x1024000]),
  (0x0124100, [0x0223000, 0x0224000, 0x1024000, 0x1025000]),
  (0x0130200, [0x0220000, 0x0221000, 0x0222000]),
  (0x0130300, [0x0220000, 0x0221000, 0x0222000, 0x1030000]),
  (0x0130400, [0x0220000, 0x0221000, 0x0222000, 0x0223000, 0x1030000]),
  (0x0130500, [0x0220000, 0x0221000, 0x0222000, 0x0223000, 0x1030000, 0x1031000]),
  (0x0130600, [0x0220000, 0x0221000, 0x0222000, 0x0223000, 0x0224000, 0x0225000]),
  (0x0130700, [0x0221000, 0x0222000, 0x0223000, 0x0224000, 0x0225000]),
  (0x0131100, [0x0221000, 0x0222000, 0x0230000, 0x1031000]),
  (0x0131200, [0x0221000, 0x0222000, 0x0223000, 0x0230000, 0x0231000, 0x1031000]),
  (0x0201500, []),
  (0x0201600, []),
  (0x0201700, []),
  (0x0201800, []),
  (0x0201900, []),
  (0x0202400, [0x0220000, 0x0221000, 0x0222000, 0x0223000, 0x0224000]),
  (0x0202500, [0x0216000, 0x0220000, 0x0221000, 0x0222000, 0x0223000, 0x0224000]),
  (0x0202600, [0x0216000, 0x0220000, 0x0221000, 0x0222000, 0x0223000, 0x0224000]),
  (0x0202700, [0x0216000, 0x0220000, 0x0221000, 0x0222000, 0x0223000, 0x0224000]),
  (0x0203200, [0x0221000, 0x0222000, 0x0223000, 0x0230000, 0x0231000, 0x1103000]),
  (0x1003400, []),
  (0x1003500, [0x1017000]),
  (0x1003600, [0x1017000]),
  (0x1003700, [0x1017000]),
  (0x1004200, [0x1022000, 0x1023000]),
  (0x1004300, [0x1022000, 0x1023000]),
  (0x1004400, [0x1017000, 0x1022000, 0x1023000, 0x1024000, 0x1025000]),
  (0x1004500, [0x1017000, 0x1018000, 0x1022000, 0x1023000, 0x1024000]),
  (0x1004600, [0x1017000, 0x1018000, 0x1022000, 0x1023000, 0x1024000]),
  (0x1004700, [0x1017000, 0x1018000, 0x1023000, 0x1024000]),
  (0x1005100, [0x1023000, 0x1024000]),
  (0x1005200, [0x1023000, 0x1024000, 0x1025000]),
  (0x1010700, []),
  (0x1010800, []),
  (0x1011500, [0x1020000, 0x1021000, 0x1022000, 0x1023000, 0x1024000, 0x1025000]),
  (0x1011600, [0x1017000, 0x1020000, 0x1021000, 0x1022000, 0x1023000, 0x1024000, 0x1025000, 0x1102000, 0x1103000, 0x1104000]),
  (0x1011700, [0x1017000, 0x1020000, 0x1021000, 0x1022000, 0x1023000, 0x1024000, 0x1025000]),
  (0x1011800, [0x1017000, 0x1021000, 0x1022000, 0x1023000, 0x1024000, 0x1025000]),
  (0x1011900, [0x1017000, 0x1022000, 0x1023000, 0x1024000, 0x1025000]),
  (0x1012400, [0x1021000, 0x1022000, 0x1023000, 0x1024000, 0x1025000, 0x1030000, 0x1031000, 0x1102000, 0x1103000, 0x1104000])]

private theorem layer_13_3_5_sound : ∀ q ∈ profiles layer_13_3_5, ¬Realizes 12 6 5 3 q :=
  verify_layer (t := 4) (previous := (profiles layer_13_3_4)) layer_13_3_4_sound (by decide +kernel)

private def layer_13_3_6 := decodeLayer 6 [
  (0x0017020, [0x0116000, 0x0116100, 0x0116200]),
  (0x0017030, [0x0044100, 0x0044300, 0x0116100, 0x0116300]),
  (0x0017100, [0x0044100]),
  (0x0017110, [0x0044100, 0x0116100]),
  (0x0017120, [0x0044100, 0x0044200, 0x0044300]),
  (0x0017130, [0x0044100, 0x0044200, 0x0044300]),
  (0x0017200, [0x0044200, 0x0045100]),
  (0x0017210, [0x0044200, 0x0044300, 0x0045100]),
  (0x0023400, []),
  (0x0023410, []),
  (0x0023420, []),
  (0x0023430, []),
  (0x0023500, []),
  (0x0023510, []),
  (0x0023520, []),
  (0x0023600, [0x0116300]),
  (0x0023610, [0x0116300]),
  (0x0024020, []),
  (0x0024030, []),
  (0x0024040, []),
  (0x0024050, []),
  (0x0024060, []),
  (0x0024110, []),
  (0x0024120, []),
  (0x0024130, []),
  (0x0024140, []),
  (0x0024150, []),
  (0x0024200, [0x0123200]),
  (0x0024210, [0x0116000, 0x0123200]),
  (0x0024220, [0x0116000, 0x0123200, 0x0123300]),
  (0x0024230, [0x0116000, 0x0116100, 0x0116200, 0x0116300, 0x0123200, 0x0123300, 0x0123400]),
  (0x0024240, [0x0116000, 0x0116100, 0x0123300, 0x0123400]),
  (0x0024300, [0x0116100, 0x0123300]),
  (0x0024310, [0x0044100, 0x0044200, 0x0116100, 0x0116200, 0x0117100, 0x0123300, 0x0123400]),
  (0x0024320, [0x0044100, 0x0116100, 0x0116200, 0x0116300, 0x0123300, 0x0123400, 0x0123500]),
  (0x0024330, [0x0044100, 0x0051300, 0x0116100, 0x0116200, 0x0116300, 0x0123400, 0x0123500]),
  (0x0024400, [0x0044200, 0x0116200, 0x0117100, 0x0123400]),
  (0x0024410, [0x0044200, 0x0044300, 0x0116200, 0x0116300, 0x0117100, 0x0117200, 0x0123400, 0x0123500]),
  (0x0024420, [0x0044200, 0x0044300, 0x0044400, 0x0045100, 0x0051400, 0x0116200, 0x0116300, 0x0116400, 0x0117100, 0x0117200, 0x0123500]),
  (0x0025040, [0x0052000, 0x0124000, 0x0124100]),
  (0x0030450, [0x0121400, 0x0121500]),
  (0x0030530, [0x0121400, 0x0121500, 0x0122300]),
  (0x0030540, [0x0121500, 0x0121600, 0x0122300]),
  (0x0030620, [0x0121500, 0x0121600, 0x0122400]),
  (0x0030630, [0x0121600, 0x0122400, 0x0122500]),
  (0x0030710, [0x0121600, 0x0121700, 0x0122500]),
  (0x0030720, [0x0121700, 0x0122500, 0x0123400]),
  (0x0030800, [0x0121700, 0x0122600]),
  (0x0031240, [0x0121200, 0x0121300, 0x0121400, 0x0121500, 0x0122100, 0x0122200, 0x0122300, 0x0123100, 0x0130200, 0x0130300]),
  (0x0031250, [0x0121300, 0x0121400, 0x0121500, 0x0122100, 0x0122200, 0x0130200, 0x0130300]),
  (0x0031260, [0x0121400, 0x0121500, 0x0122200, 0x0122300, 0x0130300, 0x0130400]),
  (0x0031330, [0x0121300, 0x0121400, 0x0121500, 0x0122200, 0x0122300, 0x0123100, 0x0130300]),
  (0x0031340, [0x0121400, 0x0121500, 0x0122200, 0x0122300, 0x0123100, 0x0123200, 0x0124000, 0x0130300, 0x0131200]),
  (0x0031350, [0x0121500, 0x0121600, 0x0121700, 0x0122300, 0x0122400, 0x0122500, 0x0123100]),
  (0x0031420, [0x0121400, 0x0121500, 0x0121600, 0x0122300, 0x0122400, 0x0122500, 0x0123200, 0x0123300]),
  (0x0031430, [0x0044100, 0x0121500, 0x0121600, 0x0121700, 0x0122300, 0x0122400, 0x0122500, 0x0123200, 0x0123300, 0x0123400, 0x0124100]),
  (0x0031440, [0x0121600, 0x0121700, 0x0122400, 0x0122500, 0x0123200, 0x0123300, 0x0124100]),
  (0x0031500, [0x0121500, 0x0122400, 0x0123300]),
  (0x0031510, [0x0121500, 0x0121600, 0x0122400, 0x0122500, 0x0123300, 0x0123400]),
  (0x0031520, [0x0044100, 0x0121600, 0x0121700, 0x0122400, 0x0122500, 0x0122600, 0x0123300, 0x0123400, 0x0123500]),
  (0x0031530, [0x0044100, 0x0121700, 0x0121800, 0x0122500, 0x0122600, 0x0122700, 0x0123300, 0x0123400, 0x0130600]),
  (0x0031600, [0x0121600, 0x0122500, 0x0123400, 0x0130600]),
  (0x0031610, [0x0121700, 0x0122500, 0x0122600, 0x0123400, 0x0123500, 0x0130600, 0x0130700]),
  (0x0032060, [0x0122100, 0x0122200, 0x0122300, 0x0122400, 0x0122500]),
  (0x0032140, [0x0122100, 0x0122200, 0x0122300, 0x0122400, 0x0122500, 0x0123000, 0x0123100, 0x0123200, 0x0123300, 0x0123400]),
  (0x0032150, [0x0122200, 0x0122300, 0x0122400, 0x0122500, 0x0122600, 0x0123000, 0x0123100, 0x0123200, 0x0123300, 0x0123400]),
  (0x0032160, [0x0050200, 0x0122300, 0x0122400, 0x0122500, 0x0122600, 0x0123100, 0x0123200, 0x0123300, 0x0131200]),
  (0x0032220, [0x0050200, 0x0122200, 0x0122300, 0x0122400, 0x0123100, 0x0123200, 0x0123300, 0x0124000, 0x0124100, 0x0131200]),
  (0x0032230, [0x0050200, 0x0050300, 0x0122200, 0x0122300, 0x0122400, 0x0122500, 0x0123100, 0x0123200, 0x0123300, 0x0123400, 0x0124000, 0x0124100, 0x0131200]),
  (0x0103330, []),
  (0x0103340, []),
  (0x0103350, []),
  (0x0103410, [0x0116000, 0x0121400]),
  (0x0103420, [0x0116000, 0x0121400, 0x0121500]),
  (0x0103430, [0x0116000, 0x0116100]),
  (0x0103440, [0x0116000, 0x1003600]),
  (0x0103500, [0x0116100, 0x0121500]),
  (0x0103510, [0x0116100, 0x0116200, 0x0121600, 0x1003600]),
  (0x0103520, [0x0116100, 0x0116200, 0x1003600, 0x1003700]),
  (0x0103530, [0x0116100, 0x0116200, 0x1003700]),
  (0x0103600, [0x0116200, 0x0117100]),
  (0x0103610, [0x0116200, 0x0116300, 0x0117100, 0x1003700]),
  (0x0103620, [0x0116200, 0x0121700, 0x0122500]),
  (0x0103700, [0x0116300, 0x0117200]),
  (0x0103710, [0x0116300, 0x0116400, 0x0117200]),
  (0x0104150, [0x0122100, 0x0122200, 0x0122300, 0x0123000, 0x0123100]),
  (0x0104160, [0x0122200, 0x0122300, 0x0123000, 0x0123100]),
  (0x0104230, [0x0122200, 0x0122300, 0x0122400, 0x0122500, 0x0123100, 0x0123200]),
  (0x0104240, [0x0122200, 0x0122300, 0x0122400, 0x0122500, 0x0123100, 0x0123200]),
  (0x0104250, [0x0122300, 0x0122400, 0x0122500, 0x0123100, 0x0123200]),
  (0x0104310, [0x0116000, 0x0116100, 0x0122300, 0x0122400, 0x0123200, 0x0123300]),
  (0x0104320, [0x0116000, 0x0116100, 0x0116200, 0x0122300, 0x0122400, 0x0122500, 0x0123200, 0x0123300, 0x0124100]),
  (0x0104330, [0x0116000, 0x0122300, 0x0122400, 0x0122500, 0x0123200, 0x0123300, 0x0124100, 0x1004400, 0x1004500]),
  (0x0104340, [0x0116000, 0x0116100, 0x0122400, 0x0122500, 0x0123200, 0x0123300, 0x0124100, 0x1004500]),
  (0x0104410, [0x0116100, 0x0116200, 0x0117100, 0x0122400, 0x0122500, 0x0123300, 0x0123400, 0x1004400, 0x1004500]),
  (0x0104420, [0x0116100, 0x0116200, 0x0116300, 0x0122400, 0x0122500, 0x0122600, 0x0123300, 0x0123400, 0x0123500, 0x1004500, 0x1004600]),
  (0x0104430, [0x0116100, 0x0116200, 0x0116300, 0x0122500, 0x0122600, 0x0122700, 0x0123300, 0x0123400, 0x0123500, 0x1004600, 0x1004700]),
  (0x0105040, [0x0123000, 0x0123100, 0x0123200, 0x0123300, 0x0123400]),
  (0x0105130, [0x0123100, 0x0123200, 0x0123300, 0x0123400, 0x0124000, 0x0124100, 0x1005100, 0x1005200]),
  (0x0110550, []),
  (0x0110630, [0x0116000]),
  (0x0110640, [0x0116000]),
  (0x0110710, [0x0116100]),
  (0x0110720, [0x0116100]),
  (0x0110730, [0x0116100]),
  (0x0110800, [0x0116200]),
  (0x0110810, [0x0116200]),
  (0x0110820, [0x0116200]),
  (0x0111440, [0x0121300, 0x0121400, 0x0121500, 0x0121600, 0x0121700, 0x0122200, 0x0122300, 0x0122400, 0x0122500, 0x0123100, 0x0123200, 0x0123300, 0x0124000, 0x0124100]),
  (0x0111450, [0x0121400, 0x0121500, 0x0121600, 0x0121700, 0x0122200, 0x0122300, 0x0122400, 0x0122500, 0x0123100, 0x0123200, 0x0123300, 0x0124000, 0x0124100]),
  (0x0111520, [0x0116000, 0x0116100, 0x0121400, 0x0121500, 0x0121600, 0x0122300, 0x0122400, 0x0122500, 0x0123200, 0x0123300, 0x0123400, 0x0124100, 0x0201500, 0x0201600, 0x0201700, 0x0202400, 0x0202500, 0x1011700]),
  (0x0111530, [0x0116000, 0x0116100, 0x0121400, 0x0121500, 0x0121600, 0x0121700, 0x0122300, 0x0122400, 0x0122500, 0x0123200, 0x0123300, 0x0123400, 0x0124100, 0x0201600, 0x0201700, 0x0202400, 0x0202500, 0x1011700, 0x1012400]),
  (0x0111540, [0x0116000, 0x0116100, 0x0121500, 0x0121600, 0x0121700, 0x0121800, 0x0122300, 0x0122400, 0x0122500, 0x0122600, 0x0123200, 0x0123300, 0x0123400, 0x0124100, 0x0201700, 0x0202500]),
  (0x0111610, [0x0116100, 0x0116200, 0x0121500, 0x0121600, 0x0122400, 0x0122500, 0x0123300, 0x0123400, 0x0201600, 0x0201700, 0x0202500, 0x0202600, 0x1011600, 0x1011700]),
  (0x0111620, [0x0116100, 0x0116200, 0x0121500, 0x0121600, 0x0121700, 0x0122400, 0x0122500, 0x0122600, 0x0123300, 0x0123400, 0x0123500, 0x0201700, 0x0201800, 0x0202500, 0x0202600, 0x0202700, 0x1011700, 0x1011800]),
  (0x0111630, [0x0116100, 0x0116200, 0x0121600, 0x0121700, 0x0121800, 0x0122400, 0x0122500, 0x0122600, 0x0122700, 0x0123300, 0x0123400, 0x0123500, 0x0201800, 0x0201900, 0x0202600, 0x0202700, 0x1011800, 0x1011900]),
  (0x0112260, [0x0121400, 0x0121500, 0x0121600, 0x0121700, 0x0122200, 0x0122300, 0x0122400, 0x0122500, 0x0123000, 0x0123100, 0x0123200, 0x0123300, 0x0130300, 0x0130400, 0x0130500, 0x0130600, 0x0131100, 0x0131200, 0x0202400, 0x0202500, 0x0202600, 0x0202700, 0x0203200, 0x1012400]),
  (0x1001550, [0x1003400, 0x1003500, 0x1003600, 0x1003700, 0x1004200, 0x1004300, 0x1004400, 0x1004500, 0x1005100, 0x1005200, 0x1010700, 0x1010800, 0x1011500, 0x1011600, 0x1011700, 0x1011800, 0x1012400])]

private theorem layer_13_3_6_sound : ∀ q ∈ profiles layer_13_3_6, ¬Realizes 12 6 6 3 q :=
  verify_layer (t := 5) (previous := (profiles layer_13_3_5)) layer_13_3_5_sound (by decide +kernel)

private def layer_13_3_7 := decodeLayer 6 [
  (0x0004701, []),
  (0x0005304, []),
  (0x0005313, []),
  (0x0005322, [0x0023410, 0x0023420]),
  (0x0005331, [0x0023420, 0x0023430]),
  (0x0005340, [0x0023430, 0x0023520]),
  (0x0005403, [0x0023410, 0x0023420, 0x0023430]),
  (0x0005412, [0x0017120, 0x0023420, 0x0023430, 0x0023500, 0x0023510, 0x0024310]),
  (0x0005421, [0x0017120, 0x0023430, 0x0023510, 0x0024320]),
  (0x0006042, [0x0024050, 0x0024130, 0x0024220]),
  (0x0006051, [0x0024140, 0x0024230]),
  (0x0006123, [0x0024130, 0x0024140, 0x0024210, 0x0024220, 0x0024300]),
  (0x0006132, [0x0024140, 0x0024220, 0x0024230, 0x0024310, 0x0024400]),
  (0x0006141, [0x0024230, 0x0024320, 0x0024410, 0x0025040]),
  (0x0006222, [0x0017020, 0x0017120, 0x0024230, 0x0024240, 0x0024310, 0x0024320, 0x0024330, 0x0024400, 0x0024410, 0x0024420]),
  (0x0011901, []),
  (0x0012504, []),
  (0x0012513, []),
  (0x0012522, [0x0023410]),
  (0x0012531, [0x0023420]),
  (0x0012540, [0x0023430]),
  (0x0012603, [0x0023400, 0x0023410, 0x0023430, 0x0103510, 0x0103520, 0x0103530, 0x0104410]),
  (0x0012612, [0x0017120, 0x0023410, 0x0023420, 0x0023500, 0x0024310, 0x0103520, 0x0103530, 0x0103600, 0x0103610]),
  (0x0012621, [0x0017120, 0x0023420, 0x0023430, 0x0023510, 0x0103530, 0x0103610]),
  (0x0012630, [0x0017130, 0x0023430, 0x0023520, 0x0024330, 0x0103620]),
  (0x0012702, [0x0017200, 0x0023500, 0x0023510, 0x0023520, 0x0030710, 0x0103610, 0x0103620]),
  (0x0012711, [0x0017210, 0x0023510, 0x0023520, 0x0023600, 0x0024410, 0x0030720, 0x0030800, 0x0031610, 0x0103620, 0x0103700]),
  (0x0013080, []),
  (0x0013152, []),
  (0x0013161, [0x0023420]),
  (0x0013170, [0x0103350]),
  (0x0013224, [0x0024020, 0x0024040, 0x0024050, 0x0024130, 0x0031240, 0x0031250, 0x0031330, 0x0103330, 0x0103340, 0x0103420]),
  (0x0013233, [0x0024030, 0x0024040, 0x0024120, 0x0031240, 0x0031250, 0x0031330, 0x0103330, 0x0103340, 0x0103410, 0x0103420]),
  (0x0013242, [0x0023410, 0x0023420, 0x0024040, 0x0024050, 0x0024130, 0x0031250, 0x0031330, 0x0103340, 0x0103420]),
  (0x0013251, [0x0023420, 0x0023430, 0x0023510, 0x0024050, 0x0024230, 0x0024240, 0x0024320, 0x0031430, 0x0031440, 0x0031520, 0x0103520, 0x0103530, 0x0103610]),
  (0x0013260, [0x0023430, 0x0023520, 0x0103440, 0x0103530, 0x0103620, 0x0103710]),
  (0x0013314, [0x0024110, 0x0024120, 0x0024130, 0x0024140, 0x0024200, 0x0024220, 0x0031330, 0x0031420, 0x0031430, 0x0103330, 0x0103340, 0x0103350, 0x0103410, 0x0103420, 0x0103430, 0x0103440, 0x0104230]),
  (0x0013323, [0x0023400, 0x0023410, 0x0024120, 0x0024130, 0x0024140, 0x0024210, 0x0024220, 0x0031330, 0x0031420, 0x0103340, 0x0103350, 0x0103420, 0x0103430, 0x0103440, 0x0103500, 0x0103510, 0x0104230, 0x0104310]),
  (0x0013332, [0x0023410, 0x0023420, 0x0023430, 0x0023500, 0x0023510, 0x0024130, 0x0024140, 0x0024220, 0x0024230, 0x0024240, 0x0024310, 0x0024320, 0x0024400, 0x0031420, 0x0031430, 0x0031440, 0x0031510, 0x0031520, 0x0031600, 0x0103430, 0x0103440, 0x0103510, 0x0103520, 0x0103530, 0x0103600, 0x0103610, 0x0104410]),
  (0x0013341, [0x0023420, 0x0023430, 0x0023510, 0x0023520, 0x0023600, 0x0024140, 0x0024150, 0x0024230, 0x0024320, 0x0024410, 0x0025040, 0x0031430, 0x0031520, 0x0031610, 0x0103520, 0x0103610]),
  (0x0013350, [0x0023430, 0x0023520, 0x0024150, 0x0024240, 0x0024330, 0x0031440, 0x0103530, 0x0103620, 0x0104340]),
  (0x0013413, [0x0017020, 0x0023400, 0x0023410, 0x0023420, 0x0023430, 0x0024210, 0x0024220, 0x0024230, 0x0024240, 0x0024300, 0x0024310, 0x0024320, 0x0031420, 0x0031430, 0x0031440, 0x0031500, 0x0031510, 0x0031520, 0x0103430, 0x0103440, 0x0103510, 0x0103520, 0x0103530, 0x0104340]),
  (0x0013422, [0x0017020, 0x0017120, 0x0023410, 0x0023420, 0x0023430, 0x0023500, 0x0023510, 0x0023520, 0x0024220, 0x0024230, 0x0024240, 0x0024310, 0x0024320, 0x0024330, 0x0024400, 0x0024410, 0x0031430, 0x0031440, 0x0031510, 0x0031520, 0x0031600, 0x0031610, 0x0103440, 0x0103520, 0x0103530, 0x0103600, 0x0103610, 0x0103620, 0x0104410]),
  (0x0013431, [0x0017030, 0x0017120, 0x0023420, 0x0023430, 0x0023510, 0x0023520, 0x0023600, 0x0023610, 0x0024230, 0x0024240, 0x0024320, 0x0024330, 0x0024410, 0x0024420, 0x0031440, 0x0031520, 0x0031530, 0x0031610, 0x0103530, 0x0103610, 0x0103620, 0x0103700, 0x0103710, 0x0104340, 0x0104420]),
  (0x0013503, [0x0017100, 0x0017110, 0x0017120, 0x0023410, 0x0023420, 0x0023430, 0x0024300, 0x0024310, 0x0024320, 0x0024330, 0x0031510, 0x0031520, 0x0031530, 0x0103520, 0x0103530, 0x0104410, 0x0104420, 0x0104430]),
  (0x0014052, [0x0023410, 0x0023420, 0x0023500, 0x0032060, 0x0032140, 0x0032150, 0x0032230, 0x0104230, 0x0104340, 0x0104410, 0x0104420]),
  (0x0014061, [0x0023420, 0x0023510, 0x0032150, 0x0032160, 0x0104160, 0x0104240, 0x0104250, 0x0104330, 0x0104420]),
  (0x0014070, [0x0023430, 0x0032160, 0x0104250, 0x0104340]),
  (0x0014133, [0x0023400, 0x0023410, 0x0023420, 0x0024040, 0x0024050, 0x0024060, 0x0024120, 0x0024130, 0x0024140, 0x0024150, 0x0024210, 0x0024220, 0x0024230, 0x0024300, 0x0024310, 0x0032140, 0x0032150, 0x0032160, 0x0032220, 0x0032230, 0x0104150, 0x0104160, 0x0104230, 0x0104240, 0x0104250, 0x0104310, 0x0104320, 0x0104340, 0x0105040]),
  (0x0020370, []),
  (0x0020451, [0x0023420, 0x0024050, 0x0024060, 0x0024140, 0x0024150, 0x0024230]),
  (0x0020460, [0x0023430, 0x0024060, 0x0024150, 0x0024240]),
  (0x0020532, [0x0023410, 0x0023420, 0x0023500, 0x0024130, 0x0024140, 0x0024150, 0x0024220, 0x0024230, 0x0024310, 0x0025040, 0x0110550, 0x0110630, 0x0110640, 0x0110720]),
  (0x0020541, [0x0023420, 0x0023430, 0x0023510, 0x0024140, 0x0024150, 0x0024230, 0x0024240, 0x0024320, 0x0025040, 0x0110720]),
  (0x0020550, [0x0023430, 0x0023520, 0x0024150, 0x0024240, 0x0024330, 0x0110730]),
  (0x0020631, [0x0023420, 0x0023430, 0x0023510, 0x0023520, 0x0023600, 0x0024230, 0x0024240, 0x0024320, 0x0024330, 0x0024410, 0x0110730, 0x0110810, 0x0111540, 0x0111620]),
  (0x0020640, [0x0023430, 0x0023520, 0x0023610, 0x0024240, 0x0024330, 0x0024420, 0x0110820, 0x0111630]),
  (0x0021270, [0x0023430, 0x0030450, 0x0030540, 0x0030720, 0x0031440, 0x0031530, 0x0111450, 0x0111540, 0x0111630, 0x0112260]),
  (0x0021351, [0x0023420, 0x0023430, 0x0023510, 0x0024050, 0x0024060, 0x0024140, 0x0024150, 0x0024230, 0x0024240, 0x0024320, 0x0030450, 0x0030530, 0x0030540, 0x0030620, 0x0030630, 0x0030710, 0x0030720, 0x0031260, 0x0031340, 0x0031350, 0x0031430, 0x0031440, 0x0031520, 0x0031530, 0x0032150, 0x0032160, 0x0111450, 0x0111530, 0x0111540, 0x0111620, 0x0111630, 0x0112260]),
  (0x0101370, [0x0103350, 0x0103440, 0x0103530, 0x0110550, 0x0110640, 0x0110730, 0x0110820]),
  (0x0101451, [0x0103340, 0x0103350, 0x0103430, 0x0103440, 0x0103520, 0x0103530, 0x0103610, 0x0104150, 0x0104160, 0x0104240, 0x0104250, 0x0104330, 0x0104340, 0x0104420, 0x0110550, 0x0110630, 0x0110640, 0x0110720, 0x0110730, 0x0110810]),
  (0x0101460, [0x0103350, 0x0103440, 0x0103530, 0x0103620, 0x0104160, 0x0104250, 0x0104340, 0x0104430, 0x0110640, 0x0110730, 0x0110820]),
  (0x0101532, [0x0103340, 0x0103350, 0x0103420, 0x0103430, 0x0103440, 0x0103510, 0x0103520, 0x0103530, 0x0103600, 0x0103610, 0x0104230, 0x0104240, 0x0104250, 0x0104320, 0x0104330, 0x0104340, 0x0104410, 0x0104420, 0x0105130, 0x0110550, 0x0110630, 0x0110640, 0x0110710, 0x0110720, 0x0110730, 0x0110800, 0x0110810, 0x0111440, 0x0111450, 0x0111520, 0x0111530, 0x0111540, 0x0111610, 0x0111620, 0x1001550])]

private theorem layer_13_3_7_sound : ∀ q ∈ profiles layer_13_3_7, ¬Realizes 12 6 7 3 q :=
  verify_layer (t := 6) (previous := (profiles layer_13_3_6)) layer_13_3_6_sound (by decide +kernel)

private def layer_13_3_8 := decodeLayer 6 [
  (0x0001821, []),
  (0x0001830, []),
  (0x0001902, []),
  (0x0002523, []),
  (0x0002532, [0x0005322, 0x0012522]),
  (0x0002541, [0x0012531, 0x0012621]),
  (0x0002550, [0x0005340, 0x0012540]),
  (0x0002604, [0x0005304, 0x0005313, 0x0005322, 0x0005331, 0x0012513, 0x0012522, 0x0012531, 0x0012540]),
  (0x0002613, [0x0005313, 0x0005322, 0x0005331, 0x0005340, 0x0012522, 0x0012531, 0x0012540]),
  (0x0002622, [0x0005322, 0x0005331, 0x0005412, 0x0006222, 0x0012531, 0x0012612, 0x0012621, 0x0013422]),
  (0x0002703, [0x0005403, 0x0005412, 0x0005421, 0x0012612, 0x0012621, 0x0012630, 0x0013503]),
  (0x0003171, []),
  (0x0003180, []),
  (0x0003234, [0x0012504, 0x0012513, 0x0012522]),
  (0x0003243, [0x0012513, 0x0012522, 0x0013152]),
  (0x0003252, [0x0012522, 0x0013161, 0x0013242]),
  (0x0003261, [0x0012531, 0x0012621, 0x0013251]),
  (0x0003270, [0x0012540, 0x0013260]),
  (0x0003315, [0x0013224, 0x0013233, 0x0013242]),
  (0x0003324, [0x0012504, 0x0012513, 0x0012522, 0x0012531, 0x0013233, 0x0013242, 0x0013251, 0x0013314]),
  (0x0003333, [0x0005313, 0x0005322, 0x0005331, 0x0012513, 0x0012522, 0x0012531, 0x0012540, 0x0012603, 0x0012612, 0x0012621, 0x0013242, 0x0013251, 0x0013323, 0x0013332]),
  (0x0003342, [0x0005322, 0x0005331, 0x0005412, 0x0006042, 0x0012522, 0x0012531, 0x0012540, 0x0012612, 0x0012621, 0x0012630, 0x0012702, 0x0013251, 0x0013332, 0x0013422]),
  (0x0003351, [0x0004701, 0x0005331, 0x0006051, 0x0006141, 0x0012531, 0x0012540, 0x0012621, 0x0012630, 0x0012711, 0x0013260, 0x0013341, 0x0013350, 0x0013431]),
  (0x0003423, [0x0005313, 0x0005322, 0x0005331, 0x0005340, 0x0005403, 0x0005412, 0x0005421, 0x0006123, 0x0006132, 0x0006141, 0x0006222, 0x0012522, 0x0012531, 0x0012540, 0x0012603, 0x0012612, 0x0012621, 0x0012630, 0x0013332, 0x0013341, 0x0013350, 0x0013413, 0x0013422, 0x0013431]),
  (0x0004062, [0x0013080, 0x0013161, 0x0013242, 0x0013251, 0x0013332, 0x0013422]),
  (0x0004143, [0x0005313, 0x0005322, 0x0005331, 0x0005403, 0x0005412, 0x0013161, 0x0013170, 0x0013242, 0x0013251, 0x0013260, 0x0013323, 0x0013332, 0x0013341, 0x0013350, 0x0013413, 0x0013422, 0x0013431, 0x0013503, 0x0014052, 0x0014133]),
  (0x0010470, []),
  (0x0010533, [0x0012513, 0x0013233, 0x0013242]),
  (0x0010551, [0x0012531, 0x0012621, 0x0013251, 0x0013341]),
  (0x0010560, [0x0012540, 0x0013260, 0x0013350]),
  (0x0010632, [0x0012522, 0x0012531, 0x0012540, 0x0012612, 0x0012621, 0x0012702, 0x0013332, 0x0013341, 0x0013422]),
  (0x0010641, [0x0011901, 0x0012531, 0x0012540, 0x0012621, 0x0012630, 0x0012711, 0x0013341, 0x0013350, 0x0013431]),
  (0x0011190, [0x0012540]),
  (0x0011271, [0x0012531, 0x0012540, 0x0012621, 0x0013080, 0x0013161, 0x0013170, 0x0013251, 0x0013260, 0x0013341, 0x0013350, 0x0013431, 0x0020541]),
  (0x0011352, [0x0012522, 0x0012531, 0x0012540, 0x0012612, 0x0012621, 0x0012702, 0x0013161, 0x0013170, 0x0013242, 0x0013251, 0x0013260, 0x0013332, 0x0013341, 0x0013350, 0x0013422, 0x0013431, 0x0014052, 0x0014061, 0x0014070, 0x0020370, 0x0020451, 0x0020460, 0x0020532, 0x0020541, 0x0020550, 0x0020631, 0x0101370, 0x0101451, 0x0101460, 0x0101532]),
  (0x0011361, [0x0011901, 0x0012531, 0x0012540, 0x0012621, 0x0012630, 0x0012711, 0x0013170, 0x0013251, 0x0013260, 0x0013341, 0x0013350, 0x0013431, 0x0014061, 0x0014070, 0x0020460, 0x0020541, 0x0020550, 0x0020631, 0x0020640, 0x0021270, 0x0021351, 0x0101460])]

private theorem layer_13_3_8_sound : ∀ q ∈ profiles layer_13_3_8, ¬Realizes 12 6 8 3 q :=
  verify_layer (t := 7) (previous := (profiles layer_13_3_7)) layer_13_3_7_sound (by decide +kernel)

private def layer_13_3_9 := decodeLayer 6 [
  (0x0000570, []),
  (0x0000633, [0x0002523, 0x0002532]),
  (0x0000642, [0x0002532, 0x0002541]),
  (0x0000714, [0x0002523, 0x0002532, 0x0002541, 0x0002550]),
  (0x0000723, [0x0002532, 0x0002541, 0x0002550, 0x0002613, 0x0002622, 0x0003423]),
  (0x0001290, [0x0003180]),
  (0x0001353, [0x0002523, 0x0002532]),
  (0x0001362, [0x0002532, 0x0002541, 0x0002622, 0x0003171, 0x0003252, 0x0004062]),
  (0x0001371, [0x0001821, 0x0002541, 0x0002550, 0x0003180, 0x0003261, 0x0010470, 0x0010551]),
  (0x0001425, [0x0002523, 0x0002532, 0x0003234, 0x0003243, 0x0003252, 0x0003315]),
  (0x0001434, [0x0002523, 0x0002532, 0x0002541, 0x0002604, 0x0002613, 0x0003243, 0x0003252, 0x0003324, 0x0003333, 0x0010533]),
  (0x0001443, [0x0001821, 0x0002523, 0x0002532, 0x0002541, 0x0002550, 0x0002613, 0x0002622, 0x0002703, 0x0003252, 0x0003261, 0x0003333, 0x0003342, 0x0003423, 0x0004143, 0x0010470]),
  (0x0001452, [0x0001821, 0x0001830, 0x0001902, 0x0002532, 0x0002541, 0x0002550, 0x0002622, 0x0003261, 0x0003270, 0x0003342, 0x0003351, 0x0010470, 0x0010551, 0x0010560, 0x0010632, 0x0010641, 0x0011361]),
  (0x0002172, [0x0002532, 0x0002541, 0x0002550, 0x0002622, 0x0003171, 0x0003180, 0x0003252, 0x0003261, 0x0003270, 0x0003342, 0x0003351, 0x0011190, 0x0011271, 0x0011352, 0x0011361])]

private theorem layer_13_3_9_sound : ∀ q ∈ profiles layer_13_3_9, ¬Realizes 12 6 9 3 q :=
  verify_layer (t := 8) (previous := (profiles layer_13_3_8)) layer_13_3_8_sound (by decide +kernel)

private def layer_13_3_10 := decodeLayer 6 [
  (0x0000273, [0x0001353]),
  (0x0000282, [0x0000642, 0x0001362]),
  (0x0000345, [0x0001353, 0x0001425]),
  (0x0000354, [0x0000633, 0x0000642, 0x0000714, 0x0001353, 0x0001362, 0x0001434]),
  (0x0000363, [0x0000570, 0x0000633, 0x0000642, 0x0000723, 0x0001290, 0x0001362, 0x0001371, 0x0001443, 0x0001452, 0x0002172]),
  (0x0000426, [0x0000633, 0x0000642, 0x0001353, 0x0001362, 0x0001371, 0x0001425, 0x0001434])]

private theorem layer_13_3_10_sound : ∀ q ∈ profiles layer_13_3_10, ¬Realizes 12 6 10 3 q :=
  verify_layer (t := 9) (previous := (profiles layer_13_3_9)) layer_13_3_9_sound (by decide +kernel)

private def layer_13_3_11 := decodeLayer 6 [
  (0x0000075, [0x0000273, 0x0000345]),
  (0x0000147, [0x0000273, 0x0000345]),
  (0x0000156, [0x0000273, 0x0000282, 0x0000345, 0x0000354, 0x0000363, 0x0000426])]

private theorem layer_13_3_11_sound : ∀ q ∈ profiles layer_13_3_11, ¬Realizes 12 6 11 3 q :=
  verify_layer (t := 10) (previous := (profiles layer_13_3_10)) layer_13_3_10_sound (by decide +kernel)

private def layer_13_3_12 := decodeLayer 6 [
  (0x0000039, [0x0000075, 0x0000147, 0x0000156])]

private theorem layer_13_3_12_sound : ∀ q ∈ profiles layer_13_3_12, ¬Realizes 12 6 12 3 q :=
  verify_layer (t := 11) (previous := (profiles layer_13_3_11)) layer_13_3_11_sound (by decide +kernel)

private theorem excluded_13_3 : ¬ Realizes 12 6 12 3 (decodeProfile 6 0x0000039) :=
  layer_13_3_12_sound _ (by simp [layer_13_3_12, profiles, decodeLayer])

private def layer_13_4_2 := decodeLayer 6 [
  (0x2000000, [])]

private theorem layer_13_4_2_sound : ∀ q ∈ profiles layer_13_4_2, ¬Realizes 12 6 2 4 q :=
  verify_layer (t := 1) (previous := ([] : List (Profile 6))) (by simp) (by decide +kernel)

private def layer_13_4_3 := decodeLayer 6 [
  (0x0400000, []),
  (0x1110000, []),
  (0x1120000, []),
  (0x1130000, [0x2000000])]

private theorem layer_13_4_3_sound : ∀ q ∈ profiles layer_13_4_3, ¬Realizes 12 6 3 4 q :=
  verify_layer (t := 2) (previous := (profiles layer_13_4_2)) layer_13_4_2_sound (by decide +kernel)

private def layer_13_4_4 := decodeLayer 6 [
  (0x0153000, []),
  (0x0216000, []),
  (0x0222000, [0x1120000, 0x1130000]),
  (0x0223000, [0x1120000, 0x1130000]),
  (0x0224000, [0x0400000, 0x1120000, 0x1130000]),
  (0x1017000, []),
  (0x1024000, [0x1110000, 0x1120000, 0x1130000]),
  (0x1025000, [0x1110000, 0x1120000, 0x1130000])]

private theorem layer_13_4_4_sound : ∀ q ∈ profiles layer_13_4_4, ¬Realizes 12 6 4 4 q :=
  verify_layer (t := 3) (previous := (profiles layer_13_4_3)) layer_13_4_3_sound (by decide +kernel)

private def layer_13_4_5 := decodeLayer 6 [
  (0x0044200, [0x0224000]),
  (0x0116100, []),
  (0x0116200, []),
  (0x0117100, [0x0153000, 0x0216000]),
  (0x0121800, []),
  (0x0122600, [0x0223000]),
  (0x0123400, [0x0216000, 0x0222000, 0x0223000, 0x0224000]),
  (0x0123500, [0x0216000, 0x0223000, 0x0224000]),
  (0x0130700, [0x0222000, 0x0223000]),
  (0x1004700, [0x1024000]),
  (0x1005500, [0x1017000, 0x1024000, 0x1025000])]

private theorem layer_13_4_5_sound : ∀ q ∈ profiles layer_13_4_5, ¬Realizes 12 6 5 4 q :=
  verify_layer (t := 4) (previous := (profiles layer_13_4_4)) layer_13_4_4_sound (by decide +kernel)

private def layer_13_4_6 := decodeLayer 6 [
  (0x0017030, [0x0116100, 0x0116200]),
  (0x0017110, [0x0044200, 0x0116200, 0x0117100]),
  (0x0023430, []),
  (0x0023510, []),
  (0x0024240, [0x0123400]),
  (0x0024320, [0x0116100, 0x0116200, 0x0123400, 0x0123500]),
  (0x0024400, [0x0044200, 0x0116200, 0x0117100, 0x0123400]),
  (0x0031530, [0x0121800, 0x0122600, 0x0123400]),
  (0x0031610, [0x0122600, 0x0123400, 0x0123500, 0x0130700]),
  (0x0103620, []),
  (0x0103700, []),
  (0x0104430, [0x0116100, 0x0122600, 0x0123400, 0x1004700]),
  (0x0104510, [0x0116200, 0x0122600, 0x0123400, 0x0123500, 0x1005500])]

private theorem layer_13_4_6_sound : ∀ q ∈ profiles layer_13_4_6, ¬Realizes 12 6 6 4 q :=
  verify_layer (t := 5) (previous := (profiles layer_13_4_5)) layer_13_4_5_sound (by decide +kernel)

private def layer_13_4_7 := decodeLayer 6 [
  (0x0005331, [0x0023430]),
  (0x0005412, [0x0023430, 0x0023510]),
  (0x0006222, [0x0024240, 0x0024320, 0x0024400]),
  (0x0012540, [0x0023430]),
  (0x0012621, [0x0023430, 0x0023510]),
  (0x0012702, [0x0023510, 0x0024400]),
  (0x0013431, [0x0017030, 0x0023430, 0x0023510, 0x0024240, 0x0024320, 0x0031530, 0x0031610, 0x0103620, 0x0103700]),
  (0x0013512, [0x0017110, 0x0023430, 0x0023510, 0x0024320, 0x0024400, 0x0031530, 0x0031610, 0x0103620, 0x0104430, 0x0104510])]

private theorem layer_13_4_7_sound : ∀ q ∈ profiles layer_13_4_7, ¬Realizes 12 6 7 4 q :=
  verify_layer (t := 6) (previous := (profiles layer_13_4_6)) layer_13_4_6_sound (by decide +kernel)

private def layer_13_4_8 := decodeLayer 6 [
  (0x0002541, [0x0012621]),
  (0x0002622, [0x0005331, 0x0005412, 0x0006222]),
  (0x0002703, [0x0005412, 0x0012621]),
  (0x0003351, [0x0005331, 0x0012540, 0x0012621, 0x0013431]),
  (0x0003432, [0x0005331, 0x0005412, 0x0006222, 0x0012540, 0x0012621, 0x0012702, 0x0013431, 0x0013512]),
  (0x0010560, [0x0012540]),
  (0x0010641, [0x0012540, 0x0012621, 0x0013431]),
  (0x0010722, [0x0012540, 0x0012621, 0x0012702, 0x0013431, 0x0013512])]

private theorem layer_13_4_8_sound : ∀ q ∈ profiles layer_13_4_8, ¬Realizes 12 6 8 4 q :=
  verify_layer (t := 7) (previous := (profiles layer_13_4_7)) layer_13_4_7_sound (by decide +kernel)

private def layer_13_4_9 := decodeLayer 6 [
  (0x0000642, [0x0002622]),
  (0x0000723, [0x0002622, 0x0002703]),
  (0x0000804, [0x0002622]),
  (0x0001290, []),
  (0x0001371, [0x0002541]),
  (0x0001452, [0x0002541, 0x0002622, 0x0003432, 0x0010722]),
  (0x0001533, [0x0002541, 0x0002622, 0x0002703, 0x0003351, 0x0003432, 0x0010560, 0x0010641, 0x0010722])]

private theorem layer_13_4_9_sound : ∀ q ∈ profiles layer_13_4_9, ¬Realizes 12 6 9 4 q :=
  verify_layer (t := 8) (previous := (profiles layer_13_4_8)) layer_13_4_8_sound (by decide +kernel)

private def layer_13_4_10 := decodeLayer 6 [
  (0x0000282, [0x0000642]),
  (0x0000363, [0x0000642, 0x0000723, 0x0001452, 0x0001533]),
  (0x0000444, [0x0000642, 0x0000723, 0x0000804, 0x0001371, 0x0001452, 0x0001533]),
  (0x0001173, [0x0001290, 0x0001371, 0x0001452, 0x0001533])]

private theorem layer_13_4_10_sound : ∀ q ∈ profiles layer_13_4_10, ¬Realizes 12 6 10 4 q :=
  verify_layer (t := 9) (previous := (profiles layer_13_4_9)) layer_13_4_9_sound (by decide +kernel)

private def layer_13_4_11 := decodeLayer 6 [
  (0x0000084, [0x0000282]),
  (0x0000246, [0x0000282, 0x0000363, 0x0000444, 0x0001173])]

private theorem layer_13_4_11_sound : ∀ q ∈ profiles layer_13_4_11, ¬Realizes 12 6 11 4 q :=
  verify_layer (t := 10) (previous := (profiles layer_13_4_10)) layer_13_4_10_sound (by decide +kernel)

private def layer_13_4_12 := decodeLayer 6 [
  (0x0000048, [0x0000084, 0x0000246])]

private theorem layer_13_4_12_sound : ∀ q ∈ profiles layer_13_4_12, ¬Realizes 12 6 12 4 q :=
  verify_layer (t := 11) (previous := (profiles layer_13_4_11)) layer_13_4_11_sound (by decide +kernel)

private theorem excluded_13_4 : ¬ Realizes 12 6 12 4 (decodeProfile 6 0x0000048) :=
  layer_13_4_12_sound _ (by simp [layer_13_4_12, profiles, decodeLayer])

end
private theorem covers_perm {n : ℕ} (f : Family M n) (need : Row M → ℕ) (hc : Covers f need)
    (e : Equiv.Perm (Fin n)) : Covers (fun i j => f i (e j)) need := by
  intro w
  obtain ⟨i,hi⟩ := hc (fun j => w (e.symm j))
  refine ⟨i,?_⟩
  have hd : hammingDist w (fun j => f i (e j)) =
      hammingDist (fun j => w (e.symm j)) (f i) := by
    unfold hammingDist
    apply Finset.card_bij (fun j _ => e j)
    · intro j hj; simpa using hj
    · intro a _ b _ hab; exact e.injective hab
    · intro b hb; exact ⟨e.symm b,by simpa using hb,e.apply_symm_apply _⟩
  rwa [hd]

private def initial (M b m : ℕ) : Profile b := fun j =>
  if j.val+1=b then m else if j.val=b then M-m else 0
private theorem first_state (b t : ℕ) (ht : b+1 ≤ t) (col : Row M → Digit) (z : Digit) :
    let m := count (fun i => col i=z)
    tally (topTier := b) t (tailNeed (fun _ => b+1) col z) (fun _ => True) = initial M b m := by
  classical
  have hsum : count (fun i => col i=z)+count (fun i => col i≠z) = M := by
    conv_rhs => rw [← total_true (M := M)]
    simp only [count,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases h : col i=z <;> simp [h]
  have hneg : count (fun i => col i≠z) = M-count (fun i => col i=z) := by omega
  dsimp only
  funext k
  have H : k.val < t := by have := k.isLt; omega
  simp only [tally,tab,H,and_true,initial]
  split_ifs with h₁ h₂
  · apply congrArg count; funext i; apply propext
    by_cases h : col i=z <;> simp [h,tailNeed] <;> omega
  · rw [← hneg]
    apply congrArg count; funext i; apply propext
    by_cases h : col i=z <;> simp [h,tailNeed] <;> omega
  · unfold count
    apply sum_eq_zero
    intro i _
    by_cases h : col i=z <;> simp [tailNeed,h] <;> omega

private theorem minimum_profile {b t : ℕ} (hb₁ : 1 ≤ b) (ht : b+1 ≤ t) (f : Family M (t+1))
    (hc : Covers f (fun _ => b+1)) : ∃ m, 3*m ≤ M ∧
      3^t ≤ dot (initial M b m) (weights t) ∧ Realizes M b t m (initial M b m) := by
  classical
  let size (ja : Fin (t+1) × Digit) := count (fun i => f i ja.1 = ja.2)
  obtain ⟨⟨j,z⟩,hmin⟩ := Finite.exists_min size
  let m := size (j,z)
  have hb : Balanced m f := fun j' z' => hmin (j',z')
  let e := Equiv.swap (0 : Fin (t+1)) j
  let g (i : Row M) (k : Fin (t+1)) := f i (e k)
  have hg : Covers g (fun _ => b+1) := covers_perm _ _ hc e
  have hbg : Balanced m g := fun k a => hb (e k) a
  have h0 : count (fun i => g i 0=z) = m := by simp [m,g,e,size]
  have h5 := class_small hbg 0 z
  rw [h0] at h5
  let need := tailNeed (fun _ => b+1) (fun i => g i 0) z
  have hn (i : Row M) : 1 ≤ need i ∧ need i ≤ b+1 := by simp [need,tailNeed]; split <;> omega
  have hprof : tally t need (fun _ => True) = (initial M b m) := by
    simpa only [need,h0] using first_state b t ht (fun i => g i 0) z
  have hct := covers_tail hg (fun _ => by omega) z
  have hv := covers_volume hn hct
  rw [hprof] at hv
  exact ⟨m,by omega,hv,fun i => Fin.tail (g i),need,hn,fun k a => hbg k.succ a,hct,hprof⟩

private theorem lower_of_game {b n R M : ℕ} (hn : R+(b+1) ≤ n)
    (hno : ∀ f : Family M n, Covers f (fun _ => b+1) → False) : LowerBound 3 n R (M+1) := by
  classical
  intro C hC
  by_contra! hsmall
  obtain ⟨c₀,h₀,_⟩ := hC (fun _ => 0)
  let e := Fintype.equivFin ↥C
  let centers (r : Row M) : ↥C :=
    if h : r.val < Fintype.card ↥C then e.symm ⟨r.val,h⟩ else ⟨c₀,h₀⟩
  have onto : Function.Surjective centers := by
    intro c
    have hi := (e c).isLt
    have hc : Fintype.card ↥C ≤ M := by simpa using (show C.card ≤ M by omega)
    refine ⟨⟨(e c).val,by omega⟩,?_⟩
    change (if h : (e c).val < Fintype.card ↥C then e.symm ⟨(e c).val,h⟩ else ⟨c₀,h₀⟩) = c
    rw [dite_eq_left hi]
    exact e.symm_apply_apply c
  apply hno (fun i => (centers i).val)
  intro w
  obtain ⟨c,hc,hd⟩ := hC w
  obtain ⟨i,hi⟩ := onto ⟨c,hc⟩
  exact ⟨i,by simpa [hi] using (show hammingDist w c + (b+1) ≤ n by omega)⟩

/-- The historical lower bound for ternary length 10 and radius 4, from Haas et al., Table 1. -/
public theorem lower_10_4 : LowerBound 3 10 4 17 := by
  apply lower_of_game (b := 5) (M := 16) (by decide)
  intro f hc
  obtain ⟨m,hmax,hv,hr⟩ := minimum_profile (b := 5) (t := 9) (by decide) (by decide) f hc
  have hw : weights (topTier := 5) 9 = ![19171,16867,12259,6883,2851,835] := by
    funext j; fin_cases j <;> decide +kernel
  simp [hw,dot,initial,Fin.sum_univ_succ] at hv
  have hm : m=4 ∨ m=5 := by omega
  rcases hm with he|he
  · rw [he] at hr
    have H : initial 16 5 4 = decodeProfile 5 0x00004c := by
      funext j; fin_cases j <;> rfl
    exact excluded_10_4 (H ▸ hr)
  · rw [he] at hr
    have H : initial 16 5 5 = decodeProfile 5 0x00005b := by
      funext j; fin_cases j <;> rfl
    exact excluded_10_5 (H ▸ hr)

/-- The historical lower bound for ternary length 11 and radius 5, from Haas et al., Table 1. -/
public theorem lower_11_5 : LowerBound 3 11 5 11 := by
  apply lower_of_game (b := 5) (M := 10) (by decide)
  intro f hc
  obtain ⟨m,hmax,hv,hr⟩ := minimum_profile (b := 5) (t := 10) (by decide) (by decide) f hc
  have hw : weights (topTier := 5) 10 = ![58025,52905,41385,26025,12585,4521] := by
    funext j; fin_cases j <;> decide +kernel
  simp [hw,dot,initial,Fin.sum_univ_succ] at hv
  have hm : m=2 ∨ m=3 := by omega
  rcases hm with he|he
  · rw [he] at hr
    have H : initial 10 5 2 = decodeProfile 5 0x000028 := by
      funext j; fin_cases j <;> rfl
    exact excluded_11_2 (H ▸ hr)
  · rw [he] at hr
    have H : initial 10 5 3 = decodeProfile 5 0x000037 := by
      funext j; fin_cases j <;> rfl
    exact excluded_11_3 (H ▸ hr)

/-- The historical lower bound for ternary length 13 and radius 6, from Haas et al., Table 1. -/
public theorem lower_13_6 : LowerBound 3 13 6 13 := by
  apply lower_of_game (b := 6) (M := 12) (by decide)
  intro f hc
  obtain ⟨m,hmax,hv,hr⟩ := minimum_profile (b := 6) (t := 12) (by decide) (by decide) f hc
  have hw : weights (topTier := 6) 12 = ![527345,502769,435185,322545,195825,94449,35313] := by
    funext j; fin_cases j <;> decide +kernel
  simp [hw,dot,initial,Fin.sum_univ_succ] at hv
  have hm : m=2 ∨ m=3 ∨ m=4 := by omega
  rcases hm with he|he|he
  · rw [he] at hr
    have H : initial 12 6 2 = decodeProfile 6 0x000002a := by
      funext j; fin_cases j <;> rfl
    exact excluded_13_2 (H ▸ hr)
  · rw [he] at hr
    have H : initial 12 6 3 = decodeProfile 6 0x0000039 := by
      funext j; fin_cases j <;> rfl
    exact excluded_13_3 (H ▸ hr)
  · rw [he] at hr
    have H : initial 12 6 4 = decodeProfile 6 0x0000048 := by
      funext j; fin_cases j <;> rfl
    exact excluded_13_4 (H ▸ hr)

end LeapsInBounds.Proofs.TernaryCoveringGame
