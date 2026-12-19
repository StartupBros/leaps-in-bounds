module

public import LeapsInBounds.Proofs.BookRamseyMore.Digits
public import LeapsInBounds.Proofs.BookRamseyMore.Atlas

@[expose] public section

/-! A packed linear combination of counts. The 96-bit digits are
validated by an upper bound on the sum of the absolute coefficients,
including terms that subsequently cancel. -/

open Finset
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyMore.Digits
namespace LeapsInBounds.Proofs.BookRamseyMore.Flags

structure Packet where
  data : ℤ
  mass : ℕ
  deriving DecidableEq, Repr

def blank : Packet := ⟨0,0⟩

def put (id : ℕ) (a : ℤ) : Packet :=
  if id = 0 then blank else ⟨a * ((1:ℕ) <<< (bits*id) : ℕ),a.natAbs⟩

def plus (p q : Packet) : Packet := ⟨p.data+q.data,p.mass+q.mass⟩

def combine (f : ℕ → Packet) : ℕ → Packet
  | 0 => blank
  | n+1 => plus (combine f n) (f n)

def Represents (F : ℕ → ℤ) (p : Packet) (z : ℤ) :=
  ∃ l : List (ℕ × ℤ), (∀ a ∈ l, a.1 < 2^16) ∧
    Digits.norm Prod.snd l = p.mass ∧
    Digits.sum Prod.snd l (fun a => (base:ℤ)^a.1) = p.data ∧
    Digits.sum Prod.snd l (fun a => F a.1) = z

variable {F : ℕ → ℤ} {x y : ℤ} {p q : Packet} {n : ℕ}

theorem Represents.blank (F : ℕ → ℤ) : Represents F Flags.blank 0 := by
  exact ⟨[],by simp [Digits.sum,Digits.norm,Flags.blank]⟩

theorem Represents.put (a : ℤ) {i : ℕ} (hi : i < 65536) (zero : F 0 = 0) :
    Represents F (Flags.put i a) (a * F i) := by
  by_cases ie : i=0
  · simpa [Flags.put,ie,zero] using Represents.blank F
  refine ⟨[(i,a)],?_⟩
  have eq : (((1:ℕ) <<< (bits*i) : ℕ) : ℤ) = (base:ℤ)^i := by
    rw [Nat.shiftLeft_eq,one_mul,base,pow_mul,Nat.cast_pow]
  simp [Digits.sum,Digits.norm,Flags.put,ie,hi,eq]

theorem Represents.plus (a : Represents F p x) (b : Represents F q y) :
    Represents F (Flags.plus p q) (x+y) := by
  obtain ⟨l,h,a,c,e⟩ := a
  obtain ⟨m,k,b,d,f⟩ := b
  refine ⟨l++m,?_,?_,?_,?_⟩
  · intro u hu
    exact (List.mem_append.mp hu).elim (h u) (k u)
  all_goals simp only [Flags.plus,Digits.sum,Digits.norm,List.map_append,List.sum_append] at *; omega

theorem Represents.combine {f : ℕ → Packet} {g : ℕ → ℤ}
    (h : ∀ i, i < n → Represents F (f i) (g i)) :
    Represents F (Flags.combine f n) (∑ i ∈ range n, g i) := by
  induction n with
  | zero => simpa [Flags.combine] using Represents.blank F
  | succ n ih =>
    rw [Flags.combine,sum_range_succ]
    exact (ih fun i hi => h i (by omega)).plus (h n (by omega))

def approved (p : Packet) : Bool :=
  decide (p.mass < half ∧ 0 ≤ p.data ∧ (p.data.toNat &&& Digits.mask 16) = 0)

theorem Represents.read (a : Represents F p x) (nn : ∀ i, 0 ≤ F i) (ap : approved p = true) :
    0 ≤ x := by
  obtain ⟨l,u,v,s,e⟩ := a
  simp only [approved,decide_eq_true_eq] at ap
  rw [←e]
  apply Digits.checked Prod.snd Prod.fst l (fun a => F a.1)
  · rw [v]; exact ap.1
  · exact u
  · exact fun a _ => nn _
  · intro a _ b _ hab
    rw [hab]
  · rw [s]; exact ap.2.1
  · rw [s]; exact ap.2.2

def Nonpos (F : ℕ → ℤ) (p : Packet) : Prop := ∃ x, x ≤ 0 ∧ Represents F p x

theorem Nonpos.blank : Nonpos F Flags.blank := ⟨0,le_rfl,Represents.blank F⟩
theorem Nonpos.plus (a : Nonpos F p) (b : Nonpos F q) : Nonpos F (Flags.plus p q) := by
  obtain ⟨x,hx,ax⟩ := a
  obtain ⟨y,hy,ay⟩ := b
  exact ⟨x+y,add_nonpos hx hy,ax.plus ay⟩

theorem Nonpos.combine {f : ℕ → Packet} (h : ∀ i, i < n → Nonpos F (f i)) :
    Nonpos F (Flags.combine f n) := by
  induction n with
  | zero => exact Nonpos.blank
  | succ n ih => exact (ih (fun i hi => h i (by omega))).plus (h n (by omega))

def join : List Packet → Packet
  | [] => blank
  | p::l => plus p (join l)

theorem Nonpos.join {l : List Packet} (h : ∀ p ∈ l, Nonpos F p) :
    Nonpos F (Flags.join l) := by
  induction l with
  | nil => exact Nonpos.blank
  | cons p l ih => exact (h p (by simp)).plus (ih fun q hq => h q (by simp [hq]))

def reserved (n : ℕ) := combine (fun i => put (i+1) (-1)) n

theorem conclude (a : Nonpos F p) (nn : ∀ i, 0 ≤ F i) (zero : F 0 = 0)
    (lim : n < 65536) (pos : ∃ i, i < n ∧ 0 < F (i+1))
    (check : approved (plus p (reserved n)) = true) : False := by
  obtain ⟨x,u,e⟩ := a
  have reserve : Represents F (reserved n) (∑ i ∈ range n, (-1)*F (i+1)) :=
    Represents.combine fun i hi => Represents.put _ (by omega) zero
  have hc := (e.plus reserve).read nn check
  obtain ⟨i,hi,gt⟩ := pos
  have lower : F (i+1) ≤ ∑ j ∈ range n, F (j+1) :=
    single_le_sum (f:=fun j => F (j+1)) (fun _ _ => nn _) (mem_range.mpr hi)
  simp only [neg_one_mul,sum_neg_distrib] at hc
  omega
end LeapsInBounds.Proofs.BookRamseyMore.Flags
