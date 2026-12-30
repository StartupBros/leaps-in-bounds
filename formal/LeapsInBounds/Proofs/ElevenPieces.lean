module
public import LeapsInBounds.Proofs.ElevenTable

/-!
# Counting isolated and constrained coordinates in separated components
-/
@[expose] public section
noncomputable section
namespace LeapsInBounds.Proofs.Eleven
open Matrix Finset
open LeapsInBounds.Proofs.SmallBorder LeapsInBounds.Proofs.Third
set_option maxHeartbeats 2500000

def Closed (A : Mat) (S : Bag) := ∀ x ∈ S, ∀ y, y ∉ S → A x y = -1
def Free (A : Mat) (i : V) := ∀ j, i ≠ j → A i j = -1

def delta (A : Mat) (i j : V) : ℝ := A i j + 1 - if i = j then 12 else 0

def Fixed (A : Mat) (i : V) := ∀ v : V → ℝ,
    (∀ x, ∑ j, delta A x j * v j = 0) → v i = 0

def Count (P : V → Prop) (S : Bag) (n : ℕ) :=
  ∃ T ⊆ S, T.card = n ∧ ∀ i ∈ T, P i

def Record (A : Mat) (S : Bag) (s : Sig) :=
  Closed A S ∧ S.card = s.n ∧ liftVol A S = (s.d:ℝ) ∧ vol A S = (s.e:ℝ) ∧
  Count (Free A) S s.loose ∧ Count (Fixed A) S s.fixed

variable {A : Mat} {S T : Bag} {s t : Sig} {n : ℕ} {g : Code n}

theorem none (P : V → Prop) (S : Bag) : Count P S 0 :=
  ⟨∅,empty_subset _,card_empty,by simp⟩

theorem empty (A : Mat) : Record A ∅ init := by
  refine ⟨by simp [Closed],rfl,?_,?_,none _ _,none _ _⟩
  · simp [liftVol,vol,init]
  · simp [vol,init]

theorem mergeCount {P : V → Prop} {a b : ℕ} (dis : Disjoint S T)
    (h : Count P S a) (k : Count P T b) : Count P (S ∪ T) (a+b) := by
  obtain ⟨X,x,rfl,g⟩ := h
  obtain ⟨Y,y,rfl,h⟩ := k
  refine ⟨X ∪ Y,union_subset_union x y,card_union_of_disjoint (dis.mono x y),?_⟩
  intro i m
  exact (mem_union.mp m).elim (g i) (h i)

theorem Closed.sep (h : Closed A S) (dis : Disjoint S T) : Apart A S T :=
  fun i u j v => h i u j (fun a => disjoint_left.mp dis a v)

theorem merge (p : Nice A) (a : Record A S s) (b : Record A T t)
    (dis : Disjoint S T) : Record A (S ∪ T) (join s t) := by
  obtain ⟨c,r,d,e,u,v⟩ := a
  obtain ⟨c',r',d',e',u',v'⟩ := b
  obtain ⟨h,k⟩ := union p.1.pd dis (c.sep dis)
  refine ⟨?_,?_,?_,?_,mergeCount dis u u',mergeCount dis v v'⟩
  · intro i hi j hj
    rw [mem_union,not_or] at hj
    exact (mem_union.mp hi).elim (fun m => c i m j hj.1) (fun m => c' i m j hj.2)
  · simp [card_union_of_disjoint dis,join,r,r']
  · simp [join,k,d,d']
  · simp [join,h,d,e,d',e']

theorem constrained (p : Nice A) (c : Closed A S) (sz : 2 ≤ S.card)
    (clique : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → A i j = 3) (i : V) (hi : i ∈ S) :
    Fixed A i := by
  intro v hv
  have rel (x) (hx : x ∈ S) : (∑ j ∈ S, v j) = v x := by
    have a : ∑ j ∈ S, delta A x j * v j = 0 := by
      rw [← hv x]
      apply sum_subset (subset_univ _)
      intro j _ out
      have ne : x ≠ j := fun e => out (e ▸ hx)
      simp [delta,c x hx j out,ne]
    have b : ∑ j ∈ S, delta A x j * v j =
        ∑ j ∈ S, (4 * v j - if j = x then 4 * v j else 0) := by
      apply sum_congr rfl
      intro j hj
      by_cases eq : x = j
      · subst j; norm_num [delta,p.1.diag]
      · norm_num [delta,clique x hx j hj eq,eq,Ne.symm eq]
    rw [b,sum_sub_distrib,← mul_sum] at a
    simp [hx] at a
    linarith
  have z : ∑ j ∈ S, v j = ∑ _j ∈ S, v i :=
    sum_congr rfl (fun j hj => (rel j hj).symm.trans (rel i hi))
  rw [rel i hi,sum_const,nsmul_eq_mul] at z
  have k : (2:ℝ) ≤ S.card := by exact_mod_cast sz
  have h : ((S.card:ℝ)-1)*v i = 0 := by linarith
  exact (mul_eq_zero.mp h).resolve_left (by linarith)

theorem record (p : Nice A) (c : Closed A S) (h : Chart A S g) :
    Record A S (stats g) := by
  have card := h.size
  obtain ⟨a,b⟩ := h.vals
  refine ⟨c,card,a,b,?_,?_⟩
  · by_cases hn : n = 1
    · refine ⟨S,Subset.rfl,by simp [stats,card,hn],?_⟩
      intro i hi j ne
      apply c _ hi
      obtain ⟨x,hx⟩ := card_eq_one.mp (card.trans hn)
      simp [hx] at hi
      simp [hx,← hi,Ne.symm ne]
    · simpa [stats,hn] using none (Free A) S
  · by_cases hn : 2 ≤ n ∧ full g = true
    · refine ⟨S,Subset.rfl,by simp [stats,card,hn],constrained p c (by omega) ?_⟩
      obtain ⟨f,_,cover,val⟩ := h
      intro i hi j hj ne
      obtain ⟨x,rfl⟩ := (cover i).mp hi
      obtain ⟨y,rfl⟩ := (cover j).mp hj
      have eq := List.all_eq_true.mp (List.all_eq_true.mp hn.2 x (List.mem_finRange _))
        y (List.mem_finRange _)
      have xy : x ≠ y := fun e => ne (congrArg f e)
      simp [xy] at eq
      rw [val,eq]; norm_num
    · simpa [stats,hn] using none (Fixed A) S

theorem append_value (p : Nice A) (a : Record A S s) (b : Chart A T g)
    (dis : Disjoint S T) : vol A (S ∪ T) = ((join s (stats g)).e:ℝ) := by
  obtain ⟨c,_,d,e,_⟩ := a
  obtain ⟨d',e'⟩ := b.vals
  rw [(union p.1.pd dis (c.sep dis)).1,d,e,d',e']
  simp [join]

end LeapsInBounds.Proofs.Eleven
