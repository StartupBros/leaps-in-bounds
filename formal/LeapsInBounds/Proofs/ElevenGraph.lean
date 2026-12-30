module
public import LeapsInBounds.Proofs.ElevenShapes

/-!
# Connected sets, growth orders and small matrix signatures
-/
@[expose] public section
noncomputable section
namespace LeapsInBounds.Proofs.Eleven
open Matrix Finset
open LeapsInBounds.Proofs.SmallBorder LeapsInBounds.Proofs.Third
set_option maxHeartbeats 2500000

def Nice (A : Mat) : Prop :=
  Admissible 10 A ∧ ∀ i j, i ≠ j → A i j = -1 ∨ A i j = 3

def Conn (A : Mat) (S : Bag) : Prop :=
  ∀ T : Bag, T ⊆ S → T.Nonempty → T ≠ S → ∃ i ∈ S, i ∉ T ∧ ∃ j ∈ T, A i j = 3

def Chart (A : Mat) (S : Bag) {n : ℕ} (g : Code n) : Prop :=
  ∃ f : Fin n → V, Function.Injective f ∧ (∀ x, x ∈ S ↔ ∃ i, f i = x) ∧
    ∀ i j, A (f i) (f j) = (g i j : ℝ)

def Grown (A : Mat) (S : Bag) (n : ℕ) : Prop :=
  Conn A S ∧ ∃ g ∈ shapes n, Chart A S g

def pairings := (shapes 3).flatMap fun g =>
  (links 3).map fun v => (stats g,stats (grow g v))

variable {A : Mat} {S T U : Bag} {i j : V} {n : ℕ} {g : Code n}

theorem Chart.size (h : Chart A S g) : S.card = n := by
  obtain ⟨f,hf,c,_⟩ := h
  have e : S = univ.image f := by ext x; simp [c]
  rw [e,card_image_of_injective _ hf,card_univ,Fintype.card_fin]

theorem Grown.size (h : Grown A S n) : S.card = n := by
  obtain ⟨_,g,_,c⟩ := h
  exact c.size

theorem Chart.vals (h : Chart A S g) :
    liftVol A S = ((stats g).d:ℝ) ∧ vol A S = ((stats g).e:ℝ) := by
  obtain ⟨f,hf,c,e⟩ := h
  have cast (g : Code n) : (zdet n g : ℝ) = ((of g).map (Int.cast : ℤ → ℝ)).det := by
    rw [zdet_eq]
    exact (Int.castRingHom ℝ).map_det (of g)
  unfold liftVol
  simp only [stats,cast,reindex _ f hf c]
  constructor <;> congr 1 <;> ext a b <;> simp [core,shift,e]

theorem extendConn (p : Nice A) (c : Conn A S)
    (_hi : i ∉ S) (hj : j ∈ S) (a : A i j = 3) : Conn A (insert i S) := by
  intro T sub ne diff
  by_cases incl : S ⊆ T
  · have out : i ∉ T := fun e => diff (Subset.antisymm sub (insert_subset e incl))
    exact ⟨i,mem_insert_self _ _,out,j,incl hj,a⟩
  by_cases empty : (T ∩ S).Nonempty
  · obtain ⟨x,xs,xt,y,yt,e⟩ := c (T ∩ S) inter_subset_right empty
      (fun eq => incl (eq ▸ inter_subset_left))
    exact ⟨x,mem_insert_of_mem xs,fun m => xt (mem_inter.mpr ⟨m,xs⟩),
      y,(mem_inter.mp yt).1,e⟩
  obtain ⟨x,hx⟩ := ne
  rcases mem_insert.mp (sub hx) with rfl|h
  · exact ⟨j,mem_insert_of_mem hj,fun z => empty ⟨j,mem_inter.mpr ⟨z,hj⟩⟩,
      x,hx,(sym p.1.pd x j).trans a⟩
  · exact (empty ⟨x,mem_inter.mpr ⟨hx,h⟩⟩).elim

theorem extendChart (p : Nice A) (c : Chart A S g) (hi : i ∉ S)
    (touch : n = 0 ∨ ∃ j ∈ S, A i j = 3) :
    ∃ v ∈ links n, Chart A (insert i S) (grow g v) := by
  obtain ⟨f,hf,c,e⟩ := c
  let v : Fin n → ℤ := fun j => if A i (f j) = 3 then 3 else -1
  have ee (j) : A i (f j) = (v j : ℝ) := by
    have ne : i ≠ f j := fun h => hi ((c _).mpr ⟨j,h.symm⟩)
    rcases p.2 _ _ ne with b|b <;> norm_num [v,b]
  refine ⟨v,?_,Fin.cons i f,?_,?_,?_⟩
  · apply List.mem_filter.mpr
    refine ⟨rows_ok v (by intro x; unfold v; split <;> simp),?_⟩
    rcases touch with rfl|⟨j,hj,z⟩
    · simp
    obtain ⟨k,rfl⟩ := (c _).mp hj
    have m : ((indices n).any fun i => v i == 3) = true :=
      List.any_eq_true.mpr ⟨k,List.mem_finRange k,by simp [v,z]⟩
    simp [m]
  · intro a b
    have ne (k) : i ≠ f k := fun h => hi ((c _).mpr ⟨k,h.symm⟩)
    cases a using Fin.cases <;> cases b using Fin.cases <;> simp [ne,Ne.symm (ne _),hf.eq_iff]
  · intro x
    simp only [mem_insert,c,Fin.exists_fin_succ,Fin.cons_zero,Fin.cons_succ,eq_comm (a:=i)]
  · intro a b
    cases a using Fin.cases <;> cases b using Fin.cases
    · norm_num [grow,p.1.diag]
    · simp [grow,ee]
    · simp [grow,sym p.1.pd i,ee]
    · simp [grow,e]

theorem more (p : Nice A) (h : Grown A S n) (hi : i ∉ S)
    (touch : ∃ j ∈ S, A i j = 3) : Grown A (insert i S) (n+1) := by
  obtain ⟨j,hj,a⟩ := touch
  obtain ⟨c,g,m,z⟩ := h
  obtain ⟨v,hv,h⟩ := extendChart p z hi (.inr ⟨j,hj,a⟩)
  exact ⟨extendConn p c hi hj a,_,List.mem_flatMap.mpr
    ⟨g,m,List.mem_map.mpr ⟨v,hv,rfl⟩⟩,h⟩

theorem select (p : Nice A) (c : Conn A S) {x} (hx : x ∈ S)
    (lo : 0 < n) (hi : n ≤ S.card) :
    ∃ T ⊆ S, x ∈ T ∧ Grown A T n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · subst n
      let g : Code 0 := Fin.elim0
      have b : Chart A ∅ g := ⟨Fin.elim0,fun i => Fin.elim0 i,
        by intro x; simp,fun i => Fin.elim0 i⟩
      obtain ⟨v,hv,z⟩ := extendChart p b (show x ∉ (∅ : Bag) by simp) (.inl rfl)
      refine ⟨{x},singleton_subset_iff.mpr hx,mem_singleton_self _,?_,_,?_,z⟩
      · intro T sub ne diff
        obtain ⟨i,hi⟩ := ne
        have a := mem_singleton.mp (sub hi)
        exact (diff (Subset.antisymm sub (singleton_subset_iff.mpr (a ▸ hi)))).elim
      · exact List.mem_flatMap.mpr ⟨g,List.mem_singleton.mpr rfl,List.mem_map.mpr ⟨v,hv,rfl⟩⟩
    obtain ⟨T,sub,m,b⟩ := ih (by omega) (by omega)
    obtain ⟨i,is,it,t⟩ := c T sub ⟨x,m⟩ (by intro eq; have := b.size; rw [eq] at this; omega)
    exact ⟨insert i T,insert_subset is sub,mem_insert_of_mem m,more p b it t⟩

end LeapsInBounds.Proofs.Eleven
