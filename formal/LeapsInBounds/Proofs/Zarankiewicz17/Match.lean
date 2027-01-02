import LeapsInBounds.Statements.Zarankiewicz
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.List.Sublists
import Mathlib.Data.List.FinRange

namespace LeapsInBounds.Proofs.Zarankiewicz17
/-! The Leaps in Bounds statement in terms of lists. -/
namespace Karp
open LeapsInBounds.Zarankiewicz

abbrev Matrix17 := Fin 17 → Fin 17 → Bool

theorem count_eq (M : Matrix17) :
    ones M = ((List.finRange 17).flatMap fun r =>
      (List.finRange 17).filter fun c => M r c).length := by
  let l := List.finRange 17
  have all : (l.product l).toFinset = Finset.univ := by
    ext ⟨i,j⟩
    simp [l, List.mem_finRange]
  have nd : (l.product l).Nodup := (List.nodup_finRange 17).product (List.nodup_finRange 17)
  unfold ones
  rw [← all, ← List.toFinset_filter (l.product l) (fun p => M p.1 p.2),
    List.toFinset_card_of_nodup (nd.filter _)]
  simp only [List.product, List.filter_flatMap, List.filter_map, List.length_flatMap,
    Function.comp_def, List.length_map, l]

theorem rectangle_iff (M : Matrix17) :
    HasAllOnes 4 M ↔ ∃ rows cols : List (Fin 17),
      rows.Nodup ∧ rows.length = 4 ∧ cols.Nodup ∧ cols.length = 4 ∧
      ∀ r ∈ rows, ∀ c ∈ cols, M r c = true := by
  constructor
  · rintro ⟨R,C,hR,hC,h⟩
    exact ⟨R.toList,C.toList,R.nodup_toList,by simpa using hR,
      C.nodup_toList,by simpa using hC,by simpa using h⟩
  · rintro ⟨R,C,nR,hR,nC,hC,h⟩
    exact ⟨R.toFinset,C.toFinset,(List.toFinset_card_of_nodup nR).trans hR,
      (List.toFinset_card_of_nodup nC).trans hC,by simpa using h⟩

end Karp
end LeapsInBounds.Proofs.Zarankiewicz17
