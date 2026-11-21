module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ArcCuts
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.Branches
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.Branches
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.Branches
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.Branches
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.Branches
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.Branches

/-! Crossing reduction after the completed determinant tables. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide

def completedPairs : List (Fin 7 × Fin 7) := [(0,3),(0,5),(2,4),(2,6),(3,5),(4,6)]

def remainingPairs : List (Fin 7 × Fin 7) :=
  corePairs.filter (fun pair => !completedPairs.contains pair)

theorem Setting.completed_crossing_excluded {a h b c e f : ℝ} {X : Fin 4 → Point}
    (S : Setting a h b c e f X) {u v : Fin 7}
    (hc : Crosses (hull a h b c e f X) (X 1) (X 2) u v)
    (hm : (u,v) ∈ completedPairs) : False := by
  simp only [completedPairs,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hm
  rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact AreaTables.ABSE.excluded S hc
  · exact AreaTables.ABFH.excluded S hc
  · exact AreaTables.CSEF.excluded S hc
  · exact AreaTables.CSHA.excluded S hc
  · exact AreaTables.SEFH.excluded S hc
  · exact AreaTables.EFHA.excluded S hc

theorem Setting.exists_remaining_crossing {a h b c e f : ℝ} {X : Fin 4 → Point}
    (S : Setting a h b c e f X) :
    ∃ u v, (u,v) ∈ remainingPairs ∧ Crosses (hull a h b c e f X) (X 1) (X 2) u v := by
  obtain ⟨u,v,hm,hc⟩ := S.exists_core_crossing
  refine ⟨u,v,List.mem_filter.mpr ⟨hm,?_⟩,hc⟩
  cases he : completedPairs.contains (u,v) with
  | false => simp
  | true => exact (S.completed_crossing_excluded hc (List.contains_iff_mem.mp he)).elim

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide
