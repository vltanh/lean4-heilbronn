module

public import Heilbronn.Ten.Construction
public import Heilbronn.Ten.Corners.TypeIII
public import Heilbronn.Ten.OneCorner.Completion
public import Heilbronn.Ten.Corners.OppositeCornerComplete
public import Heilbronn.Ten.Corners.AdjacentCorners.Completion
public import Heilbronn.Ten.LocalRigidity
public import Heilbronn.Ten.Normalization.GlobalStructure
public import Heilbronn.Ten.Assembly.FamilyN

/-!
# Assembly of the ten-point bound, attainment and uniqueness

The hypotheses are the remaining global case theorems in
`n10/hand/ASSEMBLY.md`. With those case theorems, normalization puts a
maximizer in the eight-contact sign chamber and local rigidity transfers
congruence back through the normalization. The shared `Optimum` gives the
value and classifies the equality cases.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten

section Cases

variable
  (oneCorner : OneCorner.ExcludesCounts)
  (sixContacts : Assembly.SixContactExclusion)

include oneCorner sixContacts

/-- A competitive maximizer is congruent to the construction if the remaining
normalized cases satisfy their exclusion or orientation theorems. -/
theorem maximizer_congruent_of_cases (P : Fin 10 → Point) (hP : IsMaximizer P)
    (hmin : Astar ≤ minTriangleArea P) : Congruent P optimalConfiguration := by
  obtain ⟨Q, hPQ, hQ, harea, hov, hfam⟩ :=
    GlobalStructure.normalize hP (Astar_pos.trans_le hmin)
  rw [← harea] at hmin
  apply Normalization.congruent_of_normalizes optimalConfiguration_locallyIsolated hPQ
  rcases hfam with hN | hC1 | hC2 | hII | hIII
  · exact Assembly.isN_congruent sixContacts hN hQ.1 hov hmin
  · exact (not_lt_of_ge hmin (OneCorner.isC1_exclusion_of_cases oneCorner hC1)).elim
  · exact (not_lt_of_ge hmin (OppositeCorners.minTriangleArea_lt_Astar_of_isC2 hC2)).elim
  · exact (not_lt_of_ge hmin (AdjacentCorners.isTypeII_exclusion hII)).elim
  · exact (not_lt_of_ge hmin (ThreeCorners.isTypeIII_exclusion hIII)).elim

/-- The exact optimum, conditional on the global case theorems. -/
def optimumOfCases : Optimum 10 where
  value := Astar
  models := {optimalConfiguration}
  model_mem := by
    intro M hM
    rw [show M = optimalConfiguration from hM]
    exact optimalConfiguration_mem
  model_value := by
    intro M hM
    rw [show M = optimalConfiguration from hM]
    exact minTriangleArea_optimalConfiguration
  nonempty := ⟨optimalConfiguration, rfl⟩
  uniqueness := fun P hP hmax hv =>
    ⟨optimalConfiguration, rfl,
      maximizer_congruent_of_cases oneCorner sixContacts P ⟨hP, hmax⟩ hv⟩

/-- The largest least area is `Astar`, conditional on the global case theorems. -/
theorem optimal_value_of_cases : IsGreatest (minAreaValues 10) Astar :=
  (optimumOfCases oneCorner sixContacts).isGreatest (by decide)

/-- The Heilbronn number is `Astar`, conditional on the global case theorems. -/
theorem heilbronn_number_of_cases : heilbronnNumber 10 = Astar :=
  (optimumOfCases oneCorner sixContacts).heilbronnNumber_eq (by decide)

/-- Equality characterizes the construction up to square symmetry and
relabeling, conditional on the global case theorems. -/
theorem optimal_configurations_of_cases (P : Fin 10 → Point)
    (hP : ∀ i, P i ∈ unitSquare) :
    minTriangleArea P = Astar ↔ Congruent P optimalConfiguration :=
  ((optimumOfCases oneCorner sixContacts).iff (by decide) P hP).trans
      ⟨fun ⟨M, hM, hPM⟩ => (show M = optimalConfiguration from hM) ▸ hPM,
        fun h => ⟨optimalConfiguration, rfl, h⟩⟩

end Cases
end Heilbronn.Ten
