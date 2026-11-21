module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.CornerLine.Geometry
public import Heilbronn.Ten.SevenBoundary.SingleExterior.CornerLine.Frame
public import Heilbronn.Ten.SevenBoundary.SingleExterior.ProjectedSigns

/-! Exhaust the AB/EF line class in either line orientation. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SevenBoundary.SingleExterior.CornerLine

open Cover SignTrace
open SameUpperCap (capHull)
open EightBoundary (lineWord)
open TopThreeFive (coordinates realPoint nonzero swap_interior)

set_option maxRecDepth 8192

def caseSpec : Spec SFact Split where
  atoms := fun _ => []
  branches := fun _ t => [[t.val.fact false],[t.val.fact true]]
  closedOK := fun fs tag => if h : tag < 19 then pathFacts ⟨tag,h⟩ == fs else false

theorem tree_checked : checkTree caseSpec [] signTree = true := by decide +kernel

def leafOK (row : Fin 18) : Bool :=
  match applyTrace (initialSigns ++ pathFacts row.castSucc) (trace row) with
  | none => false
  | some signs => (factors row).all (Factor.valid signs)

set_option maxHeartbeats 0 in
theorem leaves_checked (row : Fin 18) : leafOK row = true := by
  fin_cases row <;> decide +kernel

theorem false_of_factors (row : Fin 18) {z : ℕ → ℝ} (hz : Box z)
    (h : ∀ v ∈ factors row, 0 ≤ v.expr.eval (unitCoordinates z)) : False := by
  fin_cases row
  · exact rowR1_false hz h
  · exact rowR2_false hz h
  · exact rowR3_false hz h
  · exact rowR4_false hz h
  · exact rowR5_false hz h
  · exact rowR6_false hz h
  · exact rowR7_false hz h
  · exact rowR8_false hz h
  · exact rowR9_false hz h
  · exact rowR10_false hz h
  · exact rowR11_false hz h
  · exact rowR12_false hz h
  · exact rowR13_false hz h
  · exact rowR14_false hz h
  · exact rowR15_false hz h
  · exact rowR16_false hz h
  · exact rowR17_false hz h
  · exact rowR18_false hz h

section
variable {a h b c d e f : ℝ} {G O P : Point}
local notation "V" => (capHull a h b c d e f G)
local notation "u" => (coordinates a h b c d e f G O P)
local notation "W" => (realPoint u)

private theorem table_leaf_false (S : Setting a h b c d e f G O P)
    (hw : ∀ i, lineWord V O P i = arcWord 5 3 i) (F : Placement a h b e f G O P)
    (row : Fin 18) (hp : AllHold (SFact.Holds W) (pathFacts row.castSucc)) : False := by
  have hcheck := leaves_checked row
  unfold leafOK at hcheck
  rcases hTrace : applyTrace (initialSigns ++ pathFacts row.castSucc) (trace row) with _ | signs
  · simp [hTrace] at hcheck
  simp only [hTrace,List.all_eq_true] at hcheck
  have hs := applyTrace_sound ((base_sound S F hw).append hp) hTrace
  have hb := box S F
  exact false_of_factors row hb (fun v hv => factor_nonneg S F hb hs (hcheck v hv))

private theorem leaf_false (S : Setting a h b c d e f G O P)
    (hw : ∀ i, lineWord V O P i = arcWord 5 3 i) (F : Placement a h b e f G O P)
    (row : Fin 19) (hp : AllHold (SFact.Holds W) (pathFacts row)) : False := by
  by_cases h : row.val < 18
  · exact table_leaf_false S hw F ⟨row.val,h⟩ hp
  have hr : row = 18 := by apply Fin.ext; omega
  subst row
  have h₁ : OrientHolds true (Bracket.eval W (0,3,8)) :=
    Bracket.fact_sound (0,3,8) true (hp _ (by decide : orient 0 3 8 true ∈ pathFacts 18))
  have h₂ : OrientHolds false (Bracket.eval W (1,6,8)) :=
    Bracket.fact_sound (1,6,8) false (hp _ (by decide : orient 1 6 8 false ∈ pathFacts 18))
  have h₃ : OrientHolds true (Bracket.eval W (2,5,9)) :=
    Bracket.fact_sound (2,5,9) true (hp _ (by decide : orient 2 5 9 true ∈ pathFacts 18))
  have h₄ : OrientHolds true (Bracket.eval W (4,7,9)) :=
    Bracket.fact_sound (4,7,9) true (hp _ (by decide : orient 4 7 9 true ∈ pathFacts 18))
  have pos (i : Fin 8) (hi : i=0 ∨ 5 ≤ i.val) : 0 < sarea (V i) O P := by
    rw [← sarea_cycle (V i) O P]
    exact line_positive S hw hi
  have neg (i : Fin 8) (hi : 1 ≤ i.val ∧ i.val ≤ 4) : sarea (V i) O P < 0 := by
    rw [← sarea_cycle (V i) O P]
    exact line_negative S hw hi
  exact ProjectedSigns.excluded S F hw
    ⟨h₁,h₂,h₃,h₄,pos 0 (by decide),neg 1 (by decide),neg 4 (by decide),pos 5 (by decide)⟩

theorem excluded_oriented (S : Setting a h b c d e f G O P)
    (hw : ∀ i, lineWord V O P i = arcWord 5 3 i) : False := by
  have F := placement S hw
  have branch {fs : List SFact} (t : Split) (sg : Bool) (hs : OrientHolds sg (t.val.eval W)) :
      ∃ br ∈ caseSpec.branches fs t, AllHold (SFact.Holds W) br := by
    refine ⟨[t.val.fact sg],by cases sg <;> simp [caseSpec],?_⟩
    intro p hp
    obtain rfl : p = t.val.fact sg := List.mem_singleton.mp hp
    exact Bracket.fact_intro t.val sg hs
  apply checkTree_sound (σ := caseSpec) (z := fun _ => (0 : ℝ)) (Holds := SFact.Holds W)
    (fun _ => ⟨le_rfl,zero_le_one⟩) (fun _ _ _ he => by simp [caseSpec] at he)
    ?_ ?_ (by simp [AllHold]) tree_checked
  · intro fs t _
    obtain ⟨hi,hj,hk,hij,hjk,hik⟩ := t.property
    rcases lt_or_gt_of_ne (nonzero S hi hj hk hij hjk hik) with h | h
    · exact branch t false h
    · exact branch t true h
  · intro fs tag hf ht
    change (if htag : tag < 19 then pathFacts ⟨tag,htag⟩ == fs else false) = true at ht
    by_cases htag : tag < 19
    · have he : pathFacts ⟨tag,htag⟩ = fs := by simpa [htag,beq_iff_eq] using ht
      exact leaf_false S hw F ⟨tag,htag⟩ (he.symm ▸ hf)
    · simp [htag] at ht

/-- The AB/EF line class is impossible in either line orientation. -/
theorem excluded (S : Setting a h b c d e f G O P) (reverse : Bool)
    (hw : ∀ i, xor reverse (lineWord V O P i) = arcWord 5 3 i) : False := by
  cases reverse
  · exact excluded_oriented S (fun i => by simpa using hw i)
  · apply excluded_oriented (swap_interior S)
    intro i
    rw [swap_word S.nonzero_line]
    simpa using hw i

end
end Heilbronn.Ten.SevenBoundary.SingleExterior.CornerLine
