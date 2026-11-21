module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.TopThreeFive.Geometry

/-! Exhaust the eleven rows for the top three-vertex arc in either line orientation. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SevenBoundary.SingleExterior.TopThreeFive

open Cover SignTrace
open SameUpperCap (capHull)
open EightBoundary (lineWord)
open OneCorner.Pentagon (triangleInside triangleInside_sound)

set_option maxRecDepth 8192

def caseSpec : Spec SFact Split where
  atoms := fun _ => []
  branches := fun _ t => [[t.val.fact false],[t.val.fact true]]
  closedOK := fun fs tag => if h : tag < 11 then pathFacts ⟨tag,h⟩ == fs else false

theorem tree_checked : checkTree caseSpec [] signTree = true := by decide +kernel

def Row.strong (row : Fin 11) : Bool := row == 4

def leafOK (row : Fin 11) : Bool :=
  match applyTrace (baseSigns ++ pathFacts row) (trace row) with
  | none => false
  | some signs => (factors row).all (Factor.valid (Row.strong row) signs) &&
    (!Row.strong row || triangleInside signs (0,6,7) true 8)

set_option maxHeartbeats 0 in
theorem leaves_checked (row : Fin 11) : leafOK row = true := by
  fin_cases row <;> decide +kernel

theorem false_of_factors (row : Fin 11) {z : ℕ → ℝ}
    (hz : Box (Row.strong row) z)
    (h : ∀ v ∈ factors row, 0 ≤ (v.expr (Row.strong row)).eval (unitCoordinates (Row.strong row) z)) :
    False := by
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

section
variable {a h b c d e f : ℝ} {G O P : Point}
local notation "V" => (capHull a h b c d e f G)
local notation "u" => (coordinates a h b c d e f G O P)
local notation "W" => (realPoint u)

private theorem leaf_false (S : Setting a h b c d e f G O P)
    (hw : ∀ i, lineWord V O P i = arcWord 5 2 i) (F : Placement a h b c d e f G O P)
    (row : Fin 11) (hp : AllHold (SFact.Holds W) (pathFacts row)) : False := by
  have hcheck := leaves_checked row
  unfold leafOK at hcheck
  rcases hTrace : applyTrace (baseSigns ++ pathFacts row) (trace row) with _ | signs
  · simp [hTrace] at hcheck
  simp only [hTrace,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true] at hcheck
  have hs := applyTrace_sound ((base_sound S hw F).append hp) hTrace
  have hi (he : Row.strong row = true) : InTriangle O (0,a) G (0,h) := by
    rcases hcheck.2 with hr | hr
    · simp [he] at hr
    · rcases triangleInside_sound hs hr with hIn | hRev
      · exact hIn
      · have hpos := S.hull_convex 0 6 7 (by decide) (by decide)
        change 0 < sarea (0,a) G (0,h) at hpos
        have hneg := inTri_pos hRev
        change 0 < sarea (0,a) (0,h) G at hneg
        rw [sarea_swap₂₃] at hneg
        linarith only [hneg,hpos]
  have hb : Box (Row.strong row) u := by
    cases hStrong : Row.strong row
    · exact common_box S
    · exact strong_box S (hi hStrong)
  exact false_of_factors row hb (fun v hv => factor_nonneg S F hw hb hi hs (hcheck.1 v hv))

theorem excluded_oriented (S : Setting a h b c d e f G O P)
    (hw : ∀ i, lineWord V O P i = arcWord 5 2 i) : False := by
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
    change (if htag : tag < 11 then pathFacts ⟨tag,htag⟩ == fs else false) = true at ht
    by_cases htag : tag < 11
    · have he : pathFacts ⟨tag,htag⟩ = fs := by simpa [htag,beq_iff_eq] using ht
      exact leaf_false S hw F ⟨tag,htag⟩ (he.symm ▸ hf)
    · simp [htag] at ht

/-- The positive arc FGH is impossible regardless of the left and right heights. -/
theorem excluded (S : Setting a h b c d e f G O P) (reverse : Bool)
    (hw : ∀ i, xor reverse (lineWord V O P i) = arcWord 5 2 i) : False := by
  cases reverse
  · exact excluded_oriented S (fun i => by simpa using hw i)
  · apply excluded_oriented (swap_interior S)
    intro i
    rw [swap_word S.nonzero_line]
    simpa using hw i

end
end Heilbronn.Ten.SevenBoundary.SingleExterior.TopThreeFive
