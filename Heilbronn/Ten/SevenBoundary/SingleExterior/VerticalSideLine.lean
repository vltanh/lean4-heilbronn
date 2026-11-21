module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.ArcFactors.Geometry
public import Heilbronn.Ten.SevenBoundary.SingleExterior.ArcBaseSigns
public import Heilbronn.Ten.SevenBoundary.SingleExterior.VerticalSideLine.Box
public import Heilbronn.Ten.SevenBoundary.SingleExterior.VerticalSideLine.Tables
public import Heilbronn.Ten.SevenBoundary.SingleExterior.VerticalSideLine.Tree

/-! Exhaust the AH/DE line class in either line orientation. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SevenBoundary.SingleExterior.VerticalSideLine

open Cover SignTrace
open SameUpperCap (capHull)
open EightBoundary (lineWord)
open TopThreeFive (coordinates realPoint nonzero swap_interior)
open OneCorner.Pentagon (triangleInside triangleInside_sound)

set_option maxRecDepth 8192

def caseSpec : Spec SFact Split where
  atoms := fun _ => []
  branches := fun _ t => [[t.val.fact false],[t.val.fact true]]
  closedOK := fun fs tag => if h : tag < 56 then pathFacts ⟨tag,h⟩ == fs else false

theorem tree_checked : checkTree caseSpec [] signTree = true := by decide +kernel

def leafOK (row : Fin 56) : Bool :=
  match arcTrace (arcBaseSigns 4 3 ++ pathFacts row) (trace row) with
  | none => false
  | some signs => (factors row).all (ArcFactors.Factor.valid (if tight row then 43 else 42) signs) &&
      (!tight row || triangleInside signs (0,6,7) true 8)

set_option maxHeartbeats 0 in
theorem leaves_checked (row : Fin 56) : leafOK row = true := by
  fin_cases row <;> decide +kernel

section
variable {a h b c d e f : ℝ} {G O P : Point}
local notation "V" => (capHull a h b c d e f G)
local notation "u" => (coordinates a h b c d e f G O P)
local notation "W" => (realPoint u)

private theorem leaf_false (S : Setting a h b c d e f G O P)
    (hw : ∀ i, lineWord V O P i = arcWord 4 3 i)
    (row : Fin 56) (hp : AllHold (SFact.Holds W) (pathFacts row)) : False := by
  have hcheck := leaves_checked row
  unfold leafOK at hcheck
  rcases hTrace : arcTrace (arcBaseSigns 4 3 ++ pathFacts row) (trace row) with _ | signs
  · simp [hTrace] at hcheck
  simp only [hTrace,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true] at hcheck
  have hs := arcTrace_sound S ((arc_base_sound S hw).append hp) hTrace
  have hStrong (he : tight row = true) : InTriangle O (0,a) G (0,h) := by
    rcases hcheck.2 with hu | hu
    · simp [he] at hu
    · rcases triangleInside_sound hs hu with hIn | hRev
      · exact hIn
      · have hpos := S.hull_convex 0 6 7 (by decide) (by decide)
        change 0 < sarea (0,a) G (0,h) at hpos
        have hneg := inTri_pos hRev
        change 0 < sarea (0,a) (0,h) G at hneg
        rw [sarea_swap₂₃] at hneg
        linarith only [hpos,hneg]
  have hBox : TopThreeFive.Box (tight row) u := by
    cases he : tight row
    · exact TopThreeFive.common_box S
    · exact TopThreeFive.strong_box S (hStrong he)
  have gap := directed_gaps S hw
  have hb := box S gap hBox
  exact false_of_factors row hb (fun v hv =>
    ArcFactors.factor_nonneg S (eval_coord _ u) (affine_nonneg S gap hBox hb hStrong) hs (hcheck.1 v hv))


theorem excluded_oriented (S : Setting a h b c d e f G O P)
    (hw : ∀ i, lineWord V O P i = arcWord 4 3 i) : False := by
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
    change (if htag : tag < 56 then pathFacts ⟨tag,htag⟩ == fs else false) = true at ht
    by_cases htag : tag < 56
    · have he : pathFacts ⟨tag,htag⟩ = fs := by simpa [htag,beq_iff_eq] using ht
      exact leaf_false S hw ⟨tag,htag⟩ (he.symm ▸ hf)
    · simp [htag] at ht

/-- The AH/DE line class is impossible in either line orientation. -/
theorem excluded (S : Setting a h b c d e f G O P) (reverse : Bool)
    (hw : ∀ i, xor reverse (lineWord V O P i) = arcWord 4 3 i) : False := by
  cases reverse
  · exact excluded_oriented S (fun i => by simpa using hw i)
  · apply excluded_oriented (swap_interior S)
    intro i
    rw [swap_word S.nonzero_line]
    simpa using hw i

end
end Heilbronn.Ten.SevenBoundary.SingleExterior.VerticalSideLine
