module

public import Heilbronn.Ten.OneCorner.Pentagon.IsolatedEars
public import Heilbronn.Ten.OneCorner.Pentagon.FactorGeometry
public import Heilbronn.Ten.OneCorner.Pentagon.CaseTypes

/-! The finite premises of the elementary geometric implications. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.Pentagon

open Cover SignTrace
open Nine.QuadrilateralHull (InQuad)

abbrev RuleInstance := SFact × List SFact

def upperCases (f : ℕ → List RuleInstance) : List RuleInstance := [8,9].flatMap f

def simpleCases : Implication → List RuleInstance
  | .ray => upperCases fun r => [
    (orient 0 7 r true, [orient 0 5 r true]),
    (orient 0 6 r false, [orient 0 5 r false])]
  | .containD => upperCases fun r => [
    (orient 1 3 r false, [orient 0 2 r true,orient 2 5 r false,orient 3 5 r true,orient 1 3 5 false]),
    (orient 1 3 r false, [orient 0 2 r true,orient 2 5 r false,orient 0 3 r false,orient 1 3 5 false])]
  | .containF => upperCases fun r => [
    (orient 2 4 r true,[orient 0 1 r false,orient 1 5 r true,orient 4 5 r false,orient 2 4 5 true]),
    (orient 2 4 r true,[orient 0 1 r false,orient 1 5 r true,orient 0 4 r true,orient 2 4 5 true])]
  | .lower => [5,6,7].map fun l => (orient l 8 9 false,[orient 0 8 9 false,orient 2 8 9 false])
  | .ear => upperCases fun r => [
    (orient 1 3 r false,[orient 2 8 9 true,orient 3 8 9 false,orient 4 8 9 false]),
    (orient 2 4 r false,[orient 2 8 9 false,orient 3 8 9 true,orient 4 8 9 false]),
    (orient 1 3 r true,[orient 2 8 9 false,orient 3 8 9 false,orient 4 8 9 true]),
    (orient 2 4 r true,[orient 2 8 9 true,orient 3 8 9 true,orient 4 8 9 true])]
  | _ => []

def simpleImpOK (tb : List SFact) (t : Bracket) (sg : Bool) (rule : Implication) : Bool :=
  (simpleCases rule).any fun (f,ps) => f == t.fact sg && ps.all (fun p => lookup tb p.1 == some p.2)

section
variable {h c d f : ℝ} {X Y Z P Q : Point}
local notation "V" => physicalPoint (coordinates h c d f X Y Z P Q)

private theorem from_upper {p : RuleInstance} {f : ℕ → List RuleInstance} (hp : p ∈ upperCases f) :
    ∃ r, (r = 8 ∨ r = 9) ∧ p ∈ f r := by
  simp [upperCases] at hp
  rcases hp with hp | hp
  · exact ⟨8,Or.inl rfl,hp⟩
  · exact ⟨9,Or.inr rfl,hp⟩

private theorem of_lower (S : Core h c d f X Y Z P Q) {l : ℕ} (hl : l ∈ [5,6,7]) :
    InTriangle (V l) (V 0) (V 2) (V 1) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl | rfl
  · exact S.lowerMesh.y_in
  · exact S.lowerMesh.z_in
  · exact S.lowerMesh.x_in

private theorem upper_mem (S : Core h c d f X Y Z P Q) {r : ℕ} (hr : r = 8 ∨ r = 9) :
    InQuad (V r) (V 1) (V 2) (V 3) (V 4) := by
  rcases hr with rfl | rfl
  · exact S.upper_left
  · exact S.upper_right

private theorem require {tb : List SFact} (ht : AllHold (SFact.Holds V) tb)
    (i j k : ℕ) (sg : Bool) (hm : orient i j k sg ∈ tb) :
    OrientHolds sg (sarea (V i) (V j) (V k)) :=
  Bracket.fact_sound (i,j,k) sg (ht _ hm)

private theorem simple_case_sound (S : Core h c d f X Y Z P Q) {p : RuleInstance} {rule : Implication}
    (hp : p ∈ simpleCases rule) (hps : AllHold (SFact.Holds V) p.2) : SFact.Holds V p.1 := by
  cases rule
  case ray =>
    obtain ⟨r,hr,hmem⟩ := from_upper hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
    have hx : 0 ≤ (V r).1 := (S.square_physical ⟨r,by omega⟩).1
    rcases hmem with rfl | rfl
    · apply Bracket.fact_intro (0,7,r) true
      exact S.ray_positive hx (require hps 0 5 r true (by simp))
    · apply Bracket.fact_intro (0,6,r) false
      exact S.ray_negative hx (require hps 0 5 r false (by simp))
  case containD =>
    obtain ⟨r,hr,hmem⟩ := from_upper hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
    rcases hmem with rfl | rfl
    · apply Bracket.fact_intro (1,3,r) false
      exact S.containD (upper_mem S hr) (require hps 0 2 r true (by simp))
        (require hps 2 5 r false (by simp)) (Or.inl (require hps 3 5 r true (by simp)))
        (require hps 1 3 5 false (by simp))
    · apply Bracket.fact_intro (1,3,r) false
      exact S.containD (upper_mem S hr) (require hps 0 2 r true (by simp))
        (require hps 2 5 r false (by simp)) (Or.inr (require hps 0 3 r false (by simp)))
        (require hps 1 3 5 false (by simp))
  case containF =>
    obtain ⟨r,hr,hmem⟩ := from_upper hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
    rcases hmem with rfl | rfl
    · apply Bracket.fact_intro (2,4,r) true
      exact S.containF (upper_mem S hr) (require hps 0 1 r false (by simp))
        (require hps 1 5 r true (by simp)) (Or.inl (require hps 4 5 r false (by simp)))
        (require hps 2 4 5 true (by simp))
    · apply Bracket.fact_intro (2,4,r) true
      exact S.containF (upper_mem S hr) (require hps 0 1 r false (by simp))
        (require hps 1 5 r true (by simp)) (Or.inr (require hps 0 4 r true (by simp)))
        (require hps 2 4 5 true (by simp))
  case lower =>
    unfold simpleCases at hp
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hp
    apply Bracket.fact_intro (l,8,9) false
    exact S.lower_side (require hps 0 8 9 false (by simp)) (require hps 2 8 9 false (by simp)) (of_lower S hl)
  case ear =>
    obtain ⟨r,hr,hmem⟩ := from_upper hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · have hh := S.ear_c (require hps 2 8 9 true (by simp)) (require hps 3 8 9 false (by simp))
      apply Bracket.fact_intro (1,3,r) false
      rcases hr with rfl | rfl
      · exact hh.1
      · exact hh.2
    · have hh := S.ear_d (require hps 2 8 9 false (by simp)) (require hps 3 8 9 true (by simp))
        (require hps 4 8 9 false (by simp))
      apply Bracket.fact_intro (2,4,r) false
      rcases hr with rfl | rfl
      · exact hh.1
      · exact hh.2
    · have hh := S.ear_f (require hps 3 8 9 false (by simp)) (require hps 4 8 9 true (by simp))
      apply Bracket.fact_intro (1,3,r) true
      rcases hr with rfl | rfl
      · exact hh.1
      · exact hh.2
    · have hh := S.ear_h (require hps 2 8 9 true (by simp)) (require hps 4 8 9 true (by simp))
      apply Bracket.fact_intro (2,4,r) true
      rcases hr with rfl | rfl
      · exact hh.1
      · exact hh.2
  all_goals simp [simpleCases] at hp

theorem Core.simple_imp_sound (S : Core h c d f X Y Z P Q) {tb : List SFact}
    {t : Bracket} {sg : Bool} {rule : Implication} (ht : AllHold (SFact.Holds V) tb)
    (hc : simpleImpOK tb t sg rule = true) : SFact.Holds V (t.fact sg) := by
  unfold simpleImpOK at hc
  obtain ⟨⟨f,ps⟩,hm,hok⟩ := List.any_eq_true.mp hc
  simp only [Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at hok
  rw [← hok.1]
  apply simple_case_sound S hm
  intro p hp
  exact lookup_sound ht (hok.2 p hp)

end
end Heilbronn.Ten.OneCorner.Pentagon
