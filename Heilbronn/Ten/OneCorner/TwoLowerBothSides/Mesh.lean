module

public import Heilbronn.Ten.OneCorner.TwoLowerBothSides.Geometry
public import Heilbronn.Ten.OneCorner.TwoLowerBothSides.Factors
public import Heilbronn.Ten.OneCorner.Pentagon.MeshReplay
public import Heilbronn.Ten.OneCorner.Pentagon.GeometricLeaves

/-! A repeated mesh is inferred from five signed actual-triangle containments. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TwoLowerBothSides

open Pentagon (MeshLabels labelsOK triangleInside labelsOK_sound mesh_in_square meshFacts meshFacts_geometry
  hasSign hasSign_sound atLabels)
open Nine.CornerFamilies (MeshLabelled meshLabelled_reverse)
open TwoLowerSideTop (coordinates physicalPoint)
open SignTrace Cover

def positiveOrder : MeshLabels → Bool → MeshLabels
  | (a,b,c,y,z,x), true => (b,a,c,y,z,x)
  | (a,b,c,y,z,x), false => (c,a,b,y,x,z)

def meshOK (tb : List SFact) (l : MeshLabels) (sg : Bool) : Bool :=
  let (a,b,c,y,z,x) := positiveOrder l sg
  labelsOK [a,b,c,x,y,z] && hasSign tb (a,b,c) true &&
    triangleInside tb (a,b,c) true x && triangleInside tb (a,b,c) true y &&
    triangleInside tb (a,b,c) true z &&
    triangleInside tb (b,c,y) true x && triangleInside tb (a,b,y) true z

private theorem checked_in_triangle {p : ℕ → Point} {tb : List SFact} {a b c i : ℕ}
    (ht : AllHold (SFact.Holds p) tb) (hc : triangleInside tb (a,b,c) true i = true) :
    InTriangle (p i) (p a) (p b) (p c) := by
  simp only [triangleInside,Bool.and_eq_true] at hc
  exact ⟨hasSign_sound ht hc.1.1,hasSign_sound ht hc.1.2,hasSign_sound ht hc.2⟩

section
variable {h c d f : ℝ} {Y Z P Q R : Point} {m : Model}
local notation "V" => physicalPoint (coordinates h c d f Y Z P Q R)

theorem Core.mesh_labelled (S : Core h c d f Y Z P Q R m) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {l : MeshLabels} {sg : Bool} (hc : meshOK tb l sg = true) :
    let (a,b,c,y,z,x) := positiveOrder l sg
    labelsOK [a,b,c,x,y,z] = true ∧ 0 < sarea (V a) (V b) (V c) ∧
      MeshLabelled (V a) (V b) (V c) (V x) (V y) (V z) := by
  rcases hr : positiveOrder l sg with ⟨a,b,c,y,z,x⟩
  simp only [meshOK,hr,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨hl,hs⟩,hx⟩,hy⟩,hz⟩,hX⟩,hZ⟩ := hc
  obtain ⟨hlt,hnd⟩ := labelsOK_sound hl
  have hm := S.toLowerFrame.selection [a,b,c,x,y,z] (by simp) hlt hnd
  have he : atLabels V [a,b,c,x,y,z] = ![V a,V b,V c,V x,V y,V z] := by
    funext i
    fin_cases i <;> rfl
  rw [he] at hm
  refine ⟨hl,hasSign_sound ht hs,mesh_in_square ?_ ?_ ?_
    (checked_in_triangle ht hx) (checked_in_triangle ht hy) (checked_in_triangle ht hz)
    (checked_in_triangle ht hX) (checked_in_triangle ht hZ) hm⟩
  · exact S.toLowerFrame.square_physical ⟨a,hlt a (by simp)⟩
  · exact S.toLowerFrame.square_physical ⟨b,hlt b (by simp)⟩
  · exact S.toLowerFrame.square_physical ⟨c,hlt c (by simp)⟩

theorem Core.mesh_facts (S : Core h c d f Y Z P Q R m) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {l : MeshLabels} {sg : Bool}
    (hc : meshOK tb l sg = true) :
    AllHold (SFact.Holds V) (meshFacts l sg) := by
  rcases l with ⟨a,b,c,y,z,x⟩
  have h := S.mesh_labelled ht hc
  cases sg
  · apply meshFacts_geometry
    · change 0 < sarea (V a) (V b) (V c)
      rw [← sarea_cycle (V a) (V b) (V c), ← sarea_cycle (V b) (V c) (V a)]
      exact h.2.1
    · exact meshLabelled_reverse h.2.2
  · apply meshFacts_geometry
    · change sarea (V a) (V b) (V c) < 0
      rw [sarea_swap₁₂ (V b) (V a),neg_lt_zero]
      exact h.2.1
    · exact h.2.2

def meshConflictOK (tb : List SFact) (l : MeshLabels) (sg : Bool) : Bool :=
  meshOK tb l sg && (meshFacts l sg).any (fun f => lookup tb f.1 == some (!f.2))

theorem Core.mesh_conflict (S : Core h c d f Y Z P Q R m) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {l : MeshLabels} {sg : Bool}
    (hc : meshConflictOK tb l sg = true) : False := by
  simp only [meshConflictOK,Bool.and_eq_true] at hc
  obtain ⟨f,hf,hn⟩ := List.any_eq_true.mp hc.2
  have hm := S.mesh_facts ht hc.1 f hf
  have hg := lookup_sound ht (beq_iff_eq.mp hn)
  obtain ⟨t,b⟩ := f
  cases b <;> simp [SFact.Holds,OrientHolds] at hm hg <;> linarith

end

end Heilbronn.Ten.OneCorner.TwoLowerBothSides
