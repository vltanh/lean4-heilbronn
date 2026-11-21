module

public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.Domain
public import Heilbronn.Ten.OneCorner.TwoLowerBothSides.Mesh

/-! The distributed mesh on a selected triangle and its three occupants. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.LowerCentralSidePair

open Pentagon (MeshLabels labelsOK triangleInside labelsOK_sound mesh_in_square meshFacts meshFacts_geometry
  hasSign hasSign_sound atLabels)
open Nine.CornerFamilies (MeshLabelled meshLabelled_reverse)
open TwoLowerBothSides (positiveOrder meshOK)
open SignTrace Cover

section
variable {V : ℕ → Point}

private theorem checked_in_triangle {tb : List SFact} {a b c i : ℕ}
    (ht : AllHold (SFact.Holds V) tb) (hc : triangleInside tb (a,b,c) true i = true) :
    InTriangle (V i) (V a) (V b) (V c) := by
  simp only [triangleInside,Bool.and_eq_true] at hc
  exact ⟨hasSign_sound ht hc.1.1,hasSign_sound ht hc.1.2,hasSign_sound ht hc.2⟩

theorem Domain.mesh_labelled (S : Domain V) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {l : MeshLabels} {sg : Bool} (hc : meshOK tb l sg = true) :
    let (a,b,c,y,z,x) := positiveOrder l sg
    labelsOK [a,b,c,x,y,z] = true ∧ 0 < sarea (V a) (V b) (V c) ∧
      MeshLabelled (V a) (V b) (V c) (V x) (V y) (V z) := by
  rcases hr : positiveOrder l sg with ⟨a,b,c,y,z,x⟩
  simp only [meshOK,hr,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨hl,hs⟩,hx⟩,hy⟩,hz⟩,hX⟩,hZ⟩ := hc
  obtain ⟨hlt,hnd⟩ := labelsOK_sound hl
  have hm := S.selection [a,b,c,x,y,z] (by simp) hlt hnd
  have he : atLabels V [a,b,c,x,y,z] = ![V a,V b,V c,V x,V y,V z] := by
    funext i
    fin_cases i <;> rfl
  rw [he] at hm
  refine ⟨hl,hasSign_sound ht hs,mesh_in_square ?_ ?_ ?_
    (checked_in_triangle ht hx) (checked_in_triangle ht hy) (checked_in_triangle ht hz)
    (checked_in_triangle ht hX) (checked_in_triangle ht hZ) hm⟩
  · exact S.square_physical ⟨a,hlt a (by simp)⟩
  · exact S.square_physical ⟨b,hlt b (by simp)⟩
  · exact S.square_physical ⟨c,hlt c (by simp)⟩

theorem Domain.mesh_facts (S : Domain V) {tb : List SFact}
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

end

end Heilbronn.Ten.OneCorner.LowerCentralSidePair
