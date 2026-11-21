module

public import Heilbronn.Ten.OneCorner.Pentagon.RepeatedMeshes
public import Heilbronn.Ten.OneCorner.Pentagon.Replay
public import Heilbronn.Ten.OneCorner.Pentagon.FactorGeometry

/-! Geometric soundness of all the repeated seven-face sign lists. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.Pentagon

open Cover SignTrace
open Nine.CornerFamilies (MeshLabelled mesh_ccw inside_ccw inTri_rot inTri_trans)
open Nine.SixBoundary (transpose)

private theorem mesh_pattern {p : ℕ → Point} (ho : 0 < sarea (p 1) (p 0) (p 2))
    (hm : MeshLabelled (p 1) (p 0) (p 2) (p 5) (p 3) (p 4)) :
    AllHold (fun f : Bracket × Bool => OrientHolds f.2 (f.1.eval p)) meshPattern := by
  obtain ⟨_,_,_,hbzy,haxz,hcyx,hzxy,hbzx,haxy,hcyz,hbxy,hayz,hczx⟩ := mesh_ccw ho hm
  have hy := inside_ccw hm.1 ho
  have hz := inTri_trans (inside_ccw hm.2.1 hy.1) hy
  have hx := inTri_rot (inTri_rot (inTri_trans (inside_ccw hm.2.2.1 hy.2.1) (inTri_rot hy)))
  simp only [AllHold,meshPattern,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change sarea (p 0) (p 1) (p 2) < 0
    have e : sarea (p 0) (p 1) (p 2) = -(sarea (p 1) (p 0) (p 2)) := by unfold sarea; ring
    rw [e]
    exact neg_lt_zero.mpr ho
  · change sarea (p 0) (p 1) (p 3) < 0
    have e : sarea (p 0) (p 1) (p 3) = -(sarea (p 1) (p 0) (p 3)) := by unfold sarea; ring
    rw [e]
    exact neg_lt_zero.mpr hy.1
  · change sarea (p 0) (p 1) (p 4) < 0
    have e : sarea (p 0) (p 1) (p 4) = -(sarea (p 1) (p 0) (p 4)) := by unfold sarea; ring
    rw [e]
    exact neg_lt_zero.mpr hz.1
  · change sarea (p 0) (p 1) (p 5) < 0
    have e : sarea (p 0) (p 1) (p 5) = -(sarea (p 1) (p 0) (p 5)) := by unfold sarea; ring
    rw [e]
    exact neg_lt_zero.mpr hx.1
  · exact hy.2.1
  · exact hz.2.1
  · exact hx.2.1
  · exact hayz
  · change sarea (p 0) (p 3) (p 5) < 0
    have e : sarea (p 0) (p 3) (p 5) = -(sarea (p 0) (p 5) (p 3)) := by unfold sarea; ring
    rw [e]
    exact neg_lt_zero.mpr haxy
  · change sarea (p 0) (p 4) (p 5) < 0
    have e : sarea (p 0) (p 4) (p 5) = -(sarea (p 0) (p 5) (p 4)) := by unfold sarea; ring
    rw [e]
    exact neg_lt_zero.mpr haxz
  · change sarea (p 1) (p 2) (p 3) < 0
    have e : sarea (p 1) (p 2) (p 3) = -(sarea (p 2) (p 1) (p 3)) := by unfold sarea; ring
    rw [e]
    exact neg_lt_zero.mpr hy.2.2
  · change sarea (p 1) (p 2) (p 4) < 0
    have e : sarea (p 1) (p 2) (p 4) = -(sarea (p 2) (p 1) (p 4)) := by unfold sarea; ring
    rw [e]
    exact neg_lt_zero.mpr hz.2.2
  · change sarea (p 1) (p 2) (p 5) < 0
    have e : sarea (p 1) (p 2) (p 5) = -(sarea (p 2) (p 1) (p 5)) := by unfold sarea; ring
    rw [e]
    exact neg_lt_zero.mpr hx.2.2
  · change sarea (p 1) (p 3) (p 4) < 0
    have e : sarea (p 1) (p 3) (p 4) = -(sarea (p 1) (p 4) (p 3)) := by unfold sarea; ring
    rw [e]
    exact neg_lt_zero.mpr hbzy
  · change sarea (p 1) (p 3) (p 5) < 0
    have e : sarea (p 1) (p 3) (p 5) = -(sarea (p 1) (p 5) (p 3)) := by unfold sarea; ring
    rw [e]
    exact neg_lt_zero.mpr hbxy
  · exact hbzx
  · exact hcyz
  · exact hcyx
  · exact hczx
  · change 0 < sarea (p 3) (p 4) (p 5)
    have e : sarea (p 3) (p 4) (p 5) = (sarea (p 4) (p 5) (p 3)) := by unfold sarea; ring
    rw [e]
    exact hzxy

private theorem sarea_transpose (A B C : Point) :
    sarea (transpose A) (transpose B) (transpose C) = -sarea A B C := by
  simp only [transpose,sarea]
  ring

/-- Every listed sign is forced by a valid repeated mesh in either orientation. -/
theorem meshFacts_geometry (p : ℕ → Point) (l : MeshLabels) (sg : Bool)
    (ho : OrientHolds (!sg) (sarea (p (l.rename 0)) (p (l.rename 1)) (p (l.rename 2))))
    (hm : MeshLabelled (p (l.rename 1)) (p (l.rename 0)) (p (l.rename 2))
      (p (l.rename 5)) (p (l.rename 3)) (p (l.rename 4))) :
    AllHold (SFact.Holds p) (meshFacts l sg) := by
  let v : ℕ → Point := p ∘ l.rename
  intro f hf
  obtain ⟨⟨t,e⟩,he,rfl⟩ := List.mem_map.mp hf
  change SFact.Holds p (Bracket.fact (l.rename t.1,l.rename t.2.1,l.rename t.2.2) (e == sg))
  apply Bracket.fact_intro
  change OrientHolds (e == sg) (t.eval v)
  cases sg
  · have hn : 0 < sarea (transpose (v 1)) (transpose (v 0)) (transpose (v 2)) := by
      rw [sarea_transpose,neg_pos,sarea_swap₁₂ (v 0) (v 1) (v 2),neg_lt_zero]
      exact ho
    have ht : MeshLabelled (transpose (v 1)) (transpose (v 0)) (transpose (v 2))
        (transpose (v 5)) (transpose (v 3)) (transpose (v 4)) := by
      obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := hm
      exact ⟨inside_triangle_transpose h₁,inside_triangle_transpose h₂,inside_triangle_transpose h₃,
        inside_triangle_transpose h₄,inside_triangle_transpose h₅,inside_triangle_transpose h₆,
        inside_triangle_transpose h₇⟩
    have h := mesh_pattern (p := transpose ∘ v) hn ht (t,e) he
    change OrientHolds e (sarea (transpose (v t.1)) (transpose (v t.2.1)) (transpose (v t.2.2))) at h
    rw [sarea_transpose] at h
    cases e <;> simpa [Bracket.eval,OrientHolds] using h
  · have h : 0 < sarea (v 1) (v 0) (v 2) := by
      rw [sarea_swap₁₂ (v 0) (v 1) (v 2), neg_pos]
      exact ho
    have he' := mesh_pattern (p := v) h hm (t,e) he
    cases e <;> exact he'

def endpointMeshOK (tb : List SFact) (l : MeshLabels) (sg : Bool) (r : ℕ) : Bool :=
  (l == (0,1,r,5,6,7) && sg == true && hasSign tb (0,1,r) false &&
    hasSign tb (0,7,r) false && hasSign tb (0,5,r) false && hasSign tb (0,6,r) false) ||
  (l == (0,2,r,5,7,6) && sg == false && hasSign tb (0,2,r) true &&
    hasSign tb (0,7,r) true && hasSign tb (0,5,r) true && hasSign tb (0,6,r) true)

def straddleMeshOK (tb : List SFact) (l : MeshLabels) (sg : Bool) : Bool :=
  (l == (0,1,8,9,6,5) && sg == true && hasSign tb (0,1,8) false &&
    hasSign tb (0,8,9) true && hasSign tb (0,5,8) false && hasSign tb (0,5,9) true) ||
  (l == (0,2,8,9,7,5) && sg == false && hasSign tb (0,2,8) true &&
    hasSign tb (0,8,9) false && hasSign tb (2,8,9) true &&
    hasSign tb (0,5,8) true && hasSign tb (0,5,9) false)

def betweenMeshOK (tb : List SFact) (l : MeshLabels) (sg : Bool) : Bool :=
  l == (0,8,9,5,6,7) && sg == true && hasSign tb (0,8,9) false &&
    hasSign tb (0,7,8) true && hasSign tb (0,5,8) true && hasSign tb (0,6,8) true &&
    hasSign tb (0,7,9) false && hasSign tb (0,5,9) false && hasSign tb (0,6,9) false

/-- Each mesh is checked against the ray and anchor-line signs in its local context. -/
def meshOK (tb : List SFact) (l : MeshLabels) (sg : Bool) : Bool :=
  endpointMeshOK tb l sg 8 || endpointMeshOK tb l sg 9 ||
    straddleMeshOK tb l sg || betweenMeshOK tb l sg

section
variable {h c d f : ℝ} {X Y Z P Q : Point}
local notation "g" => coordinates h c d f X Y Z P Q
local notation "V" => physicalPoint g
local notation "W" => config h c d f ![X,Y,Z,P,Q]
local notation "O" => ((0,0) : Point)
local notation "H" => ((0,h) : Point)
local notation "C" => ((c,0) : Point)

set_option maxHeartbeats 1500000 in
theorem LowerCore.mesh_endpoint_checked (S : LowerCore h c d f X Y Z P Q) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {l : MeshLabels} {sg : Bool} (r : Fin 2)
    (hc : endpointMeshOK tb l sg (8+r.val) = true) : AllHold (SFact.Holds V) (meshFacts l sg) := by
  let n := 8+r.val
  let R := W (upperIndex r)
  have e : V n = R := by fin_cases r <;> rfl
  have read {a b : ℕ} {v : Bool} (ok : hasSign tb (a,b,n) v = true) :
      OrientHolds v (sarea (V a) (V b) R) := by
    rw [← e]
    exact hasSign_sound ht ok
  simp only [endpointMeshOK,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at hc
  rcases hc with ⟨⟨⟨⟨⟨rfl,rfl⟩,ha⟩,hx⟩,hy⟩,hz⟩ | ⟨⟨⟨⟨⟨rfl,rfl⟩,ha⟩,hx⟩,hy⟩,hz⟩
  · apply meshFacts_geometry V (0,1,n,5,6,7) true (hasSign_sound ht ha)
    change MeshLabelled H O (V n) X Y Z
    rw [e]
    exact S.mesh_left r (read hx) (read hy) (read hz)
  · apply meshFacts_geometry V (0,2,n,5,7,6) false (hasSign_sound ht ha)
    change MeshLabelled C O (V n) Z Y X
    rw [e]
    exact S.mesh_right r (read hx) (read hy) (read hz)

theorem LowerCore.mesh_straddle_checked (S : LowerCore h c d f X Y Z P Q) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {l : MeshLabels} {sg : Bool}
    (hc : straddleMeshOK tb l sg = true) : AllHold (SFact.Holds V) (meshFacts l sg) := by
  simp only [straddleMeshOK,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at hc
  rcases hc with ⟨⟨⟨⟨⟨rfl,rfl⟩,ha⟩,ho⟩,hp⟩,hq⟩ | ⟨⟨⟨⟨⟨⟨rfl,rfl⟩,ha⟩,ho⟩,hc⟩,hp⟩,hq⟩
  · exact meshFacts_geometry V _ true (hasSign_sound ht ha)
      (S.mesh_straddle_left (hasSign_sound ht ho) (hasSign_sound ht hp) (hasSign_sound ht hq)).1
  · exact meshFacts_geometry V _ false (hasSign_sound ht ha)
      (S.mesh_straddle_right (hasSign_sound ht ho) (hasSign_sound ht hc)
        (hasSign_sound ht hp) (hasSign_sound ht hq)).1

theorem LowerCore.mesh_between_checked (S : LowerCore h c d f X Y Z P Q) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {l : MeshLabels} {sg : Bool}
    (hc : betweenMeshOK tb l sg = true) : AllHold (SFact.Holds V) (meshFacts l sg) := by
  simp only [betweenMeshOK,Bool.and_eq_true,beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨rfl,rfl⟩,ha⟩,hxp⟩,hyp⟩,hzp⟩,hxq⟩,hyq⟩,hzq⟩ := hc
  exact meshFacts_geometry V _ true (hasSign_sound ht ha) (S.mesh_between (hasSign_sound ht ha)
    (hasSign_sound ht hxp) (hasSign_sound ht hyp) (hasSign_sound ht hzp)
    (hasSign_sound ht hxq) (hasSign_sound ht hyq) (hasSign_sound ht hzq))

theorem LowerCore.mesh_sound (S : LowerCore h c d f X Y Z P Q) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {l : MeshLabels} {sg : Bool}
    (hc : meshOK tb l sg = true) : AllHold (SFact.Holds V) (meshFacts l sg) := by
  simp only [meshOK,Bool.or_eq_true] at hc
  rcases hc with ((hc | hc) | hc) | hc
  · exact S.mesh_endpoint_checked ht 0 hc
  · exact S.mesh_endpoint_checked ht 1 hc
  · exact S.mesh_straddle_checked ht hc
  · exact S.mesh_between_checked ht hc

theorem Core.mesh_endpoint_checked (S : Core h c d f X Y Z P Q) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {l : MeshLabels} {sg : Bool} (r : Fin 2)
    (hc : endpointMeshOK tb l sg (8+r.val) = true) : AllHold (SFact.Holds V) (meshFacts l sg) :=
  S.lowerCore.mesh_endpoint_checked ht r hc

theorem Core.mesh_straddle_checked (S : Core h c d f X Y Z P Q) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {l : MeshLabels} {sg : Bool}
    (hc : straddleMeshOK tb l sg = true) : AllHold (SFact.Holds V) (meshFacts l sg) :=
  S.lowerCore.mesh_straddle_checked ht hc

theorem Core.mesh_between_checked (S : Core h c d f X Y Z P Q) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {l : MeshLabels} {sg : Bool}
    (hc : betweenMeshOK tb l sg = true) : AllHold (SFact.Holds V) (meshFacts l sg) :=
  S.lowerCore.mesh_between_checked ht hc

theorem Core.mesh_sound (S : Core h c d f X Y Z P Q) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {l : MeshLabels} {sg : Bool}
    (hc : meshOK tb l sg = true) : AllHold (SFact.Holds V) (meshFacts l sg) :=
  S.lowerCore.mesh_sound ht hc


end

end Heilbronn.Ten.OneCorner.Pentagon
