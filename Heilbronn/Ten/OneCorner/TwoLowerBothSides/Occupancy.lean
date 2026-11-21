module

public import Heilbronn.Ten.OneCorner.TwoLowerBothSides.Geometry
public import Heilbronn.Ten.OneCorner.Pentagon.FactorGeometry

/-! The actual occupants of the triangles and quadrilaterals used by the tables. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TwoLowerBothSides

open TwoLowerSideTop (coordinates physicalPoint)
open Pentagon (atLabels triangleCost quadCost σ areaTriangleOK areaQuadOK labelsOK_sound
  hasSign_sound triangleInside_sound quadConvex_sound quadInside_sound QuadLabels)
open Nine.QuadrilateralHull (ConvexQuad InQuad quadArea)
open Cover SignTrace

section
variable {h c d f : ℝ} {Y Z P Q R : Point} {m : Model}
local notation "V" => physicalPoint (coordinates h c d f Y Z P Q R)

theorem Core.selection_square (S : Core h c d f Y Z P Q R m) (labels : List ℕ)
    (hLt : ∀ j ∈ labels, j < 10) (i : Fin labels.length) :
    atLabels V labels i ∈ unitSquare :=
  S.toLowerFrame.square_physical ⟨labels.get i,hLt _ (List.get_mem _ _)⟩

/-- The four triangle costs used in the exact-pentagon proof. -/
theorem Core.triangle_cost (S : Core h c d f Y Z P Q R m) {a b c : ℕ} {ps : List ℕ}
    (hk : ps.length ≤ 3) (hLt : ∀ j ∈ a::b::c::ps, j < 10) (hnd : (a::b::c::ps).Nodup)
    (hinside : ∀ j ∈ ps, InsideTriangle (V j) (V a) (V b) (V c)) :
    (triangleCost ps.length : ℝ) ≤ |sarea (V a) (V b) (V c)| := by
  have hm := S.toLowerFrame.selection (a::b::c::ps) (by simp) hLt hnd
  rcases ps with _ | ⟨p,_ | ⟨q,_ | ⟨r,_ | ⟨j,js⟩⟩⟩⟩
  · have he : atLabels V [a,b,c] = ![V a,V b,V c] := by funext i; fin_cases i <;> rfl
    rw [he] at hm
    simpa [triangleCost,σ] using ThresholdCosts.triangle_zero hm
  · have he : atLabels V [a,b,c,p] = ![V a,V b,V c,V p] := by funext i; fin_cases i <;> rfl
    rw [he] at hm
    simpa [triangleCost,σ] using ThresholdCosts.triangle_one (hinside p (by simp)) hm
  · have he : atLabels V [a,b,c,p,q] = ![V a,V b,V c,V p,V q] := by funext i; fin_cases i <;> rfl
    rw [he] at hm
    simpa [triangleCost] using ThresholdCosts.triangle_two (hinside p (by simp)) (hinside q (by simp)) hm
  · have he : atLabels V [a,b,c,p,q,r] = ![V a,V b,V c,V p,V q,V r] := by funext i; fin_cases i <;> rfl
    rw [he] at hm
    simpa [triangleCost] using ThresholdCosts.triangle_three
      (hinside p (by simp)) (hinside q (by simp)) (hinside r (by simp)) hm
  · simp at hk; omega

/-- The seven-point square-specific quadrilateral theorem supplies the three-occupant cost. -/
theorem Core.quad_cost (S : Core h c d f Y Z P Q R m) {a b c d : ℕ} {ps : List ℕ}
    (hk : 1 ≤ ps.length ∧ ps.length ≤ 3)
    (hLt : ∀ j ∈ a::b::c::d::ps, j < 10) (hnd : (a::b::c::d::ps).Nodup)
    (hquad : ConvexQuad (V a) (V b) (V c) (V d))
    (hinside : ∀ j ∈ ps, InQuad (V j) (V a) (V b) (V c) (V d)) :
    (quadCost ps.length : ℝ) ≤ 2*quadArea (V a) (V b) (V c) (V d) := by
  have hm := S.toLowerFrame.selection (a::b::c::d::ps) (by simp) hLt hnd
  rcases ps with _ | ⟨p,_ | ⟨q,_ | ⟨r,_ | ⟨j,js⟩⟩⟩⟩
  · simp at hk
  · have he : atLabels V [a,b,c,d,p] = ![V a,V b,V c,V d,V p] := by funext i; fin_cases i <;> rfl
    rw [he] at hm
    simpa [quadCost] using ThresholdCosts.quad_one (hinside p (by simp)) hm
  · have he : atLabels V [a,b,c,d,p,q] = ![V a,V b,V c,V d,V p,V q] := by funext i; fin_cases i <;> rfl
    rw [he] at hm
    simpa [quadCost,σ] using ThresholdCosts.quad_two hquad (hinside p (by simp)) (hinside q (by simp)) hm
  · have he : atLabels V [a,b,c,d,p,q,r] = ![V a,V b,V c,V d,V p,V q,V r] := by funext i; fin_cases i <;> rfl
    rw [he] at hm
    have hsq := S.selection_square [a,b,c,d,p,q,r] hLt
    rw [he] at hsq
    simpa [quadCost] using ThresholdCosts.quad_three hquad
      (hinside p (by simp)) (hinside q (by simp)) (hinside r (by simp)) hsq hm
  · simp at hk; omega


theorem Core.triangle_checked (S : Core h c d f Y Z P Q R m) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {t : Bracket} {sg : Bool} {ps : List ℕ}
    (hf : areaTriangleOK tb t sg ps = true) :
    (triangleCost ps.length : ℝ) ≤ sgArea sg (t.eval V) := by
  rcases t with ⟨a,b,c⟩
  simp only [areaTriangleOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hf
  obtain ⟨⟨⟨hLab,hk⟩,hsg⟩,hIn⟩ := hf
  obtain ⟨hb,hn⟩ := labelsOK_sound hLab
  rw [sgArea_eq_abs (hasSign_sound ht hsg)]
  exact S.triangle_cost hk hb hn (fun j hj => triangleInside_sound ht (hIn j hj))

theorem Core.quad_checked (S : Core h c d f Y Z P Q R m) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {q : QuadLabels} {ps : List ℕ}
    (hf : areaQuadOK tb q true ps = true) :
    (quadCost ps.length : ℝ) ≤ 2*quadArea (V q.1) (V q.2.1) (V q.2.2.1) (V q.2.2.2) := by
  rcases q with ⟨a,b,c,d⟩
  simp only [areaQuadOK,ite_true,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hf
  obtain ⟨⟨⟨hLab,hk⟩,hq⟩,hIn⟩ := hf
  obtain ⟨hb,hn⟩ := labelsOK_sound hLab
  exact S.quad_cost hk hb hn (quadConvex_sound ht hq) (fun j hj => quadInside_sound ht (hIn j hj))

end

end Heilbronn.Ten.OneCorner.TwoLowerBothSides
