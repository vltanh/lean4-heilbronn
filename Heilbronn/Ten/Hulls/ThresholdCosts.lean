module

public import Heilbronn.Ten.Hulls.TriangleOccupancy
public import Heilbronn.Ten.Hulls.QuadrilateralOccupancy
public import Heilbronn.Ten.Hulls.SquareQuadrilateralThree

/-! Rational triangle and quadrilateral costs at the working clearance. -/

@[expose] public section

noncomputable section

namespace Heilbronn.Ten.ThresholdCosts

open Nine.QuadrilateralHull (ConvexQuad InQuad quadArea)

local notation "t" => (93 / 2000 : ℝ)
local notation "s" => (93 / 1000 : ℝ)

theorem triangle_zero {A B C : Point} (hm : t ≤ minTriangleArea ![A,B,C]) :
    s ≤ |sarea A B C| := by
  have h : 2*t ≤ |sarea A B C| := two_le_abs (area_of_le_min hm 0 1 2)
  linarith only [h]

theorem triangle_one {A B C P : Point} (hP : InsideTriangle P A B C)
    (hm : t ≤ minTriangleArea ![A,B,C,P]) : 3*s ≤ |sarea A B C| := by
  have get (U V W : Point) (h : InTriangle P U V W) (hm : t ≤ minTriangleArea ![U,V,W,P]) :
      3*s ≤ |sarea U V W| := by
    have h₁ : 2*t ≤ sarea U V P := sarea_ge_of_le_min_of_pos (by norm_num) hm 0 1 3 h.1
    have h₂ : 2*t ≤ sarea V W P := sarea_ge_of_le_min_of_pos (by norm_num) hm 1 2 3 h.2.1
    have h₃ : 2*t ≤ sarea W U P := sarea_ge_of_le_min_of_pos (by norm_num) hm 2 0 3 h.2.2
    rw [abs_of_pos (inTri_pos h)]
    linarith only [h₁,h₂,h₃,sarea_add_sarea_add_sarea U V W P]
  rcases hP with hP | hP
  · exact get A B C hP hm
  · rw [← abs_neg (sarea A B C),← sarea_swap₂₃]
    exact get A C B hP (min_sub hm _ ![0,2,1,3] (by decide) (by decide)
      (fun i => by fin_cases i <;> rfl))

theorem triangle_two {A B C P Q : Point} (hP : InsideTriangle P A B C) (hQ : InsideTriangle Q A B C)
    (hm : t ≤ minTriangleArea ![A,B,C,P,Q]) : 694/1000 ≤ |sarea A B C| := by
  have h := twoInteriorPointLemma A B C P Q hP hQ t (by norm_num) hm
  rw [triangleArea_eq] at h
  have hr : (433/250 : ℝ) < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  linarith only [h,hr]

theorem triangle_three {A B C P Q R : Point}
    (hP : InsideTriangle P A B C) (hQ : InsideTriangle Q A B C) (hR : InsideTriangle R A B C)
    (hm : t ≤ minTriangleArea ![A,B,C,P,Q,R]) : 823/1000 ≤ |sarea A B C| := by
  have h := Nine.CornerFamilies.sixPointTriangularHullTheorem A B C P Q R hP hQ hR t hm
  rw [triangleArea_eq] at h
  have hr : (559/250 : ℝ) < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  linarith only [h,hr]

theorem quad_one {A B C D P : Point} (hP : InQuad P A B C D)
    (hm : t ≤ minTriangleArea ![A,B,C,D,P]) : 449/1000 ≤ 2*quadArea A B C D := by
  have h := QuadrilateralOccupancy.oneInteriorPoint (by norm_num : 0 < s) hP (by linarith only [hm])
  have hroot : (140/99 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  linarith only [h,hroot]

theorem quad_two {A B C D P Q : Point} (h : ConvexQuad A B C D)
    (hP : InQuad P A B C D) (hQ : InQuad Q A B C D)
    (hm : t ≤ minTriangleArea ![A,B,C,D,P,Q]) : 8*s ≤ 2*quadArea A B C D :=
  QuadrilateralOccupancy.twoInteriorPoints h ⟨hP.1.le,hP.2.1.le,hP.2.2.1.le,hP.2.2.2.le⟩
    ⟨hQ.1.le,hQ.2.1.le,hQ.2.2.1.le,hQ.2.2.2.le⟩ (by linarith only [hm])

theorem quad_three {A B C D P Q R : Point} (h : ConvexQuad A B C D)
    (hP : InQuad P A B C D) (hQ : InQuad Q A B C D) (hR : InQuad R A B C D)
    (hsq : ∀ i : Fin 7, (![A,B,C,D,P,Q,R] : Fin 7 → Point) i ∈ unitSquare)
    (hm : t ≤ minTriangleArea ![A,B,C,D,P,Q,R]) : 93/91 ≤ 2*quadArea A B C D :=
  (SquareQuadrilateralThree.area_gt h hP hQ hR hsq hm).le

end Heilbronn.Ten.ThresholdCosts
