module

public import Heilbronn.Ten.Corners.AdjacentCorners.OneThreeThree.Trace
public import Heilbronn.Ten.Hulls.ThresholdCosts

/-!
# The exact rational triangle costs used in the witness tables
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.OneThreeThree

open Nine.CornerFamilies

local notation "σ" => ((93 : ℝ) / 1000)
local notation "τ" => ((93 : ℝ) / 2000)

theorem occupied_two {A B C P Q : Point} (p : InsideTriangle P A B C) (q : InsideTriangle Q A B C)
    (floor : τ ≤ minTriangleArea ![A,B,C,P,Q]) :
    (933 / 125 : ℝ) * σ ≤ |sarea A B C| := by
  have h := twoInteriorPointLemma A B C P Q p q τ (by norm_num) floor
  rw [triangleArea_eq] at h
  have s : (433 / 250 : ℝ) < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  linarith only [h,s]

theorem occupied_three {A B C P Q R : Point}
    (p : InsideTriangle P A B C) (q : InsideTriangle Q A B C) (r : InsideTriangle R A B C)
    (floor : τ ≤ minTriangleArea ![A,B,C,P,Q,R]) :
    (4427 / 500 : ℝ) * σ ≤ |sarea A B C| := by
  have h := sixPointTriangularHullTheorem A B C P Q R p q r τ floor
  rw [triangleArea_eq] at h
  have s : (559 / 250 : ℝ) < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  linarith only [h,s]

end Heilbronn.Ten.AdjacentCorners.OneThreeThree
