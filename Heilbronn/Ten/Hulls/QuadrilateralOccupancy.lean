module

public import Heilbronn.Nine.Hulls.QuadrilateralHull

/-!
# One or two points in a quadrilateral

The one-point bound from Section 3 of `n10/hand/U3_FOUR_ONE_SIDE.md`
uses the four fan triangles and the two diagonals through the interior
point. The two-point bound is the general quadrilateral theorem already
used in the nine-point proof.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.QuadrilateralOccupancy

open Heilbronn.Nine.QuadrilateralHull (ConvexQuad InQuad InClosedQuad quadArea)

/-- Four fan areas at least `s` have sum at least `2(1+√2)s` if the
difference between their products is at least `s²` in absolute value. -/
private theorem fan_sum {a b c d s : ℝ} (hs : 0 < s)
    (ha : s ≤ a) (hb : s ≤ b) (hc : s ≤ c) (hd : s ≤ d)
    (hprod : s^2 ≤ |a * c - b * d|) : 2 * (1 + Real.sqrt 2) * s ≤ a + b + c + d := by
  have ordered {x y z w : ℝ} (hx : s ≤ x) (hy : s ≤ y) (hz : s ≤ z) (hw : s ≤ w)
      (hgap : s^2 ≤ x * z - y * w) : 2 * (1 + Real.sqrt 2) * s ≤ x + y + z + w := by
    have hs₂ : s^2 ≤ y * w := by
      nlinarith only [mul_le_mul hy hw hs.le (hs.le.trans hy)]
    have hbig : 2 * s^2 ≤ x * z := by linarith only [hgap, hs₂]
    have hmean₁ : 2 * (Real.sqrt 2 * s) ≤ x + z := by
      have hsum : 0 ≤ x + z := by linarith only [hx, hz, hs]
      have hs' : (2 * (Real.sqrt 2 * s))^2 ≤ (x + z)^2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        nlinarith only [hbig, sq_nonneg (x - z)]
      exact le_of_sq_le_sq hs' hsum
    linarith only [hmean₁, hy, hw]
  rcases le_abs'.mp hprod with h | h
  · have := ordered hb ha hd hc (by linarith only [h])
    linarith
  · exact ordered ha hb hc hd h

/-- A convex quadrilateral with one further actual point has doubled area
at least `2(1+√2)s`, where `s` is a lower bound on the doubled least area. -/
theorem oneInteriorPoint {A B C D X : Point} {s : ℝ} (hs : 0 < s)
    (hX : InQuad X A B C D) (hmin : s / 2 ≤ minTriangleArea ![A, B, C, D, X]) :
    2 * (1 + Real.sqrt 2) * s ≤ 2 * quadArea A B C D := by
  have pos (i j : Fin 5) (hi : i ≠ 4) (hj : j ≠ 4) (hij : i ≠ j)
      (hsign : 0 ≤ sarea (![A, B, C, D, X] i) (![A, B, C, D, X] j) X) :
      s ≤ sarea (![A, B, C, D, X] i) (![A, B, C, D, X] j) X := by
    have h := two_mul_le_sarea_of_nonneg (show 0 < s / 2 by positivity) hsign
      (area_of_le_min hmin i j 4 hij hj hi)
    linarith only [h]
  have h₁ := pos 0 1 (by decide) (by decide) (by decide) hX.1.le
  have h₂ := pos 1 2 (by decide) (by decide) (by decide) hX.2.1.le
  have h₃ := pos 2 3 (by decide) (by decide) (by decide) hX.2.2.1.le
  have h₄ := pos 3 0 (by decide) (by decide) (by decide) hX.2.2.2.le
  change s ≤ sarea A B X at h₁
  change s ≤ sarea B C X at h₂
  change s ≤ sarea C D X at h₃
  change s ≤ sarea D A X at h₄
  have hAC := two_le_abs (area_of_le_min hmin 0 2 4)
  have hBD := two_le_abs (area_of_le_min hmin 1 3 4)
  change 2 * (s / 2) ≤ |sarea A C X| at hAC
  change 2 * (s / 2) ≤ |sarea B D X| at hBD
  have hsplit : sarea A B X * sarea C D X - sarea B C X * sarea D A X =
      sarea A C X * sarea B D X := by
    unfold sarea
    ring
  have hprod : s^2 ≤ |sarea A B X * sarea C D X - sarea B C X * sarea D A X| := by
    rw [hsplit, abs_mul]
    simpa only [pow_two] using mul_le_mul (show s ≤ |sarea A C X| by linarith only [hAC])
      (show s ≤ |sarea B D X| by linarith only [hBD]) hs.le (abs_nonneg _)
  have hsum := fan_sum hs h₁ h₂ h₃ h₄ hprod
  have he : 2 * quadArea A B C D =
      sarea A B X + sarea B C X + sarea C D X + sarea D A X := by
    unfold quadArea sarea
    ring
  rwa [he]

/-- Two further actual points in a convex quadrilateral require twice as
much area as in the four-triangle fan bound. -/
theorem twoInteriorPoints {A B C D O P : Point} {s : ℝ}
    (hq : ConvexQuad A B C D) (hO : InClosedQuad O A B C D) (hP : InClosedQuad P A B C D)
    (hmin : s / 2 ≤ minTriangleArea ![A, B, C, D, O, P]) :
    8 * s ≤ 2 * quadArea A B C D := by
  have h := Heilbronn.Nine.QuadrilateralHull.minTriangleArea_six_le_quadArea_div_eight hq hO hP
  linarith only [h, hmin]

end Heilbronn.Ten.QuadrilateralOccupancy
