module

public import Heilbronn.Ten.EightBoundary.BoundaryBounds
public import Heilbronn.Ten.EightBoundary.Tables.Factors
public import Heilbronn.Common.TwoInteriorPoints
public import Heilbronn.Ten.Hulls.QuadrilateralOccupancy
public import Heilbronn.Ten.Hulls.QuadrilateralSpread

/-!
# Geometric interpretation of the eight-contact factors

The certificate box uses the original contact coordinates. These lemmas
justify a factor from actual triangle areas, occupancies, or the proved
range bounds. The remaining task for a sign row is to supply the required
placement, signs, and branch-specific displacement bounds.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.EightBoundary.Tables

open Cert Cert.Expr
open Heilbronn.Nine.QuadrilateralHull (ConvexQuad InQuad quadArea)

/-- The original coordinates `a,b,c,d,e,f,g,h,x,y,u,v`. Indices beyond the
twelve used by the tables are set to the lower endpoint. -/
def literalCoordinates (a b c d e f g h : ℝ) (O P : Point) : ℕ → ℝ
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | 5 => f
  | 6 => g
  | 7 => h
  | 8 => O.1
  | 9 => O.2
  | 10 => P.1
  | 11 => P.2
  | i + 12 => low (i + 12)

section Coordinates

variable {a b c d e f g h : ℝ} {O P : Point}

local notation "X" => literalCoordinates a b c d e f g h O P
local notation "Q" => eightConfig a b c d e f g h O P
local notation "z" => unitCoordinates X

theorem literalCoordinates_mem (B : BoundaryBounds a b c d e f g h)
    (hmin : 93 / 2000 ≤ minTriangleArea Q)
    (hO : O ∈ unitSquare) (hP : P ∈ unitSquare) :
    ∀ i, (low i : ℝ) ≤ X i ∧ X i ≤ (high i : ℝ) := by
  have ha := B.offsets a (by simp [cornerOffsets])
  have hb := B.offsets b (by simp [cornerOffsets])
  have hc := B.offsets (1 - c) (by simp [cornerOffsets])
  have hd := B.offsets d (by simp [cornerOffsets])
  have he := B.offsets (1 - e) (by simp [cornerOffsets])
  have hf := B.offsets (1 - f) (by simp [cornerOffsets])
  have hg := B.offsets g (by simp [cornerOffsets])
  have hh := B.offsets (1 - h) (by simp [cornerOffsets])
  obtain ⟨Ox₀, Ox₁, Oy₀, Oy₁⟩ := interior_ranges B hmin 8 (by decide) hO
  obtain ⟨Px₀, Px₁, Py₀, Py₁⟩ := interior_ranges B hmin 9 (by decide) hP
  change 31 / 251 < O.1 at Ox₀
  change O.1 < 220 / 251 at Ox₁
  change 31 / 251 < O.2 at Oy₀
  change O.2 < 220 / 251 at Oy₁
  change 31 / 251 < P.1 at Px₀
  change P.1 < 220 / 251 at Px₁
  change 31 / 251 < P.2 at Py₀
  change P.2 < 220 / 251 at Py₁
  intro i
  by_cases hi : i < 12
  · interval_cases i <;> norm_num [low, high, ell, cap, literalCoordinates] <;>
      constructor <;> linarith only [ha.1, ha.2, hb.1, hb.2, hc.1, hc.2, hd.1, hd.2,
        he.1, he.2, hf.1, hf.2, hg.1, hg.2, hh.1, hh.2, Ox₀, Ox₁, Oy₀, Oy₁, Px₀, Px₁, Py₀, Py₁]
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 12 := ⟨i - 12, by omega⟩
    change (low (j + 12) : ℝ) ≤ low (j + 12) ∧ (low (j + 12) : ℝ) ≤ high (j + 12)
    exact ⟨le_rfl, by exact_mod_cast (low_lt_high (j + 12)).le⟩

private theorem eval_point (i : Fin 10) :
    ((point i).1.eval z, (point i).2.eval z) = Q i := by
  fin_cases i <;> simp [point, literalCoordinates, eightConfig]

@[simp]
theorem eval_tri (i j l : Fin 10) : (tri i j l).eval z = sarea (Q i) (Q j) (Q l) := by
  rw [tri, eval_esarea, eval_point, eval_point, eval_point]

/-- The affine factors through `L35` follow from the common boundary and
interior ranges, independently of the direction of the interior-point line. -/
theorem base_affineFactor_nonneg (B : BoundaryBounds a b c d e f g h)
    (hmin : 93 / 2000 ≤ minTriangleArea Q) (hO : O ∈ unitSquare) (hP : P ∈ unitSquare)
    (domain : Domain) (i : ℕ) (hi : i < 36) :
    0 ≤ (affineFactor domain i).eval z := by
  have hbox := literalCoordinates_mem B hmin hO hP
  have hl := B.spans (h - a) (by simp [sideSpans])
  have hj := B.spans (c - b) (by simp [sideSpans])
  have hr := B.spans (e - d) (by simp [sideSpans])
  have ht := B.spans (f - g) (by simp [sideSpans])
  obtain ⟨he, hh, hf, hc⟩ := B.overlap_rational
  by_cases h : i < 24
  · unfold affineFactor
    rw [ite_eq_left h]
    split
    · rw [eval_minus, eval_coord, eval_k]
      exact sub_nonneg.mpr (hbox _).1
    · rw [eval_minus, eval_coord, eval_k]
      exact sub_nonneg.mpr (hbox _).2
  · interval_cases i <;>
      norm_num [affineFactor, span, literalCoordinates] <;>
      linarith only [hl.1, hl.2, hj.1, hj.2, hr.1, hr.2, ht.1, ht.2, he, hh, hf, hc]

theorem triangleFactor_nonneg {i j l : Fin 10} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (hmin : 93 / 2000 ≤ minTriangleArea Q) (positive : Bool)
    (hsign : if positive then 0 ≤ sarea (Q i) (Q j) (Q l) else sarea (Q i) (Q j) (Q l) ≤ 0) :
    0 ≤ (triangleFactor positive i j l).eval z := by
  have harea := area_of_le_min hmin i j l hij hjl hil
  cases positive
  · simp only [Bool.false_eq_true, ↓reduceIte] at hsign
    simp only [triangleFactor, signed, Bool.false_eq_true, ↓reduceIte, eval_minus, eval_zero,
      eval_tri, eval_k]
    have h := sarea_le_of_nonpos (by norm_num) hsign harea
    norm_num [threshold]
    linarith only [h]
  · simp only [↓reduceIte] at hsign
    simp only [triangleFactor, signed, ↓reduceIte, eval_minus, eval_tri, eval_k]
    have h := two_mul_le_sarea_of_nonneg (by norm_num) hsign harea
    norm_num [threshold]
    linarith only [h]

theorem capFactor_nonneg {i j l : Fin 10} (h : sarea (Q i) (Q j) (Q l) ≤ 69 / 100) :
    0 ≤ (capFactor i j l).eval z := by
  simpa [capFactor, sub_nonneg] using h

theorem triangle_occupancyFactor_one_nonneg {i j l k : Fin 10}
    (hmin : (93 / 2000 : ℝ) ≤ minTriangleArea ![Q i, Q j, Q l, Q k])
    (hX : InTriangle (Q k) (Q i) (Q j) (Q l)) :
    0 ≤ (occupancyFactor [i.val, j.val, l.val] 1).eval z := by
  have h₁ := two_mul_le_sarea_of_nonneg (by norm_num) hX.1.le (area_of_le_min hmin 0 1 3)
  have h₂ := two_mul_le_sarea_of_nonneg (by norm_num) hX.2.1.le (area_of_le_min hmin 1 2 3)
  have h₃ := two_mul_le_sarea_of_nonneg (by norm_num) hX.2.2.le (area_of_le_min hmin 2 0 3)
  have e := sarea_add_sarea_add_sarea (Q i) (Q j) (Q l) (Q k)
  norm_num [occupancyFactor, hull, threshold]
  linarith only [h₁, h₂, h₃, e]

theorem triangle_occupancyFactor_two_nonneg {i j l k m : Fin 10}
    (hmin : (93 / 2000 : ℝ) ≤ minTriangleArea ![Q i, Q j, Q l, Q k, Q m])
    (hX : InTriangle (Q k) (Q i) (Q j) (Q l)) (hY : InTriangle (Q m) (Q i) (Q j) (Q l)) :
    0 ≤ (occupancyFactor [i.val, j.val, l.val] 2).eval z := by
  have h := two_ccw (by norm_num) hX hY hmin
  have hs : (69 / 40 : ℝ) < Real.sqrt 3 := by
    exact (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  norm_num [occupancyFactor, hull, threshold]
  linarith only [h, hs]

theorem quad_occupancyFactor_one_nonneg {i j l m k : Fin 10}
    (hmin : (93 / 2000 : ℝ) ≤ minTriangleArea ![Q i, Q j, Q l, Q m, Q k])
    (hX : InQuad (Q k) (Q i) (Q j) (Q l) (Q m)) :
    0 ≤ (occupancyFactor [i.val, j.val, l.val, m.val] 1).eval z := by
  have h := QuadrilateralOccupancy.oneInteriorPoint
    (show (0 : ℝ) < 93 / 1000 by norm_num) hX (by convert hmin using 1; norm_num)
  have hs : (7 / 5 : ℝ) < Real.sqrt 2 := by
    exact (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  norm_num [occupancyFactor, hull, threshold]
  unfold quadArea at h
  linarith only [h, hs]

theorem quad_occupancyFactor_two_nonneg {i j l m k n : Fin 10}
    (hmin : (93 / 2000 : ℝ) ≤ minTriangleArea ![Q i, Q j, Q l, Q m, Q k, Q n])
    (hq : ConvexQuad (Q i) (Q j) (Q l) (Q m))
    (hX : InQuad (Q k) (Q i) (Q j) (Q l) (Q m)) (hY : InQuad (Q n) (Q i) (Q j) (Q l) (Q m)) :
    0 ≤ (occupancyFactor [i.val, j.val, l.val, m.val] 2).eval z := by
  have h := QuadrilateralOccupancy.twoInteriorPoints (s := 93 / 1000) hq hX.closed hY.closed
    (by convert hmin using 1; norm_num)
  norm_num [occupancyFactor, hull, threshold]
  unfold quadArea at h
  linarith only [h]

theorem spreadFactor_nonneg_of_bound {a₀ b₀ c₀ d₀ i j : Fin 10} (positive : Bool)
    (multiplier : ℚ)
    (hbound : (multiplier : ℝ) * (93 / 1000) + |sarea (Q j) O P - sarea (Q i) O P| ≤
      2 * quadArea (Q a₀) (Q b₀) (Q c₀) (Q d₀)) :
    0 ≤ (spreadFactor [a₀.val, b₀.val, c₀.val, d₀.val] i j positive multiplier).eval z := by
  have evaluate (v : Fin 10) : (tri v 8 9).eval z = sarea (Q v) O P := eval_tri v 8 9
  unfold quadArea at hbound
  cases positive
  · norm_num [spreadFactor, hull, signed, threshold, evaluate, Rat.cast_mul]
    linarith only [hbound, neg_abs_le (sarea (Q j) O P - sarea (Q i) O P)]
  · norm_num [spreadFactor, hull, signed, threshold, evaluate, Rat.cast_mul]
    linarith only [hbound, le_abs_self (sarea (Q j) O P - sarea (Q i) O P)]

theorem spread_bd {A B C D O P : Point}
    (hq : ConvexQuad A B C D) (hO : InQuad O A B C D) (hP : InQuad P A B C D)
    (hx : sarea B D O * sarea B D P < 0) (hy : sarea A C O * sarea A C P < 0)
    (hmin : 93 / 2000 ≤ minTriangleArea ![A, B, C, D, O, P]) :
    (29 / 5) * (93 / 1000) + |sarea D O P - sarea B O P| ≤ 2 * quadArea A B C D := by
  have h := (QuadrilateralSpread.abs_diagonal_spread
    (show (0 : ℝ) < 93 / 1000 by norm_num) hq hO hP hx hy (by convert hmin using 1; norm_num)).1
  have hs : (7 / 5 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  linarith only [h, hs]

theorem spread_ac {A B C D O P : Point}
    (hq : ConvexQuad A B C D) (hO : InQuad O A B C D) (hP : InQuad P A B C D)
    (hx : sarea B D O * sarea B D P < 0) (hy : sarea A C O * sarea A C P < 0)
    (hmin : 93 / 2000 ≤ minTriangleArea ![A, B, C, D, O, P]) :
    (29 / 5) * (93 / 1000) + |sarea C O P - sarea A O P| ≤ 2 * quadArea A B C D := by
  let σ : Fin 6 → Fin 6 := ![1, 2, 3, 0, 4, 5]
  have hσ : Function.Injective σ := by decide
  have h' : 93 / 2000 ≤ minTriangleArea ![B, C, D, A, O, P] := by
    apply min_sub hmin _ σ (by decide) hσ
    intro i
    fin_cases i <;> rfl
  have h := spread_bd hq.rotate
    (show InQuad O B C D A from ⟨hO.2.1, hO.2.2.1, hO.2.2.2, hO.1⟩)
    (show InQuad P B C D A from ⟨hP.2.1, hP.2.2.1, hP.2.2.2, hP.1⟩)
    (by rw [sarea_swap₁₂ A C O, sarea_swap₁₂ A C P, neg_mul_neg]; exact hy) hx h'
  rwa [Heilbronn.Nine.QuadrilateralHull.quadArea_rotate, abs_sub_comm] at h

end Coordinates
end Heilbronn.Ten.EightBoundary.Tables
