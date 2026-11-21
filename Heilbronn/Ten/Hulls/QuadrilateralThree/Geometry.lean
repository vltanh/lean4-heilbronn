module

public import Heilbronn.Ten.Hulls.QuadrilateralThree.Factors
public import Heilbronn.Ten.Hulls.QuadrilateralOccupancy
public import Heilbronn.Ten.Hulls.QuadrilateralSpread
public import Heilbronn.Ten.Hulls.ClusteredTriangle
public import Heilbronn.Common.Plane

/-! Geometric interpretations of the factors in the quadrilateral capacity proof. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.QuadrilateralThree

open Cert Cert.Expr
open Heilbronn.Nine.QuadrilateralHull (ConvexQuad InClosedQuad InQuad quadArea)
open Heilbronn.Nine.CornerFamilies (Distributed MeshLabelled)

/-- The four hull vertices followed by the three interior points. -/
def config (p : Pattern) (z : ℕ → ℝ) : Fin 7 → Point :=
  let coord := fun i => if negative p i then -z i else z i
  ![(-z 0, 0), (0, -z 1), (1 - z 0, 0), (0, 1 - z 1),
    (z 2, z 3), (coord 4, z 5), (coord 6, coord 7)]

/-- Clearance at least `σ` for all doubled triangle areas of the seven points. -/
def Clearance (P : Fin 7 → Point) (t : Threshold := .affine) : Prop :=
  t.half ≤ minTriangleArea P

@[simp] theorem eval_signed (sg : Bool) (e : Expr) (z : ℕ → ℝ) :
    (signed sg e).eval z = if sg then e.eval z else -e.eval z := by
  cases sg <;> simp [signed]

theorem eval_point (p : Pattern) (z : ℕ → ℝ) (i : Fin 7) (t : Threshold := .affine) :
    ((point p i t).1.eval (unitCoordinates p z t), (point p i t).2.eval (unitCoordinates p z t)) =
      config p z i := by
  fin_cases i <;> cases p <;> simp [point, config, negative]

@[simp] theorem eval_tri (p : Pattern) (z : ℕ → ℝ) (i j k : Fin 7) (t : Threshold := .affine) :
    (tri p i j k t).eval (unitCoordinates p z t) = sarea (config p z i) (config p z j) (config p z k) := by
  simp only [tri, eval_esarea, eval_point]

/-- The signed area expression at three literal data-file indices. -/
theorem eval_tri_at (p : Pattern) (z : ℕ → ℝ) (i j l : ℕ)
    (hi : i < 7) (hj : j < 7) (hl : l < 7) (t : Threshold := .affine) :
    (tri p i j l t).eval (unitCoordinates p z t) =
      sarea (config p z ⟨i, hi⟩) (config p z ⟨j, hj⟩) (config p z ⟨l, hl⟩) :=
  eval_tri p z ⟨i, hi⟩ ⟨j, hj⟩ ⟨l, hl⟩ t

theorem affine_box_nonneg {p : Pattern} {x : ℕ → ℝ} {t : Threshold}
    (h : ∀ i, (low p i t : ℝ) ≤ x i ∧ x i ≤ (high p i t : ℝ)) (i : ℕ) (hi : i < 16) :
    0 ≤ (affineFactor p i t).eval (unitCoordinates p x t) := by
  simp only [affineFactor, ite_eq_left hi]
  split
  · simpa using sub_nonneg.mpr (h (i / 2)).1
  · simpa using sub_nonneg.mpr (h (i / 2)).2

theorem clearance_abs {P : Fin 7 → Point} {t : Threshold} (h : Clearance P t) (i j k : Fin 7)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) : t.real ≤ |sarea (P i) (P j) (P k)| := by
  have harea := two_le_abs (area_of_le_min h i j k hij hjk hik)
  change 2 * t.half ≤ _ at harea
  rw [t.half_eq] at harea
  linarith only [harea]

theorem clearance_ne {P : Fin 7 → Point} {t : Threshold} (h : Clearance P t) (i j k : Fin 7)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) : sarea (P i) (P j) (P k) ≠ 0 := by
  have h₁ := clearance_abs h i j k hij hjk hik
  intro he
  rw [he, abs_zero] at h₁
  exact (not_le_of_gt t.real_pos) h₁

theorem signed_factor_nonneg {p : Pattern} {z : ℕ → ℝ} {t : Threshold} (h : Clearance (config p z) t)
    (i j k : Fin 7) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (sg : Bool)
    (hs : 0 < if sg then sarea (config p z i) (config p z j) (config p z k)
      else -sarea (config p z i) (config p z j) (config p z k)) :
    0 ≤ (triangleFactor p sg i j k t).eval (unitCoordinates p z t) := by
  have hclr := clearance_abs h i j k hij hjk hik
  cases sg
  · simp only [Bool.false_eq_true, ite_false, neg_pos] at hs
    rw [abs_of_neg hs] at hclr
    simpa [triangleFactor, σ] using sub_nonneg.mpr hclr
  · simp only [ite_true] at hs
    rw [abs_of_pos hs] at hclr
    simpa [triangleFactor, σ] using sub_nonneg.mpr hclr

/-- An interior point stays on a given closed side of a chord if its triangle does. -/
theorem chord_nonneg {L M A B C X : Point} (hX : InTriangle X A B C)
    (ha : 0 ≤ sarea L M A) (hb : 0 ≤ sarea L M B) (hc : 0 ≤ sarea L M C) :
    0 ≤ sarea L M X := by
  obtain ⟨a, b, c, ha₀, hb₀, hc₀, habc, rfl⟩ :=
    exists_bary_of_mem_convexHull (mem_convexHull_of_inTriangle hX)
  have he : sarea L M (a * A.1 + b * B.1 + c * C.1, a * A.2 + b * B.2 + c * C.2) =
      a * sarea L M A + b * sarea L M B + c * sarea L M C := by
    obtain rfl : a = 1 - b - c := by linarith
    unfold sarea
    ring
  rw [he]
  positivity

/-- One further point gives the cost `3σ` on the containing triangle. -/
theorem one_triangle_cost {n : ℕ} {P : Fin n → Point} {t : Threshold}
    (h : t.half ≤ minTriangleArea P)
    (i j k x : Fin n) (hinj : Function.Injective ![i, j, k, x])
    (hx : InTriangle (P x) (P i) (P j) (P k)) :
    3 * t.real ≤ sarea (P i) (P j) (P k) := by
  have hsub : t.half ≤ minTriangleArea ![P i, P j, P k, P x] :=
    min_sub h _ ![i, j, k, x] (by decide) hinj (by intro m; fin_cases m <;> rfl)
  have h₁ := two_mul_le_sarea_of_nonneg t.half_pos hx.1.le
    (area_of_le_min hsub 0 1 3 (by decide) (by decide) (by decide))
  have h₂ := two_mul_le_sarea_of_nonneg t.half_pos hx.2.1.le
    (area_of_le_min hsub 1 2 3 (by decide) (by decide) (by decide))
  have h₃ := two_mul_le_sarea_of_nonneg t.half_pos hx.2.2.le
    (area_of_le_min hsub 2 0 3 (by decide) (by decide) (by decide))
  rw [t.half_eq] at h₁ h₂ h₃
  linarith only [h₁, h₂, h₃, sarea_add_sarea_add_sarea (P i) (P j) (P k) (P x)]

/-- Two further points give the weakened rational cost `Kσ`. -/
theorem two_triangle_cost {n : ℕ} {P : Fin n → Point} {t : Threshold}
    (h : t.half ≤ minTriangleArea P)
    (i j k x y : Fin n) (hinj : Function.Injective ![i, j, k, x, y])
    (hx : InTriangle (P x) (P i) (P j) (P k)) (hy : InTriangle (P y) (P i) (P j) (P k)) :
    (149 / 20 : ℝ) * t.real ≤ sarea (P i) (P j) (P k) := by
  have hsub : t.half ≤ minTriangleArea ![P i, P j, P k, P x, P y] :=
    min_sub h _ ![i, j, k, x, y] (by decide) hinj (by intro m; fin_cases m <;> rfl)
  have ht := twoInteriorPointLemma _ _ _ _ _ (Or.inl hx) (Or.inl hy) _ t.half_pos hsub
  have hΔ := inTri_pos hx
  rw [triangleArea_eq, abs_of_pos hΔ] at ht
  have hs : (69 / 40 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  rw [t.half_eq] at ht
  have hk : (149 / 20 : ℝ) ≤ 4 + 2 * Real.sqrt 3 := by linarith only [hs]
  nlinarith only [ht, mul_le_mul_of_nonneg_right hk t.real_pos.le]

/-- Three further points give the weakened rational cost `Jσ`. -/
theorem three_triangle_cost {n : ℕ} {P : Fin n → Point} {t : Threshold}
    (h : t.half ≤ minTriangleArea P)
    (i j k x y z : Fin n) (hinj : Function.Injective ![i, j, k, x, y, z])
    (hx : InTriangle (P x) (P i) (P j) (P k)) (hy : InTriangle (P y) (P i) (P j) (P k))
    (hz : InTriangle (P z) (P i) (P j) (P k)) :
    (4427 / 500 : ℝ) * t.real ≤ sarea (P i) (P j) (P k) := by
  have hsub : t.half ≤ minTriangleArea ![P i, P j, P k, P x, P y, P z] :=
    min_sub h _ ![i, j, k, x, y, z] (by decide) hinj (by intro m; fin_cases m <;> rfl)
  have ht := Heilbronn.Nine.CornerFamilies.sixPointTriangularHullTheorem
      _ _ _ _ _ _ (Or.inl hx) (Or.inl hy) (Or.inl hz) _ hsub
  rw [triangleArea_eq, abs_of_pos (inTri_pos hx)] at ht
  have hs : (559 / 250 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  rw [t.half_eq] at ht
  have hk : (4427 / 500 : ℝ) ≤ (11 + 3 * Real.sqrt 5) / 2 := by linarith only [hs]
  nlinarith only [ht, mul_le_mul_of_nonneg_right hk t.real_pos.le]

/-- One further point in the quadrilateral gives the rational cost `(24/5)σ`. -/
theorem one_quad_cost {n : ℕ} {P : Fin n → Point} {t : Threshold}
    (h : t.half ≤ minTriangleArea P)
    (i j k l x : Fin n) (hinj : Function.Injective ![i, j, k, l, x])
    (hx : InQuad (P x) (P i) (P j) (P k) (P l)) :
    (24 / 5 : ℝ) * t.real ≤ sarea (P i) (P j) (P k) + sarea (P i) (P k) (P l) := by
  have hsub : t.half ≤ minTriangleArea ![P i, P j, P k, P l, P x] :=
    min_sub h
      _ ![i, j, k, l, x] (by decide) hinj (by intro m; fin_cases m <;> rfl)
  have ht := QuadrilateralOccupancy.oneInteriorPoint t.real_pos hx (by rwa [← t.half_eq])
  unfold quadArea at ht
  have hs : (7 / 5 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hk : (24 / 5 : ℝ) ≤ 2 * (1 + Real.sqrt 2) := by linarith only [hs]
  nlinarith only [ht, mul_le_mul_of_nonneg_right hk t.real_pos.le]

/-- Two further points in a convex quadrilateral give the cost `8σ`. -/
theorem two_quad_cost {n : ℕ} {P : Fin n → Point} {t : Threshold}
    (h : t.half ≤ minTriangleArea P)
    (i j k l x y : Fin n) (hinj : Function.Injective ![i, j, k, l, x, y])
    (hq : ConvexQuad (P i) (P j) (P k) (P l))
    (hx : InQuad (P x) (P i) (P j) (P k) (P l)) (hy : InQuad (P y) (P i) (P j) (P k) (P l)) :
    8 * t.real ≤ sarea (P i) (P j) (P k) + sarea (P i) (P k) (P l) := by
  have close {X : Point} (hX : InQuad X (P i) (P j) (P k) (P l)) :
      InClosedQuad X (P i) (P j) (P k) (P l) := ⟨hX.1.le, hX.2.1.le, hX.2.2.1.le, hX.2.2.2.le⟩
  have hsub : t.half ≤ minTriangleArea ![P i, P j, P k, P l, P x, P y] :=
    min_sub h _ ![i, j, k, l, x, y] (by decide) hinj (by intro m; fin_cases m <;> rfl)
  rw [t.half_eq] at hsub
  have ht := QuadrilateralOccupancy.twoInteriorPoints hq (close hx) (close hy) hsub
  unfold quadArea at ht
  linarith only [ht]

end Heilbronn.Ten.QuadrilateralThree
