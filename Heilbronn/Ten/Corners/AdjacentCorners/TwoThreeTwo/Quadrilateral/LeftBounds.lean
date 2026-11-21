module

public import Heilbronn.Ten.Corners.AdjacentCorners.TwoThreeTwo.TriangleBounds

/-!
# Scalar bounds for a quadrilateral left hull
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.TwoThreeTwo

open Nine.TypeII Nine.CornerFamilies

local notation "σ" => ((93 : ℝ) / 1000)

structure LeftBounds (F : Frame) : Prop where
  b : 4 * σ ≤ F.b
  l : (247 / 1000 : ℝ) ≤ F.l ∧ F.l ≤ 753 / 1000
  p : (123 / 1000 : ℝ) ≤ F.P.1 ∧ F.P.1 ≤ 377 / 1000
  y : 0 ≤ F.P.2 ∧ F.P.2 ≤ 138 / 1000
  dep : σ ≤ (1 - F.l) * F.P.1
  epb : σ ≤ F.l * (F.b - F.P.1) - F.b * F.P.2
  product : σ ≤ F.b * (F.l * (1 - F.l))

namespace Frame

variable (F : Frame)

theorem quadrilateral_left_bounds (h : Nine.QuadrilateralHull.ConvexQuad ptD F.E F.P F.B) :
    LeftBounds F := by
  let q := 1 - F.l
  let p := F.P.1
  let y := F.P.2
  have q₀ : 0 < q := sub_pos.mpr F.left_lt
  have dep := F.signed 0 2 4 F.dEP
  change σ ≤ sarea ptD F.E F.P at dep
  rw [show sarea ptD F.E F.P = q * p by unfold q p ptD E ptE sarea; ring] at dep
  have epb := F.signed 2 4 3 h.2.1
  change σ ≤ sarea F.E F.P F.B at epb
  rw [show sarea F.E F.P F.B = F.l * (F.b - p) - F.b * y by unfold p y E B ptB ptE sarea; ring] at epb
  have a := mul_le_mul_of_nonneg_right dep F.left_pos.le
  have c := mul_le_mul_of_nonneg_right epb q₀.le
  have good : σ ≤ F.b * (F.l * q) := by
    have g := mul_nonneg (mul_nonneg F.bottom_pos.le F.P_square.2.2.1) q₀.le
    change 0 ≤ F.b * y * q at g
    unfold q at a c g ⊢
    linarith only [a, c, g]
  have prod : 0 ≤ F.l * q := mul_nonneg F.left_pos.le q₀.le
  have lqU : F.l * q ≤ 1 / 4 := by
    unfold q
    linarith only [sq_nonneg (F.l - 1 / 2)]
  have bmin : 4 * σ ≤ F.b := by
    linarith only [good, mul_le_mul_of_nonneg_left lqU F.bottom_pos.le]
  have lqL : 2 * σ ≤ F.l * q := by
    linarith only [good, mul_le_mul_of_nonneg_right F.bottom_half prod]
  have cut (a : ℝ) (ha : 0 ≤ a) (h : 2 * σ ≤ a * (1 - a)) : (247 / 1000 : ℝ) ≤ a := by
    by_contra! hn
    have e := mul_nonneg (sub_nonneg.mpr hn.le) (show 0 ≤ 1 - (247 / 1000 : ℝ) - a by linarith only [hn])
    linarith only [e, h]
  have lLo := cut F.l F.left_pos.le lqL
  have lHi : F.l ≤ 753 / 1000 := by
    have h : 2 * σ ≤ q * (1 - q) := by unfold q at *; linarith only [lqL]
    have h' := cut q q₀.le h
    unfold q at h'
    linarith only [h']
  have pLo : (123 / 1000 : ℝ) ≤ p := by
    have a := mul_le_mul_of_nonneg_right (show q ≤ (753 / 1000 : ℝ) by unfold q; linarith only [lLo])
      (show 0 ≤ p from F.P_square.1)
    linarith only [a, dep]
  have pHi : p ≤ 377 / 1000 := by
    have d := mul_le_mul_of_nonneg_right lHi (sub_nonneg.mpr F.P_horizontal_lt.le)
    change F.l * (F.b - p) ≤ _ at d
    have g := mul_nonneg F.bottom_pos.le (show 0 ≤ y from F.P_square.2.2.1)
    linarith only [d, epb, F.bottom_half, g]
  have yHi : y ≤ 138 / 1000 := by
    have ht : σ ≤ F.b * (q * (F.l - y)) := by
      unfold q at a c ⊢
      linarith only [a, c]
    have hPos : 0 ≤ q * (F.l - y) := by
      by_contra! hn
      linarith only [ht, mul_neg_of_pos_of_neg F.bottom_pos hn]
    have hLo := mul_le_mul_of_nonneg_right F.bottom_half hPos
    by_contra! hn
    have hU := mul_lt_mul_of_pos_left (show F.l - y < 862 / 1000 - q by unfold q; linarith only [hn]) q₀
    linarith only [ht, hLo, hU, sq_nonneg (q - 431 / 1000)]
  exact ⟨bmin, ⟨lLo, lHi⟩, ⟨pLo,pHi⟩, ⟨F.P_square.2.2.1, yHi⟩, dep, epb, good⟩

/-- The actual quadrilateral EPBC has doubled area below one. -/
theorem EPBC_area_bound (H : LeftBounds F) :
    sarea F.E F.P F.B + sarea F.E F.B ptC ≤ 993 / 1000 := by
  let p := F.P.1
  have hp : 0 < p := by linarith only [H.p.1]
  have hp₁ : p ≤ 1 := F.P_square.2.1
  have e : sarea F.E F.P F.B + sarea F.E F.B ptC =
      F.b + F.l * (1 - p) - F.b * F.P.2 := by unfold E B ptE ptB ptC p sarea; ring
  have hl : F.l ≤ 1 - σ / p := by rw [le_sub_comm, div_le_iff₀ hp]; exact H.dep
  have ha := mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr hp₁)
  have hr : σ / p * p = σ := div_mul_cancel₀ _ hp.ne'
  have hpq : (6 / 10 : ℝ) ≤ p + σ / p := by
    rw [← sub_nonneg]
    apply nonneg_of_mul_nonneg_right _ hp
    linarith only [hr, sq_nonneg (p - 3 / 10)]
  linarith only [e, ha, hpq, hr, F.bottom_half, mul_nonneg F.bottom_pos.le F.P_square.2.2.1]

theorem BCP_area_bound (H : LeftBounds F) : sarea F.B ptC F.P ≤ 446 / 1000 := by
  have e : sarea F.B ptC F.P = F.P.2 + F.b * (1 - F.P.2) - F.P.1 := by unfold B ptB ptC sarea; ring
  have a := mul_le_mul_of_nonneg_right F.bottom_half (sub_nonneg.mpr F.P_square.2.2.2)
  linarith only [e, a, H.y.2, H.p.1]

end Frame

end Heilbronn.Ten.AdjacentCorners.TwoThreeTwo
