module

public import Heilbronn.Ten.Corners.U3ThreeSide.MixedPairs
public import Heilbronn.Ten.Corners.U3ThreeSide.Factors

/-!
# The rational box for the three/one model

The upper bounds follow from the distributed mesh. The retained lower
pair and the opposite-side clearance give the six remaining coordinate
bounds and the fifth quadratic factor.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.Corners.U3ThreeSide

open U3 ThreeCorners Nine.CornerFamilies

local notation "σ" => ((93 : ℝ) / 1000)

/-- A positive determinant of actual points is at least the threshold. -/
theorem positive_clearance {P : Fin 10 → Point} {x y z : Fin 7} (F : FanGeometry P x y z)
    (a b c : Fin 10) (h : 0 < sarea (P a) (P b) (P c)) :
    σ ≤ sarea (P a) (P b) (P c) := by
  have ab : a ≠ b := by
    rintro rfl
    rw [sarea_self₁₂] at h
    exact (lt_irrefl _ h)
  have bc : b ≠ c := by
    rintro rfl
    rw [sarea_self₂₃] at h
    exact (lt_irrefl _ h)
  have ac : a ≠ c := by
    rintro rfl
    rw [sarea_self₁₃] at h
    exact (lt_irrefl _ h)
  have hfloor := F.abs_area_floor a b c ab bc ac
  rwa [abs_of_pos h] at hfloor

private theorem face_margins {P : Fin 10 → Point} {x y z : Fin 7} (F : FanGeometry P x y z)
    (a b c i : Fin 10) (h : InTriangle (P i) (P a) (P b) (P c)) :
    σ ≤ sarea (P a) (P b) (P i) ∧
      sarea (P a) (P b) (P i) + 2 * σ ≤ sarea (P a) (P b) (P c) := by
  have h1 := positive_clearance F a b i h.1
  have h2 := positive_clearance F b c i h.2.1
  have h3 := positive_clearance F c a i h.2.2
  exact ⟨h1, by linarith only [h2, h3, sarea_add_sarea_add_sarea (P a) (P b) (P c) (P i)]⟩

/-- Coordinates and separation bounds of the upper mesh. -/
structure UpperBox (Y Z X : Point) : Prop where
  horizontalY : 279 / 1000 ≤ Y.1 ∧ Y.1 ≤ 157 / 250
  verticalY : 279 / 1000 ≤ 1 - Y.2 ∧ 1 - Y.2 ≤ 907 / 2000
  horizontalZ : 93 / 1000 ≤ Z.1 ∧ Z.1 ≤ 221 / 500
  verticalZ : 93 / 250 ≤ Z.2 ∧ Z.2 ≤ 907 / 1000
  horizontalX : 149 / 500 ≤ X.1 ∧ X.1 ≤ 157 / 250
  verticalX : 93 / 1000 ≤ 1 - X.2 ∧ 1 - X.2 ≤ 107 / 400
  yDiagonal : σ ≤ Y.2 - Y.1
  yzHorizontal : 2 * σ ≤ Y.1 - Z.1
  yxVertical : 2 * σ ≤ X.2 - Y.2
  yzDiagonal : 2 * σ ≤ (Z.2 - Z.1) - (Y.2 - Y.1)
  yxDiagonal : 2 * σ ≤ (X.2 - X.1) - (Y.2 - Y.1)

/-- The three/one comparison of Y's offsets and the distributed mesh
imply the first six coordinate bounds. -/
theorem upper_box {P : Fin 10 → Point} {x y z : Fin 7} (F : FanGeometry P x y z)
    (hoff : 1 - (P (freeIndex y)).2 ≤ (P (freeIndex y)).1) :
    UpperBox (P (freeIndex y)) (P (freeIndex z)) (P (freeIndex x)) := by
  let Y := P (freeIndex y)
  let Z := P (freeIndex z)
  let X := P (freeIndex x)
  have xyz := full_upper_mesh F
  have hZ := inTri_trans F.innerZ (inTri_rot (inTri_rot F.outerY))
  have hX := inTri_trans F.innerX (inTri_rot F.outerY)
  have hYZ : InTriangle Y (P 0) (P 2) Z := inside_ccw xyz.2.2.2.2.2.1 hZ.2.1
  have hYX : InTriangle Y (P 0) (P 2) X := inside_ccw xyz.2.2.2.1 hX.2.2
  have hAC (V : Point) : sarea (P 0) (P 2) V = V.2 - V.1 := by
    rw [F.anchorA, F.anchorC]; unfold sarea; ring
  have hBA (V : Point) : sarea (P 1) (P 0) V = V.1 := by
    rw [F.anchorB, F.anchorA]; unfold sarea; ring
  have hCB (V : Point) : sarea (P 2) (P 1) V = 1 - V.2 := by
    rw [F.anchorC, F.anchorB]; unfold sarea; ring
  have hBYX : sarea (P 1) Y X = (1 - Y.2) * X.1 - Y.1 * (1 - X.2) := by
    rw [F.anchorB]; unfold sarea; ring
  have bY := positive_clearance F 0 2 (freeIndex y) F.outerY.1
  change σ ≤ sarea (P 0) (P 2) Y at bY
  rw [hAC] at bY
  have bZ := face_margins F 1 0 (freeIndex y) (freeIndex z) F.innerZ
  have bX := face_margins F 2 1 (freeIndex y) (freeIndex x) F.innerX
  change (σ ≤ sarea (P 1) (P 0) Z) ∧
    sarea (P 1) (P 0) Z + 2 * σ ≤ sarea (P 1) (P 0) Y at bZ
  change (σ ≤ sarea (P 2) (P 1) X) ∧
    sarea (P 2) (P 1) X + 2 * σ ≤ sarea (P 2) (P 1) Y at bX
  rw [hBA, hBA] at bZ
  rw [hCB, hCB] at bX
  have dZ := (face_margins F 0 2 (freeIndex z) (freeIndex y) hYZ).2
  have dX := (face_margins F 0 2 (freeIndex x) (freeIndex y) hYX).2
  change sarea (P 0) (P 2) Y + 2 * σ ≤ sarea (P 0) (P 2) Z at dZ
  change sarea (P 0) (P 2) Y + 2 * σ ≤ sarea (P 0) (P 2) X at dX
  rw [hAC, hAC] at dZ dX
  have hiZ := positive_clearance F 2 1 (freeIndex z) hZ.2.2
  change σ ≤ sarea (P 2) (P 1) Z at hiZ
  rw [hCB] at hiZ
  have upH : 1 - Y.2 ≤ 907 / 2000 := by linarith only [bY, hoff]
  have loX : (149 / 500 : ℝ) ≤ X.1 := by
    have hby := positive_clearance F 1 (freeIndex y) (freeIndex x) F.innerX.2.1
    change σ ≤ sarea (P 1) Y X at hby
    rw [hBYX] at hby
    have hXoff := mul_le_mul_of_nonneg_right hoff
      (show 0 ≤ 1 - X.2 by linarith only [bX.1])
    have hm : σ ≤ (1 - Y.2) * (X.1 - (1 - X.2)) := by linarith only [hby, hXoff]
    have hY0 : 0 ≤ 1 - Y.2 := by linarith only [bX.1, bX.2]
    have hX0 : 0 ≤ X.1 - (1 - X.2) := by
      by_contra! hn
      linarith only [mul_nonpos_of_nonneg_of_nonpos hY0 hn.le, hm]
    linarith only [mul_le_mul_of_nonneg_right upH hX0, hm, bX.1]
  exact ⟨⟨by linarith only [bZ.1, bZ.2], by linarith only [bY, bX.1, bX.2]⟩,
    ⟨by linarith only [bX.1, bX.2], upH⟩,
    ⟨bZ.1, by linarith only [bY, bX.1, bX.2, bZ.2]⟩,
    ⟨by linarith only [bY, bZ.1, dZ], by linarith only [hiZ]⟩,
    ⟨loX, by linarith only [bY, bX.1, dX]⟩, ⟨bX.1, by linarith only [bX.2, upH]⟩,
    bY, by linarith only [bZ.2], by linarith only [bX.2], by linarith only [dZ],
    by linarith only [dX]⟩


/-- Coordinates and separation bounds of the three retained lower points. -/
structure LowerBox (L M R : Point) : Prop where
  horizontalL : 207 / 1000 ≤ L.1 ∧ L.1 ≤ 407 / 500
  verticalL : 57 / 500 ≤ L.2 ∧ L.2 ≤ 307 / 1000
  horizontalM : 79 / 200 ≤ M.1 ∧ M.1 ≤ 1
  verticalM : 51 / 500 ≤ M.2 ∧ M.2 ≤ 307 / 1000
  horizontalR : 69 / 100 ≤ R.1 ∧ R.1 ≤ 1
  verticalR : 163 / 1000 ≤ R.2 ∧ R.2 ≤ 907 / 1000
  gapLM : 2 * σ ≤ M.1 - L.1
  sumR : 287 / 250 ≤ R.1 + R.2
  fifthFactor : σ * (1 + M.2) ≤ L.2 * (M.1 - M.2)

/-- The retained-pair inequalities and the C-side ray provide the last
six coordinate bounds in the rational box. -/
theorem lower_box {P : Fin 10 → Point} {x y z p q c : Fin 7}
    (F : FanGeometry P x y z) (H : RetainedPair P y p q)
    (hc : c ∈ lowerC P y)
    (hoff : 1 - (P (freeIndex y)).2 ≤ (P (freeIndex y)).1) :
    LowerBox (P (freeIndex p)) (P (freeIndex q)) (P (freeIndex c)) := by
  let L := P (freeIndex p)
  let M := P (freeIndex q)
  let R := P (freeIndex c)
  let Y := P (freeIndex y)
  have U := upper_box F hoff
  have hL := F.square (freeIndex p)
  have hM := F.square (freeIndex q)
  have hR := F.square (freeIndex c)
  have hY := F.square (freeIndex y)
  have hsc := lower_clearances F H.p_side.1
  have hxM := (lower_clearances F H.q_side.1).1
  have hsqrt : (173 / 100 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hLd := lower_height_of_A_side F H.p_side
  have hMd := lower_height_of_A_side F H.q_side
  have hRd := right_width_of_C_side F hc
  unfold lowerAreaFloor at hLd hMd hRd
  have hLhi : L.2 ≤ 307 / 1000 := by linarith only [hLd, hsqrt]
  have hMhi : M.2 ≤ 307 / 1000 := by linarith only [hMd, hsqrt]
  have hRlo : 69 / 100 ≤ R.1 := by linarith only [hRd, hsqrt]
  have hMlo : 51 / 500 ≤ M.2 := by
    have h := mul_le_mul_of_nonneg_left
      (show M.1 - σ ≤ 1 - σ by linarith only [hM.2.1]) hM.2.2.1
    linarith only [h, H.q_gap]
  have hMxlo : 79 / 200 ≤ M.1 := by
    have h := mul_le_mul_of_nonneg_right hMhi
      (show 0 ≤ M.1 - σ by exact sub_nonneg.mpr hxM)
    linarith only [h, H.q_gap]
  have hDet : σ ≤ M.1 * L.2 - L.1 * M.2 := by
    have e : -sarea (0, 0) L M = M.1 * L.2 - L.1 * M.2 := by unfold sarea; ring
    have h := H.a_sign
    change σ ≤ -sarea (0, 0) L M at h
    exact e ▸ h
  have h5 : σ * (1 + M.2) ≤ L.2 * (M.1 - M.2) := by
    have h := mul_le_mul_of_nonneg_right (show L.2 + σ ≤ L.1 by linarith only [hsc.2]) hM.2.2.1
    linarith only [hDet, h]
  have hLlo : 57 / 500 ≤ L.2 := by
    have h1 := mul_le_mul_of_nonneg_left
      (show M.1 - M.2 ≤ 1 - 51 / 500 by linarith only [hM.2.1, hMlo]) hL.2.2.1
    linarith only [h1, hMlo, h5]
  have hgap : 2 * σ ≤ M.1 - L.1 := by
    have h := H.pair_order.atB
    change σ ≤ sarea (0, 1) L M at h
    have e : sarea (0, 1) L M = M.1 - L.1 - (M.1 * L.2 - L.1 * M.2) := by unfold sarea; ring
    rw [e] at h
    linarith only [h, hDet]
  have hRbot : 163 / 1000 ≤ R.2 := by
    have h := rightmost_orientation F H hc
    rw [F.anchorA] at h
    change σ ≤ sarea (0, 0) M R at h
    have e : sarea (0, 0) M R = M.1 * R.2 - R.1 * M.2 := by unfold sarea; ring
    rw [e] at h
    have hprod : (69 / 100) * (51 / 500) ≤ R.1 * M.2 :=
      mul_le_mul hRlo hMlo (by norm_num) hR.1
    linarith only [h, hprod, mul_le_mul_of_nonneg_right hM.2.1 hR.2.2.1]
  have hRtop : R.2 ≤ 907 / 1000 := by
    have hpos : 0 < sarea (P 2) (P 1) R := by
      rw [F.anchorB, F.anchorC]
      have h : R.2 < R.1 := hc.1
      simp [sarea]
      linarith only [h, hR.2.1]
    have h := positive_clearance F 2 1 (freeIndex c) hpos
    rw [F.anchorB, F.anchorC] at h
    have e : sarea (1, 1) (0, 1) R = 1 - R.2 := by unfold sarea; ring
    rw [e] at h
    linarith only [h]
  have hRight : 287 / 250 ≤ R.1 + R.2 := by
    have hBYR := positive_clearance F 1 (freeIndex y) (freeIndex c) hc.2
    rw [F.anchorB] at hBYR
    have e : sarea (0, 1) Y R = (1 - Y.2) * R.1 - Y.1 * (1 - R.2) := by unfold sarea; ring
    change σ ≤ sarea (0, 1) Y R at hBYR
    rw [e] at hBYR
    have hprod : σ ≤ Y.1 * (R.1 + R.2 - 1) := by
      linarith only [hBYR, mul_le_mul_of_nonneg_right hoff hR.1]
    have hn : 0 ≤ R.1 + R.2 - 1 := by
      by_contra! hn
      linarith only [hprod, mul_nonpos_of_nonneg_of_nonpos hY.1 hn.le]
    linarith only [hprod, mul_le_mul_of_nonneg_right U.horizontalY.2 hn]
  exact ⟨⟨by linarith only [hLlo, hsc.2], by linarith only [hgap, hM.2.1]⟩,
    ⟨hLlo, hLhi⟩, ⟨hMxlo, hM.2.1⟩, ⟨hMlo, hMhi⟩, ⟨hRlo, hR.2.1⟩,
    ⟨hRbot, hRtop⟩, hgap, hRight, h5⟩

end Heilbronn.Ten.Corners.U3ThreeSide
