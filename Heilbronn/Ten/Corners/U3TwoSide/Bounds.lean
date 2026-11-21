module

public import Heilbronn.Ten.Corners.U3TwoSide.Reduction
public import Heilbronn.Ten.Corners.U3TwoSide.Factors

/-!
# The rational box for the two/two split
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.Corners.U3TwoSide

open U3 ThreeCorners U3ThreeSide

local notation "σ" => ((93 : ℝ) / 1000)

structure ModelBounds (Y Z X L R S : Point) : Prop where
  horizontalY : 3 / 10 ≤ Y.1 ∧ Y.1 ≤ 241 / 500
  verticalY : 3 / 10 ≤ 1 - Y.2 ∧ 1 - Y.2 ≤ 241 / 500
  horizontalZ : σ ≤ Z.1 ∧ Z.1 ≤ 3 / 10
  verticalZ : 2 * σ ≤ Z.2 ∧ Z.2 ≤ 1 - σ
  horizontalX : σ ≤ X.1 ∧ X.1 ≤ 1 - 2 * σ
  verticalX : σ ≤ 1 - X.2 ∧ 1 - X.2 ≤ 3 / 10
  horizontalL : σ ≤ L.1 ∧ L.1 ≤ 1 - σ
  verticalL : 1 / 10 ≤ L.2 ∧ L.2 ≤ 31 / 100
  horizontalR : 22 / 25 ≤ R.1 ∧ R.1 ≤ 1
  verticalR : 0 ≤ R.2 ∧ R.2 ≤ 31 / 100
  horizontalS : 69 / 100 ≤ S.1 ∧ S.1 ≤ 1
  verticalS : σ ≤ S.2 ∧ S.2 ≤ 1 - σ
  offset : σ + (69 / 100) * Y.1 ≤ 1 - Y.2

/-- The C support height and Y's ray condition give the two/two box. -/
theorem model_bounds {P : Fin 10 → Point} {x y z p r s : Fin 7}
    (F : FanGeometry P x y z) (H : CSupport P x y r s) (hP : ASelection P y p r)
    (hoff : 1 - (P (freeIndex y)).2 ≤ (P (freeIndex y)).1) :
    ModelBounds (P (freeIndex y)) (P (freeIndex z)) (P (freeIndex x))
      (P (freeIndex p)) (P (freeIndex r)) (P (freeIndex s)) := by
  let Y := P (freeIndex y)
  let R := P (freeIndex r)
  let S := P (freeIndex s)
  let L := P (freeIndex p)
  let Z := P (freeIndex z)
  let X := P (freeIndex x)
  have U := upper_box F hoff
  have hr := F.square (freeIndex r)
  have hs := F.square (freeIndex s)
  have hy := F.square (freeIndex y)
  have hroot : (173 / 100 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hγ : (69 / 100 : ℝ) ≤ lowerAreaFloor := by unfold lowerAreaFloor; linarith only [hroot]
  have hRd := hγ.trans H.r_height
  have hSx := hγ.trans (right_width_of_C_side F H.s_side)
  have hRx := hγ.trans (right_width_of_C_side F H.r_side)
  have byr := positive_clearance F 1 (freeIndex y) (freeIndex r) H.r_side.2
  rw [F.anchorB] at byr
  change σ ≤ sarea (0, 1) Y R at byr
  have e : sarea (0, 1) Y R = (1 - Y.2) * R.1 - Y.1 * (1 - R.2) := by unfold sarea; ring
  rw [e] at byr
  have hwidth : σ + (69 / 100) * Y.1 ≤ (1 - Y.2) * R.1 := by
    linarith only [byr, mul_le_mul_of_nonneg_left hRd hy.1]
  have hOff : σ + (69 / 100) * Y.1 ≤ 1 - Y.2 := by
    have ht := mul_le_mul_of_nonneg_left hr.2.1 (sub_nonneg.mpr hy.2.2.2)
    linarith only [hwidth, ht]
  have hYh : 3 / 10 ≤ 1 - Y.2 := by linarith only [hOff, hoff]
  have hYu : Y.1 ≤ 241 / 500 := by linarith only [hOff, U.yDiagonal]
  have hLarge : 22 / 25 ≤ R.1 := by
    have hk : σ ≤ Y.1 * (R.1 - 69 / 100) := by
      linarith only [hwidth, mul_le_mul_of_nonneg_right hoff hr.1]
    linarith only [hk, mul_le_mul_of_nonneg_right hYu (sub_nonneg.mpr hRx)]
  have hLa := (lower_clearances F hP.side.1).1
  have hLg := (preceding_contact F H hP.side).2
  have hLh := lower_height_of_A_side F hP.side
  have hSgap := (c_pair_bounds F H).2
  have hSup : S.2 ≤ 1 - σ := by
    have hu := positive_clearance F 2 1 (freeIndex s) H.s_inside.1
    rw [F.anchorC, F.anchorB, show sarea (1, 1) (0, 1) S = 1 - S.2 by unfold sarea; ring] at hu
    linarith only [hu]
  exact ⟨⟨hYh.trans hoff, hYu⟩, ⟨hYh, hoff.trans hYu⟩,
    ⟨U.horizontalZ.1, by linarith only [U.yzHorizontal, hYu]⟩,
    ⟨by linarith only [U.verticalZ.1], by linarith only [U.verticalZ.2]⟩,
    ⟨by linarith only [U.horizontalX.1], by linarith only [U.horizontalX.2]⟩,
    ⟨U.verticalX.1, by linarith only [U.yxVertical, hYu, hoff]⟩,
    ⟨hLa, by linarith only [hLg, hr.2.1]⟩, ⟨hP.tall, by linarith only [hLh, hγ]⟩,
    ⟨hLarge, hr.2.1⟩, ⟨hr.2.2.1, by linarith only [hRd]⟩, ⟨hSx, hs.2.1⟩,
    ⟨by linarith only [hSgap, hr.2.2.1], hSup⟩, hOff⟩

end Heilbronn.Ten.Corners.U3TwoSide
