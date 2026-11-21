module

public import Heilbronn.Ten.Corners.AdjacentCorners.TwoThreeTwo.Quadrilateral.Cuts
public import Heilbronn.Ten.Corners.AdjacentCorners.TwoThreeTwo.Quadrilateral.MeshBounds
public import Heilbronn.Ten.Corners.AdjacentCorners.TwoThreeTwo.Quadrilateral.Factors

/-!
# Bounds for both fixed rational boxes
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.TwoThreeTwo.Quadrilateral

open Nine.TypeII Nine.CornerFamilies

local notation "σ" => ((93 : ℝ) / 1000)
local notation "Kσ" => ((933 / 125 : ℝ) * σ)

def raw (F : Frame) : Fin 10 → ℝ :=
  ![F.b, F.l, F.P.1, F.P.2, F.X.1, F.X.2, F.Y.1, F.Y.2, F.Z.1, F.Z.2]

/-- A positive or negative realized sign, indexed by the catalogue bit. -/
def realizes (positive : Bool) (a : ℝ) : Prop := if positive then 0 < a else a < 0

theorem negative_box (F : Frame) (H : LeftBounds F) (G : QuadCuts F) (hz : sarea F.E ptC F.Z < 0) :
    ∀ i : Fin 10, (box false i).1 ≤ raw F i ∧ raw F i ≤ (box false i).2 := by
  have occ := F.two_inside 2 3 1 5 7 ((F.central_cut F.centralX).2 G.ecX)
    ((F.central_cut F.centralZ).2 hz) (by decide)
  change Kσ ≤ sarea F.E F.B ptC at occ
  have hb := mul_le_mul_of_nonneg_right F.bottom_half (sub_nonneg.mpr F.left_lt.le)
  have lLo : (24269 / 62500 : ℝ) ≤ F.l := by linarith only [occ, F.eBC, hb]
  have pLo : (152 / 1000 : ℝ) ≤ F.P.1 := by
    have h := mul_le_mul_of_nonneg_right (show (1 - F.l : ℝ) ≤ 1 - 24269 / 62500 by linarith only [lLo])
      F.P_square.1
    linarith only [H.dep, h]
  have M := F.mesh_coordinate_bounds
  have M' := F.mesh_bounds
  intro i
  fin_cases i <;> norm_num [box, raw]
  all_goals constructor <;> linarith only [H.b, H.l.2, lLo, pLo, H.p.2, H.y.1, H.y.2, F.bottom_half,
    M.1.1, M.1.2, M.2.1.1, M.2.1.2, M.2.2.1.1, M.2.2.1.2, M.2.2.2.1, M.2.2.2.2,
    M'.horizontalY.1, M'.horizontalY.2, M'.verticalY.1, M'.verticalY.2]

theorem positive_box (F : Frame) (H : LeftBounds F) (G : QuadCuts F) (hz : 0 < sarea F.E ptC F.Z) :
    ∀ i : Fin 10, (box true i).1 ≤ raw F i ∧ raw F i ≤ (box true i).2 := by
  let L : ℝ := 38231 / 125000
  have occ := F.two_inside 0 2 1 6 7 ((F.central_cut F.centralY).1 G.ecY)
    ((F.central_cut F.centralZ).1 hz) (by decide)
  change Kσ ≤ sarea ptD F.E ptC at occ
  have lHi : F.l ≤ L := by unfold L; linarith only [F.dEC, occ]
  have lq : F.l * (1 - F.l) ≤ L * (1 - L) := by
    have g := mul_nonneg (sub_nonneg.mpr lHi) (show 0 ≤ 1 - F.l - L by unfold L at *; linarith only [lHi])
    linarith only [g]
  have bLo : (438 / 1000 : ℝ) ≤ F.b := by
    have h := mul_le_mul_of_nonneg_left lq F.bottom_pos.le
    unfold L at h
    linarith only [H.product, h]
  have pHi : F.P.1 ≤ 196 / 1000 := by
    have h := mul_le_mul_of_nonneg_right lHi (sub_nonneg.mpr F.P_horizontal_lt.le)
    have h' := mul_le_mul_of_nonneg_left F.bottom_half (show 0 ≤ L by norm_num [L])
    unfold L at h h'
    linarith only [H.epb, h, h', mul_nonneg F.bottom_pos.le H.y.1]
  have yHi : F.P.2 ≤ 45 / 1000 := by
    have hy : 0 ≤ F.l - F.P.2 := by
      by_contra! h
      linarith only [H.epb, mul_neg_of_pos_of_neg F.bottom_pos h, mul_nonneg F.left_pos.le F.P_square.1]
    have h := mul_le_mul_of_nonneg_right F.bottom_half hy
    have p := mul_le_mul_of_nonneg_left (show 0 ≤ (754 / 1000 : ℝ) - (1 - 2 * F.P.1) by
      linarith only [H.p.1]) F.left_pos.le
    have j := mul_le_mul_of_nonneg_right lHi (show (0 : ℝ) ≤ 754 / 1000 by norm_num)
    unfold L at j
    linarith only [H.epb, h, p, j]
  have M := F.mesh_coordinate_bounds
  have M' := F.mesh_bounds
  unfold L at lHi
  intro i
  fin_cases i <;> norm_num [box, raw]
  all_goals constructor <;> linarith only [bLo, H.l.1, lHi, H.p.1, pHi, H.y.1, yHi, F.bottom_half,
    M.1.1, M.1.2, M.2.1.1, M.2.1.2, M.2.2.1.1, M.2.2.1.2, M.2.2.2.1, M.2.2.2.2,
    M'.horizontalY.1, M'.horizontalY.2, M'.verticalY.1, M'.verticalY.2]

theorem raw_bounds (F : Frame) (H : LeftBounds F) (G : QuadCuts F) (above : Bool)
    (hz : realizes above (sarea F.E ptC F.Z)) :
    ∀ i : Fin 10, (box above i).1 ≤ raw F i ∧ raw F i ≤ (box above i).2 := by
  cases above
  · exact negative_box F H G hz
  · exact positive_box F H G hz

end Heilbronn.Ten.AdjacentCorners.TwoThreeTwo.Quadrilateral
