module

public import Heilbronn.Ten.OneCorner.TwoLowerSideTop.Geometry
public import Heilbronn.Ten.OneCorner.Pentagon.Occupancy
import Heilbronn.Ten.OneCorner.SidePairOppositeCentral.InitialGeometry

/-! Initial sign consequences of the lower fan and the three upper placements. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TwoLowerSideTop

open Nine.SixBoundary (transpose sarea_transpose)
open Nine.CornerFamilies (inTri_rot)
open Pentagon (atLabels ray_trans lower_upper_signs)
open SidePairOppositeCentral (anchorSigns lower_extra_signs leftSigns)
open ThreeLowerSide (right_edges right_through_y left_as_right)
open ThreeLowerTwoTop (top_edges top_through_y)

local notation "s" => (93/1000 : ℝ)

section
variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "U" => (![Y,Z,P,Q,R] : Fin 5 → Point)
local notation "g" => coordinates h c d f Y Z P Q R
local notation "V" => physicalPoint g
local notation "O" => ((0,0) : Point)
local notation "H" => ((0,h) : Point)
local notation "C" => ((c,0) : Point)
local notation "D" => ((1,d) : Point)
local notation "F" => ((f,1) : Point)

theorem LowerFrame.selection (S : LowerFrame h c d f Y Z P Q R) (labels : List ℕ)
    (hsize : 3 ≤ labels.length) (hLt : ∀ j ∈ labels, j < 10) (hnd : labels.Nodup) :
    93/2000 ≤ minTriangleArea (atLabels V labels) := by
  let sel (i : Fin labels.length) : Fin 10 := ⟨labels.get i,hLt _ (List.get_mem _ _)⟩
  have hsel : Function.Injective sel := fun _ _ he => hnd.injective_get (congrArg Fin.val he)
  exact min_sub S.min_physical _ sel hsize hsel (fun _ => rfl)

theorem LowerFrame.corner_legs (S : LowerFrame h c d f Y Z P Q R) (i : Fin 5) :
    sarea O H (U i) < 0 ∧ 0 < sarea O C (U i) := by
  have ⟨a,b⟩ := coord_clearance S.anchors S.square S.clearance i
  simp only [sarea]
  constructor <;> linarith only [a,b]

theorem Frame.selection {side : Bool} (S : Frame h c d f Y Z P Q R side) (labels : List ℕ)
    (hsize : 3 ≤ labels.length) (hLt : ∀ j ∈ labels, j < 10) (hnd : labels.Nodup) :
    93/2000 ≤ minTriangleArea (atLabels V labels) :=
  S.toLowerFrame.selection labels hsize hLt hnd

theorem Frame.corner_legs {side : Bool} (S : Frame h c d f Y Z P Q R side) (i : Fin 5) :
    sarea O H (U i) < 0 ∧ 0 < sarea O C (U i) :=
  S.toLowerFrame.corner_legs i

theorem Frame.diagonal_rays {side : Bool} (S : Frame h c d f Y Z P Q R side)
    (hd : d < 694/1000) (hf : f < 694/1000) :
    0 < sarea O D Z ∧ sarea O F Y < 0 := by
  have hA := S.anchors
  have ⟨hy,hy'⟩ := S.corner_legs 0
  have ⟨hz,hz'⟩ := S.corner_legs 1
  have hr := S.fan.2.1
  have hx : 0 < Y.1 := by
    have hp : 0 < h*Y.1 := by simpa [sarea] using S.lowerY.2.2
    exact pos_of_mul_pos_right hp (hA.1.trans_le hA.2.1).le
  have hypos : 0 < Z.1 := by
    have hp : 0 < h*Z.1 := by simpa [sarea] using S.lowerZ.2.2
    exact pos_of_mul_pos_right hp (hA.1.trans_le hA.2.1).le
  have hcd {T : Point} (ht : InTriangle T O C H) : 0 < sarea C D T := (lower_extra_signs hA ht).2.2.1
  have hhf {T : Point} (ht : InTriangle T O C H) : 0 < sarea F H T := by
    rw [sarea_swap₁₂ H F T,neg_pos]
    exact (lower_extra_signs hA ht).2.1
  constructor
  · by_contra! hneg
    have hn : sarea O D Z ≠ 0 := S.nonzero (i := 0) (j := 3) (k := 6) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
    have hdz : sarea O D Z < 0 := lt_of_le_of_ne hneg hn
    have hzd : 0 < sarea O Z D := by rw [sarea_swap₂₃ O D Z,neg_pos]; exact hdz
    have hyd := ray_trans hx hypos.le (by norm_num : 0 ≤ D.1) hr hzd
    have YI : InTriangle Y O C D := ⟨hy',hcd S.lowerY,by rw [sarea_cycle Y D O,sarea_cycle O Y D]; exact hyd⟩
    have ZI : InTriangle Z O C D := ⟨hz',hcd S.lowerZ,by rw [sarea_cycle Z D O,sarea_cycle O Z D]; exact hzd⟩
    have hm := S.selection [0,2,3,5,6] (by decide) (by decide) (by decide)
    have he : atLabels V [0,2,3,5,6] = ![O,C,D,Y,Z] := by funext i; fin_cases i <;> rfl
    rw [he] at hm
    have h := ThresholdCosts.triangle_two (Or.inl YI) (Or.inl ZI) hm
    rw [abs_of_pos (inTri_pos YI)] at h
    simp only [sarea] at h
    nlinarith only [h,hd,mul_nonneg hA.1.le (sub_nonneg.mpr hA.2.2.2.2.2.le)]
  · by_contra! hneg
    have hn : sarea O F Y ≠ 0 := S.nonzero (i := 0) (j := 4) (k := 5) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
    have hfy : 0 < sarea O F Y := lt_of_le_of_ne hneg (Ne.symm hn)
    have hfz := ray_trans hA.2.2.2.1 hx.le hypos.le hfy hr
    have YI : InTriangle Y H O F := ⟨by rw [sarea_swap₁₂ O H Y,neg_pos]; exact hy,hfy,hhf S.lowerY⟩
    have ZI : InTriangle Z H O F := ⟨by rw [sarea_swap₁₂ O H Z,neg_pos]; exact hz,hfz,hhf S.lowerZ⟩
    have hm := S.selection [1,0,4,5,6] (by decide) (by decide) (by decide)
    have he : atLabels V [1,0,4,5,6] = ![H,O,F,Y,Z] := by funext i; fin_cases i <;> rfl
    rw [he] at hm
    have h := ThresholdCosts.triangle_two (Or.inl YI) (Or.inl ZI) hm
    rw [abs_of_pos (inTri_pos YI)] at h
    simp only [sarea] at h
    nlinarith only [h,hf,mul_nonneg hA.2.2.2.1.le (sub_nonneg.mpr hA.2.2.1.le)]

theorem left_through_lower {T L : Point} (ha : C1Anchors h c d f) (hl : InTriangle L O C H)
    (hs : T ∈ unitSquare) (hI : InCell h c d f T .left) :
    sarea F L T < 0 ∧ sarea D L T < 0 := by
  have hl' : InTriangle (transpose L) O (h,0) (0,c) :=
    inCell_transpose (k := .lower) (d := d) (f := f) hl
  have ⟨hF,hD⟩ := right_through_y (anchors_transpose ha) hl' (unitSquare_transpose hs) (left_as_right ha hs hI)
  change 0 < sarea (transpose D) (transpose L) (transpose T) at hF
  change 0 < sarea (transpose F) (transpose L) (transpose T) at hD
  rw [sarea_transpose,neg_pos] at hF hD
  exact ⟨hD,hF⟩

theorem Frame.left_top_negative (S : Frame h c d f Y Z P Q R false) :
    sarea F P R < 0 ∧ sarea F Q R < 0 := by
  let T : Fin 5 → Point := transpose ∘ U
  have hm : 93/2000 ≤ minTriangleArea (config c h f d T) := by
    dsimp only [T]
    rw [minTriangleArea_transpose]
    exact S.clearance
  obtain ⟨hp,hq,hr⟩ := S.caps
  have hA := anchors_transpose S.anchors
  have hs := fun i => unitSquare_transpose (S.square i)
  have h₁ := top_side_signed hA hs hm (p := 4) (q := 2)
    (inCell_transpose (k := .left) hr) (inCell_transpose (k := .top) hp)
  have h₂ := top_side_signed hA hs hm (p := 4) (q := 3)
    (inCell_transpose (k := .left) hr) (inCell_transpose (k := .top) hq)
  change s ≤ -sarea (transpose F) (transpose R) (transpose P) at h₁
  change s ≤ -sarea (transpose F) (transpose R) (transpose Q) at h₂
  simp only [sarea_transpose,neg_neg] at h₁ h₂
  rw [sarea_swap₂₃ F P R] at h₁
  rw [sarea_swap₂₃ F Q R] at h₂
  constructor <;> linarith only [h₁,h₂]

end

end Heilbronn.Ten.OneCorner.TwoLowerSideTop
