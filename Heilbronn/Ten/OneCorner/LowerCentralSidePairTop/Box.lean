module

public import Heilbronn.Ten.OneCorner.LowerCentralSidePairTop.Setting
public import Heilbronn.Ten.OneCorner.CentralPairSidePairTop.ContactBounds
public import Heilbronn.Ten.OneCorner.LowerCentralThreeCaps.Intervals
public import Heilbronn.Ten.OneCorner.SidePairOppositeCentral.Box

/-! The side-pair contact bounds and the exact box for one lower point. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.LowerCentralSidePairTop

open IntervalCertificate
open TwoLowerSideTop (coordinates physicalPoint Endpoints)
open SidePairOppositeCentral (anchorSigns lower_extra_signs central_caps)

local notation "s" => (93/1000 : ℝ)
local notation "ρ" => (347/500 : ℝ)
local notation "a" => (897/1000 : ℝ)
local notation "b" => (157/250 : ℝ)
local notation "c₀" => (279/1000 : ℝ)
local notation "p₀" => (851/1000 : ℝ)
local notation "q₀" => (93/628 : ℝ)
local notation "q₁" => (367737/721000 : ℝ)

def boundsList : Box :=
  [(347/500,1),(279/1000,157/250),(347/500,897/1000),(93/1000,157/250),
    (93/1000,221/500),(93/628,221/314),(93/1000,907/1000),(93/628,907/1000),
    (851/1000,1),(93/628,367737/721000),(1699/3000,344/375),(33052/176625,1323053/2163000),
    (20243/51000,1),(361229/453500,1)]

def bounds : Endpoints := fun i => boundsList[i]?.getD (0,1)

section
variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "x" => coordinates h c d f Y Z P Q R
local notation "V" => physicalPoint x
local notation "O" => ((0,0) : Point)
local notation "H" => ((0,h) : Point)
local notation "C" => ((c,0) : Point)
local notation "D" => ((1,d) : Point)
local notation "F" => ((f,1) : Point)

theorem Core.lower_fan (S : Core h c d f Y Z P Q R) :
    s ≤ h*Y.1 ∧ s ≤ c*Y.2 ∧ s ≤ h*c-h*Y.1-c*Y.2 := by
  obtain ⟨hx,hy⟩ := S.toSideCore.legs 0
  have hCY : s ≤ sarea C H Y := S.toSideCore.area_floor 2 1 5 (positive := S.lowerY.2.1)
  refine ⟨hx,hy,?_⟩
  unfold sarea at hCY
  linarith only [hCY]

theorem Core.c_floor (S : Core h c d f Y Z P Q R) : c₀ ≤ c := by
  nlinarith only [S.lower_fan.1,S.lower_fan.2.1,S.lower_fan.2.2,
    mul_le_mul_of_nonneg_right S.anchors.2.2.1.le
      (S.anchors.2.2.2.1.trans_le S.anchors.2.2.2.2.1).le]

theorem Core.lower_sum (S : Core h c d f Y Z P Q R) : Y.1+Y.2 ≤ 1-s := by
  have hs : Y ∈ unitSquare := S.square 0
  have h₀ := S.anchors.1.trans_le S.anchors.2.1
  have hc₀ := S.anchors.2.2.2.1.trans_le S.anchors.2.2.2.2.1
  have hx := mul_le_mul_of_nonneg_right S.anchors.2.2.2.2.2.le (mul_nonneg h₀.le hs.1)
  have hy := mul_le_mul_of_nonneg_right S.anchors.2.2.1.le (mul_nonneg hc₀.le hs.2.2.1)
  have hU : h*c ≤ 1 := by
    nlinarith only [mul_le_mul_of_nonneg_left S.anchors.2.2.2.2.2.le h₀.le,S.anchors.2.2.1.le]
  have hm : s ≤ h*c*(1-Y.1-Y.2) := by nlinarith only [S.lower_fan.2.2,hx,hy]
  by_contra! h
  have hb : 1-Y.1-Y.2 < s := by linarith only [h]
  nlinarith only [hm,mul_lt_mul_of_pos_right hb (mul_pos h₀ hc₀),
    mul_le_mul_of_nonneg_left hU (show 0 ≤ s by norm_num)]

theorem Core.f_floor (S : Core h c d f Y Z P Q R) : s ≤ f := by
  have hO : 0 < sarea O F H := by
    rw [sarea_swap₂₃,neg_pos]
    exact (anchorSigns S.anchors).ohf
  have hh : s ≤ sarea O F H := S.toSideCore.area_floor 0 4 1 (positive := hO)
  unfold sarea at hh
  nlinarith only [hh,mul_le_mul_of_nonneg_left S.anchors.2.2.1.le S.anchors.2.2.2.1.le]

theorem Core.q_cap (S : Core h c d f Y Z P Q R) : P.2 ≤ q₁ := by
  have hP : P ∈ unitSquare := S.square 2
  have hc := S.anchors.2.2.2.2.2.le
  have hD := S.toSideCore.d_cap
  have py := (right_point_coordinates S.anchors hP S.rightP).1
  have hh := S.outerCost
  unfold sarea at hh
  have h₁ := mul_le_mul_of_nonneg_left (sub_le_sub_right hP.2.1 c) S.anchors.1.le
  have h₂ := mul_le_mul_of_nonneg_right hD.le (sub_nonneg.mpr hc)
  have h₃ := mul_le_mul_of_nonneg_right (sub_le_sub_left S.c_floor 1) (sub_nonneg.mpr (py.trans hD).le)
  nlinarith only [hh,h₁,h₂,h₃]

theorem Core.coordinates_lower (S : Core h c d f Y Z P Q R) (i : Fin 5) :
    s ≤ (![Y,Z,P,Q,R] i).1 ∧ q₀ ≤ (![Y,Z,P,Q,R] i).2 := by
  have hw := S.square i
  obtain ⟨hx,hy⟩ := S.toSideCore.legs i
  exact ⟨by nlinarith only [hx,mul_le_mul_of_nonneg_right S.anchors.2.2.1.le hw.1],
    by nlinarith only [hy,mul_le_mul_of_nonneg_right S.toSideCore.c_bounds.2.le hw.2.2.1]⟩

theorem Core.lower_upper (S : Core h c d f Y Z P Q R) : Y.1 ≤ 221/500 ∧ Y.2 ≤ 221/314 := by
  have hx : 2*s ≤ h*(c-Y.1) := by linarith only [S.lower_fan.2.1,S.lower_fan.2.2]
  have hy : 2*s ≤ c*(h-Y.2) := by linarith only [S.lower_fan.1,S.lower_fan.2.2]
  have hx₀ := (pos_of_mul_pos_right ((by norm_num : (0:ℝ) < 2*s).trans_le hx)
    (S.anchors.1.trans_le S.anchors.2.1).le).le
  have hy₀ := (pos_of_mul_pos_right ((by norm_num : (0:ℝ) < 2*s).trans_le hy)
    (S.anchors.2.2.2.1.trans_le S.anchors.2.2.2.2.1).le).le
  exact ⟨by nlinarith only [hx,mul_le_mul_of_nonneg_right S.anchors.2.2.1.le hx₀,S.toSideCore.c_bounds.2],
    by nlinarith only [hy,mul_le_mul_of_nonneg_right S.toSideCore.c_bounds.2.le hy₀,S.anchors.2.2.1]⟩

theorem Core.central_upper (S : Core h c d f Y Z P Q R) : Z.1 ≤ 907/1000 ∧ Z.2 ≤ 907/1000 := by
  have hm₁ := S.toSideCore.area_floor 2 3 6 (positive := S.centralZ.2.1)
  have hm₂ := S.toSideCore.area_floor 3 4 6 (positive := S.centralZ.2.2.1)
  have hm₃ := S.toSideCore.area_floor 4 1 6 (positive := S.centralZ.2.2.2)
  rw [sarea_swap₁₂] at hm₃
  simpa using central_caps S.anchors (S.square 1) hm₁ hm₂ hm₃

theorem Core.top_lower (S : Core h c d f Y Z P Q R) :
    (20243/51000 : ℝ) ≤ R.1 ∧ (361229/453500 : ℝ) ≤ R.2 := by
  have hR : R ∈ unitSquare := S.square 4
  have ⟨rx,ry⟩ := TopPair.top_position S.anchors hR S.topR
  obtain ⟨hx,hy,-⟩ := S.toSideCore.top_costs S.toSideCore.top_clearance
  have hX := mul_le_mul_of_nonneg_right (sub_le_sub_left S.dLarge.le 1) (sub_nonneg.mpr rx.le)
  have hY := mul_le_mul_of_nonneg_right (sub_le_sub_left S.f_floor 1) (sub_nonneg.mpr ry.le)
  exact ⟨by nlinarith only [hx,S.f_floor,hX],by nlinarith only [hy,S.dLarge,hY]⟩

set_option maxHeartbeats 1000000 in
theorem Core.base_box (S : Core h c d f Y Z P Q R) : Box.Holds boundsList x := by
  have hcMax := S.toSideCore.c_bounds.2.le
  have hdMax := S.toSideCore.d_cap.le
  have p := S.toSideCore.outer_bounds.1.le
  have q : q₀ ≤ P.2 := (S.coordinates_lower 2).2
  have P₀ : P ∈ unitSquare := S.square 2
  have R₀ : R ∈ unitSquare := S.square 4
  have af := S.toSideCore.pair_affine
  have xl : 1699/3000 ≤ Q.1 := by linarith only [af.xLow,S.c_floor,p]
  have xu : Q.1 ≤ 344/375 := by linarith only [af.xHigh,hcMax,P₀.2.1]
  have yl : 33052/176625 ≤ Q.2 := by linarith only [af.yLow,S.dLarge,q]
  have yu : Q.2 ≤ 1323053/2163000 := by linarith only [af.yHigh,hdMax,S.q_cap]
  intro i
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i
  all_goals norm_num [Box.lower,Box.upper,boundsList,coordinates]
  · exact ⟨S.dLarge.le.trans S.anchors.2.1,S.anchors.2.2.1.le⟩
  · exact ⟨S.c_floor,hcMax⟩
  · exact ⟨S.dLarge.le,hdMax⟩
  · exact ⟨S.f_floor,S.anchors.2.2.2.2.1.trans hcMax⟩
  · exact ⟨(S.coordinates_lower 0).1,S.lower_upper.1⟩
  · exact ⟨(S.coordinates_lower 0).2,S.lower_upper.2⟩
  · exact ⟨(S.coordinates_lower 1).1,S.central_upper.1⟩
  · exact ⟨(S.coordinates_lower 1).2,S.central_upper.2⟩
  · exact ⟨p,P₀.2.1⟩
  · exact ⟨q,S.q_cap⟩
  · exact ⟨xl,xu⟩
  · exact ⟨yl,yu⟩
  · exact ⟨S.top_lower.1,R₀.2.1⟩
  · exact ⟨S.top_lower.2,R₀.2.2.2⟩

end

end Heilbronn.Ten.OneCorner.LowerCentralSidePairTop
