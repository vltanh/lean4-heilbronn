module

public import Heilbronn.Ten.OneCorner.TwoLowerBothSides.Setting
import Heilbronn.Ten.OneCorner.SidePairOppositeCentral.InitialGeometry

/-! The two wing points, the lower fan, and their common oriented cuts. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TwoLowerBothSides

open TwoLowerSideTop (coordinates physicalPoint)
open Nine.SixBoundary (transpose sarea_transpose)
open Nine.QuadrilateralHull (InQuad)
open Pentagon (atLabels ray_trans in_upper_ray_right in_upper_ray_left)
open SidePairOppositeCentral (rightSigns leftSigns)

local notation "s" => (93/1000 : ℝ)
local notation "ρ" => (347/500 : ℝ)
local notation "B" => (22/25 : ℝ)
local notation "b₀" => (347/440 : ℝ)
local notation "a₀" => (93/880 : ℝ)
local notation "W₀" => (1471/2200 : ℝ)

section
variable {h c d f : ℝ} {Y Z P Q R : Point} {m : Model}
local notation "U" => (![Y,Z,P,Q,R] : Fin 5 → Point)
local notation "g" => coordinates h c d f Y Z P Q R
local notation "V" => physicalPoint g
local notation "O" => ((0,0) : Point)
local notation "H" => ((0,h) : Point)
local notation "C" => ((c,0) : Point)
local notation "D" => ((1,d) : Point)
local notation "F" => ((f,1) : Point)

theorem Core.right_support (S : Core h c d f Y Z P Q R m) : s ≤ d*c*(1-c) :=
  (right_cap_support S.anchors S.square S.clearance m.rightIndex S.rightCap).2.1

theorem Core.left_support (S : Core h c d f Y Z P Q R m) : s ≤ f*h*(1-h) :=
  (left_cap_support S.anchors S.square S.clearance m.leftIndex S.leftCap).2.1

theorem Core.anchor_box (S : Core h c d f Y Z P Q R m) : AnchorBox h c d f :=
  TwoLowerBothSides.anchor_box S.anchors S.toLowerFrame.lower_product S.right_support S.left_support

theorem Core.right_box (S : Core h c d f Y Z P Q R m) : RightBox c d (U m.rightIndex) :=
  TwoLowerBothSides.right_box S.anchors S.anchor_box S.square S.clearance m.rightIndex S.rightCap

theorem Core.left_box (S : Core h c d f Y Z P Q R m) : RightBox h f (transpose (U m.leftIndex)) :=
  TwoLowerBothSides.left_box S.anchors S.anchor_box S.square S.clearance m.leftIndex S.leftCap

theorem Core.central_box (S : Core h c d f Y Z P Q R m) : CentralBox (U m.centralIndex) :=
  TwoLowerBothSides.central_box S.anchors S.anchor_box S.square S.clearance S.toLowerFrame.lower_product m.centralIndex S.central

theorem Core.lower_box (S : Core h c d f Y Z P Q R m) :
    3*a₀ ≤ Y.1 ∧ Y.1 ≤ W₀ ∧ a₀ ≤ Y.2 ∧ Y.2 ≤ B-4*a₀ ∧
    a₀ ≤ Z.1 ∧ Z.1 ≤ B-4*a₀ ∧ a₀ ≤ Z.2 ∧ Z.2 ≤ W₀ := by
  have sl := S.toLowerFrame.lower_slacks
  have b := S.anchor_box
  have hH := S.anchors.1.trans_le S.anchors.2.1
  have hC := S.anchors.2.2.2.1.trans_le S.anchors.2.2.2.2.1
  have y : Y ∈ unitSquare := S.square 0
  have z : Z ∈ unitSquare := S.square 1
  have hi (t x k : ℝ) (ht : t ≤ B) (hx : 0 ≤ x) (hk : k*s ≤ t*x) : k*a₀ ≤ x := by
    nlinarith only [hk,mul_le_mul_of_nonneg_right ht hx]
  have lo (t q x k : ℝ) (ht : 0 < t) (ht' : t ≤ B) (hq : q ≤ B) (hk : 0 ≤ k)
      (h : k*s ≤ t*(q-x)) : x ≤ B-k*a₀ := by
    have hu := nonneg_of_mul_nonneg_right ((mul_nonneg hk (by norm_num : 0 ≤ s)).trans h) ht
    nlinarith only [h,mul_le_mul_of_nonneg_right ht' hu,hq]
  refine ⟨hi h Y.1 3 b.h_high.le y.1 sl.fan,
    (by linarith only [lo h c Y.1 2 hH b.h_high.le b.c_high.le (by norm_num) sl.roomYx]),
    (by simpa using hi c Y.2 1 b.c_high.le y.2.2.1 (by simpa using sl.Yy)),
    lo c h Y.2 4 hC b.c_high.le b.h_high.le (by norm_num) sl.roomYy,
    (by simpa using hi h Z.1 1 b.h_high.le z.1 (by simpa using sl.Zx)),
    lo h c Z.1 4 hH b.h_high.le b.c_high.le (by norm_num) (by nlinarith only [sl.roomYx,sl.ray_gap]),
    (by simpa using hi c Z.2 1 b.c_high.le z.2.2.1 (by simpa using sl.Zy)),
    (by linarith only [lo c h Z.2 2 hC b.c_high.le b.h_high.le (by norm_num) sl.roomZy])⟩

theorem Core.lower_sum (S : Core h c d f Y Z P Q R m) :
    Y.1+Y.2 ≤ B-a₀ ∧ Z.1+Z.2 ≤ B-a₀ := by
  have hb := S.anchor_box
  have make {T : Point} (hu : T ∈ unitSquare) (ht : s ≤ sarea C H T) : T.1+T.2 ≤ B-a₀ := by
    have e : B^2 - B*(T.1+T.2) ≥ s := by
      have hx := mul_nonneg (sub_nonneg.mpr hb.h_high.le) (sub_nonneg.mpr (show T.1 ≤ c by
        have hc := S.anchors.1.trans_le S.anchors.2.1
        have ht' := ht
        simp only [sarea] at ht'
        by_contra! hT
        nlinarith only [ht',mul_pos hc (sub_pos.mpr hT),
          mul_nonneg (S.anchors.2.2.2.1.trans_le S.anchors.2.2.2.2.1).le hu.2.2.1]))
      have hy := mul_nonneg (sub_nonneg.mpr hb.c_high.le) (sub_nonneg.mpr (show T.2 ≤ h by
        have hc := S.anchors.2.2.2.1.trans_le S.anchors.2.2.2.2.1
        have ht' := ht
        simp only [sarea] at ht'
        by_contra! hT
        nlinarith only [ht',mul_pos hc (sub_pos.mpr hT),mul_nonneg (S.anchors.1.trans_le S.anchors.2.1).le hu.1]))
      simp only [sarea] at ht
      nlinarith only [ht,hx,hy,mul_nonneg (sub_nonneg.mpr hb.h_high.le) (sub_nonneg.mpr hb.c_high.le)]
    linarith only [e]
  exact ⟨make (S.square 0) (signed_clearance S.clearance 1 4 5 (by decide) (by decide) (by decide) S.lowerY.2.1),
    make (S.square 1) (signed_clearance S.clearance 1 4 6 (by decide) (by decide) (by decide) S.lowerZ.2.1)⟩

theorem Core.side_line (S : Core h c d f Y Z P Q R m) :
    let Uₛ := U m.rightIndex
    let Uₜ := U m.leftIndex
    (0 < sarea O Uₛ Uₜ ∧ 0 < sarea Y Uₛ Uₜ ∧ 0 < sarea Z Uₛ Uₜ ∧
      sarea D Uₛ Uₜ < 0 ∧ sarea F Uₛ Uₜ < 0) := by
  dsimp only
  let A := U m.rightIndex
  let B' := U m.leftIndex
  have a := S.right_box
  have b := S.left_box
  have hA := S.square m.rightIndex
  have hB := S.square m.leftIndex
  have hf : f ≤ c := S.anchors.2.2.2.2.1
  have hd : d ≤ h := S.anchors.2.1
  have ax : c < A.1 := by linarith only [a.x_gap]
  have ay : A.2 < d := by linarith only [a.y_gap]
  have bx : B'.1 < f := by
    have he : s ≤ f-B'.1 := b.y_gap
    linarith only [he]
  have by' : h < B'.2 := by
    have he : s ≤ B'.2-h := b.x_gap
    linarith only [he]
  have hH : 0 < sarea H A B' := by
    simp only [sarea]
    nlinarith only [mul_pos ((S.anchors.2.2.2.1.trans_le hf).trans ax) (sub_pos.mpr by'),
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (ay.le.trans hd)) hB.1]
  have hC : 0 < sarea C A B' := by
    simp only [sarea]
    nlinarith only [mul_pos (sub_pos.mpr ax) ((S.anchors.1.trans_le hd).trans by'),
      mul_nonpos_of_nonneg_of_nonpos hA.2.2.1 (sub_nonpos.mpr (bx.le.trans hf))]
  have hO : 0 < sarea O A B' := by
    cases m
    · exact S.rayQR
    · exact S.rayPR
    · exact S.rayPQ
  have under {T : Point} (ht : InTriangle T O C H) : 0 < sarea T A B' := by
    rw [← sarea_cycle T A B']
    have g₁ : 0 < sarea A B' O := by rwa [sarea_cycle O A B']
    have g₂ : 0 < sarea A B' C := by rwa [sarea_cycle C A B']
    have g₃ : 0 < sarea A B' H := by rwa [sarea_cycle H A B']
    exact SignTrace.interpolate (sg := true) ht g₁.le g₂.le g₃.le (Or.inl g₁)
  refine ⟨hO,under S.lowerY,under S.lowerZ,?_,?_⟩
  · simp only [sarea]
    nlinarith only [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hA.2.1) (sub_nonneg.mpr (hd.trans by'.le)),
      mul_pos_of_neg_of_neg (sub_neg.mpr ay) (sub_neg.mpr (bx.trans
        (hf.trans_lt S.anchors.2.2.2.2.2)))]
  · simp only [sarea]
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hf.trans ax.le)) (sub_nonpos.mpr hB.2.2.2),
      mul_pos_of_neg_of_neg (sub_neg.mpr (ay.trans (hd.trans_lt S.anchors.2.2.1))) (sub_neg.mpr bx)]

theorem Core.wing_rays (S : Core h c d f Y Z P Q R m) :
    sarea O Z (U m.rightIndex) < 0 ∧ 0 < sarea O Y (U m.leftIndex) := by
  let A := U m.rightIndex
  let T := U m.leftIndex
  have ha := S.anchors
  have hb := S.anchor_box
  have hA := S.square m.rightIndex
  have hT := S.square m.leftIndex
  have hAC := (rightSigns ha hA S.rightCap).hc
  have hTC := (leftSigns ha hT S.leftCap).hc
  have hp := (coord_clearance ha S.square S.clearance 0).1
  have hq := (coord_clearance ha S.square S.clearance m.leftIndex).1
  have hY : 0 < Y.1 := pos_of_mul_pos_right ((by norm_num : 0 < s).trans_le hp)
    (ha.1.trans_le ha.2.1).le
  have hT₀ : 0 < T.1 := pos_of_mul_pos_right ((by norm_num : 0 < s).trans_le hq)
    (ha.1.trans_le ha.2.1).le
  have hZ := S.square 1
  have hor := S.fan.2.1
  have ea : V m.rightLabel = A := by cases m <;> rfl
  have et : V m.leftLabel = T := by cases m <;> rfl
  constructor
  · by_contra! hn
    have hne : sarea O Z A ≠ 0 := by
      rw [← ea]
      exact S.toLowerFrame.nonzero (i := 0) (j := 6) (k := m.rightLabel) (by decide) (by decide)
        (by cases m <;> decide) (by decide) (by cases m <;> decide) (by cases m <;> decide)
    have hzA := lt_of_le_of_ne hn hne.symm
    have hyA := ray_trans hY hZ.1 hA.1 hor hzA
    have h₁ := in_upper_ray_right ha S.lowerY hA hAC hyA
    have h₂ := in_upper_ray_right ha S.lowerZ hA hAC hzA
    have hm := S.toLowerFrame.selection [0,2,m.rightLabel,5,6] (by simp)
      (by cases m <;> decide) (by cases m <;> decide)
    have he : atLabels V [0,2,m.rightLabel,5,6] = ![O,C,A,Y,Z] := by
      funext i
      fin_cases i <;> first | rfl | exact ea
    rw [he] at hm
    have hc := ThresholdCosts.triangle_two (Or.inl h₁) (Or.inl h₂) hm
    rw [abs_of_pos (inTri_pos h₁)] at hc
    have hu := mul_le_mul hb.c_high.le S.right_box.y_high hA.2.2.1 (by norm_num : 0 ≤ B)
    simp only [sarea] at hc
    nlinarith only [hc,hu]
  · by_contra! hn
    have hne : sarea O Y T ≠ 0 := by
      rw [← et]
      exact S.toLowerFrame.nonzero (i := 0) (j := 5) (k := m.leftLabel) (by decide) (by decide)
        (by cases m <;> decide) (by decide) (by cases m <;> decide) (by cases m <;> decide)
    have hyT := lt_of_le_of_ne hn hne
    have hty : 0 < sarea O T Y := by rw [sarea_swap₂₃ O Y,neg_pos]; exact hyT
    have htz := ray_trans hT₀ hY.le hZ.1 hty hor
    have hzT : sarea O Z T < 0 := by rw [sarea_swap₂₃ O T,neg_lt_zero]; exact htz
    have h₁ := in_upper_ray_left ha S.lowerY hT hTC hyT
    have h₂ := in_upper_ray_left ha S.lowerZ hT hTC hzT
    have hm := S.toLowerFrame.selection [1,0,m.leftLabel,5,6] (by simp)
      (by cases m <;> decide) (by cases m <;> decide)
    have he : atLabels V [1,0,m.leftLabel,5,6] = ![H,O,T,Y,Z] := by
      funext i
      fin_cases i <;> first | rfl | exact et
    rw [he] at hm
    have hc := ThresholdCosts.triangle_two (Or.inl h₁) (Or.inl h₂) hm
    rw [abs_of_pos (inTri_pos h₁)] at hc
    have hu := mul_le_mul hb.h_high.le S.left_box.y_high hT.1 (by norm_num : 0 ≤ B)
    change h*T.1 ≤ B*(11/25) at hu
    simp only [sarea] at hc
    nlinarith only [hc,hu]

end

end Heilbronn.Ten.OneCorner.TwoLowerBothSides
