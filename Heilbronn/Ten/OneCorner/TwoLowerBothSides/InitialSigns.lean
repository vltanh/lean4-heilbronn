module

public import Heilbronn.Ten.OneCorner.TwoLowerBothSides.Geometry
public import Heilbronn.Ten.OneCorner.TwoLowerBothSides.CaseData
import Heilbronn.Ten.OneCorner.SidePairOppositeCentral.InitialGeometry

/-! Initial signs for the three permitted angular orders. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TwoLowerBothSides

open Cover SignTrace
open Pentagon (lower_upper_signs)
open TwoLowerSideTop (coordinates physicalPoint left_through_lower)
open SidePairOppositeCentral (anchorSigns lower_extra_signs leftSigns)
open ThreeLowerSide (right_edges right_through_y)
open Nine.QuadrilateralHull (InQuad)

section
variable {h c d f : ℝ} {Y Z P Q R : Point}

local notation "g" => coordinates h c d f Y Z P Q R
local notation "V" => physicalPoint g
local notation "H" => ((0,h) : Point)

theorem Core.initial_URL (S : Core h c d f Y Z P Q R .URL) :
    AllHold (SFact.Holds V) (initial .URL) := by
  have a := anchorSigns S.anchors
  have y := lower_extra_signs S.anchors S.lowerY
  have z := lower_extra_signs S.anchors S.lowerZ
  have hHYZ : sarea H Y Z < 0 := by
    rw [sarea_swap₁₂ Y H Z,neg_lt_zero]
    exact S.fan.2.2
  have ⟨_,ys, zs,ds,fs⟩ := S.side_line
  have ⟨hzs,hyt⟩ := S.wing_rays
  have hP : InQuad P H (c,0) (1,d) (f,1) := S.central
  have hHF : sarea H (f,1) P < 0 := by
    rw [sarea_swap₁₂ (f,1) H,neg_lt_zero]
    exact hP.2.2.2
  have sqP : P ∈ unitSquare := S.square 2
  have iYP := lower_upper_signs S.anchors S.lowerY sqP hP.1
  have iZP := lower_upper_signs S.anchors S.lowerZ sqP hP.1
  have sqQ : Q ∈ unitSquare := S.square 3
  have eQ := right_edges S.anchors sqQ S.rightCap
  have iYQ := lower_upper_signs S.anchors S.lowerY sqQ eQ.hc
  have jYQ := right_through_y S.anchors S.lowerY sqQ eQ
  have iZQ := lower_upper_signs S.anchors S.lowerZ sqQ eQ.hc
  have jZQ := right_through_y S.anchors S.lowerZ sqQ eQ
  have sqR : R ∈ unitSquare := S.square 4
  have eR := leftSigns S.anchors sqR S.leftCap
  have iYR := lower_upper_signs S.anchors S.lowerY sqR eR.hc
  have jYR := left_through_lower S.anchors S.lowerY sqR S.leftCap
  have iZR := lower_upper_signs S.anchors S.lowerZ sqR eR.hc
  have jZR := left_through_lower S.anchors S.lowerZ sqR S.leftCap
  simp only [AllHold,initial,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨
    Bracket.fact_intro (0,1,2) false (a.ohc),
    Bracket.fact_intro (0,1,3) false (a.ohd),
    Bracket.fact_intro (0,1,4) false (a.ohf),
    Bracket.fact_intro (0,2,3) true (a.ocd),
    Bracket.fact_intro (0,2,4) true (a.ocf),
    Bracket.fact_intro (0,3,4) true (a.odf),
    Bracket.fact_intro (1,2,3) true (a.hcd),
    Bracket.fact_intro (1,2,4) true (a.hcf),
    Bracket.fact_intro (1,3,4) true (a.hdf),
    Bracket.fact_intro (2,3,4) true (a.cdf),
    Bracket.fact_intro (0,5,6) true (S.fan.2.1),
    Bracket.fact_intro (1,5,6) false (hHYZ),
    Bracket.fact_intro (0,7,8) true (S.rayPQ),
    Bracket.fact_intro (0,7,9) true (S.rayPR),
    Bracket.fact_intro (0,8,9) true (S.rayQR),
    Bracket.fact_intro (0,1,5) false ((S.toLowerFrame.corner_legs 0).1),
    Bracket.fact_intro (0,2,5) true ((S.toLowerFrame.corner_legs 0).2),
    Bracket.fact_intro (1,2,5) false (y.1),
    Bracket.fact_intro (1,3,5) false (y.2.2.2.2.1),
    Bracket.fact_intro (1,4,5) false (y.2.1),
    Bracket.fact_intro (2,3,5) true (y.2.2.1),
    Bracket.fact_intro (2,4,5) true (y.2.2.2.2.2),
    Bracket.fact_intro (3,4,5) true (y.2.2.2.1),
    Bracket.fact_intro (0,1,6) false ((S.toLowerFrame.corner_legs 1).1),
    Bracket.fact_intro (0,2,6) true ((S.toLowerFrame.corner_legs 1).2),
    Bracket.fact_intro (1,2,6) false (z.1),
    Bracket.fact_intro (1,3,6) false (z.2.2.2.2.1),
    Bracket.fact_intro (1,4,6) false (z.2.1),
    Bracket.fact_intro (2,3,6) true (z.2.2.1),
    Bracket.fact_intro (2,4,6) true (z.2.2.2.2.2),
    Bracket.fact_intro (3,4,6) true (z.2.2.2.1),
    Bracket.fact_intro (0,1,7) false ((S.toLowerFrame.corner_legs 2).1),
    Bracket.fact_intro (0,2,7) true ((S.toLowerFrame.corner_legs 2).2),
    Bracket.fact_intro (1,2,7) true (hP.1),
    Bracket.fact_intro (1,4,7) false (hHF),
    Bracket.fact_intro (2,3,7) true (hP.2.1),
    Bracket.fact_intro (3,4,7) true (hP.2.2.1),
    Bracket.fact_intro (1,5,7) true (iYP.1),
    Bracket.fact_intro (2,5,7) false (iYP.2),
    Bracket.fact_intro (1,6,7) true (iZP.1),
    Bracket.fact_intro (2,6,7) false (iZP.2),
    Bracket.fact_intro (0,1,8) false ((S.toLowerFrame.corner_legs 3).1),
    Bracket.fact_intro (0,2,8) true ((S.toLowerFrame.corner_legs 3).2),
    Bracket.fact_intro (1,2,8) true (eQ.hc),
    Bracket.fact_intro (1,4,8) false (eQ.hf),
    Bracket.fact_intro (2,3,8) false (eQ.cd),
    Bracket.fact_intro (3,4,8) true (eQ.df),
    Bracket.fact_intro (0,3,8) false (eQ.od),
    Bracket.fact_intro (0,4,8) false (eQ.of_line),
    Bracket.fact_intro (1,3,8) false (eQ.hd),
    Bracket.fact_intro (2,4,8) false (eQ.cf),
    Bracket.fact_intro (1,5,8) true (iYQ.1),
    Bracket.fact_intro (2,5,8) false (iYQ.2),
    Bracket.fact_intro (4,5,8) true (jYQ.1),
    Bracket.fact_intro (3,5,8) true (jYQ.2),
    Bracket.fact_intro (1,6,8) true (iZQ.1),
    Bracket.fact_intro (2,6,8) false (iZQ.2),
    Bracket.fact_intro (4,6,8) true (jZQ.1),
    Bracket.fact_intro (3,6,8) true (jZQ.2),
    Bracket.fact_intro (0,1,9) false ((S.toLowerFrame.corner_legs 4).1),
    Bracket.fact_intro (0,2,9) true ((S.toLowerFrame.corner_legs 4).2),
    Bracket.fact_intro (1,2,9) true (eR.hc),
    Bracket.fact_intro (1,4,9) true (eR.hf),
    Bracket.fact_intro (2,3,9) true (eR.cd),
    Bracket.fact_intro (3,4,9) true (eR.df),
    Bracket.fact_intro (0,3,9) true (eR.od),
    Bracket.fact_intro (0,4,9) true (eR.of_),
    Bracket.fact_intro (1,3,9) true (eR.hd),
    Bracket.fact_intro (2,4,9) true (eR.cf),
    Bracket.fact_intro (1,5,9) true (iYR.1),
    Bracket.fact_intro (2,5,9) false (iYR.2),
    Bracket.fact_intro (4,5,9) false (jYR.1),
    Bracket.fact_intro (3,5,9) false (jYR.2),
    Bracket.fact_intro (1,6,9) true (iZR.1),
    Bracket.fact_intro (2,6,9) false (iZR.2),
    Bracket.fact_intro (4,6,9) false (jZR.1),
    Bracket.fact_intro (3,6,9) false (jZR.2),
    Bracket.fact_intro (5,8,9) true (ys),
    Bracket.fact_intro (6,8,9) true (zs),
    Bracket.fact_intro (3,8,9) false (ds),
    Bracket.fact_intro (4,8,9) false (fs),
    Bracket.fact_intro (0,6,8) false (hzs),
    Bracket.fact_intro (0,5,9) true (hyt)⟩

theorem Core.initial_RUL (S : Core h c d f Y Z P Q R .RUL) :
    AllHold (SFact.Holds V) (initial .RUL) := by
  have a := anchorSigns S.anchors
  have y := lower_extra_signs S.anchors S.lowerY
  have z := lower_extra_signs S.anchors S.lowerZ
  have hHYZ : sarea H Y Z < 0 := by
    rw [sarea_swap₁₂ Y H Z,neg_lt_zero]
    exact S.fan.2.2
  have ⟨_,ys, zs,ds,fs⟩ := S.side_line
  have ⟨hzs,hyt⟩ := S.wing_rays
  have hQ : InQuad Q H (c,0) (1,d) (f,1) := S.central
  have hHF : sarea H (f,1) Q < 0 := by
    rw [sarea_swap₁₂ (f,1) H,neg_lt_zero]
    exact hQ.2.2.2
  have sqP : P ∈ unitSquare := S.square 2
  have eP := right_edges S.anchors sqP S.rightCap
  have iYP := lower_upper_signs S.anchors S.lowerY sqP eP.hc
  have jYP := right_through_y S.anchors S.lowerY sqP eP
  have iZP := lower_upper_signs S.anchors S.lowerZ sqP eP.hc
  have jZP := right_through_y S.anchors S.lowerZ sqP eP
  have sqQ : Q ∈ unitSquare := S.square 3
  have iYQ := lower_upper_signs S.anchors S.lowerY sqQ hQ.1
  have iZQ := lower_upper_signs S.anchors S.lowerZ sqQ hQ.1
  have sqR : R ∈ unitSquare := S.square 4
  have eR := leftSigns S.anchors sqR S.leftCap
  have iYR := lower_upper_signs S.anchors S.lowerY sqR eR.hc
  have jYR := left_through_lower S.anchors S.lowerY sqR S.leftCap
  have iZR := lower_upper_signs S.anchors S.lowerZ sqR eR.hc
  have jZR := left_through_lower S.anchors S.lowerZ sqR S.leftCap
  simp only [AllHold,initial,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨
    Bracket.fact_intro (0,1,2) false (a.ohc),
    Bracket.fact_intro (0,1,3) false (a.ohd),
    Bracket.fact_intro (0,1,4) false (a.ohf),
    Bracket.fact_intro (0,2,3) true (a.ocd),
    Bracket.fact_intro (0,2,4) true (a.ocf),
    Bracket.fact_intro (0,3,4) true (a.odf),
    Bracket.fact_intro (1,2,3) true (a.hcd),
    Bracket.fact_intro (1,2,4) true (a.hcf),
    Bracket.fact_intro (1,3,4) true (a.hdf),
    Bracket.fact_intro (2,3,4) true (a.cdf),
    Bracket.fact_intro (0,5,6) true (S.fan.2.1),
    Bracket.fact_intro (1,5,6) false (hHYZ),
    Bracket.fact_intro (0,7,8) true (S.rayPQ),
    Bracket.fact_intro (0,7,9) true (S.rayPR),
    Bracket.fact_intro (0,8,9) true (S.rayQR),
    Bracket.fact_intro (0,1,5) false ((S.toLowerFrame.corner_legs 0).1),
    Bracket.fact_intro (0,2,5) true ((S.toLowerFrame.corner_legs 0).2),
    Bracket.fact_intro (1,2,5) false (y.1),
    Bracket.fact_intro (1,3,5) false (y.2.2.2.2.1),
    Bracket.fact_intro (1,4,5) false (y.2.1),
    Bracket.fact_intro (2,3,5) true (y.2.2.1),
    Bracket.fact_intro (2,4,5) true (y.2.2.2.2.2),
    Bracket.fact_intro (3,4,5) true (y.2.2.2.1),
    Bracket.fact_intro (0,1,6) false ((S.toLowerFrame.corner_legs 1).1),
    Bracket.fact_intro (0,2,6) true ((S.toLowerFrame.corner_legs 1).2),
    Bracket.fact_intro (1,2,6) false (z.1),
    Bracket.fact_intro (1,3,6) false (z.2.2.2.2.1),
    Bracket.fact_intro (1,4,6) false (z.2.1),
    Bracket.fact_intro (2,3,6) true (z.2.2.1),
    Bracket.fact_intro (2,4,6) true (z.2.2.2.2.2),
    Bracket.fact_intro (3,4,6) true (z.2.2.2.1),
    Bracket.fact_intro (0,1,7) false ((S.toLowerFrame.corner_legs 2).1),
    Bracket.fact_intro (0,2,7) true ((S.toLowerFrame.corner_legs 2).2),
    Bracket.fact_intro (1,2,7) true (eP.hc),
    Bracket.fact_intro (1,4,7) false (eP.hf),
    Bracket.fact_intro (2,3,7) false (eP.cd),
    Bracket.fact_intro (3,4,7) true (eP.df),
    Bracket.fact_intro (0,3,7) false (eP.od),
    Bracket.fact_intro (0,4,7) false (eP.of_line),
    Bracket.fact_intro (1,3,7) false (eP.hd),
    Bracket.fact_intro (2,4,7) false (eP.cf),
    Bracket.fact_intro (1,5,7) true (iYP.1),
    Bracket.fact_intro (2,5,7) false (iYP.2),
    Bracket.fact_intro (4,5,7) true (jYP.1),
    Bracket.fact_intro (3,5,7) true (jYP.2),
    Bracket.fact_intro (1,6,7) true (iZP.1),
    Bracket.fact_intro (2,6,7) false (iZP.2),
    Bracket.fact_intro (4,6,7) true (jZP.1),
    Bracket.fact_intro (3,6,7) true (jZP.2),
    Bracket.fact_intro (0,1,8) false ((S.toLowerFrame.corner_legs 3).1),
    Bracket.fact_intro (0,2,8) true ((S.toLowerFrame.corner_legs 3).2),
    Bracket.fact_intro (1,2,8) true (hQ.1),
    Bracket.fact_intro (1,4,8) false (hHF),
    Bracket.fact_intro (2,3,8) true (hQ.2.1),
    Bracket.fact_intro (3,4,8) true (hQ.2.2.1),
    Bracket.fact_intro (1,5,8) true (iYQ.1),
    Bracket.fact_intro (2,5,8) false (iYQ.2),
    Bracket.fact_intro (1,6,8) true (iZQ.1),
    Bracket.fact_intro (2,6,8) false (iZQ.2),
    Bracket.fact_intro (0,1,9) false ((S.toLowerFrame.corner_legs 4).1),
    Bracket.fact_intro (0,2,9) true ((S.toLowerFrame.corner_legs 4).2),
    Bracket.fact_intro (1,2,9) true (eR.hc),
    Bracket.fact_intro (1,4,9) true (eR.hf),
    Bracket.fact_intro (2,3,9) true (eR.cd),
    Bracket.fact_intro (3,4,9) true (eR.df),
    Bracket.fact_intro (0,3,9) true (eR.od),
    Bracket.fact_intro (0,4,9) true (eR.of_),
    Bracket.fact_intro (1,3,9) true (eR.hd),
    Bracket.fact_intro (2,4,9) true (eR.cf),
    Bracket.fact_intro (1,5,9) true (iYR.1),
    Bracket.fact_intro (2,5,9) false (iYR.2),
    Bracket.fact_intro (4,5,9) false (jYR.1),
    Bracket.fact_intro (3,5,9) false (jYR.2),
    Bracket.fact_intro (1,6,9) true (iZR.1),
    Bracket.fact_intro (2,6,9) false (iZR.2),
    Bracket.fact_intro (4,6,9) false (jZR.1),
    Bracket.fact_intro (3,6,9) false (jZR.2),
    Bracket.fact_intro (5,7,9) true (ys),
    Bracket.fact_intro (6,7,9) true (zs),
    Bracket.fact_intro (3,7,9) false (ds),
    Bracket.fact_intro (4,7,9) false (fs),
    Bracket.fact_intro (0,6,7) false (hzs),
    Bracket.fact_intro (0,5,9) true (hyt)⟩

theorem Core.initial_RLU (S : Core h c d f Y Z P Q R .RLU) :
    AllHold (SFact.Holds V) (initial .RLU) := by
  have a := anchorSigns S.anchors
  have y := lower_extra_signs S.anchors S.lowerY
  have z := lower_extra_signs S.anchors S.lowerZ
  have hHYZ : sarea H Y Z < 0 := by
    rw [sarea_swap₁₂ Y H Z,neg_lt_zero]
    exact S.fan.2.2
  have ⟨_,ys, zs,ds,fs⟩ := S.side_line
  have ⟨hzs,hyt⟩ := S.wing_rays
  have hR : InQuad R H (c,0) (1,d) (f,1) := S.central
  have hHF : sarea H (f,1) R < 0 := by
    rw [sarea_swap₁₂ (f,1) H,neg_lt_zero]
    exact hR.2.2.2
  have sqP : P ∈ unitSquare := S.square 2
  have eP := right_edges S.anchors sqP S.rightCap
  have iYP := lower_upper_signs S.anchors S.lowerY sqP eP.hc
  have jYP := right_through_y S.anchors S.lowerY sqP eP
  have iZP := lower_upper_signs S.anchors S.lowerZ sqP eP.hc
  have jZP := right_through_y S.anchors S.lowerZ sqP eP
  have sqQ : Q ∈ unitSquare := S.square 3
  have eQ := leftSigns S.anchors sqQ S.leftCap
  have iYQ := lower_upper_signs S.anchors S.lowerY sqQ eQ.hc
  have jYQ := left_through_lower S.anchors S.lowerY sqQ S.leftCap
  have iZQ := lower_upper_signs S.anchors S.lowerZ sqQ eQ.hc
  have jZQ := left_through_lower S.anchors S.lowerZ sqQ S.leftCap
  have sqR : R ∈ unitSquare := S.square 4
  have iYR := lower_upper_signs S.anchors S.lowerY sqR hR.1
  have iZR := lower_upper_signs S.anchors S.lowerZ sqR hR.1
  simp only [AllHold,initial,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨
    Bracket.fact_intro (0,1,2) false (a.ohc),
    Bracket.fact_intro (0,1,3) false (a.ohd),
    Bracket.fact_intro (0,1,4) false (a.ohf),
    Bracket.fact_intro (0,2,3) true (a.ocd),
    Bracket.fact_intro (0,2,4) true (a.ocf),
    Bracket.fact_intro (0,3,4) true (a.odf),
    Bracket.fact_intro (1,2,3) true (a.hcd),
    Bracket.fact_intro (1,2,4) true (a.hcf),
    Bracket.fact_intro (1,3,4) true (a.hdf),
    Bracket.fact_intro (2,3,4) true (a.cdf),
    Bracket.fact_intro (0,5,6) true (S.fan.2.1),
    Bracket.fact_intro (1,5,6) false (hHYZ),
    Bracket.fact_intro (0,7,8) true (S.rayPQ),
    Bracket.fact_intro (0,7,9) true (S.rayPR),
    Bracket.fact_intro (0,8,9) true (S.rayQR),
    Bracket.fact_intro (0,1,5) false ((S.toLowerFrame.corner_legs 0).1),
    Bracket.fact_intro (0,2,5) true ((S.toLowerFrame.corner_legs 0).2),
    Bracket.fact_intro (1,2,5) false (y.1),
    Bracket.fact_intro (1,3,5) false (y.2.2.2.2.1),
    Bracket.fact_intro (1,4,5) false (y.2.1),
    Bracket.fact_intro (2,3,5) true (y.2.2.1),
    Bracket.fact_intro (2,4,5) true (y.2.2.2.2.2),
    Bracket.fact_intro (3,4,5) true (y.2.2.2.1),
    Bracket.fact_intro (0,1,6) false ((S.toLowerFrame.corner_legs 1).1),
    Bracket.fact_intro (0,2,6) true ((S.toLowerFrame.corner_legs 1).2),
    Bracket.fact_intro (1,2,6) false (z.1),
    Bracket.fact_intro (1,3,6) false (z.2.2.2.2.1),
    Bracket.fact_intro (1,4,6) false (z.2.1),
    Bracket.fact_intro (2,3,6) true (z.2.2.1),
    Bracket.fact_intro (2,4,6) true (z.2.2.2.2.2),
    Bracket.fact_intro (3,4,6) true (z.2.2.2.1),
    Bracket.fact_intro (0,1,7) false ((S.toLowerFrame.corner_legs 2).1),
    Bracket.fact_intro (0,2,7) true ((S.toLowerFrame.corner_legs 2).2),
    Bracket.fact_intro (1,2,7) true (eP.hc),
    Bracket.fact_intro (1,4,7) false (eP.hf),
    Bracket.fact_intro (2,3,7) false (eP.cd),
    Bracket.fact_intro (3,4,7) true (eP.df),
    Bracket.fact_intro (0,3,7) false (eP.od),
    Bracket.fact_intro (0,4,7) false (eP.of_line),
    Bracket.fact_intro (1,3,7) false (eP.hd),
    Bracket.fact_intro (2,4,7) false (eP.cf),
    Bracket.fact_intro (1,5,7) true (iYP.1),
    Bracket.fact_intro (2,5,7) false (iYP.2),
    Bracket.fact_intro (4,5,7) true (jYP.1),
    Bracket.fact_intro (3,5,7) true (jYP.2),
    Bracket.fact_intro (1,6,7) true (iZP.1),
    Bracket.fact_intro (2,6,7) false (iZP.2),
    Bracket.fact_intro (4,6,7) true (jZP.1),
    Bracket.fact_intro (3,6,7) true (jZP.2),
    Bracket.fact_intro (0,1,8) false ((S.toLowerFrame.corner_legs 3).1),
    Bracket.fact_intro (0,2,8) true ((S.toLowerFrame.corner_legs 3).2),
    Bracket.fact_intro (1,2,8) true (eQ.hc),
    Bracket.fact_intro (1,4,8) true (eQ.hf),
    Bracket.fact_intro (2,3,8) true (eQ.cd),
    Bracket.fact_intro (3,4,8) true (eQ.df),
    Bracket.fact_intro (0,3,8) true (eQ.od),
    Bracket.fact_intro (0,4,8) true (eQ.of_),
    Bracket.fact_intro (1,3,8) true (eQ.hd),
    Bracket.fact_intro (2,4,8) true (eQ.cf),
    Bracket.fact_intro (1,5,8) true (iYQ.1),
    Bracket.fact_intro (2,5,8) false (iYQ.2),
    Bracket.fact_intro (4,5,8) false (jYQ.1),
    Bracket.fact_intro (3,5,8) false (jYQ.2),
    Bracket.fact_intro (1,6,8) true (iZQ.1),
    Bracket.fact_intro (2,6,8) false (iZQ.2),
    Bracket.fact_intro (4,6,8) false (jZQ.1),
    Bracket.fact_intro (3,6,8) false (jZQ.2),
    Bracket.fact_intro (0,1,9) false ((S.toLowerFrame.corner_legs 4).1),
    Bracket.fact_intro (0,2,9) true ((S.toLowerFrame.corner_legs 4).2),
    Bracket.fact_intro (1,2,9) true (hR.1),
    Bracket.fact_intro (1,4,9) false (hHF),
    Bracket.fact_intro (2,3,9) true (hR.2.1),
    Bracket.fact_intro (3,4,9) true (hR.2.2.1),
    Bracket.fact_intro (1,5,9) true (iYR.1),
    Bracket.fact_intro (2,5,9) false (iYR.2),
    Bracket.fact_intro (1,6,9) true (iZR.1),
    Bracket.fact_intro (2,6,9) false (iZR.2),
    Bracket.fact_intro (5,7,8) true (ys),
    Bracket.fact_intro (6,7,8) true (zs),
    Bracket.fact_intro (3,7,8) false (ds),
    Bracket.fact_intro (4,7,8) false (fs),
    Bracket.fact_intro (0,6,7) false (hzs),
    Bracket.fact_intro (0,5,8) true (hyt)⟩


theorem Core.initial_signs {m : Model} (S : Core h c d f Y Z P Q R m) :
    AllHold (SFact.Holds V) (initial m) := by
  cases m
  · exact S.initial_URL
  · exact S.initial_RUL
  · exact S.initial_RLU

end

end Heilbronn.Ten.OneCorner.TwoLowerBothSides
