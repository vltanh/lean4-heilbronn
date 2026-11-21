module

public import Heilbronn.Ten.OneCorner.TwoLowerSideTop.InitialGeometry
public import Heilbronn.Ten.OneCorner.TwoLowerSideTop.TraceData
import Heilbronn.Ten.OneCorner.SidePairOppositeCentral.InitialGeometry

/-! The initial signs and the two case signs at the top endpoints. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TwoLowerSideTop

open Cover SignTrace
open Pentagon (lower_upper_signs)
open SidePairOppositeCentral (anchorSigns lower_extra_signs leftSigns)
open ThreeLowerSide (right_edges right_through_y)
open ThreeLowerTwoTop (top_edges top_through_y)

section
variable {h c d f : ℝ} {Y Z P Q R : Point}

local notation "g" => coordinates h c d f Y Z P Q R
local notation "V" => physicalPoint g
local notation "H" => ((0,h) : Point)
local notation "D" => ((1,d) : Point)
local notation "F" => ((f,1) : Point)

theorem Frame.initial_RTT (S : Frame h c d f Y Z P Q R true)
    (hd : d < 694/1000) (hf : f < 694/1000) :
    AllHold (SFact.Holds V) initialRTT := by
  have a := anchorSigns S.anchors
  have y := lower_extra_signs S.anchors S.lowerY
  have z := lower_extra_signs S.anchors S.lowerZ
  have ⟨odZ,ofY⟩ := S.diagonal_rays hd hf
  have hHYZ : sarea H Y Z < 0 := by
    rw [sarea_swap₁₂ Y H Z,neg_lt_zero]
    exact S.fan.2.2
  obtain ⟨hP,hQ,hR⟩ := S.caps
  have sqP : P ∈ unitSquare := S.square 2
  have eP := right_edges S.anchors sqP hP
  have iYP := lower_upper_signs S.anchors S.lowerY sqP eP.hc
  have jYP := right_through_y S.anchors S.lowerY sqP eP
  have iZP := lower_upper_signs S.anchors S.lowerZ sqP eP.hc
  have jZP := right_through_y S.anchors S.lowerZ sqP eP
  have sqQ : Q ∈ unitSquare := S.square 3
  have eQ := top_edges S.anchors sqQ hQ
  have iYQ := lower_upper_signs S.anchors S.lowerY sqQ eQ.hc
  have jYQ := top_through_y S.anchors S.lowerY sqQ eQ
  have iZQ := lower_upper_signs S.anchors S.lowerZ sqQ eQ.hc
  have jZQ := top_through_y S.anchors S.lowerZ sqQ eQ
  have hfQ : sarea H F Q < 0 := by rw [sarea_swap₁₂ F H Q,neg_lt_zero]; exact eQ.fh
  have sqR : R ∈ unitSquare := S.square 4
  have eR := top_edges S.anchors sqR hR
  have iYR := lower_upper_signs S.anchors S.lowerY sqR eR.hc
  have jYR := top_through_y S.anchors S.lowerY sqR eR
  have iZR := lower_upper_signs S.anchors S.lowerZ sqR eR.hc
  have jZR := top_through_y S.anchors S.lowerZ sqR eR
  have hfR : sarea H F R < 0 := by rw [sarea_swap₁₂ F H R,neg_lt_zero]; exact eR.fh
  have dPQ : sarea D P Q < 0 := by
    have hh := top_side_signed S.anchors S.square S.clearance (p := 2) (q := 3) hP hQ
    change (93/1000 : ℝ) ≤ -sarea D P Q at hh
    linarith only [hh]
  have dPR : sarea D P R < 0 := by
    have hh := top_side_signed S.anchors S.square S.clearance (p := 2) (q := 4) hP hR
    change (93/1000 : ℝ) ≤ -sarea D P R at hh
    linarith only [hh]
  simp only [AllHold,initialRTT,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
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
    Bracket.fact_intro (0,3,6) true (odZ),
    Bracket.fact_intro (0,4,5) false (ofY),
    Bracket.fact_intro (0,7,8) true (S.rayPQ),
    Bracket.fact_intro (0,7,9) true (S.rayPR),
    Bracket.fact_intro (0,8,9) true (S.rayQR),
    Bracket.fact_intro (0,1,5) false ((S.corner_legs 0).1),
    Bracket.fact_intro (0,2,5) true ((S.corner_legs 0).2),
    Bracket.fact_intro (1,2,5) false (y.1),
    Bracket.fact_intro (1,3,5) false (y.2.2.2.2.1),
    Bracket.fact_intro (1,4,5) false (y.2.1),
    Bracket.fact_intro (2,3,5) true (y.2.2.1),
    Bracket.fact_intro (2,4,5) true (y.2.2.2.2.2),
    Bracket.fact_intro (3,4,5) true (y.2.2.2.1),
    Bracket.fact_intro (0,1,6) false ((S.corner_legs 1).1),
    Bracket.fact_intro (0,2,6) true ((S.corner_legs 1).2),
    Bracket.fact_intro (1,2,6) false (z.1),
    Bracket.fact_intro (1,3,6) false (z.2.2.2.2.1),
    Bracket.fact_intro (1,4,6) false (z.2.1),
    Bracket.fact_intro (2,3,6) true (z.2.2.1),
    Bracket.fact_intro (2,4,6) true (z.2.2.2.2.2),
    Bracket.fact_intro (3,4,6) true (z.2.2.2.1),
    Bracket.fact_intro (0,1,7) false ((S.corner_legs 2).1),
    Bracket.fact_intro (0,2,7) true ((S.corner_legs 2).2),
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
    Bracket.fact_intro (0,1,8) false ((S.corner_legs 3).1),
    Bracket.fact_intro (0,2,8) true ((S.corner_legs 3).2),
    Bracket.fact_intro (1,2,8) true (eQ.hc),
    Bracket.fact_intro (1,4,8) false (hfQ),
    Bracket.fact_intro (2,3,8) true (eQ.cd),
    Bracket.fact_intro (3,4,8) false (eQ.df),
    Bracket.fact_intro (0,3,8) true (eQ.od),
    Bracket.fact_intro (0,4,8) false (eQ.of_line),
    Bracket.fact_intro (1,3,8) true (eQ.hd),
    Bracket.fact_intro (2,4,8) false (eQ.cf),
    Bracket.fact_intro (1,5,8) true (iYQ.1),
    Bracket.fact_intro (2,5,8) false (iYQ.2),
    Bracket.fact_intro (4,5,8) true (jYQ.1),
    Bracket.fact_intro (3,5,8) false (jYQ.2),
    Bracket.fact_intro (1,6,8) true (iZQ.1),
    Bracket.fact_intro (2,6,8) false (iZQ.2),
    Bracket.fact_intro (4,6,8) true (jZQ.1),
    Bracket.fact_intro (3,6,8) false (jZQ.2),
    Bracket.fact_intro (0,1,9) false ((S.corner_legs 4).1),
    Bracket.fact_intro (0,2,9) true ((S.corner_legs 4).2),
    Bracket.fact_intro (1,2,9) true (eR.hc),
    Bracket.fact_intro (1,4,9) false (hfR),
    Bracket.fact_intro (2,3,9) true (eR.cd),
    Bracket.fact_intro (3,4,9) false (eR.df),
    Bracket.fact_intro (0,3,9) true (eR.od),
    Bracket.fact_intro (0,4,9) false (eR.of_line),
    Bracket.fact_intro (1,3,9) true (eR.hd),
    Bracket.fact_intro (2,4,9) false (eR.cf),
    Bracket.fact_intro (1,5,9) true (iYR.1),
    Bracket.fact_intro (2,5,9) false (iYR.2),
    Bracket.fact_intro (4,5,9) true (jYR.1),
    Bracket.fact_intro (3,5,9) false (jYR.2),
    Bracket.fact_intro (1,6,9) true (iZR.1),
    Bracket.fact_intro (2,6,9) false (iZR.2),
    Bracket.fact_intro (4,6,9) true (jZR.1),
    Bracket.fact_intro (3,6,9) false (jZR.2),
    Bracket.fact_intro (3,7,8) false (dPQ),
    Bracket.fact_intro (3,7,9) false (dPR)⟩

theorem Frame.initial_TTL (S : Frame h c d f Y Z P Q R false)
    (hd : d < 694/1000) (hf : f < 694/1000) :
    AllHold (SFact.Holds V) initialTTL := by
  have a := anchorSigns S.anchors
  have y := lower_extra_signs S.anchors S.lowerY
  have z := lower_extra_signs S.anchors S.lowerZ
  have ⟨odZ,ofY⟩ := S.diagonal_rays hd hf
  have hHYZ : sarea H Y Z < 0 := by
    rw [sarea_swap₁₂ Y H Z,neg_lt_zero]
    exact S.fan.2.2
  obtain ⟨hP,hQ,hR⟩ := S.caps
  have sqP : P ∈ unitSquare := S.square 2
  have eP := top_edges S.anchors sqP hP
  have iYP := lower_upper_signs S.anchors S.lowerY sqP eP.hc
  have jYP := top_through_y S.anchors S.lowerY sqP eP
  have iZP := lower_upper_signs S.anchors S.lowerZ sqP eP.hc
  have jZP := top_through_y S.anchors S.lowerZ sqP eP
  have hfP : sarea H F P < 0 := by rw [sarea_swap₁₂ F H P,neg_lt_zero]; exact eP.fh
  have sqQ : Q ∈ unitSquare := S.square 3
  have eQ := top_edges S.anchors sqQ hQ
  have iYQ := lower_upper_signs S.anchors S.lowerY sqQ eQ.hc
  have jYQ := top_through_y S.anchors S.lowerY sqQ eQ
  have iZQ := lower_upper_signs S.anchors S.lowerZ sqQ eQ.hc
  have jZQ := top_through_y S.anchors S.lowerZ sqQ eQ
  have hfQ : sarea H F Q < 0 := by rw [sarea_swap₁₂ F H Q,neg_lt_zero]; exact eQ.fh
  have sqR : R ∈ unitSquare := S.square 4
  have eR := leftSigns S.anchors sqR hR
  have iYR := lower_upper_signs S.anchors S.lowerY sqR eR.hc
  have jYR := left_through_lower S.anchors S.lowerY sqR hR
  have iZR := lower_upper_signs S.anchors S.lowerZ sqR eR.hc
  have jZR := left_through_lower S.anchors S.lowerZ sqR hR
  have ⟨fPR,fQR⟩ := S.left_top_negative
  simp only [AllHold,initialTTL,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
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
    Bracket.fact_intro (0,3,6) true (odZ),
    Bracket.fact_intro (0,4,5) false (ofY),
    Bracket.fact_intro (0,7,8) true (S.rayPQ),
    Bracket.fact_intro (0,7,9) true (S.rayPR),
    Bracket.fact_intro (0,8,9) true (S.rayQR),
    Bracket.fact_intro (0,1,5) false ((S.corner_legs 0).1),
    Bracket.fact_intro (0,2,5) true ((S.corner_legs 0).2),
    Bracket.fact_intro (1,2,5) false (y.1),
    Bracket.fact_intro (1,3,5) false (y.2.2.2.2.1),
    Bracket.fact_intro (1,4,5) false (y.2.1),
    Bracket.fact_intro (2,3,5) true (y.2.2.1),
    Bracket.fact_intro (2,4,5) true (y.2.2.2.2.2),
    Bracket.fact_intro (3,4,5) true (y.2.2.2.1),
    Bracket.fact_intro (0,1,6) false ((S.corner_legs 1).1),
    Bracket.fact_intro (0,2,6) true ((S.corner_legs 1).2),
    Bracket.fact_intro (1,2,6) false (z.1),
    Bracket.fact_intro (1,3,6) false (z.2.2.2.2.1),
    Bracket.fact_intro (1,4,6) false (z.2.1),
    Bracket.fact_intro (2,3,6) true (z.2.2.1),
    Bracket.fact_intro (2,4,6) true (z.2.2.2.2.2),
    Bracket.fact_intro (3,4,6) true (z.2.2.2.1),
    Bracket.fact_intro (0,1,7) false ((S.corner_legs 2).1),
    Bracket.fact_intro (0,2,7) true ((S.corner_legs 2).2),
    Bracket.fact_intro (1,2,7) true (eP.hc),
    Bracket.fact_intro (1,4,7) false (hfP),
    Bracket.fact_intro (2,3,7) true (eP.cd),
    Bracket.fact_intro (3,4,7) false (eP.df),
    Bracket.fact_intro (0,3,7) true (eP.od),
    Bracket.fact_intro (0,4,7) false (eP.of_line),
    Bracket.fact_intro (1,3,7) true (eP.hd),
    Bracket.fact_intro (2,4,7) false (eP.cf),
    Bracket.fact_intro (1,5,7) true (iYP.1),
    Bracket.fact_intro (2,5,7) false (iYP.2),
    Bracket.fact_intro (4,5,7) true (jYP.1),
    Bracket.fact_intro (3,5,7) false (jYP.2),
    Bracket.fact_intro (1,6,7) true (iZP.1),
    Bracket.fact_intro (2,6,7) false (iZP.2),
    Bracket.fact_intro (4,6,7) true (jZP.1),
    Bracket.fact_intro (3,6,7) false (jZP.2),
    Bracket.fact_intro (0,1,8) false ((S.corner_legs 3).1),
    Bracket.fact_intro (0,2,8) true ((S.corner_legs 3).2),
    Bracket.fact_intro (1,2,8) true (eQ.hc),
    Bracket.fact_intro (1,4,8) false (hfQ),
    Bracket.fact_intro (2,3,8) true (eQ.cd),
    Bracket.fact_intro (3,4,8) false (eQ.df),
    Bracket.fact_intro (0,3,8) true (eQ.od),
    Bracket.fact_intro (0,4,8) false (eQ.of_line),
    Bracket.fact_intro (1,3,8) true (eQ.hd),
    Bracket.fact_intro (2,4,8) false (eQ.cf),
    Bracket.fact_intro (1,5,8) true (iYQ.1),
    Bracket.fact_intro (2,5,8) false (iYQ.2),
    Bracket.fact_intro (4,5,8) true (jYQ.1),
    Bracket.fact_intro (3,5,8) false (jYQ.2),
    Bracket.fact_intro (1,6,8) true (iZQ.1),
    Bracket.fact_intro (2,6,8) false (iZQ.2),
    Bracket.fact_intro (4,6,8) true (jZQ.1),
    Bracket.fact_intro (3,6,8) false (jZQ.2),
    Bracket.fact_intro (0,1,9) false ((S.corner_legs 4).1),
    Bracket.fact_intro (0,2,9) true ((S.corner_legs 4).2),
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
    Bracket.fact_intro (4,7,9) false (fPR),
    Bracket.fact_intro (4,8,9) false (fQR)⟩


theorem RowFrame.start_signs {r : Row} (S : RowFrame h c d f Y Z P Q R r) :
    AllHold (SFact.Holds V) (start r) := by
  have main : AllHold (SFact.Holds V) (if r.right then initialRTT else initialTTL) := by
    by_cases hr : r.right = true
    · have hb : SideBox h c d f := by simpa [hr] using S.sideBox
      simp only [hr,ite_true]
      have W := S.frame
      rw [hr] at W
      exact W.initial_RTT (by linarith only [hb.d_range.2]) (by linarith only [hb.f_high])
    · have he : r.right = false := Bool.eq_false_of_not_eq_true hr
      have hb : SideBox c h f d := by simpa [he] using S.sideBox
      simp only [he,Bool.false_eq_true,ite_false]
      have W := S.frame
      rw [he] at W
      exact W.initial_TTL (by linarith only [hb.f_high]) (by linarith only [hb.d_range.2])
  apply main.append
  have hI := S.nested.inside
  cases r <;> simp only [Row.roots,AllHold,List.forall_mem_cons,List.not_mem_nil,
    false_implies,implies_true,and_true]
  · exact ⟨Bracket.fact_intro (3,8,9) false (by
      change sarea D Q R < 0
      rw [sarea_swap₂₃ D R Q,neg_lt_zero]
      exact hI.1),Bracket.fact_intro (4,8,9) true (by
      change 0 < sarea F Q R
      rw [sarea_cycle R F Q]
      exact hI.2.1)⟩
  · exact ⟨Bracket.fact_intro (3,8,9) true hI.1,Bracket.fact_intro (4,8,9) false (by
      change sarea F Q R < 0
      rw [sarea_swap₁₂ Q F R,neg_lt_zero]
      exact hI.2.1)⟩
  · exact ⟨Bracket.fact_intro (3,7,8) false (by
      change sarea D P Q < 0
      rw [sarea_swap₂₃ D Q P,neg_lt_zero]
      exact hI.1),Bracket.fact_intro (4,7,8) true (by
      change 0 < sarea F P Q
      rw [sarea_cycle Q F P]
      exact hI.2.1)⟩
  · exact ⟨Bracket.fact_intro (3,7,8) true hI.1,Bracket.fact_intro (4,7,8) false (by
      change sarea F P Q < 0
      rw [sarea_swap₁₂ P F Q,neg_lt_zero]
      exact hI.2.1)⟩

end

end Heilbronn.Ten.OneCorner.TwoLowerSideTop
