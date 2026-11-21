module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.ABEF
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal

/-! The scalar contradiction of the AB/EF route BoundsRppmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_EF.BoundsRppmmp

open Cover SignTrace IntervalCertificate
open Heilbronn.Ten.SixBoundary.UpperPairSidePair (cost_seed cap_seed equation_clause signed_clause quad_cost_clause)
open Heilbronn.Ten.SixBoundary.UpperPairSidePair.ScalarTrace
open Heilbronn.Ten.SixBoundary.UpperSidePairTop (coords unsigned_le_of_corners)
open Heilbronn.Ten.OneCorner.LowerCentralSidePair (Relation SignedPoly Endpoint areaIndex areaVars signed_areaVars_index polarity
  BaryTest scalarBox scalarBox_sound)
open Nine.SixBoundaryTwoSideUpper (octagonXY)
open Nine.QuadrilateralHull (quadArea)
open OneCorner.CentralPairThreeCaps (Combination)
open TwoLowerSide (vertices physical vertexTest_sound triangleTests_sound)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => octagonXY a h b c e f (X 2) (X 3)
local notation "W" => vertices a h b c e f X

open UpperSigns.AB_EF (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (2,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (2,5,7) false, Bracket.fact (4,0,7) false, Bracket.fact (7,9,4) false, Bracket.fact (6,9,4) false, Bracket.fact (7,9,0) true, Bracket.fact (6,9,0) true, Bracket.fact (6,8,5) true, Bracket.fact (7,2,8) true, Bracket.fact (7,2,1) false, Bracket.fact (6,2,1) false, Bracket.fact (3,6,5) false, Bracket.fact (7,0,3) true, Bracket.fact (6,0,3) true, Bracket.fact (2,6,8) false, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,5,6) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,5,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    have hout : ¬ InTriangle (W 8) (W 2) (W 6) (W 0) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 3 (j := 1) (k := 6) (by decide) (by decide)) ((hP 3).le) (p.vertex_edge_nonneg 3 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 2 6 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,0,8)) (sg := true) ht0 (by decide)) (Bracket.read_sound (b := (0,2,8)) (sg := true) ht0 (by decide))
    apply Bracket.fact_intro (2,6,8) false
    exact h
  let tb1 := (Bracket.fact (2,6,8) false) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (6,0,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 0) (W 6) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 2 (j := 1) (k := 6) (by decide) (by decide)) ((hP 2).le) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 6 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,1,3)) (sg := true) ht1 (by decide)) (Bracket.read_sound (b := (1,0,3)) (sg := true) ht1 (by decide))
    apply Bracket.fact_intro (6,0,3) true
    change 0 < sarea (W 6) (W 0) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb2 := (Bracket.fact (6,0,3) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (7,0,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 0) (W 7) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 2 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 2).le) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 7 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,1,3)) (sg := true) ht2 (by decide)) (Bracket.read_sound (b := (1,0,3)) (sg := true) ht2 (by decide))
    apply Bracket.fact_intro (7,0,3) true
    change 0 < sarea (W 7) (W 0) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb3 := (Bracket.fact (7,0,3) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (3,6,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 3) (W 6) (W 2) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 5) (by decide) (by decide)) ((hP 5).le) (p.vertex_edge_nonneg 5 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 3 6 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,5)) (sg := true) ht3 (by decide)) (Bracket.read_sound (b := (2,3,5)) (sg := true) ht3 (by decide))
    apply Bracket.fact_intro (3,6,5) false
    exact h
  let tb4 := (Bracket.fact (3,6,5) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (6,2,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 6) (W 2) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hP 7)) (p.vertex_edge_nonneg 7 1) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 2 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,1)) (sg := true) ht4 (by decide)) (Bracket.read_sound (b := (3,6,1)) (sg := true) ht4 (by decide))
    apply Bracket.fact_intro (6,2,1) false
    exact h
  let tb5 := (Bracket.fact (6,2,1) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (7,2,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 7) (W 2) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hQ 7)) (p.vertex_edge_nonneg 7 1) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 2 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,1)) (sg := true) ht5 (by decide)) (Bracket.read_sound (b := (3,7,1)) (sg := true) ht5 (by decide))
    apply Bracket.fact_intro (7,2,1) false
    exact h
  let tb6 := (Bracket.fact (7,2,1) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (7,2,8) true) := by
    have hout : ¬ InTriangle (W 8) (W 2) (W 7) (W 6) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 3 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 3).le) ((hP 3).le)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 2 7 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,6,8)) (sg := true) ht6 (by decide)) (Bracket.read_sound (b := (6,2,8)) (sg := true) ht6 (by decide))
    apply Bracket.fact_intro (7,2,8) true
    change 0 < sarea (W 7) (W 2) (W 8)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb7 := (Bracket.fact (7,2,8) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (6,8,5) true) := by
    have hout : ¬ InTriangle (W 5) (W 8) (W 6) (W 2) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 6) (by decide) (by decide)) ((hP 5).le) (p.vertex_edge_nonneg 5 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,5)) (sg := true) ht7 (by decide)) (Bracket.read_sound (b := (2,8,5)) (sg := true) ht7 (by decide))
    apply Bracket.fact_intro (6,8,5) true
    change 0 < sarea (W 6) (W 8) (W 5)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb8 := (Bracket.fact (6,8,5) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (6,9,0) true) := by
    have hout : ¬ InTriangle (W 0) (W 9) (W 6) (W 5) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 6) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,5,0)) (sg := true) ht8 (by decide)) (Bracket.read_sound (b := (5,9,0)) (sg := true) ht8 (by decide))
    apply Bracket.fact_intro (6,9,0) true
    change 0 < sarea (W 6) (W 9) (W 0)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb9 := (Bracket.fact (6,9,0) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (7,9,0) true) := by
    have hout : ¬ InTriangle (W 0) (W 9) (W 7) (W 5) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 0).le) (p.vertex_edge_nonneg 0 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 7 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,0)) (sg := true) ht9 (by decide)) (Bracket.read_sound (b := (5,9,0)) (sg := true) ht9 (by decide))
    apply Bracket.fact_intro (7,9,0) true
    change 0 < sarea (W 7) (W 9) (W 0)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb10 := (Bracket.fact (7,9,0) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (6,9,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 6) (W 9) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        ((hP 4)) (p.vertex_edge_nonneg 4 6) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,4)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (1,6,4)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (6,9,4) false
    exact h
  let tb11 := (Bracket.fact (6,9,4) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (7,9,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 7) (W 9) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        ((hQ 4)) (p.vertex_edge_nonneg 4 6) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 9 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,4)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (1,7,4)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (7,9,4) false
    exact h
  let tb12 := (Bracket.fact (7,9,4) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (4,0,7) false) := by
    have hp : InTriangle (W 6) (W 4) (W 0) (W 2) := ⟨Bracket.read_sound (b := (4,0,6)) (sg := true) ht12 (by decide), Bracket.read_sound (b := (0,2,6)) (sg := true) ht12 (by decide), Bracket.read_sound (b := (2,4,6)) (sg := true) ht12 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 4) (W 0) (W 2) := by
      intro hq
      have hc := p.two_triangle_cost (i := 4) (j := 0) (k := 1) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.2.1
      rw [← sarea_cycle (V 4) (V 0) (V 1)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 4 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (2,4,7)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (4,0,7) false
    exact h
  let tb13 := (Bracket.fact (4,0,7) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    have hp : InTriangle (W 6) (W 2) (W 5) (W 0) := ⟨Bracket.read_sound (b := (2,5,6)) (sg := true) ht13 (by decide), Bracket.read_sound (b := (5,0,6)) (sg := true) ht13 (by decide), Bracket.read_sound (b := (0,2,6)) (sg := true) ht13 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 2) (W 5) (W 0) := by
      intro hq
      have hc := p.two_triangle_cost (i := 1) (j := 5) (k := 0) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 5)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 5 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,7)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (2,5,7) false
    exact h
  let tb14 := (Bracket.fact (2,5,7) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (0,7,8) false) :=
    Plucker.infer_sound (p := ⟨0,2,4,7,8⟩) ht14
      (by decide : Plucker.infer ⟨0,2,4,7,8⟩ tb14 = some (Bracket.fact (0,7,8) false))
  let tb15 := (Bracket.fact (0,7,8) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (2,7,9) true) :=
    Plucker.infer_sound (p := ⟨2,0,5,7,9⟩) ht15
      (by decide : Plucker.infer ⟨2,0,5,7,9⟩ tb15 = some (Bracket.fact (2,7,9) true))
  let tb16 := (Bracket.fact (2,7,9) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  exact ht16

def seeds : List Endpoint := [⟨areaIndex (3,1,8), false, (69/100)⟩, ⟨areaIndex (3,5,1), false, (220/251)⟩, ⟨areaIndex (3,4,1), false, (220/251)⟩, ⟨areaIndex (3,4,5), false, (31657/55000)⟩, ⟨areaIndex (2,4,1), false, (220/251)⟩, ⟨areaIndex (2,4,5), false, (69/100)⟩, ⟨areaIndex (0,4,8), false, (189/251)⟩, ⟨areaIndex (0,4,1), false, (189/251)⟩, ⟨areaIndex (0,4,5), false, (69/100)⟩, ⟨areaIndex (0,3,5), false, (220/251)⟩, ⟨areaIndex (0,2,1), false, (5983173/13805000)⟩, ⟨areaIndex (0,2,4), false, (69/100)⟩, ⟨areaIndex (1,6,7), true, (93/1000)⟩, ⟨areaIndex (5,6,7), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (4,7,8), true, (93/1000)⟩, ⟨areaIndex (4,6,7), true, (93/1000)⟩, ⟨areaIndex (4,1,9), true, (93/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,1,6), true, (279/1000)⟩, ⟨areaIndex (4,5,8), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,6), true, (279/1000)⟩, ⟨areaIndex (4,5,1), true, (31/251)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (347/500)⟩, ⟨areaIndex (3,4,5), true, (31/251)⟩, ⟨areaIndex (2,6,7), true, (93/1000)⟩, ⟨areaIndex (2,5,7), true, (93/1000)⟩, ⟨areaIndex (2,5,6), true, (93/1000)⟩, ⟨areaIndex (2,5,1), true, (279/1000)⟩, ⟨areaIndex (2,4,7), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (347/500)⟩, ⟨areaIndex (2,4,5), true, (279/1000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,7), true, (93/1000)⟩, ⟨areaIndex (2,3,4), true, (93/1000)⟩, ⟨areaIndex (0,7,8), true, (279/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,6,7), true, (93/1000)⟩, ⟨areaIndex (0,1,6), true, (93/1000)⟩, ⟨areaIndex (0,4,8), true, (279/1000)⟩, ⟨areaIndex (0,4,7), true, (93/1000)⟩, ⟨areaIndex (0,4,6), true, (93/1000)⟩, ⟨areaIndex (0,4,1), true, (279/1000)⟩, ⟨areaIndex (0,4,5), true, (279/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,2,7), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,5), true, (279/1000)⟩, ⟨areaIndex (0,2,4), true, (279/1000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds (p.upper_in_radial_octagon 0 p.upperP) (p.upper_in_radial_octagon 1 p.upperQ)
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((5983173/13805000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [(rel.index facts false).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,3,4,5,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C6

namespace C7
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [(rel.index facts true).getD []]
end C7

namespace C8
def rel : Relation := Relation.six 2 7 3 4 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C8

namespace C9
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [(rel.index facts true).getD []]
end C9

namespace C10
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [(rel.index facts true).getD []]
end C10

namespace C11
def rel : Relation := Relation.six 5 6 2 3 4 1
def clause : Clause := [(rel.index facts true).getD []]
end C11

namespace C12
def rel : Relation := Relation.six 6 7 2 3 4 1
def clause : Clause := [(rel.index facts false).getD []]
end C12

namespace C13
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C13

namespace C14
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C14

namespace C15
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C15

namespace C16
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C16

namespace C17
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C17

namespace C18
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C18

namespace C19
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C19

namespace C20
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C22

namespace C23
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [(rel.index facts false).getD []]
end C24

namespace C25
def rel : Relation := Relation.six 0 4 2 1 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def rel : Relation := Relation.supportPent (5,4,8,3,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C29

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel true (by decide) (by decide +kernel),
    equation_clause hs C2.rel true (by decide) (by decide +kernel),
    equation_clause hs C3.rel false (by decide) (by decide +kernel),
    equation_clause hs C4.rel false (by decide) (by decide +kernel),
    equation_clause hs C5.rel true (by decide) (by decide +kernel),
    equation_clause hs C6.rel false (by decide) (by decide +kernel),
    equation_clause hs C7.rel true (by decide) (by decide +kernel),
    equation_clause hs C8.rel false (by decide) (by decide +kernel),
    equation_clause hs C9.rel true (by decide) (by decide +kernel),
    equation_clause hs C10.rel true (by decide) (by decide +kernel),
    equation_clause hs C11.rel true (by decide) (by decide +kernel),
    equation_clause hs C12.rel false (by decide) (by decide +kernel),
    equation_clause hs C13.rel true (by decide) (by decide +kernel),
    equation_clause hs C14.rel true (by decide) (by decide +kernel),
    equation_clause hs C15.rel true (by decide) (by decide +kernel),
    equation_clause hs C16.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C18.terms (by simpa [C18.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C19.terms (by
      have h := p.upper_area.1
      norm_num [C19.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    equation_clause hs C20.rel true (by decide) (by decide +kernel),
    equation_clause hs C21.rel true (by decide) (by decide +kernel),
    equation_clause hs C22.rel false (by decide) (by decide +kernel),
    equation_clause hs C23.rel true (by decide) (by decide +kernel),
    equation_clause hs C24.rel false (by decide) (by decide +kernel),
    equation_clause hs C25.rel true (by decide) (by decide +kernel),
    equation_clause hs C26.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,4,8,3,6) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C29.terms (by
      have h := p.upper_area.2
      norm_num [C29.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [4, 33, 18], ⟨areaIndex (2,1,7), false, (138099/200000)⟩⟩, ⟨.polynomial 1, [55, 35, 52, 39, 12], ⟨areaIndex (2,3,1), true, (106073/1000000)⟩⟩, ⟨.polynomial 2, [0, 28, 38, 29, 2], ⟨areaIndex (2,3,4), true, (21567/200000)⟩⟩, ⟨.polynomial 3, [56, 21, 47, 37, 10], ⟨areaIndex (2,4,7), true, (120173/1000000)⟩⟩, ⟨.polynomial 4, [55, 31, 50, 2, 8], ⟨areaIndex (0,3,1), true, (107401/1000000)⟩⟩, ⟨.polynomial 5, [3, 24, 39, 29, 7], ⟨areaIndex (2,1,6), true, (107401/1000000)⟩⟩, ⟨.polynomial 6, [31, 25, 30, 29, 8], ⟨areaIndex (5,1,6), true, (74101/500000)⟩⟩, ⟨.polynomial 7, [53, 37, 25, 59, 51, 39, 12], ⟨areaIndex (0,1,7), true, (112813/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (0,1,7), true, (112813/1000000)⟩, ⟨areaIndex (5,1,6), true, (74101/500000)⟩, ⟨areaIndex (2,1,6), true, (107401/1000000)⟩, ⟨areaIndex (0,3,1), true, (107401/1000000)⟩, ⟨areaIndex (2,4,7), true, (120173/1000000)⟩, ⟨areaIndex (2,3,4), true, (21567/200000)⟩, ⟨areaIndex (2,3,1), true, (106073/1000000)⟩, ⟨areaIndex (2,1,7), false, (138099/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [35, 37, 27, 45, 32, 4, 7], ⟨areaIndex (3,4,6), true, (29447/200000)⟩⟩, ⟨.polynomial 9, [56, 33, 31, 4, 54, 34, 11], ⟨areaIndex (0,5,6), true, (108823/1000000)⟩⟩, ⟨.polynomial 10, [45, 34, 32, 8, 41, 37, 11], ⟨areaIndex (2,4,6), true, (34251/250000)⟩⟩, ⟨.polynomial 11, [8, 4, 38, 42, 9, 33, 15], ⟨areaIndex (3,5,6), true, (62817/500000)⟩⟩, ⟨.polynomial 12, [9, 24, 39, 41, 10, 28, 16], ⟨areaIndex (3,6,7), true, (96333/1000000)⟩⟩, ⟨.polynomial 13, [63, 58, 2], ⟨areaIndex (0,2,4), true, (80751/250000)⟩⟩, ⟨.polynomial 14, [62, 59, 5], ⟨areaIndex (0,3,4), true, (66647/200000)⟩⟩, ⟨.polynomial 15, [59, 7, 33], ⟨areaIndex (0,4,1), true, (298813/1000000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (0,4,1), true, (298813/1000000)⟩, ⟨areaIndex (0,3,4), true, (66647/200000)⟩, ⟨areaIndex (0,2,4), true, (80751/250000)⟩, ⟨areaIndex (3,6,7), true, (96333/1000000)⟩, ⟨areaIndex (3,5,6), true, (62817/500000)⟩, ⟨areaIndex (2,4,6), true, (34251/250000)⟩, ⟨areaIndex (0,5,6), true, (108823/1000000)⟩, ⟨areaIndex (3,4,6), true, (29447/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [10, 45, 28], ⟨areaIndex (2,1,7), true, (293401/1000000)⟩⟩, ⟨.polynomial 17, [1, 25], ⟨areaIndex (0,5,1), true, (97267/1000000)⟩⟩, ⟨.polynomial 18, [15], ⟨areaIndex (2,3,1), true, (21567/200000)⟩⟩, ⟨.polynomial 19, [46], ⟨areaIndex (4,5,1), false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [29, 8, 10, 68, 63, 46, 40], ⟨areaIndex (4,6,8), true, (5983/50000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,2, true⟩, [28, 39, 13, 65, 32, 31], ⟨areaIndex (0,2,7), false, (573089/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [29, 40, 14, 66, 8, 56], ⟨areaIndex (2,4,7), true, (15701/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,1, false⟩, [30, 41, 15, 67, 74, 27], ⟨areaIndex (2,1,7), false, (1297/2000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (2,1,7), false, (1297/2000)⟩, ⟨areaIndex (2,4,7), true, (15701/125000)⟩, ⟨areaIndex (0,2,7), false, (573089/1000000)⟩, ⟨areaIndex (4,6,8), true, (5983/50000)⟩, ⟨areaIndex (4,5,1), false, (153/500)⟩, ⟨areaIndex (2,3,1), true, (21567/200000)⟩, ⟨areaIndex (0,5,1), true, (97267/1000000)⟩, ⟨areaIndex (2,1,7), true, (293401/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [31, 42, 16, 68, 9, 51], ⟨areaIndex (3,4,7), true, (126871/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [29, 43, 8, 2, 6, 27], ⟨areaIndex (3,1,7), false, (129289/200000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [2, 38, 55, 20, 23, 53, 1], ⟨areaIndex (3,4,6), true, (24381/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [29, 46, 51, 0, 8, 61], ⟨areaIndex (2,1,6), true, (107961/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [30, 47, 52, 1, 56, 29], ⟨areaIndex (3,5,6), false, (49139/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [31, 48, 53, 2, 32, 9], ⟨areaIndex (4,5,6), false, (11363/25000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [32, 49, 54, 3, 32], ⟨areaIndex (4,1,6), false, (588447/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [5, 43, 18, 55, 85, 82, 80], ⟨areaIndex (0,2,6), true, (59879/500000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (0,2,6), true, (59879/500000)⟩, ⟨areaIndex (4,1,6), false, (588447/1000000)⟩, ⟨areaIndex (4,5,6), false, (11363/25000)⟩, ⟨areaIndex (3,5,6), false, (49139/100000)⟩, ⟨areaIndex (2,1,6), true, (107961/1000000)⟩, ⟨areaIndex (3,4,6), true, (24381/125000)⟩, ⟨areaIndex (3,1,7), false, (129289/200000)⟩, ⟨areaIndex (3,4,7), true, (126871/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [2, 45, 48, 53, 16, 14, 74], ⟨areaIndex (0,1,7), true, (8499/62500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [2, 45, 49, 51, 67, 22], ⟨areaIndex (2,4,7), true, (65667/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [3, 46, 50, 52, 61, 7], ⟨areaIndex (3,4,7), true, (140507/1000000)⟩⟩, ⟨.polynomial 20, [3, 76, 64], ⟨areaIndex (0,2,7), true, (152879/500000)⟩⟩, ⟨.polynomial 21, [80, 3, 54], ⟨areaIndex (0,4,1), true, (5031/15625)⟩⟩, ⟨.polynomial 22, [82, 77, 16], ⟨areaIndex (0,4,8), true, (15283/50000)⟩⟩, ⟨.polynomial 23, [4, 68, 59], ⟨areaIndex (2,4,5), true, (158667/500000)⟩⟩, ⟨.polynomial 24, [11, 68, 51], ⟨areaIndex (2,1,7), true, (293961/1000000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (2,1,7), true, (293961/1000000)⟩, ⟨areaIndex (2,4,5), true, (158667/500000)⟩, ⟨areaIndex (0,4,8), true, (15283/50000)⟩, ⟨areaIndex (0,4,1), true, (5031/15625)⟩, ⟨areaIndex (0,2,7), true, (152879/500000)⟩, ⟨areaIndex (3,4,7), true, (140507/1000000)⟩, ⟨areaIndex (2,4,7), true, (65667/500000)⟩, ⟨areaIndex (0,1,7), true, (8499/62500)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 1, [94, 74, 91, 37, 51], ⟨areaIndex (2,3,1), true, (108073/1000000)⟩⟩, ⟨.polynomial 2, [0, 67, 77, 68, 41], ⟨areaIndex (2,3,4), true, (21621/200000)⟩⟩, ⟨.polynomial 5, [1, 61, 76, 66, 44], ⟨areaIndex (2,1,6), true, (108037/1000000)⟩⟩, ⟨.polynomial 25, [0, 87, 72, 6, 3, 88, 54], ⟨areaIndex (1,6,7), true, (4879/50000)⟩⟩, ⟨.polynomial 10, [5, 68, 66, 3, 75, 71, 45], ⟨areaIndex (2,4,6), true, (35427/250000)⟩⟩, ⟨.polynomial 12, [3, 1, 72, 74, 4, 61, 49], ⟨areaIndex (3,6,7), true, (48569/500000)⟩⟩, ⟨.polynomial 16, [3, 75, 2], ⟨areaIndex (2,1,7), true, (298617/1000000)⟩⟩, ⟨.polynomial 26, [65, 63, 3], ⟨areaIndex (4,1,6), true, (14179/50000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (4,1,6), true, (14179/50000)⟩, ⟨areaIndex (2,1,7), true, (298617/1000000)⟩, ⟨areaIndex (3,6,7), true, (48569/500000)⟩, ⟨areaIndex (2,4,6), true, (35427/250000)⟩, ⟨areaIndex (1,6,7), true, (4879/50000)⟩, ⟨areaIndex (2,1,6), true, (108037/1000000)⟩, ⟨areaIndex (2,3,4), true, (21621/200000)⟩, ⟨areaIndex (2,3,1), true, (108073/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 27, [10, 59], ⟨areaIndex (2,4,8), true, (12437/125000)⟩⟩, ⟨.polynomial 17, [12, 57], ⟨areaIndex (0,5,1), true, (10481/100000)⟩⟩, ⟨.polynomial 28, [72, 21], ⟨areaIndex (3,4,5), true, (18123/125000)⟩⟩, ⟨.polynomial 18, [9], ⟨areaIndex (2,3,1), true, (21621/200000)⟩⟩, ⟨.polynomial 29, [1], ⟨areaIndex (3,5,1), false, (106877/125000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,8, true⟩, [31, 82, 94, 21, 15, 4, 68], ⟨areaIndex (4,6,8), true, (32141/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [58, 72, 7, 20, 2, 56], ⟨areaIndex (3,1,7), false, (64069/100000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [31, 11, 84, 12, 13, 82, 20], ⟨areaIndex (3,4,6), true, (49381/250000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (3,4,6), true, (49381/250000)⟩, ⟨areaIndex (3,1,7), false, (64069/100000)⟩, ⟨areaIndex (4,6,8), true, (32141/250000)⟩, ⟨areaIndex (3,5,1), false, (106877/125000)⟩, ⟨areaIndex (2,3,1), true, (21621/200000)⟩, ⟨areaIndex (3,4,5), true, (18123/125000)⟩, ⟨areaIndex (0,5,1), true, (10481/100000)⟩, ⟨areaIndex (2,4,8), true, (12437/125000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [58, 8, 80, 0, 4, 90], ⟨areaIndex (2,1,6), true, (27153/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [59, 9, 81, 1, 6, 4], ⟨areaIndex (3,5,6), false, (472281/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [60, 10, 82, 2, 61, 38], ⟨areaIndex (4,5,6), false, (226879/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [61, 11, 83, 3, 61], ⟨areaIndex (4,1,6), false, (585971/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [5, 16, 14, 84, 114, 111, 24], ⟨areaIndex (0,2,6), true, (123883/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [2, 74, 77, 82, 24, 11, 103], ⟨areaIndex (0,1,7), true, (142351/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [2, 18, 78, 80, 96, 17], ⟨areaIndex (2,4,7), true, (26527/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [3, 19, 79, 81, 90, 7], ⟨areaIndex (3,4,7), true, (70747/500000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (3,4,7), true, (70747/500000)⟩, ⟨areaIndex (2,4,7), true, (26527/200000)⟩, ⟨areaIndex (0,1,7), true, (142351/1000000)⟩, ⟨areaIndex (0,2,6), true, (123883/1000000)⟩, ⟨areaIndex (4,1,6), false, (585971/1000000)⟩, ⟨areaIndex (4,5,6), false, (226879/500000)⟩, ⟨areaIndex (3,5,6), false, (472281/1000000)⟩, ⟨areaIndex (2,1,6), true, (27153/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 20, [3, 105, 93], ⟨areaIndex (0,2,7), true, (309883/1000000)⟩⟩, ⟨.polynomial 21, [109, 3, 83], ⟨areaIndex (0,4,1), true, (328351/1000000)⟩⟩, ⟨.polynomial 22, [111, 106, 12], ⟨areaIndex (0,4,8), true, (78641/250000)⟩⟩, ⟨.polynomial 23, [4, 97, 88], ⟨areaIndex (2,4,5), true, (63727/200000)⟩⟩, ⟨.polynomial 24, [11, 97, 24], ⟨areaIndex (2,1,7), true, (37399/125000)⟩⟩, ⟨.polynomial 1, [123, 103, 120, 27, 80], ⟨areaIndex (2,3,1), true, (108109/1000000)⟩⟩, ⟨.polynomial 2, [0, 96, 106, 97, 70], ⟨areaIndex (2,3,4), true, (10811/100000)⟩⟩, ⟨.polynomial 5, [1, 23, 105, 95, 73], ⟨areaIndex (2,1,6), true, (54307/500000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (2,1,6), true, (54307/500000)⟩, ⟨areaIndex (2,3,4), true, (10811/100000)⟩, ⟨areaIndex (2,3,1), true, (108109/1000000)⟩, ⟨areaIndex (2,1,7), true, (37399/125000)⟩, ⟨areaIndex (2,4,5), true, (63727/200000)⟩, ⟨areaIndex (0,4,8), true, (78641/250000)⟩, ⟨areaIndex (0,4,1), true, (328351/1000000)⟩, ⟨areaIndex (0,2,7), true, (309883/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 25, [0, 116, 101, 6, 3, 117, 83], ⟨areaIndex (1,6,7), true, (99221/1000000)⟩⟩, ⟨.polynomial 10, [5, 97, 95, 3, 104, 100, 20], ⟨areaIndex (2,4,6), true, (145421/1000000)⟩⟩, ⟨.polynomial 12, [3, 1, 101, 103, 4, 90, 78], ⟨areaIndex (3,6,7), true, (19469/200000)⟩⟩, ⟨.polynomial 16, [3, 104, 2], ⟨areaIndex (2,1,7), true, (60167/200000)⟩⟩, ⟨.polynomial 26, [94, 92, 3], ⟨areaIndex (4,1,6), true, (285221/1000000)⟩⟩, ⟨.polynomial 27, [10, 88], ⟨areaIndex (2,4,8), true, (51197/500000)⟩⟩, ⟨.polynomial 17, [12, 86], ⟨areaIndex (0,5,1), true, (53441/500000)⟩⟩, ⟨.polynomial 28, [101, 21], ⟨areaIndex (3,4,5), true, (37549/250000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (3,4,5), true, (37549/250000)⟩, ⟨areaIndex (0,5,1), true, (53441/500000)⟩, ⟨areaIndex (2,4,8), true, (51197/500000)⟩, ⟨areaIndex (4,1,6), true, (285221/1000000)⟩, ⟨areaIndex (2,1,7), true, (60167/200000)⟩, ⟨areaIndex (3,6,7), true, (19469/200000)⟩, ⟨areaIndex (2,4,6), true, (145421/1000000)⟩, ⟨areaIndex (1,6,7), true, (99221/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 18, [9], ⟨areaIndex (2,3,1), true, (10811/100000)⟩⟩, ⟨.polynomial 29, [1], ⟨areaIndex (3,5,1), false, (212451/250000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,8, true⟩, [60, 111, 123, 21, 15, 4, 97], ⟨areaIndex (4,6,8), true, (130479/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [89, 0, 123, 128, 137, 12, 119], ⟨areaIndex (2,3,6), true, (47433/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [88, 102, 8, 21, 3, 86], ⟨areaIndex (3,1,7), false, (639389/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [61, 12, 114, 13, 14, 112, 21], ⟨areaIndex (3,4,6), true, (98861/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [88, 9, 110, 0, 5, 120], ⟨areaIndex (2,1,6), true, (6801/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [89, 10, 111, 1, 7, 5], ⟨areaIndex (3,5,6), false, (116791/250000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (3,5,6), false, (116791/250000)⟩, ⟨areaIndex (2,1,6), true, (6801/62500)⟩, ⟨areaIndex (3,4,6), true, (98861/500000)⟩, ⟨areaIndex (3,1,7), false, (639389/1000000)⟩, ⟨areaIndex (2,3,6), true, (47433/500000)⟩, ⟨areaIndex (4,6,8), true, (130479/1000000)⟩, ⟨areaIndex (3,5,1), false, (212451/250000)⟩, ⟨areaIndex (2,3,1), true, (10811/100000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [90, 11, 112, 2, 91, 68], ⟨areaIndex (4,5,6), false, (453697/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [91, 12, 113, 3, 91], ⟨areaIndex (4,1,6), false, (585773/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [5, 17, 15, 114, 144, 141, 25], ⟨areaIndex (0,2,6), true, (24909/200000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [2, 104, 107, 112, 25, 12, 133], ⟨areaIndex (0,1,7), true, (18011/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [2, 19, 108, 110, 126, 18], ⟨areaIndex (2,4,7), true, (13327/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [3, 20, 109, 111, 120, 7], ⟨areaIndex (3,4,7), true, (141573/1000000)⟩⟩, ⟨.polynomial 20, [3, 135, 123], ⟨areaIndex (0,2,7), true, (62109/200000)⟩⟩, ⟨.polynomial 21, [139, 3, 113], ⟨areaIndex (0,4,1), true, (41261/125000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (0,4,1), true, (41261/125000)⟩, ⟨areaIndex (0,2,7), true, (62109/200000)⟩, ⟨areaIndex (3,4,7), true, (141573/1000000)⟩, ⟨areaIndex (2,4,7), true, (13327/100000)⟩, ⟨areaIndex (0,1,7), true, (18011/125000)⟩, ⟨areaIndex (0,2,6), true, (24909/200000)⟩, ⟨areaIndex (4,1,6), false, (585773/1000000)⟩, ⟨areaIndex (4,5,6), false, (453697/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 22, [141, 136, 13], ⟨areaIndex (0,4,8), true, (316479/1000000)⟩⟩, ⟨.polynomial 23, [4, 127, 118], ⟨areaIndex (2,4,5), true, (31927/100000)⟩⟩, ⟨.polynomial 24, [11, 127, 25], ⟨areaIndex (2,1,7), true, (301037/1000000)⟩⟩, ⟨.polynomial 25, [12, 143, 128, 3, 0, 144, 110], ⟨areaIndex (1,6,7), true, (99731/1000000)⟩⟩, ⟨.polynomial 10, [2, 124, 122, 19, 131, 127, 18], ⟨areaIndex (2,4,6), true, (73191/500000)⟩⟩, ⟨.polynomial 12, [30, 1, 128, 130, 20, 117, 105], ⟨areaIndex (3,6,7), true, (1522/15625)⟩⟩, ⟨.polynomial 16, [15, 131, 2], ⟨areaIndex (2,1,7), true, (301547/1000000)⟩⟩, ⟨.polynomial 26, [121, 119, 3], ⟨areaIndex (4,1,6), true, (285731/1000000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (4,1,6), true, (285731/1000000)⟩, ⟨areaIndex (2,1,7), true, (301547/1000000)⟩, ⟨areaIndex (3,6,7), true, (1522/15625)⟩, ⟨areaIndex (2,4,6), true, (73191/500000)⟩, ⟨areaIndex (1,6,7), true, (99731/1000000)⟩, ⟨areaIndex (2,1,7), true, (301037/1000000)⟩, ⟨areaIndex (2,4,5), true, (31927/100000)⟩, ⟨areaIndex (0,4,8), true, (316479/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 27, [7, 115], ⟨areaIndex (2,4,8), true, (51509/500000)⟩⟩, ⟨.polynomial 17, [9, 113], ⟨areaIndex (0,5,1), true, (13431/125000)⟩⟩, ⟨.polynomial 28, [128, 18], ⟨areaIndex (3,4,5), true, (151591/1000000)⟩⟩, ⟨.polynomial 29, [0], ⟨areaIndex (3,5,1), false, (848409/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,8, true⟩, [86, 137, 149, 17, 11, 3, 123], ⟨areaIndex (4,6,8), true, (130891/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [113, 127, 6, 16, 28, 111], ⟨areaIndex (3,1,7), false, (319377/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [86, 10, 139, 23, 39, 137, 16], ⟨areaIndex (3,4,6), true, (98873/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [113, 7, 135, 0, 30, 145], ⟨areaIndex (2,1,6), true, (108879/1000000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (2,1,6), true, (108879/1000000)⟩, ⟨areaIndex (3,4,6), true, (98873/500000)⟩, ⟨areaIndex (3,1,7), false, (319377/500000)⟩, ⟨areaIndex (4,6,8), true, (130891/1000000)⟩, ⟨areaIndex (3,5,1), false, (848409/1000000)⟩, ⟨areaIndex (3,4,5), true, (151591/1000000)⟩, ⟨areaIndex (0,5,1), true, (13431/125000)⟩, ⟨areaIndex (2,4,8), true, (51509/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [114, 8, 136, 1, 5, 4], ⟨areaIndex (3,5,6), false, (465729/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [115, 9, 137, 2, 116, 93], ⟨areaIndex (4,5,6), false, (45369/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [116, 10, 138, 3, 116], ⟨areaIndex (4,1,6), false, (585749/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [5, 15, 13, 139, 169, 166, 20], ⟨areaIndex (0,2,6), true, (124673/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [2, 129, 132, 137, 20, 10, 158], ⟨areaIndex (0,1,7), true, (144561/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [2, 17, 133, 135, 151, 16], ⟨areaIndex (2,4,7), true, (33357/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [3, 18, 134, 136, 145, 7], ⟨areaIndex (3,4,7), true, (141583/1000000)⟩⟩, ⟨.polynomial 20, [3, 160, 148], ⟨areaIndex (0,2,7), true, (310673/1000000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (0,2,7), true, (310673/1000000)⟩, ⟨areaIndex (3,4,7), true, (141583/1000000)⟩, ⟨areaIndex (2,4,7), true, (33357/250000)⟩, ⟨areaIndex (0,1,7), true, (144561/1000000)⟩, ⟨areaIndex (0,2,6), true, (124673/1000000)⟩, ⟨areaIndex (4,1,6), false, (585749/1000000)⟩, ⟨areaIndex (4,5,6), false, (45369/100000)⟩, ⟨areaIndex (3,5,6), false, (465729/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 21, [164, 3, 138], ⟨areaIndex (0,4,1), true, (330561/1000000)⟩⟩, ⟨.polynomial 22, [166, 161, 12], ⟨areaIndex (0,4,8), true, (316891/1000000)⟩⟩, ⟨.polynomial 23, [4, 152, 143], ⟨areaIndex (2,4,5), true, (79857/250000)⟩⟩, ⟨.polynomial 24, [11, 152, 23], ⟨areaIndex (2,1,7), true, (30161/100000)⟩⟩, ⟨.polynomial 25, [12, 168, 153, 3, 0, 169, 135], ⟨areaIndex (1,6,7), true, (2497/25000)⟩⟩, ⟨.polynomial 10, [2, 149, 147, 44, 156, 152, 17], ⟨areaIndex (2,4,6), true, (1833/12500)⟩⟩, ⟨.polynomial 12, [55, 1, 153, 155, 45, 142, 130], ⟨areaIndex (3,6,7), true, (97427/1000000)⟩⟩, ⟨.polynomial 16, [15, 156, 2], ⟨areaIndex (2,1,7), true, (301759/1000000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (2,1,7), true, (301759/1000000)⟩, ⟨areaIndex (3,6,7), true, (97427/1000000)⟩, ⟨areaIndex (2,4,6), true, (1833/12500)⟩, ⟨areaIndex (1,6,7), true, (2497/25000)⟩, ⟨areaIndex (2,1,7), true, (30161/100000)⟩, ⟨areaIndex (2,4,5), true, (79857/250000)⟩, ⟨areaIndex (0,4,8), true, (316891/1000000)⟩, ⟨areaIndex (0,4,1), true, (330561/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 26, [146, 144, 3], ⟨areaIndex (4,1,6), true, (7147/25000)⟩⟩, ⟨.polynomial 27, [7, 140], ⟨areaIndex (2,4,8), true, (6447/62500)⟩⟩, ⟨.polynomial 17, [9, 138], ⟨areaIndex (0,5,1), true, (107601/1000000)⟩⟩, ⟨.polynomial 28, [153, 18], ⟨areaIndex (3,4,5), true, (151983/1000000)⟩⟩, ⟨.polynomial 29, [0], ⟨areaIndex (3,5,1), false, (848017/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,8, true⟩, [111, 162, 174, 17, 11, 3, 148], ⟨areaIndex (4,6,8), true, (6549/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [138, 152, 6, 16, 53, 136], ⟨areaIndex (3,1,7), false, (159649/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [111, 10, 164, 23, 64, 162, 16], ⟨areaIndex (3,4,6), true, (197751/1000000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (3,4,6), true, (197751/1000000)⟩, ⟨areaIndex (3,1,7), false, (159649/250000)⟩, ⟨areaIndex (4,6,8), true, (6549/50000)⟩, ⟨areaIndex (3,5,1), false, (848017/1000000)⟩, ⟨areaIndex (3,4,5), true, (151983/1000000)⟩, ⟨areaIndex (0,5,1), true, (107601/1000000)⟩, ⟨areaIndex (2,4,8), true, (6447/62500)⟩, ⟨areaIndex (4,1,6), true, (7147/25000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [138, 7, 160, 0, 55, 170], ⟨areaIndex (2,1,6), true, (54449/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [139, 8, 161, 1, 140, 117], ⟨areaIndex (4,5,6), false, (453689/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [140, 9, 162, 2, 140], ⟨areaIndex (4,1,6), false, (36609/62500)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [4, 14, 12, 163, 193, 190, 19], ⟨areaIndex (0,2,6), true, (1247/10000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [2, 153, 156, 161, 19, 9, 182], ⟨areaIndex (0,1,7), true, (144689/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [2, 16, 157, 159, 175, 15], ⟨areaIndex (2,4,7), true, (13347/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [3, 17, 158, 160, 169, 6], ⟨areaIndex (3,4,7), true, (28317/200000)⟩⟩, ⟨.polynomial 20, [3, 184, 172], ⟨areaIndex (0,2,7), true, (3107/10000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (0,2,7), true, (3107/10000)⟩, ⟨areaIndex (3,4,7), true, (28317/200000)⟩, ⟨areaIndex (2,4,7), true, (13347/100000)⟩, ⟨areaIndex (0,1,7), true, (144689/1000000)⟩, ⟨areaIndex (0,2,6), true, (1247/10000)⟩, ⟨areaIndex (4,1,6), false, (36609/62500)⟩, ⟨areaIndex (4,5,6), false, (453689/1000000)⟩, ⟨areaIndex (2,1,6), true, (54449/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 21, [188, 3, 162], ⟨areaIndex (0,4,1), true, (330689/1000000)⟩⟩, ⟨.polynomial 22, [190, 185, 11], ⟨areaIndex (0,4,8), true, (15849/50000)⟩⟩, ⟨.polynomial 23, [4, 176, 167], ⟨areaIndex (2,4,5), true, (31947/100000)⟩⟩, ⟨.polynomial 24, [10, 176, 22], ⟨areaIndex (2,1,7), true, (150889/500000)⟩⟩, ⟨.polynomial 25, [11, 192, 177, 3, 0, 193, 159], ⟨areaIndex (1,6,7), true, (99923/1000000)⟩⟩, ⟨.polynomial 10, [2, 173, 171, 68, 180, 176, 16], ⟨areaIndex (2,4,6), true, (146713/1000000)⟩⟩, ⟨.polynomial 12, [79, 1, 177, 179, 69, 166, 154], ⟨areaIndex (3,6,7), true, (12179/125000)⟩⟩, ⟨.polynomial 16, [14, 180, 2], ⟨areaIndex (2,1,7), true, (301821/1000000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (2,1,7), true, (301821/1000000)⟩, ⟨areaIndex (3,6,7), true, (12179/125000)⟩, ⟨areaIndex (2,4,6), true, (146713/1000000)⟩, ⟨areaIndex (1,6,7), true, (99923/1000000)⟩, ⟨areaIndex (2,1,7), true, (150889/500000)⟩, ⟨areaIndex (2,4,5), true, (31947/100000)⟩, ⟨areaIndex (0,4,8), true, (15849/50000)⟩, ⟨areaIndex (0,4,1), true, (330689/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 26, [170, 168, 3], ⟨areaIndex (4,1,6), true, (285923/1000000)⟩⟩, ⟨.polynomial 27, [7, 164], ⟨areaIndex (2,4,8), true, (103181/1000000)⟩⟩, ⟨.polynomial 17, [9, 162], ⟨areaIndex (0,5,1), true, (107643/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,8, true⟩, [133, 184, 196, 15, 9, 1, 170], ⟨areaIndex (4,6,8), true, (130999/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [160, 174, 4, 14, 75, 158], ⟨areaIndex (3,1,7), false, (319277/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [133, 8, 186, 20, 86, 184, 14], ⟨areaIndex (3,4,6), true, (24719/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [160, 5, 182, 0, 77, 192], ⟨areaIndex (2,1,6), true, (108903/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [161, 6, 183, 1, 162, 139], ⟨areaIndex (4,5,6), false, (56711/125000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (4,5,6), false, (56711/125000)⟩, ⟨areaIndex (2,1,6), true, (108903/1000000)⟩, ⟨areaIndex (3,4,6), true, (24719/125000)⟩, ⟨areaIndex (3,1,7), false, (319277/500000)⟩, ⟨areaIndex (4,6,8), true, (130999/1000000)⟩, ⟨areaIndex (0,5,1), true, (107643/1000000)⟩, ⟨areaIndex (2,4,8), true, (103181/1000000)⟩, ⟨areaIndex (4,1,6), true, (285923/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [162, 7, 184, 2, 162], ⟨areaIndex (4,1,6), false, (585743/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [4, 12, 10, 185, 215, 212, 17], ⟨areaIndex (0,2,6), true, (62353/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [2, 175, 178, 183, 17, 7, 204], ⟨areaIndex (0,1,7), true, (36181/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [2, 14, 179, 181, 92, 82, 79], ⟨areaIndex (2,3,7), true, (24807/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [3, 15, 180, 182, 198, 14], ⟨areaIndex (2,4,7), true, (66741/500000)⟩⟩, ⟨.polynomial 20, [3, 206, 194], ⟨areaIndex (0,2,7), true, (155353/500000)⟩⟩, ⟨.polynomial 21, [210, 3, 184], ⟨areaIndex (0,4,1), true, (82681/250000)⟩⟩, ⟨.polynomial 22, [212, 207, 11], ⟨areaIndex (0,4,8), true, (316999/1000000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (0,4,8), true, (316999/1000000)⟩, ⟨areaIndex (0,4,1), true, (82681/250000)⟩, ⟨areaIndex (0,2,7), true, (155353/500000)⟩, ⟨areaIndex (2,4,7), true, (66741/500000)⟩, ⟨areaIndex (2,3,7), true, (24807/250000)⟩, ⟨areaIndex (0,1,7), true, (36181/250000)⟩, ⟨areaIndex (0,2,6), true, (62353/500000)⟩, ⟨areaIndex (4,1,6), false, (585743/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 24, [9, 197, 19], ⟨areaIndex (2,1,7), true, (150913/500000)⟩⟩, ⟨.polynomial 25, [10, 213, 198, 2, 0, 214, 180], ⟨areaIndex (1,6,7), true, (49967/500000)⟩⟩, ⟨.polynomial 12, [99, 0, 197, 199, 89, 186, 174], ⟨areaIndex (3,6,7), true, (97433/1000000)⟩⟩, ⟨.polynomial 16, [12, 200, 1], ⟨areaIndex (2,1,7), true, (301837/1000000)⟩⟩, ⟨.polynomial 26, [190, 188, 2], ⟨areaIndex (4,1,6), true, (142967/500000)⟩⟩, ⟨.polynomial 27, [5, 184], ⟨areaIndex (2,4,8), true, (103187/1000000)⟩⟩, ⟨.polynomial 17, [7, 182], ⟨areaIndex (0,5,1), true, (21531/200000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,8, true⟩, [153, 204, 216, 13, 7, 1, 190], ⟨areaIndex (4,6,8), true, (131003/1000000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (4,6,8), true, (131003/1000000)⟩, ⟨areaIndex (0,5,1), true, (21531/200000)⟩, ⟨areaIndex (2,4,8), true, (103187/1000000)⟩, ⟨areaIndex (4,1,6), true, (142967/500000)⟩, ⟨areaIndex (2,1,7), true, (301837/1000000)⟩, ⟨areaIndex (3,6,7), true, (97433/1000000)⟩, ⟨areaIndex (1,6,7), true, (49967/500000)⟩, ⟨areaIndex (2,1,7), true, (150913/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [180, 194, 4, 11, 95, 178], ⟨areaIndex (3,1,7), false, (319271/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [179, 4, 201, 19, 96, 211], ⟨areaIndex (2,1,6), true, (13613/125000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [1, 8, 7, 202, 232, 229, 12], ⟨areaIndex (0,2,6), true, (124707/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [19, 192, 195, 200, 12, 4, 221], ⟨areaIndex (0,1,7), true, (72367/500000)⟩⟩, ⟨.polynomial 21, [224, 0, 198], ⟨areaIndex (0,4,1), true, (165367/500000)⟩⟩, ⟨.polynomial 22, [226, 221, 5], ⟨areaIndex (0,4,8), true, (317003/1000000)⟩⟩, ⟨.polynomial 24, [4, 211, 12], ⟨areaIndex (2,1,7), true, (150919/500000)⟩⟩, ⟨.polynomial 25, [5, 227, 212, 2, 0, 228, 194], ⟨areaIndex (1,6,7), true, (49969/500000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (1,6,7), true, (49969/500000)⟩, ⟨areaIndex (2,1,7), true, (150919/500000)⟩, ⟨areaIndex (0,4,8), true, (317003/1000000)⟩, ⟨areaIndex (0,4,1), true, (165367/500000)⟩, ⟨areaIndex (0,1,7), true, (72367/500000)⟩, ⟨areaIndex (0,2,6), true, (124707/1000000)⟩, ⟨areaIndex (2,1,6), true, (13613/125000)⟩, ⟨areaIndex (3,1,7), false, (319271/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 26, [202, 200, 0], ⟨areaIndex (4,1,6), true, (142969/500000)⟩⟩, ⟨.polynomial 27, [3, 196], ⟨areaIndex (2,4,8), true, (25797/250000)⟩⟩, ⟨.polynomial 17, [5, 194], ⟨areaIndex (0,5,1), true, (53829/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,8, true⟩, [165, 216, 228, 8, 5, 1, 202], ⟨areaIndex (4,6,8), true, (32751/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [190, 3, 212, 30, 107, 222], ⟨areaIndex (2,1,6), true, (21781/200000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [29, 202, 205, 210, 8, 2, 231], ⟨areaIndex (0,1,7), true, (4523/31250)⟩⟩, ⟨.polynomial 21, [234, 0, 208], ⟨areaIndex (0,4,1), true, (20671/62500)⟩⟩, ⟨.polynomial 22, [236, 231, 3], ⟨areaIndex (0,4,8), true, (79251/250000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (0,4,8), true, (79251/250000)⟩, ⟨areaIndex (0,4,1), true, (20671/62500)⟩, ⟨areaIndex (0,1,7), true, (4523/31250)⟩, ⟨areaIndex (2,1,6), true, (21781/200000)⟩, ⟨areaIndex (4,6,8), true, (32751/250000)⟩, ⟨areaIndex (0,5,1), true, (53829/500000)⟩, ⟨areaIndex (2,4,8), true, (25797/250000)⟩, ⟨areaIndex (4,1,6), true, (142969/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 24, [3, 221, 8], ⟨areaIndex (2,1,7), true, (301843/1000000)⟩⟩, ⟨.polynomial 25, [4, 237, 222, 2, 0, 238, 204], ⟨areaIndex (1,6,7), true, (99939/1000000)⟩⟩, ⟨.polynomial 16, [5, 223, 0], ⟨areaIndex (2,1,7), true, (75461/250000)⟩⟩, ⟨.polynomial 26, [213, 211, 1], ⟨areaIndex (4,1,6), true, (285939/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [36, 209, 212, 217, 5, 9, 238], ⟨areaIndex (0,1,7), true, (144737/1000000)⟩⟩, ⟨.polynomial 21, [241, 0, 215], ⟨areaIndex (0,4,1), true, (330737/1000000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (0,4,1), true, (330737/1000000)⟩, ⟨areaIndex (0,1,7), true, (144737/1000000)⟩, ⟨areaIndex (4,1,6), true, (285939/1000000)⟩, ⟨areaIndex (2,1,7), true, (75461/250000)⟩, ⟨areaIndex (1,6,7), true, (99939/1000000)⟩, ⟨areaIndex (2,1,7), true, (301843/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-79251/250000),[])]
def factor1 : Polynomial := [(1,[5]), (-1,[0]), ((-330737/1000000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]
def factor4 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-47433/500000),[])]
def factor7 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-24807/250000),[])]
def factor8 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-144737/1000000),[])]
def factor9 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-285939/1000000),[])]
def factor10 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-75461/250000),[])]
def factor13 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-279/1000),[])]
def factor16 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation17
def rel : Relation := Relation.quad (0,2,7,5) [6] false
end CoordinateRelation17
def factor17 : Polynomial := [(1,[1, 9]), (-1,[0, 1]), (-1,[4, 9]), (1,[0, 4]), (1,[8]), ((-449/1000),[])]
namespace CoordinateRelation18
def rel : Relation := Relation.quad (2,4,5,6) [7] false
end CoordinateRelation18
def factor18 : Polynomial := [((551/1000),[]), (-1,[3, 4]), (1,[1, 3]), (1,[4, 7]), (-1,[1, 7]), (-1,[6])]
def factor19 : Polynomial := [(-1,[4, 5]), (1,[3, 4]), (1,[5]), ((-347/500),[])]
def factor20 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[5]),(-1,[3])]
def factor22 : Polynomial := [(1,[2]),(-1,[4])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state24, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨areaIndex (0,4,8), true, (79251/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((79251/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,1), true, (330737/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((330737/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,1), true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,6), true, (47433/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((47433/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,7), true, (24807/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((24807/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,7), true, (144737/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((144737/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,6), true, (285939/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((285939/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,1,7), true, (75461/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((75461/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,7,8), true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,7,5) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation17.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation17.rel.index facts true).getD [] = (CoordinateRelation17.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation17.rel.terms) hs (by decide +kernel) hr
    unfold factor17
    norm_num [CoordinateRelation17.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (2,4,5,6) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation18.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation18.rel.index facts true).getD [] = (CoordinateRelation18.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation18.rel.terms) hs (by decide +kernel) hr
    unfold factor18
    norm_num [CoordinateRelation18.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨areaIndex (4,5,1), false, (153/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,5,1)) ≤ (((153/500):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,6,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]

def terminalBox : Box := [((31/251),(272879/500000)), ((31/251),(31657/55000)), ((467779/1000000),(220/251)), ((97273/200000),(220/251)), ((97273/200000),(220/251)), ((97273/200000),(220/251)), ((31/251),(125891/200000)), ((43301/200000),(147639/250000)), ((88279/250000),(220/251)), ((40129/100000),(156699/200000)), ((630603/1000000),1), ((31/251),(559491/1000000)), ((31/251),(31657/55000)), ((324439/500000),1)]

def box0 : Box := [((31/251),(272879/500000)), ((31/251),(31657/55000)), ((23343/55000),(220/251)), ((446507/1000000),(220/251)), ((23343/55000),(220/251)), ((227121/500000),(220/251)), ((31/251),(220/251)), ((62993/500000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((611627/1000000),1), ((31/251),(559491/1000000)), ((31/251),(31657/55000)), ((9957/15625),1)]
def cutGroup0 : List Cut := [⟨0,11,false,(559491/1000000)⟩, ⟨1,0,false,(272879/500000)⟩, ⟨1,5,true,(227121/500000)⟩, ⟨2,10,true,(611627/1000000)⟩, ⟨3,3,true,(446507/1000000)⟩, ⟨4,13,true,(542789/1000000)⟩, ⟨5,13,true,(9957/15625)⟩, ⟨6,7,true,(62993/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(272879/500000)), ((31/251),(31657/55000)), ((23343/55000),(220/251)), ((446507/1000000),(220/251)), ((23343/55000),(220/251)), ((227121/500000),(220/251)), ((31/251),(10317/15625)), ((62993/500000),(147639/250000)), ((30569/100000),(220/251)), ((148191/500000),(156699/200000)), ((611627/1000000),1), ((31/251),(559491/1000000)), ((31/251),(31657/55000)), ((9957/15625),1)]
def cutGroup1 : List Cut := [⟨7,9,true,(65889/500000)⟩, ⟨8,8,true,(24027/125000)⟩, ⟨9,7,false,(147639/250000)⟩, ⟨10,9,false,(156699/200000)⟩, ⟨11,6,false,(10317/15625)⟩, ⟨12,8,true,(49459/200000)⟩, ⟨13,9,true,(148191/500000)⟩, ⟨14,8,true,(30569/100000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(272879/500000)), ((31/251),(31657/55000)), ((23343/55000),(220/251)), ((467779/1000000),(220/251)), ((446507/1000000),(220/251)), ((467779/1000000),(220/251)), ((31/251),(164867/250000)), ((43301/200000),(147639/250000)), ((13787/40000),(220/251)), ((49601/125000),(156699/200000)), ((611627/1000000),1), ((31/251),(559491/1000000)), ((31/251),(31657/55000)), ((9957/15625),1)]
def cutGroup2 : List Cut := [⟨15,9,true,(49601/125000)⟩, ⟨16,4,true,(446507/1000000)⟩, ⟨17,8,true,(168421/500000)⟩, ⟨18,6,false,(164867/250000)⟩, ⟨19,3,true,(467779/1000000)⟩, ⟨20,7,true,(43301/200000)⟩, ⟨14,8,true,(13787/40000)⟩, ⟨21,5,true,(467779/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(272879/500000)), ((31/251),(31657/55000)), ((446507/1000000),(220/251)), ((97273/200000),(220/251)), ((467779/1000000),(220/251)), ((467779/1000000),(220/251)), ((31/251),(12869/20000)), ((43301/200000),(147639/250000)), ((88279/250000),(220/251)), ((40129/100000),(156699/200000)), ((630603/1000000),1), ((31/251),(559491/1000000)), ((31/251),(31657/55000)), ((324439/500000),1)]
def cutGroup3 : List Cut := [⟨22,2,true,(446507/1000000)⟩, ⟨16,4,true,(467779/1000000)⟩, ⟨18,6,false,(12869/20000)⟩, ⟨2,10,true,(630603/1000000)⟩, ⟨19,3,true,(97273/200000)⟩, ⟨5,13,true,(324439/500000)⟩, ⟨14,8,true,(88279/250000)⟩, ⟨15,9,true,(40129/100000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def cutGroup4 : List Cut := [⟨21,5,true,(97273/200000)⟩, ⟨22,2,true,(467779/1000000)⟩, ⟨16,4,true,(97273/200000)⟩, ⟨18,6,false,(125891/200000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state24, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := p.coarseBox_holds (p.upper_in_radial_octagon 0 p.upperP) (p.upper_in_radial_octagon 1 p.upperQ)
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hEHP hEHQ hAEP hAPR hBFP
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  have hstate2 := replayWithCorners_sound hs hx hr hstate1 checked2
  have hstate3 := replayWithCorners_sound hs hx hr hstate2 checked3
  have hstate4 := replayWithCorners_sound hs hx hr hstate3 checked4
  have hstate5 := replayWithCorners_sound hs hx hr hstate4 checked5
  have hstate6 := replayWithCorners_sound hs hx hr hstate5 checked6
  have hstate7 := replayWithCorners_sound hs hx hr hstate6 checked7
  have hstate8 := replayWithCorners_sound hs hx hr hstate7 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  exact coordinate_bounds p hs hstate24


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (2,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (2,5,7) false, Bracket.fact (4,0,7) false, Bracket.fact (7,9,4) false, Bracket.fact (7,9,0) true, Bracket.fact (6,9,0) true, Bracket.fact (7,2,8) true, Bracket.fact (6,2,1) false, Bracket.fact (3,6,5) false, Bracket.fact (6,0,3) true, Bracket.fact (2,6,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,1,7) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,5,6) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,5,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-2073590795491/31375000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-49677662003/1380500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (2,1,7) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((67695730038177/866263750000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (4,6,9) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((2104170007261/25100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (5,6,8) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    have hout : ¬ InTriangle (W 8) (W 2) (W 6) (W 0) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 3 (j := 1) (k := 6) (by decide) (by decide)) ((hP 3).le) (p.vertex_edge_nonneg 3 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 2 6 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,0,8)) (sg := true) ht4 (by decide)) (Bracket.read_sound (b := (0,2,8)) (sg := true) ht4 (by decide))
    apply Bracket.fact_intro (2,6,8) false
    exact h
  let tb5 := (Bracket.fact (2,6,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (6,0,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 0) (W 6) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 2 (j := 1) (k := 6) (by decide) (by decide)) ((hP 2).le) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 6 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,1,3)) (sg := true) ht5 (by decide)) (Bracket.read_sound (b := (1,0,3)) (sg := true) ht5 (by decide))
    apply Bracket.fact_intro (6,0,3) true
    change 0 < sarea (W 6) (W 0) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb6 := (Bracket.fact (6,0,3) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (3,6,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 3) (W 6) (W 2) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 5) (by decide) (by decide)) ((hP 5).le) (p.vertex_edge_nonneg 5 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 3 6 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,5)) (sg := true) ht6 (by decide)) (Bracket.read_sound (b := (2,3,5)) (sg := true) ht6 (by decide))
    apply Bracket.fact_intro (3,6,5) false
    exact h
  let tb7 := (Bracket.fact (3,6,5) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (6,2,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 6) (W 2) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hP 7)) (p.vertex_edge_nonneg 7 1) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 2 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,1)) (sg := true) ht7 (by decide)) (Bracket.read_sound (b := (3,6,1)) (sg := true) ht7 (by decide))
    apply Bracket.fact_intro (6,2,1) false
    exact h
  let tb8 := (Bracket.fact (6,2,1) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (7,2,8) true) := by
    have hout : ¬ InTriangle (W 8) (W 2) (W 7) (W 6) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 3 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 3).le) ((hP 3).le)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 2 7 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,6,8)) (sg := true) ht8 (by decide)) (Bracket.read_sound (b := (6,2,8)) (sg := true) ht8 (by decide))
    apply Bracket.fact_intro (7,2,8) true
    change 0 < sarea (W 7) (W 2) (W 8)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb9 := (Bracket.fact (7,2,8) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (6,9,0) true) := by
    have hout : ¬ InTriangle (W 0) (W 9) (W 6) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 6) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,4,0)) (sg := true) ht9 (by decide)) (Bracket.read_sound (b := (4,9,0)) (sg := true) ht9 (by decide))
    apply Bracket.fact_intro (6,9,0) true
    change 0 < sarea (W 6) (W 9) (W 0)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb10 := (Bracket.fact (6,9,0) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (7,9,0) true) := by
    have hout : ¬ InTriangle (W 0) (W 9) (W 7) (W 5) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 0).le) (p.vertex_edge_nonneg 0 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 7 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,0)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (5,9,0)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (7,9,0) true
    change 0 < sarea (W 7) (W 9) (W 0)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb11 := (Bracket.fact (7,9,0) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (7,9,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 7) (W 9) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        ((hQ 4)) (p.vertex_edge_nonneg 4 6) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 9 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,4)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (1,7,4)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (7,9,4) false
    exact h
  let tb12 := (Bracket.fact (7,9,4) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (4,0,7) false) := by
    have hp : InTriangle (W 6) (W 4) (W 0) (W 2) := ⟨Bracket.read_sound (b := (4,0,6)) (sg := true) ht12 (by decide), Bracket.read_sound (b := (0,2,6)) (sg := true) ht12 (by decide), Bracket.read_sound (b := (2,4,6)) (sg := true) ht12 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 4) (W 0) (W 2) := by
      intro hq
      have hc := p.two_triangle_cost (i := 4) (j := 0) (k := 1) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.2.1
      rw [← sarea_cycle (V 4) (V 0) (V 1)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 4 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (2,4,7)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (4,0,7) false
    exact h
  let tb13 := (Bracket.fact (4,0,7) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    have hp : InTriangle (W 6) (W 2) (W 5) (W 0) := ⟨Bracket.read_sound (b := (2,5,6)) (sg := true) ht13 (by decide), Bracket.read_sound (b := (5,0,6)) (sg := true) ht13 (by decide), Bracket.read_sound (b := (0,2,6)) (sg := true) ht13 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 2) (W 5) (W 0) := by
      intro hq
      have hc := p.two_triangle_cost (i := 1) (j := 5) (k := 0) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 5)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 5 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,7)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (2,5,7) false
    exact h
  let tb14 := (Bracket.fact (2,5,7) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (0,7,8) false) :=
    Plucker.infer_sound (p := ⟨0,2,4,7,8⟩) ht14
      (by decide : Plucker.infer ⟨0,2,4,7,8⟩ tb14 = some (Bracket.fact (0,7,8) false))
  let tb15 := (Bracket.fact (0,7,8) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (2,7,9) true) :=
    Plucker.infer_sound (p := ⟨2,0,5,7,9⟩) ht15
      (by decide : Plucker.infer ⟨2,0,5,7,9⟩ tb15 = some (Bracket.fact (2,7,9) true))
  let tb16 := (Bracket.fact (2,7,9) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  exact ht16

def seeds : List Endpoint := [⟨areaIndex (3,1,8), false, (69/100)⟩, ⟨areaIndex (3,4,1), false, (220/251)⟩, ⟨areaIndex (3,4,5), false, (52318142011/100000000000)⟩, ⟨areaIndex (2,4,1), false, (220/251)⟩, ⟨areaIndex (2,4,5), false, (69/100)⟩, ⟨areaIndex (0,4,1), false, (189/251)⟩, ⟨areaIndex (0,4,5), false, (69/100)⟩, ⟨areaIndex (0,2,4), false, (69/100)⟩, ⟨areaIndex (1,6,7), true, (93/1000)⟩, ⟨areaIndex (5,6,7), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (4,6,7), true, (93/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,1,6), true, (279/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,1), true, (31/251)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (47681857989/100000000000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (347/500)⟩, ⟨areaIndex (2,6,7), true, (93/1000)⟩, ⟨areaIndex (2,5,7), true, (93/1000)⟩, ⟨areaIndex (2,5,1), true, (3011878568779/10040000000000)⟩, ⟨areaIndex (2,4,7), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (347/500)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,7), true, (93/1000)⟩, ⟨areaIndex (2,3,4), true, (93/1000)⟩, ⟨areaIndex (0,7,8), true, (279/1000)⟩, ⟨areaIndex (0,1,6), true, (93/1000)⟩, ⟨areaIndex (0,4,7), true, (93/1000)⟩, ⟨areaIndex (0,4,6), true, (93/1000)⟩, ⟨areaIndex (0,4,1), true, (279/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,5), true, (279/1000)⟩, ⟨areaIndex (0,2,4), true, (279/1000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (52318142011/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((52318142011/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (47681857989/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-47681857989/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (3011878568779/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-3011878568779/10040000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,3,4,5,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C5

namespace C6
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [(rel.index facts true).getD []]
end C6

namespace C7
def rel : Relation := Relation.six 2 7 3 4 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C7

namespace C8
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C8

namespace C9
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C9

namespace C10
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C10

namespace C11
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C11

namespace C12
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C12

namespace C13
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [(rel.index facts true).getD []]
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨6,4,5,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C14

namespace C15
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C15

namespace C16
def rel : Relation := Relation.supportPent (6,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C16

namespace C17
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C17

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel true (by decide) (by decide +kernel),
    equation_clause hs C2.rel true (by decide) (by decide +kernel),
    equation_clause hs C3.rel false (by decide) (by decide +kernel),
    equation_clause hs C4.rel true (by decide) (by decide +kernel),
    equation_clause hs C5.rel false (by decide) (by decide +kernel),
    equation_clause hs C6.rel true (by decide) (by decide +kernel),
    equation_clause hs C7.rel false (by decide) (by decide +kernel),
    equation_clause hs C8.rel true (by decide) (by decide +kernel),
    equation_clause hs C9.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C11.terms (by
      have h := p.upper_area.1
      norm_num [C11.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    equation_clause hs C12.rel true (by decide) (by decide +kernel),
    equation_clause hs C13.rel true (by decide) (by decide +kernel),
    equation_clause hs C14.rel false (by decide) (by decide +kernel),
    equation_clause hs C15.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (6,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C17.terms (by simpa [C17.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [3, 23, 12], ⟨areaIndex (2,1,7), false, (138099/200000)⟩⟩, ⟨.polynomial 1, [38, 25, 35, 28, 8], ⟨areaIndex (2,3,1), true, (106073/1000000)⟩⟩, ⟨.polynomial 2, [0, 20, 27, 21, 2], ⟨areaIndex (2,3,4), true, (21567/200000)⟩⟩, ⟨.polynomial 3, [39, 15, 33, 27, 8], ⟨areaIndex (2,4,7), true, (120173/1000000)⟩⟩, ⟨.polynomial 4, [2, 17, 28, 20, 5], ⟨areaIndex (2,1,6), true, (107401/1000000)⟩⟩, ⟨.polynomial 5, [22, 18, 21, 20, 6], ⟨areaIndex (5,1,6), true, (82441/500000)⟩⟩, ⟨.polynomial 6, [38, 27, 18, 41, 36, 28, 10], ⟨areaIndex (0,1,7), true, (115641/1000000)⟩⟩, ⟨.polynomial 7, [26, 27, 20, 33, 23, 3, 6], ⟨areaIndex (3,4,6), true, (29447/200000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (3,4,6), true, (29447/200000)⟩, ⟨areaIndex (0,1,7), true, (115641/1000000)⟩, ⟨areaIndex (5,1,6), true, (82441/500000)⟩, ⟨areaIndex (2,1,6), true, (107401/1000000)⟩, ⟨areaIndex (2,4,7), true, (120173/1000000)⟩, ⟨areaIndex (2,3,4), true, (21567/200000)⟩, ⟨areaIndex (2,3,1), true, (106073/1000000)⟩, ⟨areaIndex (2,1,7), false, (138099/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [41, 39, 0], ⟨areaIndex (0,3,4), true, (66647/200000)⟩⟩, ⟨.polynomial 9, [39, 2, 21], ⟨areaIndex (0,4,1), true, (301641/1000000)⟩⟩, ⟨.polynomial 10, [0, 16], ⟨areaIndex (0,5,1), true, (24547/250000)⟩⟩, ⟨.polynomial 11, [30], ⟨areaIndex (4,5,1), false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,1, false⟩, [17, 24, 5, 42, 46, 15], ⟨areaIndex (2,1,7), false, (1297/2000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [18, 25, 6, 43, 4, 32], ⟨areaIndex (3,4,7), true, (126871/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [1, 22, 34, 9, 11, 33, 0], ⟨areaIndex (3,4,6), true, (24381/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [16, 28, 31, 0, 17, 3], ⟨areaIndex (4,5,6), false, (20967/50000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (4,5,6), false, (20967/50000)⟩, ⟨areaIndex (3,4,6), true, (24381/125000)⟩, ⟨areaIndex (3,4,7), true, (126871/1000000)⟩, ⟨areaIndex (2,1,7), false, (1297/2000)⟩, ⟨areaIndex (4,5,1), false, (153/500)⟩, ⟨areaIndex (0,5,1), true, (24547/250000)⟩, ⟨areaIndex (0,4,1), true, (301641/1000000)⟩, ⟨areaIndex (0,3,4), true, (66647/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [17, 29, 32, 1, 17], ⟨areaIndex (4,1,6), false, (588447/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [1, 26, 28, 31, 7, 6, 46], ⟨areaIndex (0,1,7), true, (70211/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 1,6, false⟩, [2, 27, 29, 32, 31, 12], ⟨areaIndex (1,6,7), true, (49221/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [2, 0, 30, 31, 38, 4], ⟨areaIndex (3,4,7), true, (140507/1000000)⟩⟩, ⟨.polynomial 12, [50, 2, 32], ⟨areaIndex (0,4,1), true, (163211/500000)⟩⟩, ⟨.polynomial 13, [33, 32, 2], ⟨areaIndex (4,1,6), true, (142221/500000)⟩⟩, ⟨.polynomial 1, [59, 46, 56, 19, 29], ⟨areaIndex (2,3,1), true, (108073/1000000)⟩⟩, ⟨.polynomial 2, [0, 41, 48, 42, 23], ⟨areaIndex (2,3,4), true, (21621/200000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (2,3,4), true, (21621/200000)⟩, ⟨areaIndex (2,3,1), true, (108073/1000000)⟩, ⟨areaIndex (4,1,6), true, (142221/500000)⟩, ⟨areaIndex (0,4,1), true, (163211/500000)⟩, ⟨areaIndex (3,4,7), true, (140507/1000000)⟩, ⟨areaIndex (1,6,7), true, (49221/500000)⟩, ⟨areaIndex (0,1,7), true, (70211/500000)⟩, ⟨areaIndex (4,1,6), false, (588447/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 4, [1, 2, 48, 40, 25], ⟨areaIndex (2,1,6), true, (27177/250000)⟩⟩, ⟨.polynomial 5, [42, 3, 41, 40, 26], ⟨areaIndex (5,1,6), true, (83921/500000)⟩⟩, ⟨.polynomial 14, [4, 35, 37, 0, 10], ⟨areaIndex (1,6,7), true, (50153/500000)⟩⟩, ⟨.polynomial 15, [39, 38, 0], ⟨areaIndex (4,1,6), true, (143153/500000)⟩⟩, ⟨.polynomial 10, [7, 34], ⟨areaIndex (0,5,1), true, (53127/500000)⟩⟩, ⟨.polynomial 16, [1, 13], ⟨areaIndex (5,1,6), true, (33789/200000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [17, 3, 50, 5, 6, 49, 10], ⟨areaIndex (3,4,6), true, (98779/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [32, 3, 47, 0, 33, 19], ⟨areaIndex (4,5,6), false, (209359/500000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (4,5,6), false, (209359/500000)⟩, ⟨areaIndex (3,4,6), true, (98779/500000)⟩, ⟨areaIndex (5,1,6), true, (33789/200000)⟩, ⟨areaIndex (0,5,1), true, (53127/500000)⟩, ⟨areaIndex (4,1,6), true, (143153/500000)⟩, ⟨areaIndex (1,6,7), true, (50153/500000)⟩, ⟨areaIndex (5,1,6), true, (83921/500000)⟩, ⟨areaIndex (2,1,6), true, (27177/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [33, 4, 48, 1, 33], ⟨areaIndex (4,1,6), false, (585937/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [1, 42, 44, 47, 12, 4, 62], ⟨areaIndex (0,1,7), true, (36947/250000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 1,6, false⟩, [2, 43, 45, 48, 6, 4], ⟨areaIndex (1,6,7), true, (50557/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [2, 0, 46, 47, 54, 4], ⟨areaIndex (3,4,7), true, (35377/250000)⟩⟩, ⟨.polynomial 12, [66, 2, 48], ⟨areaIndex (0,4,1), true, (83447/250000)⟩⟩, ⟨.polynomial 13, [49, 48, 2], ⟨areaIndex (4,1,6), true, (143557/500000)⟩⟩, ⟨.polynomial 1, [75, 62, 72, 14, 45], ⟨areaIndex (2,3,1), true, (108109/1000000)⟩⟩, ⟨.polynomial 2, [0, 57, 64, 58, 39], ⟨areaIndex (2,3,4), true, (10811/100000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (2,3,4), true, (10811/100000)⟩, ⟨areaIndex (2,3,1), true, (108109/1000000)⟩, ⟨areaIndex (4,1,6), true, (143557/500000)⟩, ⟨areaIndex (0,4,1), true, (83447/250000)⟩, ⟨areaIndex (3,4,7), true, (35377/250000)⟩, ⟨areaIndex (1,6,7), true, (50557/500000)⟩, ⟨areaIndex (0,1,7), true, (36947/250000)⟩, ⟨areaIndex (4,1,6), false, (585937/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 4, [1, 2, 64, 56, 41], ⟨areaIndex (2,1,6), true, (109049/1000000)⟩⟩, ⟨.polynomial 5, [58, 3, 57, 56, 42], ⟨areaIndex (5,1,6), true, (10581/62500)⟩⟩, ⟨.polynomial 14, [4, 51, 53, 0, 10], ⟨areaIndex (1,6,7), true, (101371/1000000)⟩⟩, ⟨.polynomial 15, [55, 54, 0], ⟨areaIndex (4,1,6), true, (287371/1000000)⟩⟩, ⟨.polynomial 10, [7, 50], ⟨areaIndex (0,5,1), true, (27163/250000)⟩⟩, ⟨.polynomial 16, [1, 13], ⟨areaIndex (5,1,6), true, (42437/250000)⟩⟩, ⟨.polynomial 17, [6], ⟨areaIndex (2,3,1), true, (10811/100000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [34, 4, 67, 6, 7, 66, 11], ⟨areaIndex (3,4,6), true, (197747/1000000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (3,4,6), true, (197747/1000000)⟩, ⟨areaIndex (2,3,1), true, (10811/100000)⟩, ⟨areaIndex (5,1,6), true, (42437/250000)⟩, ⟨areaIndex (0,5,1), true, (27163/250000)⟩, ⟨areaIndex (4,1,6), true, (287371/1000000)⟩, ⟨areaIndex (1,6,7), true, (101371/1000000)⟩, ⟨areaIndex (5,1,6), true, (10581/62500)⟩, ⟨areaIndex (2,1,6), true, (109049/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [49, 4, 64, 0, 50, 36], ⟨areaIndex (4,5,6), false, (418671/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [50, 5, 65, 1, 50], ⟨areaIndex (4,1,6), false, (146437/250000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [1, 59, 61, 64, 13, 5, 79], ⟨areaIndex (0,1,7), true, (149963/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 1,6, false⟩, [2, 60, 62, 65, 7, 5], ⟨areaIndex (1,6,7), true, (5077/50000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [2, 0, 63, 64, 71, 4], ⟨areaIndex (3,4,7), true, (141583/1000000)⟩⟩, ⟨.polynomial 12, [83, 2, 65], ⟨areaIndex (0,4,1), true, (335963/1000000)⟩⟩, ⟨.polynomial 13, [66, 65, 2], ⟨areaIndex (4,1,6), true, (14377/50000)⟩⟩, ⟨.polynomial 4, [8, 0, 79, 71, 56], ⟨areaIndex (2,1,6), true, (54551/500000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (2,1,6), true, (54551/500000)⟩, ⟨areaIndex (4,1,6), true, (14377/50000)⟩, ⟨areaIndex (0,4,1), true, (335963/1000000)⟩, ⟨areaIndex (3,4,7), true, (141583/1000000)⟩, ⟨areaIndex (1,6,7), true, (5077/50000)⟩, ⟨areaIndex (0,1,7), true, (149963/1000000)⟩, ⟨areaIndex (4,1,6), false, (146437/250000)⟩, ⟨areaIndex (4,5,6), false, (418671/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 14, [1, 65, 67, 10, 7], ⟨areaIndex (1,6,7), true, (50789/500000)⟩⟩, ⟨.polynomial 15, [69, 68, 0], ⟨areaIndex (4,1,6), true, (143789/500000)⟩⟩, ⟨.polynomial 10, [4, 64], ⟨areaIndex (0,5,1), true, (1367/12500)⟩⟩, ⟨.polynomial 16, [1, 10], ⟨areaIndex (5,1,6), true, (42471/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [47, 3, 80, 4, 20, 79, 7], ⟨areaIndex (3,4,6), true, (98881/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [62, 3, 77, 0, 63, 49], ⟨areaIndex (4,5,6), false, (104667/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [63, 4, 78, 1, 63], ⟨areaIndex (4,1,6), false, (585733/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [1, 72, 74, 77, 9, 4, 92], ⟨areaIndex (0,1,7), true, (37651/250000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (0,1,7), true, (37651/250000)⟩, ⟨areaIndex (4,1,6), false, (585733/1000000)⟩, ⟨areaIndex (4,5,6), false, (104667/250000)⟩, ⟨areaIndex (3,4,6), true, (98881/500000)⟩, ⟨areaIndex (5,1,6), true, (42471/250000)⟩, ⟨areaIndex (0,5,1), true, (1367/12500)⟩, ⟨areaIndex (4,1,6), true, (143789/500000)⟩, ⟨areaIndex (1,6,7), true, (50789/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 1,6, false⟩, [2, 73, 75, 78, 6, 4], ⟨areaIndex (1,6,7), true, (101617/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [2, 0, 76, 77, 84, 4], ⟨areaIndex (3,4,7), true, (141589/1000000)⟩⟩, ⟨.polynomial 12, [96, 2, 78], ⟨areaIndex (0,4,1), true, (84151/250000)⟩⟩, ⟨.polynomial 13, [79, 78, 2], ⟨areaIndex (4,1,6), true, (287617/1000000)⟩⟩, ⟨.polynomial 4, [21, 0, 92, 84, 69], ⟨areaIndex (2,1,6), true, (13639/125000)⟩⟩, ⟨.polynomial 14, [1, 78, 80, 9, 7], ⟨areaIndex (1,6,7), true, (50813/500000)⟩⟩, ⟨.polynomial 15, [82, 81, 0], ⟨areaIndex (4,1,6), true, (143813/500000)⟩⟩, ⟨.polynomial 10, [4, 77], ⟨areaIndex (0,5,1), true, (109569/1000000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (0,5,1), true, (109569/1000000)⟩, ⟨areaIndex (4,1,6), true, (143813/500000)⟩, ⟨areaIndex (1,6,7), true, (50813/500000)⟩, ⟨areaIndex (2,1,6), true, (13639/125000)⟩, ⟨areaIndex (4,1,6), true, (287617/1000000)⟩, ⟨areaIndex (0,4,1), true, (84151/250000)⟩, ⟨areaIndex (3,4,7), true, (141589/1000000)⟩, ⟨areaIndex (1,6,7), true, (101617/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 16, [1, 10], ⟨areaIndex (5,1,6), true, (169913/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [60, 3, 93, 4, 33, 92, 7], ⟨areaIndex (3,4,6), true, (49441/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [75, 3, 90, 0, 76, 62], ⟨areaIndex (4,5,6), false, (418667/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [0, 84, 86, 89, 8, 3, 104], ⟨areaIndex (0,1,7), true, (150793/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 1,6, false⟩, [1, 85, 87, 90, 5, 3], ⟨areaIndex (1,6,7), true, (50817/500000)⟩⟩, ⟨.polynomial 12, [107, 1, 89], ⟨areaIndex (0,4,1), true, (336793/1000000)⟩⟩, ⟨.polynomial 13, [90, 89, 1], ⟨areaIndex (4,1,6), true, (143817/500000)⟩⟩, ⟨.polynomial 4, [32, 0, 103, 95, 80], ⟨areaIndex (2,1,6), true, (54557/500000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (2,1,6), true, (54557/500000)⟩, ⟨areaIndex (4,1,6), true, (143817/500000)⟩, ⟨areaIndex (0,4,1), true, (336793/1000000)⟩, ⟨areaIndex (1,6,7), true, (50817/500000)⟩, ⟨areaIndex (0,1,7), true, (150793/1000000)⟩, ⟨areaIndex (4,5,6), false, (418667/1000000)⟩, ⟨areaIndex (3,4,6), true, (49441/250000)⟩, ⟨areaIndex (5,1,6), true, (169913/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 14, [1, 89, 91, 7, 5], ⟨areaIndex (1,6,7), true, (25409/250000)⟩⟩, ⟨.polynomial 15, [93, 92, 0], ⟨areaIndex (4,1,6), true, (71909/250000)⟩⟩, ⟨.polynomial 10, [4, 88], ⟨areaIndex (0,5,1), true, (10963/100000)⟩⟩, ⟨.polynomial 16, [1, 8], ⟨areaIndex (5,1,6), true, (169919/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [9, 93, 95, 98, 6, 1, 113], ⟨areaIndex (0,1,7), true, (2357/15625)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 1,6, false⟩, [10, 94, 96, 99, 3, 1], ⟨areaIndex (1,6,7), true, (50819/500000)⟩⟩, ⟨.polynomial 12, [116, 1, 98], ⟨areaIndex (0,4,1), true, (21053/62500)⟩⟩, ⟨.polynomial 13, [99, 98, 1], ⟨areaIndex (4,1,6), true, (143819/500000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (4,1,6), true, (143819/500000)⟩, ⟨areaIndex (0,4,1), true, (21053/62500)⟩, ⟨areaIndex (1,6,7), true, (50819/500000)⟩, ⟨areaIndex (0,1,7), true, (2357/15625)⟩, ⟨areaIndex (5,1,6), true, (169919/1000000)⟩, ⟨areaIndex (0,5,1), true, (10963/100000)⟩, ⟨areaIndex (4,1,6), true, (71909/250000)⟩, ⟨areaIndex (1,6,7), true, (25409/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 10, [1, 94], ⟨areaIndex (0,5,1), true, (6853/62500)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [14, 98, 100, 103, 2, 0, 118], ⟨areaIndex (0,1,7), true, (9429/62500)⟩⟩, ⟨.polynomial 12, [120, 0, 102], ⟨areaIndex (0,4,1), true, (10527/31250)⟩⟩, ⟨.polynomial 10, [0, 97], ⟨areaIndex (0,5,1), true, (109653/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [17, 101, 103, 106, 1, 0, 121], ⟨areaIndex (0,1,7), true, (150869/1000000)⟩⟩, ⟨.polynomial 12, [123, 0, 105], ⟨areaIndex (0,4,1), true, (336869/1000000)⟩⟩, ⟨.polynomial 10, [0, 100], ⟨areaIndex (0,5,1), true, (21931/200000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [20, 104, 106, 109, 1, 0, 124], ⟨areaIndex (0,1,7), true, (150871/1000000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (0,1,7), true, (150871/1000000)⟩, ⟨areaIndex (0,5,1), true, (21931/200000)⟩, ⟨areaIndex (0,4,1), true, (336869/1000000)⟩, ⟨areaIndex (0,1,7), true, (150869/1000000)⟩, ⟨areaIndex (0,5,1), true, (109653/1000000)⟩, ⟨areaIndex (0,4,1), true, (10527/31250)⟩, ⟨areaIndex (0,1,7), true, (9429/62500)⟩, ⟨areaIndex (0,5,1), true, (6853/62500)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 12, [126, 0, 108], ⟨areaIndex (0,4,1), true, (336871/1000000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (0,4,1), true, (336871/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def factor0 : Polynomial := [(1,[5]), (-1,[0]), ((-336871/1000000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor2 : Polynomial := [(-1,[4, 5]), (1,[3, 4]), (1,[5]), ((-347/500),[])]
def factor3 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor4 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-143819/500000),[])]
def factor5 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-279/1000),[])]
def factor7 : Polynomial := [(1,[5]),(-1,[3])]
def factor8 : Polynomial := [(1,[2]),(-1,[4])]
def factor9 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation10
def rel : Relation := Relation.quad (2,4,5,6) [7] false
end CoordinateRelation10
def factor10 : Polynomial := [((551/1000),[]), (-1,[3, 4]), (1,[1, 3]), (1,[4, 7]), (-1,[1, 7]), (-1,[6])]
def factor11 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-54557/500000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state12, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨areaIndex (0,4,1), true, (336871/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((336871/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,5,1), false, (153/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,5,1)) ≤ (((153/500):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,6), true, (143819/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((143819/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,7,8), true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,4,5,6) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation10.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation10.rel.index facts true).getD [] = (CoordinateRelation10.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation10.rel.terms) hs (by decide +kernel) hr
    unfold factor10
    norm_num [CoordinateRelation10.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨areaIndex (2,1,6), true, (54557/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((54557/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(67453/125000)), ((31/251),(31657/55000)), ((32027/62500),(220/251)), ((13009/25000),(220/251)), ((13009/25000),(220/251)), ((13009/25000),(220/251)), ((12709/100000),(301289/500000)), ((43301/200000),(588857/1000000)), ((7461/20000),(220/251)), ((80501/200000),(156699/200000)), ((169413/250000),1), ((31/251),(559491/1000000)), ((31/251),(31657/55000)), ((687239/1000000),1)]

def box0 : Box := [((31/251),(67453/125000)), ((31/251),(31657/55000)), ((467779/1000000),(220/251)), ((501273/1000000),(220/251)), ((97273/200000),(220/251)), ((501273/1000000),(220/251)), ((31/251),(125891/200000)), ((43301/200000),(588857/1000000)), ((362117/1000000),(220/251)), ((80501/200000),(156699/200000)), ((324439/500000),1), ((31/251),(559491/1000000)), ((31/251),(31657/55000)), ((132969/200000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(67453/125000)⟩, ⟨1,10,true,(324439/500000)⟩, ⟨2,3,true,(501273/1000000)⟩, ⟨3,13,true,(132969/200000)⟩, ⟨4,7,false,(588857/1000000)⟩, ⟨5,8,true,(362117/1000000)⟩, ⟨6,9,true,(80501/200000)⟩, ⟨7,5,true,(501273/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(67453/125000)), ((31/251),(31657/55000)), ((97273/200000),(220/251)), ((32027/62500),(220/251)), ((501273/1000000),(220/251)), ((32027/62500),(220/251)), ((31/251),(12339/20000)), ((43301/200000),(588857/1000000)), ((368559/1000000),(220/251)), ((80501/200000),(156699/200000)), ((132969/200000),1), ((31/251),(559491/1000000)), ((31/251),(31657/55000)), ((169413/250000),1)]
def cutGroup1 : List Cut := [⟨8,2,true,(97273/200000)⟩, ⟨9,4,true,(501273/1000000)⟩, ⟨10,6,false,(12339/20000)⟩, ⟨1,10,true,(132969/200000)⟩, ⟨2,3,true,(32027/62500)⟩, ⟨3,13,true,(169413/250000)⟩, ⟨5,8,true,(368559/1000000)⟩, ⟨7,5,true,(32027/62500)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(67453/125000)), ((31/251),(31657/55000)), ((501273/1000000),(220/251)), ((13009/25000),(220/251)), ((32027/62500),(220/251)), ((32027/62500),(220/251)), ((12709/100000),(152137/250000)), ((43301/200000),(588857/1000000)), ((7461/20000),(220/251)), ((80501/200000),(156699/200000)), ((169413/250000),1), ((31/251),(559491/1000000)), ((31/251),(31657/55000)), ((687239/1000000),1)]
def cutGroup2 : List Cut := [⟨8,2,true,(501273/1000000)⟩, ⟨9,4,true,(32027/62500)⟩, ⟨10,6,false,(152137/250000)⟩, ⟨1,10,true,(169413/250000)⟩, ⟨2,3,true,(13009/25000)⟩, ⟨3,13,true,(687239/1000000)⟩, ⟨11,6,true,(12709/100000)⟩, ⟨5,8,true,(7461/20000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def cutGroup3 : List Cut := [⟨7,5,true,(13009/25000)⟩, ⟨8,2,true,(32027/62500)⟩, ⟨9,4,true,(13009/25000)⟩, ⟨10,6,false,(301289/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state12, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAEP hAPR hBFP
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  have hstate2 := replayWithCorners_sound hs hx hr hstate1 checked2
  have hstate3 := replayWithCorners_sound hs hx hr hstate2 checked3
  have hstate4 := replayWithCorners_sound hs hx hr hstate3 checked4
  have hstate5 := replayWithCorners_sound hs hx hr hstate4 checked5
  have hstate6 := replayWithCorners_sound hs hx hr hstate5 checked6
  have hstate7 := replayWithCorners_sound hs hx hr hstate6 checked7
  have hstate8 := replayWithCorners_sound hs hx hr hstate7 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  exact coordinate_bounds p hbox hs hstate12


end Stage1

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := Stage0.phaseOne_box p hc hEHP hEHQ hAEP hAPR hBFP
  exact Stage1.phaseOne_box p hc hbox hEHP hEHQ hAEP hAPR hBFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_EF.BoundsRppmmp
