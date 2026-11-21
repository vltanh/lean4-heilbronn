module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.ABEF
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal

/-! The scalar contradiction of the AB/EF route BoundsRpmmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_EF.BoundsRpmmpm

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

def facts : List SFact := [Bracket.fact (9,3,7) true, Bracket.fact (0,4,6) false, Bracket.fact (2,9,7) false, Bracket.fact (2,5,7) false, Bracket.fact (7,9,0) true, Bracket.fact (6,9,0) true, Bracket.fact (7,8,1) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,9) true, Bracket.fact (6,8,5) true, Bracket.fact (7,2,8) true, Bracket.fact (4,6,9) false, Bracket.fact (7,2,1) false, Bracket.fact (6,2,1) false, Bracket.fact (3,6,9) false, Bracket.fact (3,6,5) false, Bracket.fact (7,0,4) true, Bracket.fact (7,0,3) true, Bracket.fact (6,0,3) true, Bracket.fact (2,6,8) false, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,6,8) false, Bracket.fact (2,5,6) true, Bracket.fact (2,6,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,6,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, base_holds p hc⟩⟩⟩⟩⟩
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
  have hf3 : SFact.Holds W (Bracket.fact (7,0,4) true) := by
    have hout : ¬ InTriangle (W 4) (W 0) (W 7) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 4 (j := 1) (k := 4) (by decide) (by decide)) ((hQ 4).le) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 7 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,1,4)) (sg := true) ht3 (by decide)) (Bracket.read_sound (b := (1,0,4)) (sg := true) ht3 (by decide))
    apply Bracket.fact_intro (7,0,4) true
    change 0 < sarea (W 7) (W 0) (W 4)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb4 := (Bracket.fact (7,0,4) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (3,6,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 3) (W 6) (W 2) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 5) (by decide) (by decide)) ((hP 5).le) (p.vertex_edge_nonneg 5 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 3 6 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,5)) (sg := true) ht4 (by decide)) (Bracket.read_sound (b := (2,3,5)) (sg := true) ht4 (by decide))
    apply Bracket.fact_intro (3,6,5) false
    exact h
  let tb5 := (Bracket.fact (3,6,5) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 3) (W 6) (W 2) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 4) (by decide) (by decide)) ((hP 6).le) (p.vertex_edge_nonneg 6 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 3 6 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,9)) (sg := true) ht5 (by decide)) (Bracket.read_sound (b := (2,3,9)) (sg := true) ht5 (by decide))
    apply Bracket.fact_intro (3,6,9) false
    exact h
  let tb6 := (Bracket.fact (3,6,9) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (6,2,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 6) (W 2) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hP 7)) (p.vertex_edge_nonneg 7 1) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 2 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,1)) (sg := true) ht6 (by decide)) (Bracket.read_sound (b := (3,6,1)) (sg := true) ht6 (by decide))
    apply Bracket.fact_intro (6,2,1) false
    exact h
  let tb7 := (Bracket.fact (6,2,1) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (7,2,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 7) (W 2) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hQ 7)) (p.vertex_edge_nonneg 7 1) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 2 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,1)) (sg := true) ht7 (by decide)) (Bracket.read_sound (b := (3,7,1)) (sg := true) ht7 (by decide))
    apply Bracket.fact_intro (7,2,1) false
    exact h
  let tb8 := (Bracket.fact (7,2,1) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 4) (W 6) (W 2) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 6) (by decide) (by decide)) ((hP 6).le) (p.vertex_edge_nonneg 6 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 4 6 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,9)) (sg := true) ht8 (by decide)) (Bracket.read_sound (b := (2,4,9)) (sg := true) ht8 (by decide))
    apply Bracket.fact_intro (4,6,9) false
    exact h
  let tb9 := (Bracket.fact (4,6,9) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (7,2,8) true) := by
    have hout : ¬ InTriangle (W 8) (W 2) (W 7) (W 6) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 3 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 3).le) ((hP 3).le)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 2 7 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,6,8)) (sg := true) ht9 (by decide)) (Bracket.read_sound (b := (6,2,8)) (sg := true) ht9 (by decide))
    apply Bracket.fact_intro (7,2,8) true
    change 0 < sarea (W 7) (W 2) (W 8)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb10 := (Bracket.fact (7,2,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (6,8,5) true) := by
    have hout : ¬ InTriangle (W 5) (W 8) (W 6) (W 2) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 6) (by decide) (by decide)) ((hP 5).le) (p.vertex_edge_nonneg 5 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,5)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (2,8,5)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (6,8,5) true
    change 0 < sarea (W 6) (W 8) (W 5)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb11 := (Bracket.fact (6,8,5) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    have hout : ¬ InTriangle (W 9) (W 8) (W 6) (W 2) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 5) (by decide) (by decide)) ((hP 6).le) (p.vertex_edge_nonneg 6 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,9)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (2,8,9)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (6,8,9) true
    change 0 < sarea (W 6) (W 8) (W 9)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb12 := (Bracket.fact (6,8,9) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (7,8,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        ((hQ 0)) (p.vertex_edge_nonneg 0 3) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,0)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (4,7,0)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (7,8,0) false
    exact h
  let tb13 := (Bracket.fact (7,8,0) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (7,8,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hQ 7)) (p.vertex_edge_nonneg 7 3) (p.vertex_edge_nonneg 7 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,1)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (4,7,1)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (7,8,1) false
    exact h
  let tb14 := (Bracket.fact (7,8,1) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (6,9,0) true) := by
    have hout : ¬ InTriangle (W 0) (W 9) (W 6) (W 5) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 6) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,5,0)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (5,9,0)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (6,9,0) true
    change 0 < sarea (W 6) (W 9) (W 0)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb15 := (Bracket.fact (6,9,0) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (7,9,0) true) := by
    have hout : ¬ InTriangle (W 0) (W 9) (W 7) (W 5) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 0).le) (p.vertex_edge_nonneg 0 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 7 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,0)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (5,9,0)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (7,9,0) true
    change 0 < sarea (W 7) (W 9) (W 0)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb16 := (Bracket.fact (7,9,0) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    have hp : InTriangle (W 6) (W 2) (W 5) (W 0) := ⟨Bracket.read_sound (b := (2,5,6)) (sg := true) ht16 (by decide), Bracket.read_sound (b := (5,0,6)) (sg := true) ht16 (by decide), Bracket.read_sound (b := (0,2,6)) (sg := true) ht16 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 2) (W 5) (W 0) := by
      intro hq
      have hc := p.two_triangle_cost (i := 1) (j := 5) (k := 0) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 5)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 5 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,7)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (2,5,7) false
    exact h
  let tb17 := (Bracket.fact (2,5,7) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (2,9,7) false) := by
    have hp : InTriangle (W 6) (W 2) (W 9) (W 0) := ⟨Bracket.read_sound (b := (2,9,6)) (sg := true) ht17 (by decide), Bracket.read_sound (b := (9,0,6)) (sg := true) ht17 (by decide), Bracket.read_sound (b := (0,2,6)) (sg := true) ht17 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 2) (W 9) (W 0) := by
      intro hq
      have hc := p.two_triangle_cost (i := 1) (j := 6) (k := 0) (by decide) (by decide) (by decide) hp hq
      have hcap := p.abs_small
      rw [sarea_cycle (V 0) (V 1) (V 6)] at hc
      exact hcap.not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 9 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,0,7)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (2,9,7) false
    exact h
  let tb18 := (Bracket.fact (2,9,7) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    have hp : InTriangle (W 7) (W 0) (W 4) (W 5) := ⟨Bracket.read_sound (b := (0,4,7)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (4,5,7)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (5,0,7)) (sg := true) ht18 (by decide)⟩
    have hout : ¬ InTriangle (W 6) (W 0) (W 4) (W 5) := by
      intro hq
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hq hp
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (5,0,6)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (0,4,6) false
    exact h
  let tb19 := (Bracket.fact (0,4,6) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (9,3,7) true) := by
    have hp : InTriangle (W 6) (W 3) (W 9) (W 1) := ⟨Bracket.read_sound (b := (3,9,6)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (9,1,6)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (1,3,6)) (sg := true) ht19 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 3) (W 9) (W 1) := by
      intro hq
      have hc := p.two_triangle_cost (i := 2) (j := 6) (k := 7) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.2.2.2.2.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 3 9 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (1,3,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (9,3,7) true
    change 0 < sarea (W 9) (W 3) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb20 := (Bracket.fact (9,3,7) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨areaIndex (4,5,9), false, (27134527/55220000)⟩, ⟨areaIndex (4,5,1), false, (31657/55000)⟩, ⟨areaIndex (3,1,9), false, (69/100)⟩, ⟨areaIndex (3,5,1), false, (220/251)⟩, ⟨areaIndex (3,4,1), false, (220/251)⟩, ⟨areaIndex (3,4,5), false, (31657/55000)⟩, ⟨areaIndex (2,1,9), false, (31657/55000)⟩, ⟨areaIndex (2,5,1), false, (2908323117/3465055000)⟩, ⟨areaIndex (2,4,9), false, (220/251)⟩, ⟨areaIndex (2,4,5), false, (69/100)⟩, ⟨areaIndex (0,4,5), false, (69/100)⟩, ⟨areaIndex (0,3,5), false, (220/251)⟩, ⟨areaIndex (0,3,4), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,2,9), false, (31657/55000)⟩, ⟨areaIndex (0,2,5), false, (69/100)⟩, ⟨areaIndex (0,2,4), false, (69/100)⟩, ⟨areaIndex (1,6,9), true, (93/1000)⟩, ⟨areaIndex (5,7,9), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (5,1,7), true, (93/1000)⟩, ⟨areaIndex (4,7,8), true, (93/1000)⟩, ⟨areaIndex (4,6,7), true, (93/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,9), true, (93/1000)⟩, ⟨areaIndex (4,5,8), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,6), true, (279/1000)⟩, ⟨areaIndex (4,5,1), true, (279/1000)⟩, ⟨areaIndex (3,7,9), true, (93/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,9), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,9), true, (105001787101/607420000000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (23343/55000)⟩, ⟨areaIndex (2,6,9), true, (93/1000)⟩, ⟨areaIndex (2,6,7), true, (93/1000)⟩, ⟨areaIndex (2,1,9), true, (279/1000)⟩, ⟨areaIndex (2,1,7), true, (279/1000)⟩, ⟨areaIndex (2,1,6), true, (93/1000)⟩, ⟨areaIndex (2,5,7), true, (93/1000)⟩, ⟨areaIndex (2,5,6), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (23343/55000)⟩, ⟨areaIndex (2,4,5), true, (279/1000)⟩, ⟨areaIndex (2,3,7), true, (93/1000)⟩, ⟨areaIndex (2,3,1), true, (93/1000)⟩, ⟨areaIndex (2,3,5), true, (93/1000)⟩, ⟨areaIndex (2,3,4), true, (93/1000)⟩, ⟨areaIndex (0,6,9), true, (93/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,1,7), true, (93/1000)⟩, ⟨areaIndex (0,1,6), true, (93/1000)⟩, ⟨areaIndex (0,5,9), true, (93/1000)⟩, ⟨areaIndex (0,5,7), true, (93/1000)⟩, ⟨areaIndex (0,5,1), true, (93/1000)⟩, ⟨areaIndex (0,4,8), true, (279/1000)⟩, ⟨areaIndex (0,4,7), true, (93/1000)⟩, ⟨areaIndex (0,4,6), true, (93/1000)⟩, ⟨areaIndex (0,4,5), true, (279/1000)⟩, ⟨areaIndex (0,3,7), true, (279/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,1), true, (93/1000)⟩, ⟨areaIndex (0,3,5), true, (23343/55000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds (p.upper_in_radial_octagon 0 p.upperP) (p.upper_in_radial_octagon 1 p.upperQ)
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,9) true (27134527/55220000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((27134527/55220000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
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
    cap_seed hs (2,1,9) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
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
    cap_seed hs (0,3,4) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (105001787101/607420000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-105001787101/607420000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨4,2,5,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C1

namespace C2
def rel : Relation := Relation.six 3 4 2 1 6 9
def clause : Clause := [(rel.index facts true).getD []]
end C2

namespace C3
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [(rel.index facts true).getD []]
end C3

namespace C4
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [(rel.index facts true).getD []]
end C4

namespace C5
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C5

namespace C6
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C6

namespace C7
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C7

namespace C8
def rel : Relation := Relation.supportPent (4,6,0,1,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C8

namespace C9
def rel : Relation := Relation.supportPent (4,6,0,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C9

namespace C10
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C10

namespace C11
def terms : SignedPoly := earSupportTerms (2,4,5,9,1) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C11

namespace C12
def rel : Relation := Relation.fan (0,2,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C12

namespace C13
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C13

namespace C14
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C14

namespace C15
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C15

namespace C16
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C16

namespace C17
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [(rel.index facts false).getD []]
end C17

namespace C18
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [(rel.index facts false).getD []]
end C18

namespace C19
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [(rel.index facts false).getD []]
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def rel : Relation := Relation.six 3 1 2 4 6 9
def clause : Clause := [(rel.index facts false).getD []]
end C21

namespace C22
def rel : Relation := Relation.six 4 6 0 2 5 9
def clause : Clause := [(rel.index facts false).getD []]
end C22

namespace C23
def rel : Relation := Relation.six 5 7 2 4 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C26

namespace C27
def rel : Relation := Relation.six 0 9 2 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C27

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel false (by decide) (by decide +kernel),
    equation_clause hs C1.rel false (by decide) (by decide +kernel),
    equation_clause hs C2.rel true (by decide) (by decide +kernel),
    equation_clause hs C3.rel true (by decide) (by decide +kernel),
    equation_clause hs C4.rel true (by decide) (by decide +kernel),
    equation_clause hs C5.rel true (by decide) (by decide +kernel),
    equation_clause hs C6.rel true (by decide) (by decide +kernel),
    equation_clause hs C7.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (4,6,0,1,5) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,6,0,9,5) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C10.terms (by
      have h := p.upper_area.1
      norm_num [C10.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 2 4 5 9 1 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    equation_clause hs C12.rel true (by decide) (by decide +kernel),
    equation_clause hs C13.rel true (by decide) (by decide +kernel),
    equation_clause hs C14.rel false (by decide) (by decide +kernel),
    equation_clause hs C15.rel true (by decide) (by decide +kernel),
    equation_clause hs C16.rel true (by decide) (by decide +kernel),
    equation_clause hs C17.rel false (by decide) (by decide +kernel),
    equation_clause hs C18.rel false (by decide) (by decide +kernel),
    equation_clause hs C19.rel false (by decide) (by decide +kernel),
    equation_clause hs C20.rel true (by decide) (by decide +kernel),
    equation_clause hs C21.rel false (by decide) (by decide +kernel),
    equation_clause hs C22.rel false (by decide) (by decide +kernel),
    equation_clause hs C23.rel true (by decide) (by decide +kernel),
    equation_clause hs C24.rel true (by decide) (by decide +kernel),
    equation_clause hs C25.rel true (by decide) (by decide +kernel),
    equation_clause hs C26.rel false (by decide) (by decide +kernel),
    equation_clause hs C27.rel false (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [43, 22, 42, 25, 1], ⟨areaIndex (2,4,7), true, (22731/200000)⟩⟩, ⟨.polynomial 1, [43, 19, 38, 28, 8], ⟨areaIndex (4,1,9), true, (17471/125000)⟩⟩, ⟨.polynomial 2, [41, 34, 18, 49, 37, 36, 8], ⟨areaIndex (3,4,6), true, (27883/250000)⟩⟩, ⟨.polynomial 3, [62, 32, 29, 65, 61, 34, 7], ⟨areaIndex (0,5,6), true, (104239/1000000)⟩⟩, ⟨.polynomial 4, [47, 33, 30, 49, 45, 38, 7], ⟨areaIndex (2,4,6), true, (104239/1000000)⟩⟩, ⟨.polynomial 5, [69, 63, 0], ⟨areaIndex (0,2,4), true, (290239/1000000)⟩⟩, ⟨.polynomial 6, [67, 64, 3], ⟨areaIndex (0,3,4), true, (74383/250000)⟩⟩, ⟨.polynomial 7, [6, 47, 32], ⟨areaIndex (2,4,5), true, (59931/200000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (2,4,5), true, (59931/200000)⟩, ⟨areaIndex (0,3,4), true, (74383/250000)⟩, ⟨areaIndex (0,2,4), true, (290239/1000000)⟩, ⟨areaIndex (2,4,6), true, (104239/1000000)⟩, ⟨areaIndex (0,5,6), true, (104239/1000000)⟩, ⟨areaIndex (3,4,6), true, (27883/250000)⟩, ⟨areaIndex (4,1,9), true, (17471/125000)⟩, ⟨areaIndex (2,4,7), true, (22731/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [34, 9], ⟨areaIndex (4,1,6), true, (122023/1000000)⟩⟩, ⟨.polynomial 9, [35, 9], ⟨areaIndex (4,6,9), true, (18123/125000)⟩⟩, ⟨.polynomial 10, [37], ⟨areaIndex (3,4,1), false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [26, 6, 69, 75, 62, 49, 33], ⟨areaIndex (1,6,7), true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [27, 7, 70, 76, 62, 49, 10], ⟨areaIndex (1,6,9), true, (124373/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,4, false⟩, [26, 48, 61, 77, 6, 60, 45], ⟨areaIndex (3,4,6), true, (138951/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [27, 49, 62, 78, 77, 60, 44], ⟨areaIndex (3,5,6), true, (146549/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [28, 50, 63, 79, 75, 59, 43], ⟨areaIndex (3,6,7), true, (123053/1000000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (3,6,7), true, (123053/1000000)⟩, ⟨areaIndex (3,5,6), true, (146549/1000000)⟩, ⟨areaIndex (3,4,6), true, (138951/1000000)⟩, ⟨areaIndex (1,6,9), true, (124373/1000000)⟩, ⟨areaIndex (1,6,7), true, (118069/1000000)⟩, ⟨areaIndex (3,4,1), false, (721/1000)⟩, ⟨areaIndex (4,6,9), true, (18123/125000)⟩, ⟨areaIndex (4,1,6), true, (122023/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [28, 2, 74, 77, 71, 47, 43], ⟨areaIndex (5,1,6), true, (150331/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [28, 2, 13, 78, 73, 50, 41], ⟨areaIndex (4,6,8), true, (124099/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 0,2, true⟩, [28, 43, 72, 75, 33, 32], ⟨areaIndex (0,2,7), false, (597/1000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,3, true⟩, [28, 44, 59, 18, 85, 31, 30], ⟨areaIndex (0,3,7), false, (370407/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [29, 45, 60, 19, 57, 18, 38], ⟨areaIndex (1,7,9), true, (124373/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [27, 8, 56, 60, 68, 55, 53], ⟨areaIndex (3,4,6), true, (159453/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [11, 13, 51, 0, 88, 16, 87], ⟨areaIndex (0,2,6), true, (118441/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [24, 42, 45, 48, 81, 19, 75], ⟨areaIndex (0,6,7), true, (18963/200000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (0,6,7), true, (18963/200000)⟩, ⟨areaIndex (0,2,6), true, (118441/1000000)⟩, ⟨areaIndex (3,4,6), true, (159453/1000000)⟩, ⟨areaIndex (1,7,9), true, (124373/1000000)⟩, ⟨areaIndex (0,3,7), false, (370407/500000)⟩, ⟨areaIndex (0,2,7), false, (597/1000)⟩, ⟨areaIndex (4,6,8), true, (124099/1000000)⟩, ⟨areaIndex (5,1,6), true, (150331/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [25, 43, 46, 49, 16, 66], ⟨areaIndex (2,4,7), true, (1828/15625)⟩⟩, ⟨.polynomial 11, [67, 31], ⟨areaIndex (2,4,9), true, (2939/12500)⟩⟩, ⟨.polynomial 12, [3, 74, 61], ⟨areaIndex (0,2,9), true, (304441/1000000)⟩⟩, ⟨.polynomial 13, [88, 3, 11], ⟨areaIndex (0,3,7), true, (77717/250000)⟩⟩, ⟨.polynomial 14, [86, 77, 10], ⟨areaIndex (0,4,8), true, (310099/1000000)⟩⟩, ⟨.polynomial 15, [4, 69, 54], ⟨areaIndex (2,4,5), true, (18937/62500)⟩⟩, ⟨.polynomial 16, [71, 69, 13], ⟨areaIndex (2,5,1), true, (336331/1000000)⟩⟩, ⟨.polynomial 17, [70, 67, 19], ⟨areaIndex (2,1,7), true, (304069/1000000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (2,1,7), true, (304069/1000000)⟩, ⟨areaIndex (2,5,1), true, (336331/1000000)⟩, ⟨areaIndex (2,4,5), true, (18937/62500)⟩, ⟨areaIndex (0,4,8), true, (310099/1000000)⟩, ⟨areaIndex (0,3,7), true, (77717/250000)⟩, ⟨areaIndex (0,2,9), true, (304441/1000000)⟩, ⟨areaIndex (2,4,9), true, (2939/12500)⟩, ⟨areaIndex (2,4,7), true, (1828/15625)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 18, [71, 67, 19], ⟨areaIndex (2,1,9), true, (310373/1000000)⟩⟩, ⟨.polynomial 19, [62, 17, 21], ⟨areaIndex (3,1,7), true, (167061/500000)⟩⟩, ⟨.polynomial 0, [4, 56, 76, 59, 35], ⟨areaIndex (2,4,7), true, (117531/1000000)⟩⟩, ⟨.polynomial 20, [5, 53, 4, 58, 36], ⟨areaIndex (2,5,9), true, (103299/1000000)⟩⟩, ⟨.polynomial 1, [78, 54, 3, 63, 43], ⟨areaIndex (4,1,9), true, (150197/1000000)⟩⟩, ⟨.polynomial 3, [96, 66, 63, 99, 95, 68, 26], ⟨areaIndex (0,5,6), true, (126719/1000000)⟩⟩, ⟨.polynomial 21, [28, 83, 73, 72, 12, 67, 40], ⟨areaIndex (2,4,6), true, (21687/200000)⟩⟩, ⟨.polynomial 22, [3, 97, 92, 0, 12, 65, 53], ⟨areaIndex (4,6,9), true, (75819/500000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (4,6,9), true, (75819/500000)⟩, ⟨areaIndex (2,4,6), true, (21687/200000)⟩, ⟨areaIndex (0,5,6), true, (126719/1000000)⟩, ⟨areaIndex (4,1,9), true, (150197/1000000)⟩, ⟨areaIndex (2,5,9), true, (103299/1000000)⟩, ⟨areaIndex (2,4,7), true, (117531/1000000)⟩, ⟨areaIndex (3,1,7), true, (167061/500000)⟩, ⟨areaIndex (2,1,9), true, (310373/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 23, [82, 57, 3, 80, 7, 65, 48], ⟨areaIndex (5,1,7), true, (93901/1000000)⟩⟩, ⟨.polynomial 5, [18, 99, 2], ⟨areaIndex (0,2,4), true, (79969/250000)⟩⟩, ⟨.polynomial 7, [7, 82, 67], ⟨areaIndex (2,4,5), true, (303531/1000000)⟩⟩, ⟨.polynomial 24, [68, 65, 2], ⟨areaIndex (4,5,1), true, (279901/1000000)⟩⟩, ⟨.polynomial 10, [0], ⟨areaIndex (3,4,1), false, (720099/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [60, 6, 103, 22, 100, 14, 1], ⟨areaIndex (5,1,6), true, (157879/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [61, 7, 104, 23, 97, 14, 68], ⟨areaIndex (1,6,7), true, (15181/125000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [28, 83, 23, 24, 97, 14, 26], ⟨areaIndex (1,6,9), true, (133747/1000000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (1,6,9), true, (133747/1000000)⟩, ⟨areaIndex (1,6,7), true, (15181/125000)⟩, ⟨areaIndex (5,1,6), true, (157879/1000000)⟩, ⟨areaIndex (3,4,1), false, (720099/1000000)⟩, ⟨areaIndex (4,5,1), true, (279901/1000000)⟩, ⟨areaIndex (2,4,5), true, (303531/1000000)⟩, ⟨areaIndex (0,2,4), true, (79969/250000)⟩, ⟨areaIndex (5,1,7), true, (93901/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [61, 83, 96, 25, 20, 92, 76], ⟨areaIndex (3,6,7), true, (64101/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [29, 0, 25, 110, 20, 82, 69], ⟨areaIndex (4,6,8), true, (13057/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [59, 75, 90, 15, 17, 13, 68], ⟨areaIndex (1,7,9), true, (130007/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,7, false⟩, [57, 3, 86, 90, 95, 17, 79], ⟨areaIndex (3,6,7), true, (131959/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [58, 4, 87, 91, 92, 11, 69], ⟨areaIndex (5,6,7), true, (18629/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [8, 44, 82, 31, 119, 11, 118], ⟨areaIndex (0,2,6), true, (1223/10000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [55, 13, 76, 79, 112, 16, 106], ⟨areaIndex (0,6,7), true, (6153/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [56, 14, 77, 80, 12, 97], ⟨areaIndex (2,4,7), true, (58809/500000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (2,4,7), true, (58809/500000)⟩, ⟨areaIndex (0,6,7), true, (6153/62500)⟩, ⟨areaIndex (0,2,6), true, (1223/10000)⟩, ⟨areaIndex (5,6,7), true, (18629/200000)⟩, ⟨areaIndex (3,6,7), true, (131959/1000000)⟩, ⟨areaIndex (1,7,9), true, (130007/1000000)⟩, ⟨areaIndex (4,6,8), true, (13057/100000)⟩, ⟨areaIndex (3,6,7), true, (64101/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 12, [2, 104, 91], ⟨areaIndex (0,2,9), true, (3083/10000)⟩⟩, ⟨.polynomial 14, [115, 106, 7], ⟨areaIndex (0,4,8), true, (31657/100000)⟩⟩, ⟨.polynomial 15, [2, 98, 83], ⟨areaIndex (2,4,5), true, (151809/500000)⟩⟩, ⟨.polynomial 16, [100, 98, 13], ⟨areaIndex (2,5,1), true, (343879/1000000)⟩⟩, ⟨.polynomial 17, [99, 96, 13], ⟨areaIndex (2,1,7), true, (38431/125000)⟩⟩, ⟨.polynomial 18, [100, 96, 13], ⟨areaIndex (2,1,9), true, (319747/1000000)⟩⟩, ⟨.polynomial 19, [91, 10, 15], ⟨areaIndex (3,1,7), true, (346407/1000000)⟩⟩, ⟨.polynomial 25, [88, 84, 10], ⟨areaIndex (4,5,6), true, (55829/200000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (4,5,6), true, (55829/200000)⟩, ⟨areaIndex (3,1,7), true, (346407/1000000)⟩, ⟨areaIndex (2,1,9), true, (319747/1000000)⟩, ⟨areaIndex (2,1,7), true, (38431/125000)⟩, ⟨areaIndex (2,5,1), true, (343879/1000000)⟩, ⟨areaIndex (2,4,5), true, (151809/500000)⟩, ⟨areaIndex (0,4,8), true, (31657/100000)⟩, ⟨areaIndex (0,2,9), true, (3083/10000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 0, [5, 86, 106, 89, 65], ⟨areaIndex (2,4,7), true, (1838/15625)⟩⟩, ⟨.polynomial 20, [6, 83, 5, 88, 66], ⟨areaIndex (2,5,9), true, (104619/1000000)⟩⟩, ⟨.polynomial 1, [108, 84, 4, 22, 73], ⟨areaIndex (4,1,9), true, (19207/125000)⟩⟩, ⟨.polynomial 3, [126, 96, 3, 129, 125, 98, 22], ⟨areaIndex (0,5,6), true, (7931/62500)⟩⟩, ⟨.polynomial 21, [28, 113, 103, 102, 42, 97, 70], ⟨areaIndex (2,4,6), true, (27333/250000)⟩⟩, ⟨.polynomial 22, [3, 127, 122, 0, 12, 5, 83], ⟨areaIndex (4,6,9), true, (76781/500000)⟩⟩, ⟨.polynomial 23, [112, 87, 3, 110, 8, 95, 78], ⟨areaIndex (5,1,7), true, (47631/500000)⟩⟩, ⟨.polynomial 5, [17, 129, 2], ⟨areaIndex (0,2,4), true, (40579/125000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (0,2,4), true, (40579/125000)⟩, ⟨areaIndex (5,1,7), true, (47631/500000)⟩, ⟨areaIndex (4,6,9), true, (76781/500000)⟩, ⟨areaIndex (2,4,6), true, (27333/250000)⟩, ⟨areaIndex (0,5,6), true, (7931/62500)⟩, ⟨areaIndex (4,1,9), true, (19207/125000)⟩, ⟨areaIndex (2,5,9), true, (104619/1000000)⟩, ⟨areaIndex (2,4,7), true, (1838/15625)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 7, [7, 112, 97], ⟨areaIndex (2,4,5), true, (18977/62500)⟩⟩, ⟨.polynomial 24, [98, 95, 2], ⟨areaIndex (4,5,1), true, (140631/500000)⟩⟩, ⟨.polynomial 8, [10, 75], ⟨areaIndex (4,1,6), true, (61043/500000)⟩⟩, ⟨.polynomial 10, [1], ⟨areaIndex (3,4,1), false, (359369/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [91, 7, 134, 22, 131, 16, 2], ⟨areaIndex (5,1,6), true, (80091/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [92, 8, 135, 23, 128, 16, 99], ⟨areaIndex (1,6,7), true, (121903/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [59, 114, 23, 24, 128, 16, 27], ⟨areaIndex (1,6,9), true, (34493/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [59, 27, 24, 140, 21, 112, 99], ⟨areaIndex (4,6,8), true, (132823/1000000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (4,6,8), true, (132823/1000000)⟩, ⟨areaIndex (1,6,9), true, (34493/250000)⟩, ⟨areaIndex (1,6,7), true, (121903/1000000)⟩, ⟨areaIndex (5,1,6), true, (80091/500000)⟩, ⟨areaIndex (3,4,1), false, (359369/500000)⟩, ⟨areaIndex (4,1,6), true, (61043/500000)⟩, ⟨areaIndex (4,5,1), true, (140631/500000)⟩, ⟨areaIndex (2,4,5), true, (18977/62500)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [89, 105, 120, 15, 18, 13, 98], ⟨areaIndex (1,7,9), true, (16467/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,7, false⟩, [87, 2, 116, 120, 125, 18, 109], ⟨areaIndex (3,6,7), true, (16743/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [88, 3, 117, 121, 122, 11, 99], ⟨areaIndex (5,6,7), true, (18673/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [7, 8, 112, 61, 149, 11, 148], ⟨areaIndex (0,2,6), true, (122971/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [85, 13, 106, 109, 142, 16, 136], ⟨areaIndex (0,6,7), true, (24619/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [86, 14, 107, 110, 12, 127], ⟨areaIndex (2,4,7), true, (23527/200000)⟩⟩, ⟨.polynomial 12, [2, 134, 121], ⟨areaIndex (0,2,9), true, (308971/1000000)⟩⟩, ⟨.polynomial 14, [145, 136, 7], ⟨areaIndex (0,4,8), true, (318823/1000000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (0,4,8), true, (318823/1000000)⟩, ⟨areaIndex (0,2,9), true, (308971/1000000)⟩, ⟨areaIndex (2,4,7), true, (23527/200000)⟩, ⟨areaIndex (0,6,7), true, (24619/250000)⟩, ⟨areaIndex (0,2,6), true, (122971/1000000)⟩, ⟨areaIndex (5,6,7), true, (18673/200000)⟩, ⟨areaIndex (3,6,7), true, (16743/125000)⟩, ⟨areaIndex (1,7,9), true, (16467/125000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 15, [2, 128, 113], ⟨areaIndex (2,4,5), true, (60727/200000)⟩⟩, ⟨.polynomial 16, [130, 128, 12], ⟨areaIndex (2,5,1), true, (173091/500000)⟩⟩, ⟨.polynomial 17, [129, 126, 12], ⟨areaIndex (2,1,7), true, (307903/1000000)⟩⟩, ⟨.polynomial 18, [130, 126, 12], ⟨areaIndex (2,1,9), true, (80993/250000)⟩⟩, ⟨.polynomial 19, [121, 10, 14], ⟨areaIndex (3,1,7), true, (348847/1000000)⟩⟩, ⟨.polynomial 25, [118, 114, 10], ⟨areaIndex (4,5,6), true, (55873/200000)⟩⟩, ⟨.polynomial 20, [5, 112, 4, 117, 95], ⟨areaIndex (2,5,9), true, (52497/500000)⟩⟩, ⟨.polynomial 26, [160, 28, 145, 137, 101], ⟨areaIndex (0,4,1), true, (46701/500000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (0,4,1), true, (46701/500000)⟩, ⟨areaIndex (2,5,9), true, (52497/500000)⟩, ⟨areaIndex (4,5,6), true, (55873/200000)⟩, ⟨areaIndex (3,1,7), true, (348847/1000000)⟩, ⟨areaIndex (2,1,9), true, (80993/250000)⟩, ⟨areaIndex (2,1,7), true, (307903/1000000)⟩, ⟨areaIndex (2,5,1), true, (173091/500000)⟩, ⟨areaIndex (2,4,5), true, (60727/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 1, [138, 114, 4, 22, 103], ⟨areaIndex (4,1,9), true, (15559/100000)⟩⟩, ⟨.polynomial 3, [156, 126, 3, 159, 155, 128, 21], ⟨areaIndex (0,5,6), true, (25433/200000)⟩⟩, ⟨.polynomial 21, [28, 143, 133, 132, 72, 127, 100], ⟨areaIndex (2,4,6), true, (109591/1000000)⟩⟩, ⟨.polynomial 22, [4, 157, 152, 0, 12, 5, 113], ⟨areaIndex (4,6,9), true, (154017/1000000)⟩⟩, ⟨.polynomial 23, [142, 117, 3, 140, 8, 125, 108], ⟨areaIndex (5,1,7), true, (23979/250000)⟩⟩, ⟨.polynomial 5, [17, 159, 2], ⟨areaIndex (0,2,4), true, (162781/500000)⟩⟩, ⟨.polynomial 24, [127, 124, 1], ⟨areaIndex (4,5,1), true, (70479/250000)⟩⟩, ⟨.polynomial 8, [9, 104], ⟨areaIndex (4,1,6), true, (61091/500000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (4,1,6), true, (61091/500000)⟩, ⟨areaIndex (4,5,1), true, (70479/250000)⟩, ⟨areaIndex (0,2,4), true, (162781/500000)⟩, ⟨areaIndex (5,1,7), true, (23979/250000)⟩, ⟨areaIndex (4,6,9), true, (154017/1000000)⟩, ⟨areaIndex (2,4,6), true, (109591/1000000)⟩, ⟨areaIndex (0,5,6), true, (25433/200000)⟩, ⟨areaIndex (4,1,9), true, (15559/100000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 10, [1], ⟨areaIndex (3,4,1), false, (179521/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [120, 6, 163, 21, 160, 15, 2], ⟨areaIndex (5,1,6), true, (20099/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [121, 7, 164, 22, 157, 15, 128], ⟨areaIndex (1,6,7), true, (24393/200000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [88, 143, 22, 23, 157, 15, 26], ⟨areaIndex (1,6,9), true, (69539/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [88, 26, 23, 169, 20, 141, 128], ⟨areaIndex (4,6,8), true, (13383/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [118, 134, 149, 23, 17, 12, 127], ⟨areaIndex (1,7,9), true, (132567/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,7, false⟩, [116, 2, 145, 149, 154, 17, 138], ⟨areaIndex (3,6,7), true, (67169/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [117, 3, 146, 150, 151, 10, 128], ⟨areaIndex (5,6,7), true, (93471/1000000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (5,6,7), true, (93471/1000000)⟩, ⟨areaIndex (3,6,7), true, (67169/500000)⟩, ⟨areaIndex (1,7,9), true, (132567/1000000)⟩, ⟨areaIndex (4,6,8), true, (13383/100000)⟩, ⟨areaIndex (1,6,9), true, (69539/500000)⟩, ⟨areaIndex (1,6,7), true, (24393/200000)⟩, ⟨areaIndex (5,1,6), true, (20099/125000)⟩, ⟨areaIndex (3,4,1), false, (179521/250000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [7, 8, 141, 90, 178, 10, 177], ⟨areaIndex (0,2,6), true, (123119/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [8, 9, 142, 91, 118, 114], ⟨areaIndex (4,5,6), false, (250519/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [115, 13, 136, 139, 172, 16, 166], ⟨areaIndex (0,6,7), true, (2463/25000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [1, 3, 136, 140, 19, 170, 167], ⟨areaIndex (0,1,7), true, (46537/500000)⟩⟩, ⟨.polynomial 12, [3, 164, 151], ⟨areaIndex (0,2,9), true, (309119/1000000)⟩⟩, ⟨.polynomial 14, [175, 166, 8], ⟨areaIndex (0,4,8), true, (31983/100000)⟩⟩, ⟨.polynomial 16, [159, 157, 12], ⟨areaIndex (2,5,1), true, (43349/125000)⟩⟩, ⟨.polynomial 17, [158, 155, 12], ⟨areaIndex (2,1,7), true, (61593/200000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (2,1,7), true, (61593/200000)⟩, ⟨areaIndex (2,5,1), true, (43349/125000)⟩, ⟨areaIndex (0,4,8), true, (31983/100000)⟩, ⟨areaIndex (0,2,9), true, (309119/1000000)⟩, ⟨areaIndex (0,1,7), true, (46537/500000)⟩, ⟨areaIndex (0,6,7), true, (2463/25000)⟩, ⟨areaIndex (4,5,6), false, (250519/500000)⟩, ⟨areaIndex (0,2,6), true, (123119/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 18, [159, 155, 12], ⟨areaIndex (2,1,9), true, (162539/500000)⟩⟩, ⟨.polynomial 19, [150, 10, 14], ⟨areaIndex (3,1,7), true, (349303/1000000)⟩⟩, ⟨.polynomial 25, [147, 143, 10], ⟨areaIndex (4,5,6), true, (279471/1000000)⟩⟩, ⟨.polynomial 20, [34, 141, 4, 146, 124], ⟨areaIndex (2,5,9), true, (105093/1000000)⟩⟩, ⟨.polynomial 26, [189, 27, 174, 166, 130], ⟨areaIndex (0,4,1), true, (18743/200000)⟩⟩, ⟨.polynomial 1, [167, 143, 4, 22, 132], ⟨areaIndex (4,1,9), true, (78107/500000)⟩⟩, ⟨.polynomial 3, [185, 155, 3, 188, 184, 157, 21], ⟨areaIndex (0,5,6), true, (25459/200000)⟩⟩, ⟨.polynomial 21, [27, 172, 162, 161, 101, 156, 129], ⟨areaIndex (2,4,6), true, (109653/1000000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (2,4,6), true, (109653/1000000)⟩, ⟨areaIndex (0,5,6), true, (25459/200000)⟩, ⟨areaIndex (4,1,9), true, (78107/500000)⟩, ⟨areaIndex (0,4,1), true, (18743/200000)⟩, ⟨areaIndex (2,5,9), true, (105093/1000000)⟩, ⟨areaIndex (4,5,6), true, (279471/1000000)⟩, ⟨areaIndex (3,1,7), true, (349303/1000000)⟩, ⟨areaIndex (2,1,9), true, (162539/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 22, [4, 186, 181, 0, 11, 5, 142], ⟨areaIndex (4,6,9), true, (77073/500000)⟩⟩, ⟨.polynomial 23, [171, 146, 3, 169, 8, 154, 137], ⟨areaIndex (5,1,7), true, (96099/1000000)⟩⟩, ⟨.polynomial 5, [17, 188, 2], ⟨areaIndex (0,2,4), true, (81443/250000)⟩⟩, ⟨.polynomial 24, [156, 153, 1], ⟨areaIndex (4,5,1), true, (282099/1000000)⟩⟩, ⟨.polynomial 8, [9, 133], ⟨areaIndex (4,1,6), true, (122229/1000000)⟩⟩, ⟨.polynomial 10, [1], ⟨areaIndex (3,4,1), false, (717901/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [149, 6, 192, 21, 189, 15, 2], ⟨areaIndex (5,1,6), true, (40237/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [150, 7, 193, 22, 19, 15, 157], ⟨areaIndex (1,6,7), true, (24397/200000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (1,6,7), true, (24397/200000)⟩, ⟨areaIndex (5,1,6), true, (40237/250000)⟩, ⟨areaIndex (3,4,1), false, (717901/1000000)⟩, ⟨areaIndex (4,1,6), true, (122229/1000000)⟩, ⟨areaIndex (4,5,1), true, (282099/1000000)⟩, ⟨areaIndex (0,2,4), true, (81443/250000)⟩, ⟨areaIndex (5,1,7), true, (96099/1000000)⟩, ⟨areaIndex (4,6,9), true, (77073/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [117, 172, 21, 23, 186, 15, 26], ⟨areaIndex (1,6,9), true, (69729/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [117, 26, 22, 198, 19, 170, 157], ⟨areaIndex (4,6,8), true, (33533/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [147, 163, 178, 52, 17, 12, 156], ⟨areaIndex (1,7,9), true, (83/625)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,7, false⟩, [145, 2, 174, 178, 183, 17, 167], ⟨areaIndex (3,6,7), true, (33603/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [146, 3, 175, 179, 180, 10, 157], ⟨areaIndex (5,6,7), true, (187/2000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [7, 8, 170, 119, 207, 10, 206], ⟨areaIndex (0,2,6), true, (61577/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [8, 9, 171, 120, 147, 143], ⟨areaIndex (4,5,6), false, (501019/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [144, 13, 165, 168, 201, 16, 195], ⟨areaIndex (0,6,7), true, (98541/1000000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (0,6,7), true, (98541/1000000)⟩, ⟨areaIndex (4,5,6), false, (501019/1000000)⟩, ⟨areaIndex (0,2,6), true, (61577/500000)⟩, ⟨areaIndex (5,6,7), true, (187/2000)⟩, ⟨areaIndex (3,6,7), true, (33603/250000)⟩, ⟨areaIndex (1,7,9), true, (83/625)⟩, ⟨areaIndex (4,6,8), true, (33533/250000)⟩, ⟨areaIndex (1,6,9), true, (69729/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [1, 3, 165, 169, 19, 199, 196], ⟨areaIndex (0,1,7), true, (93133/1000000)⟩⟩, ⟨.polynomial 12, [3, 193, 180], ⟨areaIndex (0,2,9), true, (154577/500000)⟩⟩, ⟨.polynomial 14, [204, 195, 8], ⟨areaIndex (0,4,8), true, (80033/250000)⟩⟩, ⟨.polynomial 16, [188, 186, 12], ⟨areaIndex (2,5,1), true, (86737/250000)⟩⟩, ⟨.polynomial 17, [187, 184, 12], ⟨areaIndex (2,1,7), true, (61597/200000)⟩⟩, ⟨.polynomial 18, [188, 184, 12], ⟨areaIndex (2,1,9), true, (162729/500000)⟩⟩, ⟨.polynomial 19, [179, 10, 14], ⟨areaIndex (3,1,7), true, (349397/1000000)⟩⟩, ⟨.polynomial 25, [176, 172, 10], ⟨areaIndex (4,5,6), true, (559/2000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (4,5,6), true, (559/2000)⟩, ⟨areaIndex (3,1,7), true, (349397/1000000)⟩, ⟨areaIndex (2,1,9), true, (162729/500000)⟩, ⟨areaIndex (2,1,7), true, (61597/200000)⟩, ⟨areaIndex (2,5,1), true, (86737/250000)⟩, ⟨areaIndex (0,4,8), true, (80033/250000)⟩, ⟨areaIndex (0,2,9), true, (154577/500000)⟩, ⟨areaIndex (0,1,7), true, (93133/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 20, [63, 170, 4, 175, 153], ⟨areaIndex (2,5,9), true, (52559/500000)⟩⟩, ⟨.polynomial 26, [218, 27, 203, 195, 159], ⟨areaIndex (0,4,1), true, (11727/125000)⟩⟩, ⟨.polynomial 1, [196, 172, 4, 22, 161], ⟨areaIndex (4,1,9), true, (156413/1000000)⟩⟩, ⟨.polynomial 3, [214, 184, 3, 217, 213, 186, 21], ⟨areaIndex (0,5,6), true, (127331/1000000)⟩⟩, ⟨.polynomial 21, [27, 201, 191, 190, 130, 185, 158], ⟨areaIndex (2,4,6), true, (10967/100000)⟩⟩, ⟨.polynomial 22, [4, 215, 210, 0, 11, 5, 171], ⟨areaIndex (4,6,9), true, (154179/1000000)⟩⟩, ⟨.polynomial 23, [200, 175, 3, 198, 8, 183, 166], ⟨areaIndex (5,1,7), true, (96161/1000000)⟩⟩, ⟨.polynomial 5, [17, 217, 2], ⟨areaIndex (0,2,4), true, (5091/15625)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (0,2,4), true, (5091/15625)⟩, ⟨areaIndex (5,1,7), true, (96161/1000000)⟩, ⟨areaIndex (4,6,9), true, (154179/1000000)⟩, ⟨areaIndex (2,4,6), true, (10967/100000)⟩, ⟨areaIndex (0,5,6), true, (127331/1000000)⟩, ⟨areaIndex (4,1,9), true, (156413/1000000)⟩, ⟨areaIndex (0,4,1), true, (11727/125000)⟩, ⟨areaIndex (2,5,9), true, (52559/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 24, [185, 182, 1], ⟨areaIndex (4,5,1), true, (282161/1000000)⟩⟩, ⟨.polynomial 8, [9, 162], ⟨areaIndex (4,1,6), true, (122241/1000000)⟩⟩, ⟨.polynomial 10, [1], ⟨areaIndex (3,4,1), false, (717839/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [178, 6, 221, 21, 218, 15, 2], ⟨areaIndex (5,1,6), true, (160989/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [179, 7, 222, 22, 19, 15, 186], ⟨areaIndex (1,6,7), true, (121997/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [146, 201, 21, 23, 215, 15, 26], ⟨areaIndex (1,6,9), true, (139579/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [146, 26, 22, 227, 19, 199, 186], ⟨areaIndex (4,6,8), true, (13421/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [176, 192, 207, 81, 17, 12, 185], ⟨areaIndex (1,7,9), true, (66439/500000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (1,7,9), true, (66439/500000)⟩, ⟨areaIndex (4,6,8), true, (13421/100000)⟩, ⟨areaIndex (1,6,9), true, (139579/1000000)⟩, ⟨areaIndex (1,6,7), true, (121997/1000000)⟩, ⟨areaIndex (5,1,6), true, (160989/1000000)⟩, ⟨areaIndex (3,4,1), false, (717839/1000000)⟩, ⟨areaIndex (4,1,6), true, (122241/1000000)⟩, ⟨areaIndex (4,5,1), true, (282161/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 3,7, false⟩, [174, 2, 203, 207, 212, 17, 196], ⟨areaIndex (3,6,7), true, (134427/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [175, 3, 204, 208, 209, 10, 186], ⟨areaIndex (5,6,7), true, (9351/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [7, 8, 199, 148, 236, 10, 235], ⟨areaIndex (0,2,6), true, (123163/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [8, 9, 200, 149, 176, 172], ⟨areaIndex (4,5,6), false, (501013/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [173, 13, 194, 197, 230, 16, 224], ⟨areaIndex (0,6,7), true, (98547/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [1, 3, 194, 198, 19, 228, 225], ⟨areaIndex (0,1,7), true, (2911/31250)⟩⟩, ⟨.polynomial 12, [3, 222, 209], ⟨areaIndex (0,2,9), true, (309163/1000000)⟩⟩, ⟨.polynomial 14, [233, 224, 8], ⟨areaIndex (0,4,8), true, (32021/100000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (0,4,8), true, (32021/100000)⟩, ⟨areaIndex (0,2,9), true, (309163/1000000)⟩, ⟨areaIndex (0,1,7), true, (2911/31250)⟩, ⟨areaIndex (0,6,7), true, (98547/1000000)⟩, ⟨areaIndex (4,5,6), false, (501013/1000000)⟩, ⟨areaIndex (0,2,6), true, (123163/1000000)⟩, ⟨areaIndex (5,6,7), true, (9351/100000)⟩, ⟨areaIndex (3,6,7), true, (134427/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 16, [217, 215, 12], ⟨areaIndex (2,5,1), true, (346989/1000000)⟩⟩, ⟨.polynomial 17, [216, 213, 12], ⟨areaIndex (2,1,7), true, (307997/1000000)⟩⟩, ⟨.polynomial 18, [217, 213, 12], ⟨areaIndex (2,1,9), true, (325579/1000000)⟩⟩, ⟨.polynomial 19, [208, 10, 14], ⟨areaIndex (3,1,7), true, (21839/62500)⟩⟩, ⟨.polynomial 25, [205, 201, 10], ⟨areaIndex (4,5,6), true, (27951/100000)⟩⟩, ⟨.polynomial 20, [92, 199, 4, 204, 182], ⟨areaIndex (2,5,9), true, (26281/250000)⟩⟩, ⟨.polynomial 1, [224, 200, 3, 21, 189], ⟨areaIndex (4,1,9), true, (156477/1000000)⟩⟩, ⟨.polynomial 3, [242, 212, 2, 245, 241, 214, 20], ⟨areaIndex (0,5,6), true, (127343/1000000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (0,5,6), true, (127343/1000000)⟩, ⟨areaIndex (4,1,9), true, (156477/1000000)⟩, ⟨areaIndex (2,5,9), true, (26281/250000)⟩, ⟨areaIndex (4,5,6), true, (27951/100000)⟩, ⟨areaIndex (3,1,7), true, (21839/62500)⟩, ⟨areaIndex (2,1,9), true, (325579/1000000)⟩, ⟨areaIndex (2,1,7), true, (307997/1000000)⟩, ⟨areaIndex (2,5,1), true, (346989/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 21, [26, 229, 219, 218, 158, 213, 186], ⟨areaIndex (2,4,6), true, (54837/500000)⟩⟩, ⟨.polynomial 22, [3, 243, 238, 0, 10, 4, 199], ⟨areaIndex (4,6,9), true, (38547/250000)⟩⟩, ⟨.polynomial 23, [228, 203, 3, 226, 7, 211, 194], ⟨areaIndex (5,1,7), true, (96181/1000000)⟩⟩, ⟨.polynomial 5, [16, 245, 2], ⟨areaIndex (0,2,4), true, (325837/1000000)⟩⟩, ⟨.polynomial 24, [213, 210, 1], ⟨areaIndex (4,5,1), true, (282181/1000000)⟩⟩, ⟨.polynomial 8, [8, 190], ⟨areaIndex (4,1,6), true, (61123/500000)⟩⟩, ⟨.polynomial 10, [1], ⟨areaIndex (3,4,1), false, (717819/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [206, 6, 249, 20, 17, 13, 213], ⟨areaIndex (1,6,7), true, (61001/500000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (1,6,7), true, (61001/500000)⟩, ⟨areaIndex (3,4,1), false, (717819/1000000)⟩, ⟨areaIndex (4,1,6), true, (61123/500000)⟩, ⟨areaIndex (4,5,1), true, (282181/1000000)⟩, ⟨areaIndex (0,2,4), true, (325837/1000000)⟩, ⟨areaIndex (5,1,7), true, (96181/1000000)⟩, ⟨areaIndex (4,6,9), true, (38547/250000)⟩, ⟨areaIndex (2,4,6), true, (54837/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [173, 228, 19, 21, 242, 13, 24], ⟨areaIndex (1,6,9), true, (69809/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [173, 24, 20, 254, 17, 226, 213], ⟨areaIndex (4,6,8), true, (134229/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [203, 219, 234, 108, 15, 11, 212], ⟨areaIndex (1,7,9), true, (132903/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,7, false⟩, [201, 2, 230, 234, 239, 15, 223], ⟨areaIndex (3,6,7), true, (134431/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [202, 3, 231, 235, 236, 9, 213], ⟨areaIndex (5,6,7), true, (93513/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [6, 7, 226, 175, 263, 9, 262], ⟨areaIndex (0,2,6), true, (61583/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [7, 8, 227, 176, 203, 199], ⟨areaIndex (4,5,6), false, (50101/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [200, 12, 221, 224, 257, 15, 251], ⟨areaIndex (0,6,7), true, (24637/250000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (0,6,7), true, (24637/250000)⟩, ⟨areaIndex (4,5,6), false, (50101/100000)⟩, ⟨areaIndex (0,2,6), true, (61583/500000)⟩, ⟨areaIndex (5,6,7), true, (93513/1000000)⟩, ⟨areaIndex (3,6,7), true, (134431/1000000)⟩, ⟨areaIndex (1,7,9), true, (132903/1000000)⟩, ⟨areaIndex (4,6,8), true, (134229/1000000)⟩, ⟨areaIndex (1,6,9), true, (69809/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 14, [258, 249, 6], ⟨areaIndex (0,4,8), true, (320229/1000000)⟩⟩, ⟨.polynomial 18, [240, 236, 8], ⟨areaIndex (2,1,9), true, (162809/500000)⟩⟩, ⟨.polynomial 19, [231, 6, 10], ⟨areaIndex (3,1,7), true, (349433/1000000)⟩⟩, ⟨.polynomial 25, [228, 224, 6], ⟨areaIndex (4,5,6), true, (279513/1000000)⟩⟩, ⟨.polynomial 1, [246, 222, 2, 15, 211], ⟨areaIndex (4,1,9), true, (78249/500000)⟩⟩, ⟨.polynomial 3, [264, 234, 1, 267, 263, 236, 14], ⟨areaIndex (0,5,6), true, (127347/1000000)⟩⟩, ⟨.polynomial 21, [20, 251, 241, 240, 180, 235, 208], ⟨areaIndex (2,4,6), true, (27419/250000)⟩⟩, ⟨.polynomial 23, [249, 224, 2, 247, 5, 232, 215], ⟨areaIndex (5,1,7), true, (96187/1000000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (5,1,7), true, (96187/1000000)⟩, ⟨areaIndex (2,4,6), true, (27419/250000)⟩, ⟨areaIndex (0,5,6), true, (127347/1000000)⟩, ⟨areaIndex (4,1,9), true, (78249/500000)⟩, ⟨areaIndex (4,5,6), true, (279513/1000000)⟩, ⟨areaIndex (3,1,7), true, (349433/1000000)⟩, ⟨areaIndex (2,1,9), true, (162809/500000)⟩, ⟨areaIndex (0,4,8), true, (320229/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 5, [10, 266, 1], ⟨areaIndex (0,2,4), true, (162921/500000)⟩⟩, ⟨.polynomial 24, [234, 231, 1], ⟨areaIndex (4,5,1), true, (282187/1000000)⟩⟩, ⟨.polynomial 8, [6, 211], ⟨areaIndex (4,1,6), true, (122247/1000000)⟩⟩, ⟨.polynomial 10, [1], ⟨areaIndex (3,4,1), false, (717813/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [193, 248, 12, 14, 262, 10, 17], ⟨areaIndex (1,6,9), true, (139631/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [193, 17, 13, 274, 12, 246, 233], ⟨areaIndex (4,6,8), true, (134233/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [223, 239, 254, 128, 12, 9, 232], ⟨areaIndex (1,7,9), true, (132911/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,7, false⟩, [221, 2, 250, 254, 259, 12, 243], ⟨areaIndex (3,6,7), true, (134433/1000000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (3,6,7), true, (134433/1000000)⟩, ⟨areaIndex (1,7,9), true, (132911/1000000)⟩, ⟨areaIndex (4,6,8), true, (134233/1000000)⟩, ⟨areaIndex (1,6,9), true, (139631/1000000)⟩, ⟨areaIndex (3,4,1), false, (717813/1000000)⟩, ⟨areaIndex (4,1,6), true, (122247/1000000)⟩, ⟨areaIndex (4,5,1), true, (282187/1000000)⟩, ⟨areaIndex (0,2,4), true, (162921/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [4, 5, 245, 194, 282, 7, 281], ⟨areaIndex (0,2,6), true, (123167/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [218, 9, 239, 242, 275, 11, 269], ⟨areaIndex (0,6,7), true, (98549/1000000)⟩⟩, ⟨.polynomial 12, [1, 266, 253], ⟨areaIndex (0,2,9), true, (309167/1000000)⟩⟩, ⟨.polynomial 14, [277, 268, 5], ⟨areaIndex (0,4,8), true, (320233/1000000)⟩⟩, ⟨.polynomial 18, [259, 255, 7], ⟨areaIndex (2,1,9), true, (325631/1000000)⟩⟩, ⟨.polynomial 1, [263, 239, 0, 11, 228], ⟨areaIndex (4,1,9), true, (31301/200000)⟩⟩, ⟨.polynomial 27, [133, 272, 12, 3, 264, 275, 229], ⟨areaIndex (0,4,9), true, (184613/1000000)⟩⟩, ⟨.polynomial 23, [265, 240, 1, 263, 2, 248, 231], ⟨areaIndex (5,1,7), true, (96189/1000000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (5,1,7), true, (96189/1000000)⟩, ⟨areaIndex (0,4,9), true, (184613/1000000)⟩, ⟨areaIndex (4,1,9), true, (31301/200000)⟩, ⟨areaIndex (2,1,9), true, (325631/1000000)⟩, ⟨areaIndex (0,4,8), true, (320233/1000000)⟩, ⟨areaIndex (0,2,9), true, (309167/1000000)⟩, ⟨areaIndex (0,6,7), true, (98549/1000000)⟩, ⟨areaIndex (0,2,6), true, (123167/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 24, [249, 246, 0], ⟨areaIndex (4,5,1), true, (282189/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [206, 261, 7, 8, 275, 4, 10], ⟨areaIndex (1,6,9), true, (27927/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [206, 10, 8, 287, 6, 259, 246], ⟨areaIndex (4,6,8), true, (26847/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [236, 252, 267, 141, 8, 4, 280], ⟨areaIndex (0,7,9), true, (134483/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [234, 2, 263, 267, 268, 4, 245], ⟨areaIndex (5,6,7), true, (18703/200000)⟩⟩, ⟨.polynomial 14, [287, 278, 2], ⟨areaIndex (0,4,8), true, (64047/200000)⟩⟩, ⟨.polynomial 18, [269, 265, 4], ⟨areaIndex (2,1,9), true, (65127/200000)⟩⟩, ⟨.polynomial 25, [256, 252, 2], ⟨areaIndex (4,5,6), true, (55903/200000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (4,5,6), true, (55903/200000)⟩, ⟨areaIndex (2,1,9), true, (65127/200000)⟩, ⟨areaIndex (0,4,8), true, (64047/200000)⟩, ⟨areaIndex (5,6,7), true, (18703/200000)⟩, ⟨areaIndex (0,7,9), true, (134483/1000000)⟩, ⟨areaIndex (4,6,8), true, (26847/200000)⟩, ⟨areaIndex (1,6,9), true, (27927/200000)⟩, ⟨areaIndex (4,5,1), true, (282189/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 26, [297, 10, 282, 274, 238], ⟨areaIndex (0,4,1), true, (93863/1000000)⟩⟩, ⟨.polynomial 1, [275, 251, 2, 8, 240], ⟨areaIndex (4,1,9), true, (156507/1000000)⟩⟩, ⟨.polynomial 8, [2, 235], ⟨areaIndex (4,1,6), true, (15281/125000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [36, 6, 256, 260, 2, 290, 287], ⟨areaIndex (0,1,7), true, (93161/1000000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (0,1,7), true, (93161/1000000)⟩, ⟨areaIndex (4,1,6), true, (15281/125000)⟩, ⟨areaIndex (4,1,9), true, (156507/1000000)⟩, ⟨areaIndex (0,4,1), true, (93863/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-64047/200000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-156507/1000000),[])]
def factor3 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-93161/1000000),[])]
def factor5 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-15281/125000),[])]
def factor6 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-134483/1000000),[])]
def factor10 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12]
theorem coordinateFactors_hold (_p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state29, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨areaIndex (0,4,8), true, (64047/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((64047/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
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
  · have he := hb (⟨areaIndex (4,1,9), true, (156507/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((156507/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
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
  · have he := hb (⟨areaIndex (0,1,7), true, (93161/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((93161/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,6), true, (15281/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((15281/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,6,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,7,9), true, (134483/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((134483/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,6,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(31657/55000)), ((31/251),(31657/55000)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((31/251),(241291/500000)), ((43301/200000),(627797/1000000)), ((372203/1000000),(220/251)), ((258709/500000),(220/251)), ((611627/1000000),1), ((31/251),(27813/50000)), ((31/251),(31657/55000)), ((611627/1000000),1)]

def box0 : Box := [((31/251),(31657/55000)), ((31/251),(31657/55000)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((31/251),(88693/125000)), ((31/251),(754247/1000000)), ((123721/1000000),(220/251)), ((258709/500000),(220/251)), ((611627/1000000),1), ((31/251),(27813/50000)), ((31/251),(31657/55000)), ((611627/1000000),1)]
def cutGroup0 : List Cut := [⟨0,11,false,(27813/50000)⟩, ⟨1,10,true,(611627/1000000)⟩, ⟨2,13,true,(23237/40000)⟩, ⟨3,13,true,(611627/1000000)⟩, ⟨4,8,true,(123721/1000000)⟩, ⟨5,7,false,(754247/1000000)⟩, ⟨6,9,true,(258709/500000)⟩, ⟨7,6,false,(88693/125000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def cutGroup1 : List Cut := [⟨8,6,false,(105789/200000)⟩, ⟨9,8,true,(104469/500000)⟩, ⟨10,8,true,(372203/1000000)⟩, ⟨11,7,false,(160437/250000)⟩, ⟨12,7,true,(43301/200000)⟩, ⟨8,6,false,(241291/500000)⟩, ⟨11,7,false,(627797/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state29, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := p.coarseBox_holds (p.upper_in_radial_octagon 0 p.upperP) (p.upper_in_radial_octagon 1 p.upperQ)
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hEHP hEHQ hAPR hBFP hBPS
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
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  exact coordinate_bounds p hs hstate29


end Stage0

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9))) : Stage0.terminalBox.Holds (coords a h b c e f X) := by
  exact Stage0.phaseOne_box p hc hEHP hEHQ hAPR hBFP hBPS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_EF.BoundsRpmmpm
