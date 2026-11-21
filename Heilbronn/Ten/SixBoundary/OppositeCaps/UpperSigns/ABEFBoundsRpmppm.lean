module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.ABEF
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal

/-! The scalar contradiction of the AB/EF route BoundsRpmppm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_EF.BoundsRpmppm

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

def facts : List SFact := [Bracket.fact (9,3,7) true, Bracket.fact (2,9,7) false, Bracket.fact (2,5,7) false, Bracket.fact (7,9,0) true, Bracket.fact (7,8,1) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,9,0) true, Bracket.fact (6,8,2) false, Bracket.fact (4,6,0) false, Bracket.fact (6,8,9) true, Bracket.fact (4,6,9) false, Bracket.fact (7,2,1) false, Bracket.fact (6,2,1) false, Bracket.fact (3,6,9) false, Bracket.fact (3,6,5) false, Bracket.fact (7,0,4) true, Bracket.fact (7,0,3) true, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (5,6,8) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,6,8) true, Bracket.fact (2,5,6) true, Bracket.fact (2,6,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,6,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    have hout : ¬ InTriangle (W 8) (W 6) (W 5) (W 0) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hP 3)) (p.vertex_edge_nonneg 3 5) (p.vertex_edge_nonneg 3 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 5 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,8)) (sg := true) ht0 (by decide)) (Bracket.read_sound (b := (0,6,8)) (sg := true) ht0 (by decide))
    apply Bracket.fact_intro (5,6,8) true
    change 0 < sarea (W 5) (W 6) (W 8)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb1 := (Bracket.fact (5,6,8) true) :: tb0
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
  have hf2 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    have hout : ¬ InTriangle (W 8) (W 6) (W 1) (W 0) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hP 3)) (p.vertex_edge_nonneg 3 7) (p.vertex_edge_nonneg 3 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 1 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (1,0,8)) (sg := true) ht2 (by decide)) (Bracket.read_sound (b := (0,6,8)) (sg := true) ht2 (by decide))
    apply Bracket.fact_intro (1,6,8) true
    change 0 < sarea (W 1) (W 6) (W 8)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb3 := (Bracket.fact (1,6,8) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (7,0,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 0) (W 7) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 2 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 2).le) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 7 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,1,3)) (sg := true) ht3 (by decide)) (Bracket.read_sound (b := (1,0,3)) (sg := true) ht3 (by decide))
    apply Bracket.fact_intro (7,0,3) true
    change 0 < sarea (W 7) (W 0) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb4 := (Bracket.fact (7,0,3) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (7,0,4) true) := by
    have hout : ¬ InTriangle (W 4) (W 0) (W 7) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 4 (j := 1) (k := 4) (by decide) (by decide)) ((hQ 4).le) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 7 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,1,4)) (sg := true) ht4 (by decide)) (Bracket.read_sound (b := (1,0,4)) (sg := true) ht4 (by decide))
    apply Bracket.fact_intro (7,0,4) true
    change 0 < sarea (W 7) (W 0) (W 4)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb5 := (Bracket.fact (7,0,4) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (3,6,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 3) (W 6) (W 2) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 5) (by decide) (by decide)) ((hP 5).le) (p.vertex_edge_nonneg 5 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 3 6 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,5)) (sg := true) ht5 (by decide)) (Bracket.read_sound (b := (2,3,5)) (sg := true) ht5 (by decide))
    apply Bracket.fact_intro (3,6,5) false
    exact h
  let tb6 := (Bracket.fact (3,6,5) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 3) (W 6) (W 2) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 4) (by decide) (by decide)) ((hP 6).le) (p.vertex_edge_nonneg 6 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 3 6 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,9)) (sg := true) ht6 (by decide)) (Bracket.read_sound (b := (2,3,9)) (sg := true) ht6 (by decide))
    apply Bracket.fact_intro (3,6,9) false
    exact h
  let tb7 := (Bracket.fact (3,6,9) false) :: tb6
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
  have hf8 : SFact.Holds W (Bracket.fact (7,2,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 7) (W 2) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hQ 7)) (p.vertex_edge_nonneg 7 1) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 2 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,1)) (sg := true) ht8 (by decide)) (Bracket.read_sound (b := (3,7,1)) (sg := true) ht8 (by decide))
    apply Bracket.fact_intro (7,2,1) false
    exact h
  let tb9 := (Bracket.fact (7,2,1) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 4) (W 6) (W 2) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 6) (by decide) (by decide)) ((hP 6).le) (p.vertex_edge_nonneg 6 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 4 6 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,9)) (sg := true) ht9 (by decide)) (Bracket.read_sound (b := (2,4,9)) (sg := true) ht9 (by decide))
    apply Bracket.fact_intro (4,6,9) false
    exact h
  let tb10 := (Bracket.fact (4,6,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    have hout : ¬ InTriangle (W 9) (W 8) (W 6) (W 3) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 5) (by decide) (by decide)) ((hP 6).le) (p.vertex_edge_nonneg 6 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,9)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (3,8,9)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (6,8,9) true
    change 0 < sarea (W 6) (W 8) (W 9)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb11 := (Bracket.fact (6,8,9) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (4,6,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 4) (W 6) (W 8) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 4) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 3)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 4 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,8,0)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (8,4,0)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (4,6,0) false
    exact h
  let tb12 := (Bracket.fact (4,6,0) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (6,8,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 6) (W 8) (W 4) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hP 1)) (p.vertex_edge_nonneg 1 3) (p.vertex_edge_nonneg 1 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 8 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,2)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (4,6,2)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (6,8,2) false
    exact h
  let tb13 := (Bracket.fact (6,8,2) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (6,9,0) true) := by
    have hout : ¬ InTriangle (W 0) (W 9) (W 6) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 6) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,4,0)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (4,9,0)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (6,9,0) true
    change 0 < sarea (W 6) (W 9) (W 0)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb14 := (Bracket.fact (6,9,0) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (7,8,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        ((hQ 0)) (p.vertex_edge_nonneg 0 3) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,0)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (4,7,0)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (7,8,0) false
    exact h
  let tb15 := (Bracket.fact (7,8,0) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (7,8,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hQ 1)) (p.vertex_edge_nonneg 1 3) (p.vertex_edge_nonneg 1 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,2)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (4,7,2)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (7,8,2) false
    exact h
  let tb16 := (Bracket.fact (7,8,2) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (7,8,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hQ 7)) (p.vertex_edge_nonneg 7 3) (p.vertex_edge_nonneg 7 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,1)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (4,7,1)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (7,8,1) false
    exact h
  let tb17 := (Bracket.fact (7,8,1) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (7,9,0) true) := by
    have hout : ¬ InTriangle (W 0) (W 9) (W 7) (W 5) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 0).le) (p.vertex_edge_nonneg 0 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 7 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,0)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (5,9,0)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (7,9,0) true
    change 0 < sarea (W 7) (W 9) (W 0)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb18 := (Bracket.fact (7,9,0) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    have hp : InTriangle (W 6) (W 2) (W 5) (W 0) := ⟨Bracket.read_sound (b := (2,5,6)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (5,0,6)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (0,2,6)) (sg := true) ht18 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 2) (W 5) (W 0) := by
      intro hq
      have hc := p.two_triangle_cost (i := 1) (j := 5) (k := 0) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 5)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 5 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (2,5,7) false
    exact h
  let tb19 := (Bracket.fact (2,5,7) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (2,9,7) false) := by
    have hp : InTriangle (W 6) (W 2) (W 9) (W 0) := ⟨Bracket.read_sound (b := (2,9,6)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (9,0,6)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (0,2,6)) (sg := true) ht19 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 2) (W 9) (W 0) := by
      intro hq
      have hc := p.two_triangle_cost (i := 1) (j := 6) (k := 0) (by decide) (by decide) (by decide) hp hq
      have hcap := p.abs_small
      rw [sarea_cycle (V 0) (V 1) (V 6)] at hc
      exact hcap.not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 9 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,0,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (2,9,7) false
    exact h
  let tb20 := (Bracket.fact (2,9,7) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (9,3,7) true) := by
    have hp : InTriangle (W 6) (W 3) (W 9) (W 1) := ⟨Bracket.read_sound (b := (3,9,6)) (sg := true) ht20 (by decide), Bracket.read_sound (b := (9,1,6)) (sg := true) ht20 (by decide), Bracket.read_sound (b := (1,3,6)) (sg := true) ht20 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 3) (W 9) (W 1) := by
      intro hq
      have hc := p.two_triangle_cost (i := 2) (j := 6) (k := 7) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.2.2.2.2.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 3 9 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,7)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (1,3,7)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (9,3,7) true
    change 0 < sarea (W 9) (W 3) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb21 := (Bracket.fact (9,3,7) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨areaIndex (4,5,9), false, (27134527/55220000)⟩, ⟨areaIndex (4,5,1), false, (31657/55000)⟩, ⟨areaIndex (3,1,9), false, (69/100)⟩, ⟨areaIndex (3,1,8), false, (69/100)⟩, ⟨areaIndex (3,5,1), false, (220/251)⟩, ⟨areaIndex (3,4,1), false, (220/251)⟩, ⟨areaIndex (3,4,5), false, (31657/55000)⟩, ⟨areaIndex (2,1,9), false, (31657/55000)⟩, ⟨areaIndex (2,5,1), false, (2908323117/3465055000)⟩, ⟨areaIndex (2,4,9), false, (220/251)⟩, ⟨areaIndex (2,4,5), false, (69/100)⟩, ⟨areaIndex (0,4,5), false, (69/100)⟩, ⟨areaIndex (0,3,8), false, (31657/55000)⟩, ⟨areaIndex (0,2,9), false, (31657/55000)⟩, ⟨areaIndex (0,2,8), false, (31657/55000)⟩, ⟨areaIndex (0,2,5), false, (69/100)⟩, ⟨areaIndex (0,2,4), false, (69/100)⟩, ⟨areaIndex (1,7,8), true, (93/1000)⟩, ⟨areaIndex (1,6,8), true, (93/1000)⟩, ⟨areaIndex (5,7,9), true, (93/1000)⟩, ⟨areaIndex (5,6,7), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (5,1,8), true, (105001787101/607420000000)⟩, ⟨areaIndex (5,1,7), true, (93/1000)⟩, ⟨areaIndex (4,7,8), true, (93/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,9), true, (93/1000)⟩, ⟨areaIndex (4,5,8), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,6), true, (279/1000)⟩, ⟨areaIndex (4,5,1), true, (279/1000)⟩, ⟨areaIndex (3,8,9), true, (93/1000)⟩, ⟨areaIndex (3,7,9), true, (93/1000)⟩, ⟨areaIndex (3,1,8), true, (279/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,8), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,9), true, (105001787101/607420000000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,5), true, (31/251)⟩, ⟨areaIndex (2,6,9), true, (93/1000)⟩, ⟨areaIndex (2,6,8), true, (93/1000)⟩, ⟨areaIndex (2,6,7), true, (93/1000)⟩, ⟨areaIndex (2,1,9), true, (279/1000)⟩, ⟨areaIndex (2,1,7), true, (279/1000)⟩, ⟨areaIndex (2,1,6), true, (93/1000)⟩, ⟨areaIndex (2,5,7), true, (93/1000)⟩, ⟨areaIndex (2,5,6), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (23343/55000)⟩, ⟨areaIndex (2,4,5), true, (279/1000)⟩, ⟨areaIndex (2,3,9), true, (93/1000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,7), true, (93/1000)⟩, ⟨areaIndex (2,3,1), true, (93/1000)⟩, ⟨areaIndex (2,3,4), true, (93/1000)⟩, ⟨areaIndex (0,6,9), true, (93/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,1,8), true, (93/1000)⟩, ⟨areaIndex (0,1,7), true, (93/1000)⟩, ⟨areaIndex (0,1,6), true, (93/1000)⟩, ⟨areaIndex (0,5,9), true, (93/1000)⟩, ⟨areaIndex (0,5,7), true, (93/1000)⟩, ⟨areaIndex (0,5,1), true, (93/1000)⟩, ⟨areaIndex (0,4,7), true, (93/1000)⟩, ⟨areaIndex (0,4,6), true, (93/1000)⟩, ⟨areaIndex (0,4,1), true, (93/1000)⟩, ⟨areaIndex (0,4,5), true, (279/1000)⟩, ⟨areaIndex (0,3,8), true, (279/1000)⟩, ⟨areaIndex (0,3,7), true, (279/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,1), true, (93/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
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
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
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
    cap_seed hs (0,3,8) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((31657/55000))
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
    cap_seed hs (0,2,8) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((31657/55000))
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
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (105001787101/607420000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-105001787101/607420000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨4,2,5,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C3

namespace C4
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [(rel.index facts true).getD []]
end C4

namespace C5
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [(rel.index facts true).getD []]
end C5

namespace C6
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C6

namespace C7
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C7

namespace C8
def rel : Relation := Relation.supportPent (4,6,0,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C8

namespace C9
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C9

namespace C10
def terms : SignedPoly := earSupportTerms (2,4,5,9,1) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C10

namespace C11
def terms : SignedPoly := earSupportTerms (1,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C11

namespace C12
def rel : Relation := Relation.fan (0,2,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C12

namespace C13
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [(rel.index facts true).getD []]
end C13

namespace C14
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C14

namespace C15
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C15

namespace C16
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [(rel.index facts false).getD []]
end C16

namespace C17
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [(rel.index facts false).getD []]
end C17

namespace C18
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C18

namespace C19
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def rel : Relation := Relation.six 3 1 2 4 6 9
def clause : Clause := [(rel.index facts false).getD []]
end C22

namespace C23
def rel : Relation := Relation.six 4 6 0 2 5 9
def clause : Clause := [(rel.index facts false).getD []]
end C23

namespace C24
def rel : Relation := Relation.six 5 7 2 4 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.supportPent (5,4,8,3,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def rel : Relation := Relation.supportPent (1,7,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C28

namespace C29
def rel : Relation := Relation.plucker ⟨5,2,1,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C29

namespace C30
def rel : Relation := Relation.six 2 9 3 4 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C30

namespace C31
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C31

namespace C32
def rel : Relation := Relation.six 2 9 0 1 6 8
def clause : Clause := [(rel.index facts false).getD []]
end C32

namespace C33
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def rel : Relation := Relation.six 0 9 2 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C34

namespace C35
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [(rel.index facts false).getD []]
end C35

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel false (by decide) (by decide +kernel),
    equation_clause hs C2.rel false (by decide) (by decide +kernel),
    equation_clause hs C3.rel false (by decide) (by decide +kernel),
    equation_clause hs C4.rel true (by decide) (by decide +kernel),
    equation_clause hs C5.rel true (by decide) (by decide +kernel),
    equation_clause hs C6.rel true (by decide) (by decide +kernel),
    equation_clause hs C7.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (4,6,0,9,5) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C9.terms (by
      have h := p.upper_area.1
      norm_num [C9.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 2 4 5 9 1 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 1 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (1,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    equation_clause hs C12.rel true (by decide) (by decide +kernel),
    equation_clause hs C13.rel true (by decide) (by decide +kernel),
    equation_clause hs C14.rel true (by decide) (by decide +kernel),
    equation_clause hs C15.rel true (by decide) (by decide +kernel),
    equation_clause hs C16.rel false (by decide) (by decide +kernel),
    equation_clause hs C17.rel false (by decide) (by decide +kernel),
    equation_clause hs C18.rel false (by decide) (by decide +kernel),
    equation_clause hs C19.rel true (by decide) (by decide +kernel),
    equation_clause hs C20.rel true (by decide) (by decide +kernel),
    equation_clause hs C21.rel true (by decide) (by decide +kernel),
    equation_clause hs C22.rel false (by decide) (by decide +kernel),
    equation_clause hs C23.rel false (by decide) (by decide +kernel),
    equation_clause hs C24.rel true (by decide) (by decide +kernel),
    equation_clause hs C25.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (5,4,8,3,6) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,7,4,8,3) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C28.terms (by
      have h := p.upper_area.2
      norm_num [C28.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    equation_clause hs C29.rel false (by decide) (by decide +kernel),
    equation_clause hs C30.rel false (by decide) (by decide +kernel),
    equation_clause hs C31.rel false (by decide) (by decide +kernel),
    equation_clause hs C32.rel false (by decide) (by decide +kernel),
    equation_clause hs C33.rel true (by decide) (by decide +kernel),
    equation_clause hs C34.rel false (by decide) (by decide +kernel),
    equation_clause hs C35.rel false (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [1, 28, 25], ⟨areaIndex (5,1,7), false, (194791/500000)⟩⟩, ⟨.polynomial 1, [51, 26, 50, 29, 2], ⟨areaIndex (2,4,7), true, (22731/200000)⟩⟩, ⟨.polynomial 2, [41, 29, 40, 32, 8], ⟨areaIndex (4,1,8), true, (22731/200000)⟩⟩, ⟨.polynomial 3, [52, 24, 47, 33, 11], ⟨areaIndex (4,1,9), true, (17471/125000)⟩⟩, ⟨.polynomial 4, [72, 38, 33, 76, 70, 40, 9], ⟨areaIndex (0,5,6), true, (104239/1000000)⟩⟩, ⟨.polynomial 5, [55, 39, 34, 59, 53, 44, 9], ⟨areaIndex (2,4,6), true, (104239/1000000)⟩⟩, ⟨.polynomial 6, [79, 72, 0], ⟨areaIndex (0,2,4), true, (290239/1000000)⟩⟩, ⟨.polynomial 7, [5, 54, 35], ⟨areaIndex (2,4,5), true, (59931/200000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (2,4,5), true, (59931/200000)⟩, ⟨areaIndex (0,2,4), true, (290239/1000000)⟩, ⟨areaIndex (2,4,6), true, (104239/1000000)⟩, ⟨areaIndex (0,5,6), true, (104239/1000000)⟩, ⟨areaIndex (4,1,9), true, (17471/125000)⟩, ⟨areaIndex (4,1,8), true, (22731/200000)⟩, ⟨areaIndex (2,4,7), true, (22731/200000)⟩, ⟨areaIndex (5,1,7), false, (194791/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [37, 8], ⟨areaIndex (4,6,9), true, (18123/125000)⟩⟩, ⟨.polynomial 9, [39], ⟨areaIndex (3,4,1), false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [26, 4, 76, 83, 68, 54, 6], ⟨areaIndex (1,6,9), true, (124373/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [25, 53, 68, 84, 78, 60, 8], ⟨areaIndex (4,1,6), true, (74943/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [26, 54, 69, 85, 77, 10, 36], ⟨areaIndex (4,6,7), true, (96337/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [27, 55, 70, 86, 73, 58, 30], ⟨areaIndex (1,6,7), true, (123053/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [27, 55, 70, 87, 84, 67, 46], ⟨areaIndex (3,6,7), true, (123053/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,8, false⟩, [28, 56, 71, 88, 84, 67, 46], ⟨areaIndex (3,6,8), true, (123053/1000000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (3,6,8), true, (123053/1000000)⟩, ⟨areaIndex (3,6,7), true, (123053/1000000)⟩, ⟨areaIndex (1,6,7), true, (123053/1000000)⟩, ⟨areaIndex (4,6,7), true, (96337/1000000)⟩, ⟨areaIndex (4,1,6), true, (74943/500000)⟩, ⟨areaIndex (1,6,9), true, (124373/1000000)⟩, ⟨areaIndex (3,4,1), false, (721/1000)⟩, ⟨areaIndex (4,6,9), true, (18123/125000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [28, 0, 73, 87, 80, 52, 38], ⟨areaIndex (5,1,6), true, (159453/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 0,2, true⟩, [28, 45, 80, 82, 33, 32], ⟨areaIndex (0,2,7), false, (597/1000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [28, 46, 65, 16, 62, 14, 39], ⟨areaIndex (1,7,9), true, (124373/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [26, 8, 60, 65, 74, 58, 56], ⟨areaIndex (3,4,6), true, (159453/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [10, 8, 54, 0, 95, 13, 94], ⟨areaIndex (0,2,6), true, (118441/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [11, 9, 55, 1, 61, 25], ⟨areaIndex (3,5,6), false, (35331/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [23, 45, 47, 50, 88, 17, 83], ⟨areaIndex (0,6,7), true, (18963/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [24, 46, 48, 51, 15, 72], ⟨areaIndex (2,4,7), true, (1828/15625)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (2,4,7), true, (1828/15625)⟩, ⟨areaIndex (0,6,7), true, (18963/200000)⟩, ⟨areaIndex (3,5,6), false, (35331/62500)⟩, ⟨areaIndex (0,2,6), true, (118441/1000000)⟩, ⟨areaIndex (3,4,6), true, (159453/1000000)⟩, ⟨areaIndex (1,7,9), true, (124373/1000000)⟩, ⟨areaIndex (0,2,7), false, (597/1000)⟩, ⟨areaIndex (5,1,6), true, (159453/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [25, 47, 49, 52, 62, 59, 57], ⟨areaIndex (3,7,8), true, (123053/1000000)⟩⟩, ⟨.polynomial 10, [74, 32], ⟨areaIndex (2,4,9), true, (2939/12500)⟩⟩, ⟨.polynomial 11, [62, 29], ⟨areaIndex (5,1,8), true, (197491/1000000)⟩⟩, ⟨.polynomial 12, [6, 83, 68], ⟨areaIndex (0,2,9), true, (304441/1000000)⟩⟩, ⟨.polynomial 13, [99, 85, 12], ⟨areaIndex (0,3,8), true, (309053/1000000)⟩⟩, ⟨.polynomial 14, [5, 76, 57], ⟨areaIndex (2,4,5), true, (18937/62500)⟩⟩, ⟨.polynomial 15, [78, 76, 13], ⟨areaIndex (2,5,1), true, (345453/1000000)⟩⟩, ⟨.polynomial 16, [77, 72, 20], ⟨areaIndex (2,1,9), true, (310373/1000000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (2,1,9), true, (310373/1000000)⟩, ⟨areaIndex (2,5,1), true, (345453/1000000)⟩, ⟨areaIndex (2,4,5), true, (18937/62500)⟩, ⟨areaIndex (0,3,8), true, (309053/1000000)⟩, ⟨areaIndex (0,2,9), true, (304441/1000000)⟩, ⟨areaIndex (5,1,8), true, (197491/1000000)⟩, ⟨areaIndex (2,4,9), true, (2939/12500)⟩, ⟨areaIndex (3,7,8), true, (123053/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 17, [66, 17, 18], ⟨areaIndex (3,1,7), true, (169553/500000)⟩⟩, ⟨.polynomial 18, [67, 17, 51], ⟨areaIndex (3,1,8), true, (309053/1000000)⟩⟩, ⟨.polynomial 19, [62, 21, 54], ⟨areaIndex (4,5,6), true, (282337/1000000)⟩⟩, ⟨.polynomial 20, [75, 1, 73, 71, 25], ⟨areaIndex (3,5,8), true, (26921/250000)⟩⟩, ⟨.polynomial 1, [6, 61, 85, 64, 37], ⟨areaIndex (2,4,7), true, (117531/1000000)⟩⟩, ⟨.polynomial 21, [7, 58, 6, 63, 38], ⟨areaIndex (2,5,9), true, (26193/250000)⟩⟩, ⟨.polynomial 3, [87, 59, 6, 68, 46], ⟨areaIndex (4,1,9), true, (150197/1000000)⟩⟩, ⟨.polynomial 4, [107, 73, 4, 111, 105, 75, 29], ⟨areaIndex (0,5,6), true, (2543/20000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (0,5,6), true, (2543/20000)⟩, ⟨areaIndex (4,1,9), true, (150197/1000000)⟩, ⟨areaIndex (2,5,9), true, (26193/250000)⟩, ⟨areaIndex (2,4,7), true, (117531/1000000)⟩, ⟨areaIndex (3,5,8), true, (26921/250000)⟩, ⟨areaIndex (4,5,6), true, (282337/1000000)⟩, ⟨areaIndex (3,1,8), true, (309053/1000000)⟩, ⟨areaIndex (3,1,7), true, (169553/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 22, [31, 94, 81, 79, 14, 74, 42], ⟨areaIndex (2,4,6), true, (21687/200000)⟩⟩, ⟨.polynomial 23, [3, 107, 103, 0, 13, 6, 56], ⟨areaIndex (4,6,9), true, (38327/250000)⟩⟩, ⟨.polynomial 24, [91, 61, 3, 89, 10, 70, 51], ⟨areaIndex (5,1,7), true, (93901/1000000)⟩⟩, ⟨.polynomial 6, [22, 109, 2], ⟨areaIndex (0,2,4), true, (79969/250000)⟩⟩, ⟨.polynomial 7, [7, 91, 72], ⟨areaIndex (2,4,5), true, (303531/1000000)⟩⟩, ⟨.polynomial 25, [73, 70, 2], ⟨areaIndex (4,5,1), true, (279901/1000000)⟩⟩, ⟨.polynomial 26, [11, 24], ⟨areaIndex (3,4,5), true, (126321/1000000)⟩⟩, ⟨.polynomial 27, [14, 50], ⟨areaIndex (1,7,8), true, (110383/1000000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (1,7,8), true, (110383/1000000)⟩, ⟨areaIndex (3,4,5), true, (126321/1000000)⟩, ⟨areaIndex (4,5,1), true, (279901/1000000)⟩, ⟨areaIndex (2,4,5), true, (303531/1000000)⟩, ⟨areaIndex (0,2,4), true, (79969/250000)⟩, ⟨areaIndex (5,1,7), true, (93901/1000000)⟩, ⟨areaIndex (4,6,9), true, (38327/250000)⟩, ⟨areaIndex (2,4,6), true, (21687/200000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 9, [2], ⟨areaIndex (3,4,1), false, (720099/1000000)⟩⟩, ⟨.polynomial 28, [2], ⟨areaIndex (3,5,1), false, (873679/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [32, 93, 27, 29, 21, 102, 25], ⟨areaIndex (3,6,8), true, (66309/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [33, 94, 28, 30, 109, 19, 32], ⟨areaIndex (1,6,9), true, (133747/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [66, 94, 109, 31, 119, 101, 49], ⟨areaIndex (4,1,6), true, (150799/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [67, 95, 110, 32, 118, 16, 77], ⟨areaIndex (4,6,7), true, (96963/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [66, 3, 111, 125, 118, 90, 27], ⟨areaIndex (5,1,6), true, (20429/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [67, 4, 112, 126, 115, 22, 7], ⟨areaIndex (1,6,7), true, (135573/1000000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (1,6,7), true, (135573/1000000)⟩, ⟨areaIndex (5,1,6), true, (20429/125000)⟩, ⟨areaIndex (4,6,7), true, (96963/1000000)⟩, ⟨areaIndex (4,1,6), true, (150799/1000000)⟩, ⟨areaIndex (1,6,9), true, (133747/1000000)⟩, ⟨areaIndex (3,6,8), true, (66309/500000)⟩, ⟨areaIndex (3,5,1), false, (873679/1000000)⟩, ⟨areaIndex (3,4,1), false, (720099/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [66, 84, 103, 19, 24, 17, 77], ⟨areaIndex (1,7,9), true, (130007/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,7, false⟩, [64, 5, 98, 103, 110, 24, 89], ⟨areaIndex (3,6,7), true, (33191/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [65, 6, 99, 104, 105, 15, 77], ⟨areaIndex (5,6,7), true, (18629/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [10, 6, 93, 39, 134, 15, 133], ⟨areaIndex (0,2,6), true, (1223/10000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [11, 7, 94, 40, 13, 10], ⟨areaIndex (3,5,6), false, (56157/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [62, 18, 86, 89, 127, 21, 122], ⟨areaIndex (0,6,7), true, (98517/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [63, 19, 87, 90, 17, 111], ⟨areaIndex (2,4,7), true, (58809/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [64, 20, 88, 91, 101, 27, 29], ⟨areaIndex (3,7,8), true, (130281/1000000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (3,7,8), true, (130281/1000000)⟩, ⟨areaIndex (2,4,7), true, (58809/500000)⟩, ⟨areaIndex (0,6,7), true, (98517/1000000)⟩, ⟨areaIndex (3,5,6), false, (56157/100000)⟩, ⟨areaIndex (0,2,6), true, (1223/10000)⟩, ⟨areaIndex (5,6,7), true, (18629/200000)⟩, ⟨areaIndex (3,6,7), true, (33191/250000)⟩, ⟨areaIndex (1,7,9), true, (130007/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 12, [4, 120, 105], ⟨areaIndex (0,2,9), true, (3083/10000)⟩⟩, ⟨.polynomial 13, [136, 122, 14], ⟨areaIndex (0,3,8), true, (159309/500000)⟩⟩, ⟨.polynomial 14, [3, 113, 94], ⟨areaIndex (2,4,5), true, (151809/500000)⟩⟩, ⟨.polynomial 15, [115, 113, 12], ⟨areaIndex (2,5,1), true, (43679/125000)⟩⟩, ⟨.polynomial 16, [114, 109, 16], ⟨areaIndex (2,1,9), true, (319747/1000000)⟩⟩, ⟨.polynomial 17, [103, 11, 13], ⟨areaIndex (3,1,7), true, (361337/1000000)⟩⟩, ⟨.polynomial 18, [104, 19, 88], ⟨areaIndex (3,1,8), true, (159309/500000)⟩⟩, ⟨.polynomial 19, [99, 17, 12], ⟨areaIndex (4,5,6), true, (70777/250000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (4,5,6), true, (70777/250000)⟩, ⟨areaIndex (3,1,8), true, (159309/500000)⟩, ⟨areaIndex (3,1,7), true, (361337/1000000)⟩, ⟨areaIndex (2,1,9), true, (319747/1000000)⟩, ⟨areaIndex (2,5,1), true, (43679/125000)⟩, ⟨areaIndex (2,4,5), true, (151809/500000)⟩, ⟨areaIndex (0,3,8), true, (159309/500000)⟩, ⟨areaIndex (0,2,9), true, (3083/10000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 20, [25, 1, 110, 108, 23], ⟨areaIndex (3,5,8), true, (22141/200000)⟩⟩, ⟨.polynomial 1, [6, 98, 122, 101, 74], ⟨areaIndex (2,4,7), true, (1838/15625)⟩⟩, ⟨.polynomial 2, [113, 101, 112, 28, 80], ⟨areaIndex (4,1,8), true, (569/5000)⟩⟩, ⟨.polynomial 29, [7, 94, 122, 96, 74], ⟨areaIndex (2,5,9), true, (6601/62500)⟩⟩, ⟨.polynomial 3, [125, 97, 7, 30, 84], ⟨areaIndex (4,1,9), true, (19207/125000)⟩⟩, ⟨.polynomial 30, [2, 128, 6, 51, 115, 8, 28], ⟨areaIndex (2,8,9), true, (20003/125000)⟩⟩, ⟨.polynomial 4, [146, 112, 6, 150, 144, 114, 29], ⟨areaIndex (0,5,6), true, (7963/62500)⟩⟩, ⟨.polynomial 22, [37, 133, 120, 118, 53, 113, 81], ⟨areaIndex (2,4,6), true, (109557/1000000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (2,4,6), true, (109557/1000000)⟩, ⟨areaIndex (0,5,6), true, (7963/62500)⟩, ⟨areaIndex (2,8,9), true, (20003/125000)⟩, ⟨areaIndex (4,1,9), true, (19207/125000)⟩, ⟨areaIndex (2,5,9), true, (6601/62500)⟩, ⟨areaIndex (4,1,8), true, (569/5000)⟩, ⟨areaIndex (2,4,7), true, (1838/15625)⟩, ⟨areaIndex (3,5,8), true, (22141/200000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 23, [4, 146, 142, 0, 15, 8, 95], ⟨areaIndex (4,6,9), true, (155497/1000000)⟩⟩, ⟨.polynomial 24, [130, 100, 4, 128, 12, 109, 90], ⟨areaIndex (5,1,7), true, (47631/500000)⟩⟩, ⟨.polynomial 6, [22, 148, 2], ⟨areaIndex (0,2,4), true, (324857/1000000)⟩⟩, ⟨.polynomial 7, [9, 130, 111], ⟨areaIndex (2,4,5), true, (18977/62500)⟩⟩, ⟨.polynomial 25, [112, 109, 2], ⟨areaIndex (4,5,1), true, (140631/500000)⟩⟩, ⟨.polynomial 26, [13, 24], ⟨areaIndex (3,4,5), true, (127697/1000000)⟩⟩, ⟨.polynomial 27, [16, 89], ⟨areaIndex (1,7,8), true, (117619/1000000)⟩⟩, ⟨.polynomial 9, [2], ⟨areaIndex (3,4,1), false, (359369/500000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (3,4,1), false, (359369/500000)⟩, ⟨areaIndex (1,7,8), true, (117619/1000000)⟩, ⟨areaIndex (3,4,5), true, (127697/1000000)⟩, ⟨areaIndex (4,5,1), true, (140631/500000)⟩, ⟨areaIndex (2,4,5), true, (18977/62500)⟩, ⟨areaIndex (0,2,4), true, (324857/1000000)⟩, ⟨areaIndex (5,1,7), true, (47631/500000)⟩, ⟨areaIndex (4,6,9), true, (155497/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 28, [2], ⟨areaIndex (3,5,1), false, (872303/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [71, 132, 27, 29, 23, 141, 25], ⟨areaIndex (3,6,8), true, (135783/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [72, 133, 28, 30, 148, 21, 33], ⟨areaIndex (1,6,9), true, (68999/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [105, 133, 148, 31, 158, 140, 16], ⟨areaIndex (4,1,6), true, (18871/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [106, 134, 149, 32, 157, 18, 116], ⟨areaIndex (4,6,7), true, (96979/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [105, 3, 150, 164, 153, 23, 6], ⟨areaIndex (1,6,7), true, (70167/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [104, 122, 141, 20, 25, 17, 115], ⟨areaIndex (1,7,9), true, (16467/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,7, false⟩, [102, 4, 136, 141, 148, 25, 127], ⟨areaIndex (3,6,7), true, (34089/250000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (3,6,7), true, (34089/250000)⟩, ⟨areaIndex (1,7,9), true, (16467/125000)⟩, ⟨areaIndex (1,6,7), true, (70167/500000)⟩, ⟨areaIndex (4,6,7), true, (96979/1000000)⟩, ⟨areaIndex (4,1,6), true, (18871/125000)⟩, ⟨areaIndex (1,6,9), true, (68999/500000)⟩, ⟨areaIndex (3,6,8), true, (135783/1000000)⟩, ⟨areaIndex (3,5,1), false, (872303/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [103, 5, 137, 142, 143, 14, 115], ⟨areaIndex (5,6,7), true, (18673/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [9, 5, 131, 77, 172, 14, 171], ⟨areaIndex (0,2,6), true, (123/1000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [10, 6, 132, 78, 12, 9], ⟨areaIndex (3,5,6), false, (279843/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [100, 17, 124, 127, 165, 20, 160], ⟨areaIndex (0,6,7), true, (98559/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [101, 18, 125, 128, 16, 149], ⟨areaIndex (2,4,7), true, (23527/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [102, 19, 126, 129, 139, 28, 30], ⟨areaIndex (3,7,8), true, (26463/200000)⟩⟩, ⟨.polynomial 12, [4, 158, 143], ⟨areaIndex (0,2,9), true, (309/1000)⟩⟩, ⟨.polynomial 13, [174, 160, 13], ⟨areaIndex (0,3,8), true, (321783/1000000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (0,3,8), true, (321783/1000000)⟩, ⟨areaIndex (0,2,9), true, (309/1000)⟩, ⟨areaIndex (3,7,8), true, (26463/200000)⟩, ⟨areaIndex (2,4,7), true, (23527/200000)⟩, ⟨areaIndex (0,6,7), true, (98559/1000000)⟩, ⟨areaIndex (3,5,6), false, (279843/500000)⟩, ⟨areaIndex (0,2,6), true, (123/1000)⟩, ⟨areaIndex (5,6,7), true, (18673/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 14, [3, 151, 132], ⟨areaIndex (2,4,5), true, (60727/200000)⟩⟩, ⟨.polynomial 16, [151, 146, 14], ⟨areaIndex (2,1,9), true, (161999/500000)⟩⟩, ⟨.polynomial 17, [140, 10, 12], ⟨areaIndex (3,1,7), true, (36969/100000)⟩⟩, ⟨.polynomial 18, [141, 17, 125], ⟨areaIndex (3,1,8), true, (321783/1000000)⟩⟩, ⟨.polynomial 19, [136, 15, 11], ⟨areaIndex (4,5,6), true, (17709/62500)⟩⟩, ⟨.polynomial 20, [23, 1, 147, 145, 21], ⟨areaIndex (3,5,8), true, (112087/1000000)⟩⟩, ⟨.polynomial 2, [149, 137, 148, 25, 116], ⟨areaIndex (4,1,8), true, (5701/50000)⟩⟩, ⟨.polynomial 31, [185, 34, 169, 160, 118], ⟨areaIndex (0,4,1), true, (46701/500000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (0,4,1), true, (46701/500000)⟩, ⟨areaIndex (4,1,8), true, (5701/50000)⟩, ⟨areaIndex (3,5,8), true, (112087/1000000)⟩, ⟨areaIndex (4,5,6), true, (17709/62500)⟩, ⟨areaIndex (3,1,8), true, (321783/1000000)⟩, ⟨areaIndex (3,1,7), true, (36969/100000)⟩, ⟨areaIndex (2,1,9), true, (161999/500000)⟩, ⟨areaIndex (2,4,5), true, (60727/200000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 3, [161, 133, 6, 27, 120], ⟨areaIndex (4,1,9), true, (155599/1000000)⟩⟩, ⟨.polynomial 32, [174, 35, 170, 7, 172, 154, 126], ⟨areaIndex (1,6,8), true, (5827/62500)⟩⟩, ⟨.polynomial 30, [3, 165, 6, 88, 152, 8, 26], ⟨areaIndex (2,8,9), true, (161941/1000000)⟩⟩, ⟨.polynomial 4, [183, 149, 6, 187, 181, 151, 27], ⟨areaIndex (0,5,6), true, (399/3125)⟩⟩, ⟨.polynomial 22, [35, 170, 157, 155, 90, 150, 118], ⟨areaIndex (2,4,6), true, (27463/250000)⟩⟩, ⟨.polynomial 23, [41, 183, 179, 0, 14, 8, 132], ⟨areaIndex (4,6,9), true, (15593/100000)⟩⟩, ⟨.polynomial 24, [167, 137, 5, 165, 12, 146, 127], ⟨areaIndex (5,1,7), true, (1199/12500)⟩⟩, ⟨.polynomial 6, [21, 185, 2], ⟨areaIndex (0,2,4), true, (81463/250000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (0,2,4), true, (81463/250000)⟩, ⟨areaIndex (5,1,7), true, (1199/12500)⟩, ⟨areaIndex (4,6,9), true, (15593/100000)⟩, ⟨areaIndex (2,4,6), true, (27463/250000)⟩, ⟨areaIndex (0,5,6), true, (399/3125)⟩, ⟨areaIndex (2,8,9), true, (161941/1000000)⟩, ⟨areaIndex (1,6,8), true, (5827/62500)⟩, ⟨areaIndex (4,1,9), true, (155599/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 33, [154, 30, 6], ⟨areaIndex (3,1,8), true, (64403/200000)⟩⟩, ⟨.polynomial 25, [149, 146, 2], ⟨areaIndex (4,5,1), true, (881/3125)⟩⟩, ⟨.polynomial 26, [13, 23], ⟨areaIndex (3,4,5), true, (5133/40000)⟩⟩, ⟨.polynomial 27, [16, 126], ⟨areaIndex (1,7,8), true, (60169/500000)⟩⟩, ⟨.polynomial 9, [2], ⟨areaIndex (3,4,1), false, (2244/3125)⟩⟩, ⟨.polynomial 28, [2], ⟨areaIndex (3,5,1), false, (34867/40000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [108, 169, 26, 28, 22, 178, 24], ⟨areaIndex (3,6,8), true, (136739/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [109, 170, 27, 29, 185, 21, 32], ⟨areaIndex (1,6,9), true, (34779/250000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (1,6,9), true, (34779/250000)⟩, ⟨areaIndex (3,6,8), true, (136739/1000000)⟩, ⟨areaIndex (3,5,1), false, (34867/40000)⟩, ⟨areaIndex (3,4,1), false, (2244/3125)⟩, ⟨areaIndex (1,7,8), true, (60169/500000)⟩, ⟨areaIndex (3,4,5), true, (5133/40000)⟩, ⟨areaIndex (4,5,1), true, (881/3125)⟩, ⟨areaIndex (3,1,8), true, (64403/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [142, 170, 185, 30, 16, 177, 17], ⟨areaIndex (4,1,6), true, (37823/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [143, 171, 186, 31, 194, 28, 153], ⟨areaIndex (4,6,7), true, (4849/50000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [142, 3, 187, 201, 190, 23, 6], ⟨areaIndex (1,6,7), true, (142123/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [141, 159, 178, 30, 25, 18, 152], ⟨areaIndex (1,7,9), true, (132571/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,7, false⟩, [139, 4, 173, 178, 185, 25, 164], ⟨areaIndex (3,6,7), true, (68853/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [140, 5, 174, 179, 180, 14, 152], ⟨areaIndex (5,6,7), true, (93471/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [9, 5, 168, 114, 209, 14, 208], ⟨areaIndex (0,2,6), true, (123157/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [10, 6, 169, 115, 12, 9], ⟨areaIndex (3,5,6), false, (558511/1000000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (3,5,6), false, (558511/1000000)⟩, ⟨areaIndex (0,2,6), true, (123157/1000000)⟩, ⟨areaIndex (5,6,7), true, (93471/1000000)⟩, ⟨areaIndex (3,6,7), true, (68853/500000)⟩, ⟨areaIndex (1,7,9), true, (132571/1000000)⟩, ⟨areaIndex (1,6,7), true, (142123/1000000)⟩, ⟨areaIndex (4,6,7), true, (4849/50000)⟩, ⟨areaIndex (4,1,6), true, (37823/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [11, 7, 170, 116, 142, 137], ⟨areaIndex (4,5,6), false, (250519/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [138, 18, 162, 165, 203, 21, 198], ⟨areaIndex (0,6,7), true, (98603/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [139, 19, 163, 166, 176, 28, 17], ⟨areaIndex (3,7,8), true, (133087/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [2, 5, 9, 167, 27, 203, 200], ⟨areaIndex (0,1,7), true, (46537/500000)⟩⟩, ⟨.polynomial 12, [5, 196, 181], ⟨areaIndex (0,2,9), true, (309157/1000000)⟩⟩, ⟨.polynomial 13, [212, 198, 14], ⟨areaIndex (0,3,8), true, (322739/1000000)⟩⟩, ⟨.polynomial 16, [188, 183, 14], ⟨areaIndex (2,1,9), true, (81279/250000)⟩⟩, ⟨.polynomial 17, [177, 10, 12], ⟨areaIndex (3,1,7), true, (372829/1000000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (3,1,7), true, (372829/1000000)⟩, ⟨areaIndex (2,1,9), true, (81279/250000)⟩, ⟨areaIndex (0,3,8), true, (322739/1000000)⟩, ⟨areaIndex (0,2,9), true, (309157/1000000)⟩, ⟨areaIndex (0,1,7), true, (46537/500000)⟩, ⟨areaIndex (3,7,8), true, (133087/1000000)⟩, ⟨areaIndex (0,6,7), true, (98603/1000000)⟩, ⟨areaIndex (4,5,6), false, (250519/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 18, [178, 17, 30], ⟨areaIndex (3,1,8), true, (322971/1000000)⟩⟩, ⟨.polynomial 19, [173, 15, 11], ⟨areaIndex (4,5,6), true, (283451/1000000)⟩⟩, ⟨.polynomial 20, [23, 1, 184, 182, 21], ⟨areaIndex (3,5,8), true, (28171/250000)⟩⟩, ⟨.polynomial 2, [186, 174, 185, 25, 153], ⟨areaIndex (4,1,8), true, (114127/1000000)⟩⟩, ⟨.polynomial 31, [222, 35, 206, 197, 155], ⟨areaIndex (0,4,1), true, (23429/250000)⟩⟩, ⟨.polynomial 3, [198, 170, 6, 27, 157], ⟨areaIndex (4,1,9), true, (39057/250000)⟩⟩, ⟨.polynomial 32, [211, 35, 207, 7, 209, 191, 163], ⟨areaIndex (1,6,8), true, (93723/1000000)⟩⟩, ⟨.polynomial 30, [3, 202, 6, 125, 189, 8, 26], ⟨areaIndex (2,8,9), true, (162637/1000000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (2,8,9), true, (162637/1000000)⟩, ⟨areaIndex (1,6,8), true, (93723/1000000)⟩, ⟨areaIndex (4,1,9), true, (39057/250000)⟩, ⟨areaIndex (0,4,1), true, (23429/250000)⟩, ⟨areaIndex (4,1,8), true, (114127/1000000)⟩, ⟨areaIndex (3,5,8), true, (28171/250000)⟩, ⟨areaIndex (4,5,6), true, (283451/1000000)⟩, ⟨areaIndex (3,1,8), true, (322971/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 4, [220, 186, 6, 224, 218, 188, 27], ⟨areaIndex (0,5,6), true, (127811/1000000)⟩⟩, ⟨.polynomial 22, [35, 207, 194, 192, 127, 187, 155], ⟨areaIndex (2,4,6), true, (10991/100000)⟩⟩, ⟨.polynomial 23, [78, 220, 216, 0, 13, 8, 169], ⟨areaIndex (4,6,9), true, (3121/20000)⟩⟩, ⟨.polynomial 24, [204, 174, 5, 202, 12, 183, 164], ⟨areaIndex (5,1,7), true, (19221/200000)⟩⟩, ⟨.polynomial 6, [21, 222, 2], ⟨areaIndex (0,2,4), true, (326067/1000000)⟩⟩, ⟨.polynomial 33, [191, 30, 6], ⟨areaIndex (3,1,8), true, (161731/500000)⟩⟩, ⟨.polynomial 25, [186, 183, 2], ⟨areaIndex (4,5,1), true, (56421/200000)⟩⟩, ⟨.polynomial 26, [13, 23], ⟨areaIndex (3,4,5), true, (128699/1000000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (3,4,5), true, (128699/1000000)⟩, ⟨areaIndex (4,5,1), true, (56421/200000)⟩, ⟨areaIndex (3,1,8), true, (161731/500000)⟩, ⟨areaIndex (0,2,4), true, (326067/1000000)⟩, ⟨areaIndex (5,1,7), true, (19221/200000)⟩, ⟨areaIndex (4,6,9), true, (3121/20000)⟩, ⟨areaIndex (2,4,6), true, (10991/100000)⟩, ⟨areaIndex (0,5,6), true, (127811/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 27, [16, 163], ⟨areaIndex (1,7,8), true, (1517/12500)⟩⟩, ⟨.polynomial 9, [2], ⟨areaIndex (3,4,1), false, (143579/200000)⟩⟩, ⟨.polynomial 28, [2], ⟨areaIndex (3,5,1), false, (871301/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [145, 206, 25, 28, 21, 215, 24], ⟨areaIndex (3,6,8), true, (68529/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [146, 207, 26, 29, 222, 21, 32], ⟨areaIndex (1,6,9), true, (279/2000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [179, 207, 222, 30, 16, 214, 17], ⟨areaIndex (4,1,6), true, (37879/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [178, 2, 223, 237, 26, 22, 5], ⟨areaIndex (1,6,7), true, (28569/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [177, 195, 214, 66, 24, 17, 188], ⟨areaIndex (1,7,9), true, (132807/1000000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (1,7,9), true, (132807/1000000)⟩, ⟨areaIndex (1,6,7), true, (28569/200000)⟩, ⟨areaIndex (4,1,6), true, (37879/250000)⟩, ⟨areaIndex (1,6,9), true, (279/2000)⟩, ⟨areaIndex (3,6,8), true, (68529/500000)⟩, ⟨areaIndex (3,5,1), false, (871301/1000000)⟩, ⟨areaIndex (3,4,1), false, (143579/200000)⟩, ⟨areaIndex (1,7,8), true, (1517/12500)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 3,7, false⟩, [175, 3, 209, 214, 221, 24, 200], ⟨areaIndex (3,6,7), true, (138213/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [176, 4, 210, 215, 216, 13, 188], ⟨areaIndex (5,6,7), true, (93501/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [8, 4, 204, 150, 245, 13, 244], ⟨areaIndex (0,2,6), true, (15399/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [9, 5, 205, 151, 11, 8], ⟨areaIndex (3,5,6), false, (557863/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [10, 6, 206, 152, 178, 173], ⟨areaIndex (4,5,6), false, (250509/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [174, 17, 198, 201, 239, 20, 234], ⟨areaIndex (0,6,7), true, (1541/15625)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [175, 18, 199, 202, 212, 27, 16], ⟨areaIndex (3,7,8), true, (133417/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [2, 5, 45, 203, 26, 239, 236], ⟨areaIndex (0,1,7), true, (93133/1000000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (0,1,7), true, (93133/1000000)⟩, ⟨areaIndex (3,7,8), true, (133417/1000000)⟩, ⟨areaIndex (0,6,7), true, (1541/15625)⟩, ⟨areaIndex (4,5,6), false, (250509/500000)⟩, ⟨areaIndex (3,5,6), false, (557863/1000000)⟩, ⟨areaIndex (0,2,6), true, (15399/125000)⟩, ⟨areaIndex (5,6,7), true, (93501/1000000)⟩, ⟨areaIndex (3,6,7), true, (138213/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 12, [5, 232, 217], ⟨areaIndex (0,2,9), true, (38649/125000)⟩⟩, ⟨.polynomial 13, [248, 234, 13], ⟨areaIndex (0,3,8), true, (161529/500000)⟩⟩, ⟨.polynomial 16, [224, 219, 13], ⟨areaIndex (2,1,9), true, (651/2000)⟩⟩, ⟨.polynomial 17, [213, 10, 12], ⟨areaIndex (3,1,7), true, (187029/500000)⟩⟩, ⟨.polynomial 18, [214, 16, 29], ⟨areaIndex (3,1,8), true, (323781/1000000)⟩⟩, ⟨.polynomial 19, [209, 51, 11], ⟨areaIndex (4,5,6), true, (283481/1000000)⟩⟩, ⟨.polynomial 20, [22, 1, 220, 218, 20], ⟨areaIndex (3,5,8), true, (56513/500000)⟩⟩, ⟨.polynomial 2, [222, 210, 221, 24, 189], ⟨areaIndex (4,1,8), true, (28539/250000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (4,1,8), true, (28539/250000)⟩, ⟨areaIndex (3,5,8), true, (56513/500000)⟩, ⟨areaIndex (4,5,6), true, (283481/1000000)⟩, ⟨areaIndex (3,1,8), true, (323781/1000000)⟩, ⟨areaIndex (3,1,7), true, (187029/500000)⟩, ⟨areaIndex (2,1,9), true, (651/2000)⟩, ⟨areaIndex (0,3,8), true, (161529/500000)⟩, ⟨areaIndex (0,2,9), true, (38649/125000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 31, [258, 34, 242, 233, 191], ⟨areaIndex (0,4,1), true, (46909/500000)⟩⟩, ⟨.polynomial 3, [234, 206, 6, 26, 193], ⟨areaIndex (4,1,9), true, (156429/1000000)⟩⟩, ⟨.polynomial 32, [247, 34, 243, 7, 245, 227, 199], ⟨areaIndex (1,6,8), true, (93897/1000000)⟩⟩, ⟨.polynomial 30, [3, 238, 6, 161, 225, 8, 25], ⟨areaIndex (2,8,9), true, (162997/1000000)⟩⟩, ⟨.polynomial 4, [256, 222, 6, 260, 254, 224, 26], ⟨areaIndex (0,5,6), true, (15981/125000)⟩⟩, ⟨.polynomial 22, [34, 243, 230, 228, 163, 223, 191], ⟨areaIndex (2,4,6), true, (109927/1000000)⟩⟩, ⟨.polynomial 23, [114, 256, 252, 0, 13, 8, 205], ⟨areaIndex (4,6,9), true, (1951/12500)⟩⟩, ⟨.polynomial 24, [240, 210, 5, 238, 12, 219, 200], ⟨areaIndex (5,1,7), true, (96167/1000000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (5,1,7), true, (96167/1000000)⟩, ⟨areaIndex (4,6,9), true, (1951/12500)⟩, ⟨areaIndex (2,4,6), true, (109927/1000000)⟩, ⟨areaIndex (0,5,6), true, (15981/125000)⟩, ⟨areaIndex (2,8,9), true, (162997/1000000)⟩, ⟨areaIndex (1,6,8), true, (93897/1000000)⟩, ⟨areaIndex (4,1,9), true, (156429/1000000)⟩, ⟨areaIndex (0,4,1), true, (46909/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 6, [21, 258, 2], ⟨areaIndex (0,2,4), true, (326119/1000000)⟩⟩, ⟨.polynomial 33, [227, 29, 6], ⟨areaIndex (3,1,8), true, (64791/200000)⟩⟩, ⟨.polynomial 25, [222, 219, 2], ⟨areaIndex (4,5,1), true, (282167/1000000)⟩⟩, ⟨.polynomial 26, [13, 23], ⟨areaIndex (3,4,5), true, (32223/250000)⟩⟩, ⟨.polynomial 27, [16, 199], ⟨areaIndex (1,7,8), true, (761/6250)⟩⟩, ⟨.polynomial 9, [2], ⟨areaIndex (3,4,1), false, (717833/1000000)⟩⟩, ⟨.polynomial 28, [2], ⟨areaIndex (3,5,1), false, (217777/250000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [181, 242, 25, 28, 21, 251, 24], ⟨areaIndex (3,6,8), true, (68589/500000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (3,6,8), true, (68589/500000)⟩, ⟨areaIndex (3,5,1), false, (217777/250000)⟩, ⟨areaIndex (3,4,1), false, (717833/1000000)⟩, ⟨areaIndex (1,7,8), true, (761/6250)⟩, ⟨areaIndex (3,4,5), true, (32223/250000)⟩, ⟨areaIndex (4,5,1), true, (282167/1000000)⟩, ⟨areaIndex (3,1,8), true, (64791/200000)⟩, ⟨areaIndex (0,2,4), true, (326119/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [182, 243, 26, 29, 258, 21, 32], ⟨areaIndex (1,6,9), true, (139623/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [215, 243, 258, 30, 16, 250, 17], ⟨areaIndex (4,1,6), true, (151587/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [214, 2, 259, 273, 26, 22, 5], ⟨areaIndex (1,6,7), true, (143149/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [213, 231, 250, 102, 24, 17, 224], ⟨areaIndex (1,7,9), true, (66443/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,7, false⟩, [211, 3, 245, 250, 257, 24, 236], ⟨areaIndex (3,6,7), true, (34603/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [212, 4, 246, 251, 252, 13, 224], ⟨areaIndex (5,6,7), true, (93511/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [8, 4, 240, 186, 281, 13, 280], ⟨areaIndex (0,2,6), true, (61601/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [9, 5, 241, 187, 11, 8], ⟨areaIndex (3,5,6), false, (557597/1000000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (3,5,6), false, (557597/1000000)⟩, ⟨areaIndex (0,2,6), true, (61601/500000)⟩, ⟨areaIndex (5,6,7), true, (93511/1000000)⟩, ⟨areaIndex (3,6,7), true, (34603/250000)⟩, ⟨areaIndex (1,7,9), true, (66443/500000)⟩, ⟨areaIndex (1,6,7), true, (143149/1000000)⟩, ⟨areaIndex (4,1,6), true, (151587/1000000)⟩, ⟨areaIndex (1,6,9), true, (139623/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [10, 6, 242, 188, 214, 209], ⟨areaIndex (4,5,6), false, (125253/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [210, 17, 234, 237, 275, 20, 270], ⟨areaIndex (0,6,7), true, (9863/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [211, 18, 235, 238, 248, 27, 16], ⟨areaIndex (3,7,8), true, (8347/62500)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [2, 5, 81, 239, 26, 275, 272], ⟨areaIndex (0,1,7), true, (2911/31250)⟩⟩, ⟨.polynomial 12, [5, 268, 253], ⟨areaIndex (0,2,9), true, (154601/500000)⟩⟩, ⟨.polynomial 13, [284, 270, 13], ⟨areaIndex (0,3,8), true, (161589/500000)⟩⟩, ⟨.polynomial 16, [260, 255, 13], ⟨areaIndex (2,1,9), true, (325623/1000000)⟩⟩, ⟨.polynomial 17, [249, 10, 12], ⟨areaIndex (3,1,7), true, (374561/1000000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (3,1,7), true, (374561/1000000)⟩, ⟨areaIndex (2,1,9), true, (325623/1000000)⟩, ⟨areaIndex (0,3,8), true, (161589/500000)⟩, ⟨areaIndex (0,2,9), true, (154601/500000)⟩, ⟨areaIndex (0,1,7), true, (2911/31250)⟩, ⟨areaIndex (3,7,8), true, (8347/62500)⟩, ⟨areaIndex (0,6,7), true, (9863/100000)⟩, ⟨areaIndex (4,5,6), false, (125253/250000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 18, [250, 16, 29], ⟨areaIndex (3,1,8), true, (12963/40000)⟩⟩, ⟨.polynomial 19, [245, 87, 11], ⟨areaIndex (4,5,6), true, (283491/1000000)⟩⟩, ⟨.polynomial 20, [22, 1, 256, 254, 20], ⟨areaIndex (3,5,8), true, (14147/125000)⟩⟩, ⟨.polynomial 2, [258, 246, 257, 24, 225], ⟨areaIndex (4,1,8), true, (57083/500000)⟩⟩, ⟨.polynomial 31, [294, 34, 278, 269, 227], ⟨areaIndex (0,4,1), true, (1877/20000)⟩⟩, ⟨.polynomial 3, [270, 242, 6, 26, 229], ⟨areaIndex (4,1,9), true, (31299/200000)⟩⟩, ⟨.polynomial 32, [283, 34, 279, 7, 281, 263, 235], ⟨areaIndex (1,6,8), true, (3759/40000)⟩⟩, ⟨.polynomial 30, [3, 274, 6, 197, 261, 8, 25], ⟨areaIndex (2,8,9), true, (261/1600)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (2,8,9), true, (261/1600)⟩, ⟨areaIndex (1,6,8), true, (3759/40000)⟩, ⟨areaIndex (4,1,9), true, (31299/200000)⟩, ⟨areaIndex (0,4,1), true, (1877/20000)⟩, ⟨areaIndex (4,1,8), true, (57083/500000)⟩, ⟨areaIndex (3,5,8), true, (14147/125000)⟩, ⟨areaIndex (4,5,6), true, (283491/1000000)⟩, ⟨areaIndex (3,1,8), true, (12963/40000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 4, [292, 258, 6, 296, 290, 260, 26], ⟨areaIndex (0,5,6), true, (6393/50000)⟩⟩, ⟨.polynomial 22, [34, 279, 266, 264, 199, 259, 227], ⟨areaIndex (2,4,6), true, (109931/1000000)⟩⟩, ⟨.polynomial 23, [150, 292, 288, 0, 13, 8, 241], ⟨areaIndex (4,6,9), true, (156089/1000000)⟩⟩, ⟨.polynomial 24, [276, 246, 5, 274, 12, 255, 236], ⟨areaIndex (5,1,7), true, (96187/1000000)⟩⟩, ⟨.polynomial 6, [21, 294, 2], ⟨areaIndex (0,2,4), true, (326133/1000000)⟩⟩, ⟨.polynomial 33, [263, 29, 6], ⟨areaIndex (3,1,8), true, (324153/1000000)⟩⟩, ⟨.polynomial 25, [258, 255, 2], ⟨areaIndex (4,5,1), true, (282187/1000000)⟩⟩, ⟨.polynomial 26, [13, 23], ⟨areaIndex (3,4,5), true, (128971/1000000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (3,4,5), true, (128971/1000000)⟩, ⟨areaIndex (4,5,1), true, (282187/1000000)⟩, ⟨areaIndex (3,1,8), true, (324153/1000000)⟩, ⟨areaIndex (0,2,4), true, (326133/1000000)⟩, ⟨areaIndex (5,1,7), true, (96187/1000000)⟩, ⟨areaIndex (4,6,9), true, (156089/1000000)⟩, ⟨areaIndex (2,4,6), true, (109931/1000000)⟩, ⟨areaIndex (0,5,6), true, (6393/50000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 27, [16, 235], ⟨areaIndex (1,7,8), true, (30481/250000)⟩⟩, ⟨.polynomial 9, [2], ⟨areaIndex (3,4,1), false, (717813/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [216, 277, 24, 27, 20, 286, 23], ⟨areaIndex (3,6,8), true, (5489/40000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [217, 278, 25, 28, 293, 20, 31], ⟨areaIndex (1,6,9), true, (69831/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [250, 278, 293, 29, 15, 285, 16], ⟨areaIndex (4,1,6), true, (15161/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [249, 2, 294, 308, 25, 21, 4], ⟨areaIndex (1,6,7), true, (143269/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [248, 266, 285, 137, 23, 16, 259], ⟨areaIndex (1,7,9), true, (132911/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,7, false⟩, [246, 3, 280, 285, 292, 23, 271], ⟨areaIndex (3,6,7), true, (138493/1000000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (3,6,7), true, (138493/1000000)⟩, ⟨areaIndex (1,7,9), true, (132911/1000000)⟩, ⟨areaIndex (1,6,7), true, (143269/1000000)⟩, ⟨areaIndex (4,1,6), true, (15161/100000)⟩, ⟨areaIndex (1,6,9), true, (69831/500000)⟩, ⟨areaIndex (3,6,8), true, (5489/40000)⟩, ⟨areaIndex (3,4,1), false, (717813/1000000)⟩, ⟨areaIndex (1,7,8), true, (30481/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [247, 4, 281, 286, 287, 12, 259], ⟨areaIndex (5,6,7), true, (46757/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [7, 4, 275, 221, 316, 12, 315], ⟨areaIndex (0,2,6), true, (30801/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [8, 5, 276, 222, 248, 243], ⟨areaIndex (4,5,6), false, (50101/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [244, 15, 268, 271, 309, 18, 304], ⟨areaIndex (0,6,7), true, (12329/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [245, 16, 269, 272, 282, 25, 14], ⟨areaIndex (3,7,8), true, (16701/125000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [2, 4, 115, 273, 24, 309, 306], ⟨areaIndex (0,1,7), true, (46579/500000)⟩⟩, ⟨.polynomial 12, [4, 302, 287], ⟨areaIndex (0,2,9), true, (77301/250000)⟩⟩, ⟨.polynomial 13, [318, 304, 12], ⟨areaIndex (0,3,8), true, (12929/40000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (0,3,8), true, (12929/40000)⟩, ⟨areaIndex (0,2,9), true, (77301/250000)⟩, ⟨areaIndex (0,1,7), true, (46579/500000)⟩, ⟨areaIndex (3,7,8), true, (16701/125000)⟩, ⟨areaIndex (0,6,7), true, (12329/125000)⟩, ⟨areaIndex (4,5,6), false, (50101/100000)⟩, ⟨areaIndex (0,2,6), true, (30801/250000)⟩, ⟨areaIndex (5,6,7), true, (46757/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 16, [294, 289, 12], ⟨areaIndex (2,1,9), true, (162831/500000)⟩⟩, ⟨.polynomial 17, [283, 9, 11], ⟨areaIndex (3,1,7), true, (187381/500000)⟩⟩, ⟨.polynomial 18, [284, 15, 27], ⟨areaIndex (3,1,8), true, (1621/5000)⟩⟩, ⟨.polynomial 19, [279, 121, 10], ⟨areaIndex (4,5,6), true, (141747/500000)⟩⟩, ⟨.polynomial 20, [20, 1, 290, 288, 18], ⟨areaIndex (3,5,8), true, (113237/1000000)⟩⟩, ⟨.polynomial 2, [292, 280, 291, 22, 259], ⟨areaIndex (4,1,8), true, (11417/100000)⟩⟩, ⟨.polynomial 31, [328, 32, 312, 303, 261], ⟨areaIndex (0,4,1), true, (93861/1000000)⟩⟩, ⟨.polynomial 3, [304, 276, 6, 24, 263], ⟨areaIndex (4,1,9), true, (31303/200000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (4,1,9), true, (31303/200000)⟩, ⟨areaIndex (0,4,1), true, (93861/1000000)⟩, ⟨areaIndex (4,1,8), true, (11417/100000)⟩, ⟨areaIndex (3,5,8), true, (113237/1000000)⟩, ⟨areaIndex (4,5,6), true, (141747/500000)⟩, ⟨areaIndex (3,1,8), true, (1621/5000)⟩, ⟨areaIndex (3,1,7), true, (187381/500000)⟩, ⟨areaIndex (2,1,9), true, (162831/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 34, [151, 314, 25, 9, 305, 318, 264], ⟨areaIndex (0,4,9), true, (92313/500000)⟩⟩, ⟨.polynomial 32, [318, 33, 314, 8, 316, 298, 270], ⟨areaIndex (1,6,8), true, (47001/500000)⟩⟩, ⟨.polynomial 4, [326, 292, 6, 330, 324, 294, 24], ⟨areaIndex (0,5,6), true, (15983/125000)⟩⟩, ⟨.polynomial 22, [32, 313, 300, 298, 233, 293, 261], ⟨areaIndex (2,4,6), true, (27483/250000)⟩⟩, ⟨.polynomial 24, [309, 279, 4, 307, 11, 288, 269], ⟨areaIndex (5,1,7), true, (96193/1000000)⟩⟩, ⟨.polynomial 6, [19, 327, 1], ⟨areaIndex (0,2,4), true, (40767/125000)⟩⟩, ⟨.polynomial 33, [296, 27, 4], ⟨areaIndex (3,1,8), true, (324227/1000000)⟩⟩, ⟨.polynomial 25, [291, 288, 2], ⟨areaIndex (4,5,1), true, (282193/1000000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (4,5,1), true, (282193/1000000)⟩, ⟨areaIndex (3,1,8), true, (324227/1000000)⟩, ⟨areaIndex (0,2,4), true, (40767/125000)⟩, ⟨areaIndex (5,1,7), true, (96193/1000000)⟩, ⟨areaIndex (2,4,6), true, (27483/250000)⟩, ⟨areaIndex (0,5,6), true, (15983/125000)⟩, ⟨areaIndex (1,6,8), true, (47001/500000)⟩, ⟨areaIndex (0,4,9), true, (92313/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 27, [14, 267], ⟨areaIndex (1,7,8), true, (121989/1000000)⟩⟩, ⟨.polynomial 9, [1], ⟨areaIndex (3,4,1), false, (717807/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [248, 309, 22, 24, 18, 318, 21], ⟨areaIndex (3,6,8), true, (34311/250000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [249, 310, 23, 25, 325, 18, 28], ⟨areaIndex (1,6,9), true, (5587/40000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [282, 310, 325, 26, 13, 317, 14], ⟨areaIndex (4,1,6), true, (75809/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [281, 2, 326, 340, 23, 19, 4], ⟨areaIndex (1,6,7), true, (35829/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [280, 298, 317, 169, 23, 13, 332], ⟨areaIndex (0,7,9), true, (13449/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [281, 299, 318, 170, 22, 15, 292], ⟨areaIndex (1,7,9), true, (132919/1000000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (1,7,9), true, (132919/1000000)⟩, ⟨areaIndex (0,7,9), true, (13449/100000)⟩, ⟨areaIndex (1,6,7), true, (35829/250000)⟩, ⟨areaIndex (4,1,6), true, (75809/500000)⟩, ⟨areaIndex (1,6,9), true, (5587/40000)⟩, ⟨areaIndex (3,6,8), true, (34311/250000)⟩, ⟨areaIndex (3,4,1), false, (717807/1000000)⟩, ⟨areaIndex (1,7,8), true, (121989/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 3,7, false⟩, [279, 4, 313, 318, 325, 22, 304], ⟨areaIndex (3,6,7), true, (5541/40000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [280, 5, 314, 319, 320, 12, 292], ⟨areaIndex (5,6,7), true, (18703/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [8, 5, 308, 254, 349, 12, 348], ⟨areaIndex (0,2,6), true, (24641/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [9, 6, 309, 255, 281, 276], ⟨areaIndex (4,5,6), false, (501009/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [277, 15, 301, 304, 342, 17, 337], ⟨areaIndex (0,6,7), true, (98633/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [278, 16, 302, 305, 315, 24, 14], ⟨areaIndex (3,7,8), true, (13363/100000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [2, 4, 148, 306, 23, 342, 339], ⟨areaIndex (0,1,7), true, (2329/25000)⟩⟩, ⟨.polynomial 13, [350, 336, 12], ⟨areaIndex (0,3,8), true, (80811/250000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (0,3,8), true, (80811/250000)⟩, ⟨areaIndex (0,1,7), true, (2329/25000)⟩, ⟨areaIndex (3,7,8), true, (13363/100000)⟩, ⟨areaIndex (0,6,7), true, (98633/1000000)⟩, ⟨areaIndex (4,5,6), false, (501009/1000000)⟩, ⟨areaIndex (0,2,6), true, (24641/200000)⟩, ⟨areaIndex (5,6,7), true, (18703/200000)⟩, ⟨areaIndex (3,6,7), true, (5541/40000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 16, [326, 321, 12], ⟨areaIndex (2,1,9), true, (13027/40000)⟩⟩, ⟨.polynomial 17, [315, 8, 11], ⟨areaIndex (3,1,7), true, (374841/1000000)⟩⟩, ⟨.polynomial 2, [321, 309, 320, 18, 288], ⟨areaIndex (4,1,8), true, (114171/1000000)⟩⟩, ⟨.polynomial 31, [357, 27, 341, 332, 290], ⟨areaIndex (0,4,1), true, (11733/125000)⟩⟩, ⟨.polynomial 3, [333, 305, 3, 20, 292], ⟨areaIndex (4,1,9), true, (78261/500000)⟩⟩, ⟨.polynomial 24, [334, 304, 0, 332, 4, 313, 294], ⟨areaIndex (5,1,7), true, (19239/200000)⟩⟩, ⟨.polynomial 25, [314, 311, 0], ⟨areaIndex (4,5,1), true, (56439/200000)⟩⟩, ⟨.polynomial 27, [5, 290], ⟨areaIndex (1,7,8), true, (24403/200000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (1,7,8), true, (24403/200000)⟩, ⟨areaIndex (4,5,1), true, (56439/200000)⟩, ⟨areaIndex (5,1,7), true, (19239/200000)⟩, ⟨areaIndex (4,1,9), true, (78261/500000)⟩, ⟨areaIndex (0,4,1), true, (11733/125000)⟩, ⟨areaIndex (4,1,8), true, (114171/1000000)⟩, ⟨areaIndex (3,1,7), true, (374841/1000000)⟩, ⟨areaIndex (2,1,9), true, (13027/40000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [270, 331, 11, 13, 8, 340, 10], ⟨areaIndex (3,6,8), true, (34313/250000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [271, 332, 12, 14, 347, 8, 17], ⟨areaIndex (1,6,9), true, (139679/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [304, 332, 347, 15, 6, 339, 7], ⟨areaIndex (4,1,6), true, (7581/50000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [303, 2, 348, 362, 12, 9, 3], ⟨areaIndex (1,6,7), true, (28667/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [299, 2, 333, 338, 339, 6, 311], ⟨areaIndex (5,6,7), true, (23379/250000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [17, 0, 163, 321, 9, 357, 354], ⟨areaIndex (0,1,7), true, (93161/1000000)⟩⟩, ⟨.polynomial 35, [340, 337, 2], ⟨areaIndex (2,1,7), true, (65867/200000)⟩⟩, ⟨.polynomial 16, [341, 336, 5], ⟨areaIndex (2,1,9), true, (325679/1000000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (2,1,9), true, (325679/1000000)⟩, ⟨areaIndex (2,1,7), true, (65867/200000)⟩, ⟨areaIndex (0,1,7), true, (93161/1000000)⟩, ⟨areaIndex (5,6,7), true, (23379/250000)⟩, ⟨areaIndex (1,6,7), true, (28667/200000)⟩, ⟨areaIndex (4,1,6), true, (7581/50000)⟩, ⟨areaIndex (1,6,9), true, (139679/1000000)⟩, ⟨areaIndex (3,6,8), true, (34313/250000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 3, [345, 317, 0, 9, 304], ⟨areaIndex (4,1,9), true, (39131/250000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (4,1,9), true, (39131/250000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-39131/250000),[])]
def factor2 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-93161/1000000),[])]
def factor4 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-7581/50000),[])]
def factor5 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-65867/200000),[])]
def factor11 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-13449/100000),[])]
def factor12 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13]
theorem coordinateFactors_hold (_p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state37, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨areaIndex (3,4,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,9), true, (39131/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((39131/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,7), true, (93161/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((93161/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,6), true, (7581/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((7581/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,6,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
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
  · have he := hb (⟨areaIndex (0,3,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,1,7), true, (65867/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((65867/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,7,9), true, (13449/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((13449/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,1,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(31657/55000)), ((31/251),(31657/55000)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((140243/1000000),(241291/500000)), ((140243/1000000),(241291/500000)), ((372203/1000000),(220/251)), ((258709/500000),(220/251)), ((611627/1000000),1), ((31/251),(31657/55000)), ((31/251),(31657/55000)), ((611627/1000000),1)]

def box0 : Box := [((31/251),(31657/55000)), ((31/251),(31657/55000)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((31/251),(334469/500000)), ((31/251),(309651/500000)), ((123721/1000000),(220/251)), ((258709/500000),(220/251)), ((611627/1000000),1), ((31/251),(31657/55000)), ((31/251),(31657/55000)), ((611627/1000000),1)]
def cutGroup0 : List Cut := [⟨0,10,true,(611627/1000000)⟩, ⟨1,13,true,(290471/500000)⟩, ⟨2,13,true,(611627/1000000)⟩, ⟨3,8,true,(123721/1000000)⟩, ⟨4,7,false,(5799/8000)⟩, ⟨5,9,true,(258709/500000)⟩, ⟨6,7,false,(309651/500000)⟩, ⟨7,6,false,(334469/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def cutGroup1 : List Cut := [⟨8,6,false,(241291/500000)⟩, ⟨9,7,true,(140243/1000000)⟩, ⟨10,8,true,(162877/1000000)⟩, ⟨11,8,true,(104473/500000)⟩, ⟨12,8,true,(372203/1000000)⟩, ⟨6,7,false,(241291/500000)⟩, ⟨13,6,true,(140243/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state37, e.Holds (areaVars W)) :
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
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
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
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  exact coordinate_bounds p hs hstate37


end Stage0

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9))) : Stage0.terminalBox.Holds (coords a h b c e f X) := by
  exact Stage0.phaseOne_box p hc hEHP hEHQ hAPR hBFP hBPS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_EF.BoundsRpmppm
