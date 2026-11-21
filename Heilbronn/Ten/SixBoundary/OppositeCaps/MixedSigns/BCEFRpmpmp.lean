module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCEF
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal

/-! The scalar contradiction of the BC/EF route rpmpmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_EF.Rpmpmp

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

open MixedSigns.BC_EF (base)

def facts : List SFact := [Bracket.fact (2,4,6) false, Bracket.fact (7,9,4) false, Bracket.fact (6,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,9,2) true, Bracket.fact (7,9,0) true, Bracket.fact (6,9,2) true, Bracket.fact (6,9,0) true, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,5) true, Bracket.fact (6,8,0) true, Bracket.fact (4,6,1) false, Bracket.fact (4,6,0) false, Bracket.fact (7,2,1) false, Bracket.fact (7,0,3) true, Bracket.fact (5,6,3) true, Bracket.fact (7,0,5) false, Bracket.fact (2,7,4) false, Bracket.fact (6,0,5) false, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) false, Bracket.fact (0,4,7) true, Bracket.fact (2,6,8) false, Bracket.fact (3,5,7) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds false (Bracket.eval W (0,3,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (2,6,8) false :: Bracket.fact (3,5,7) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) false hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) false hBPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (6,0,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 6) (W 0) (W 2) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        ((hP 5)) (p.vertex_edge_nonneg 5 0) (p.vertex_edge_nonneg 5 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 0 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,5)) (sg := true) ht0 (by decide)) (Bracket.read_sound (b := (2,6,5)) (sg := true) ht0 (by decide))
    apply Bracket.fact_intro (6,0,5) false
    exact h
  let tb1 := (Bracket.fact (6,0,5) false) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (2,7,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 2) (W 7) (W 0) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 4 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 4).le) (p.vertex_edge_nonneg 4 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 2 7 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,0,4)) (sg := true) ht1 (by decide)) (Bracket.read_sound (b := (0,2,4)) (sg := true) ht1 (by decide))
    apply Bracket.fact_intro (2,7,4) false
    exact h
  let tb2 := (Bracket.fact (2,7,4) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (7,0,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 7) (W 0) (W 2) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        ((hQ 5)) (p.vertex_edge_nonneg 5 0) (p.vertex_edge_nonneg 5 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 0 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,5)) (sg := true) ht2 (by decide)) (Bracket.read_sound (b := (2,7,5)) (sg := true) ht2 (by decide))
    apply Bracket.fact_intro (7,0,5) false
    exact h
  let tb3 := (Bracket.fact (7,0,5) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (5,6,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 6) (W 5) (W 0) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        ((hP 2)) (p.vertex_edge_nonneg 2 5) (p.vertex_edge_nonneg 2 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 5 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,3)) (sg := true) ht3 (by decide)) (Bracket.read_sound (b := (0,6,3)) (sg := true) ht3 (by decide))
    apply Bracket.fact_intro (5,6,3) true
    change 0 < sarea (W 5) (W 6) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb4 := (Bracket.fact (5,6,3) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (7,0,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 0) (W 7) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 2 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 2).le) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 7 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,1,3)) (sg := true) ht4 (by decide)) (Bracket.read_sound (b := (1,0,3)) (sg := true) ht4 (by decide))
    apply Bracket.fact_intro (7,0,3) true
    change 0 < sarea (W 7) (W 0) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb5 := (Bracket.fact (7,0,3) true) :: tb4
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
  have hf6 : SFact.Holds W (Bracket.fact (4,6,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 4) (W 6) (W 3) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 4) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 4 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,0)) (sg := true) ht6 (by decide)) (Bracket.read_sound (b := (3,4,0)) (sg := true) ht6 (by decide))
    apply Bracket.fact_intro (4,6,0) false
    exact h
  let tb7 := (Bracket.fact (4,6,0) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (4,6,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 4) (W 6) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 7 (j := 1) (k := 5) (by decide) (by decide)) ((hP 7).le) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 4 6 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,1)) (sg := true) ht7 (by decide)) (Bracket.read_sound (b := (3,4,1)) (sg := true) ht7 (by decide))
    apply Bracket.fact_intro (4,6,1) false
    exact h
  let tb8 := (Bracket.fact (4,6,1) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (6,8,0) true) := by
    have hout : ¬ InTriangle (W 0) (W 8) (W 6) (W 3) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 3) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,0)) (sg := true) ht8 (by decide)) (Bracket.read_sound (b := (3,8,0)) (sg := true) ht8 (by decide))
    apply Bracket.fact_intro (6,8,0) true
    change 0 < sarea (W 6) (W 8) (W 0)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb9 := (Bracket.fact (6,8,0) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (6,8,5) true) := by
    have hout : ¬ InTriangle (W 5) (W 8) (W 6) (W 3) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 6) (by decide) (by decide)) ((hP 5).le) (p.vertex_edge_nonneg 5 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,5)) (sg := true) ht9 (by decide)) (Bracket.read_sound (b := (3,8,5)) (sg := true) ht9 (by decide))
    apply Bracket.fact_intro (6,8,5) true
    change 0 < sarea (W 6) (W 8) (W 5)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb10 := (Bracket.fact (6,8,5) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (6,8,1) true) := by
    have hout : ¬ InTriangle (W 1) (W 8) (W 6) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 7 (j := 1) (k := 4) (by decide) (by decide)) ((hP 7).le) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,1)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (3,8,1)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (6,8,1) true
    change 0 < sarea (W 6) (W 8) (W 1)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb11 := (Bracket.fact (6,8,1) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (7,8,5) true) := by
    have hout : ¬ InTriangle (W 5) (W 8) (W 7) (W 3) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 5).le) (p.vertex_edge_nonneg 5 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 7 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,3,5)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (3,8,5)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (7,8,5) true
    change 0 < sarea (W 7) (W 8) (W 5)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb12 := (Bracket.fact (7,8,5) true) :: tb11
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
  have hf13 : SFact.Holds W (Bracket.fact (7,8,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hQ 1)) (p.vertex_edge_nonneg 1 3) (p.vertex_edge_nonneg 1 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,2)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (4,7,2)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (7,8,2) false
    exact h
  let tb14 := (Bracket.fact (7,8,2) false) :: tb13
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
  have hf15 : SFact.Holds W (Bracket.fact (6,9,2) true) := by
    have hout : ¬ InTriangle (W 2) (W 9) (W 6) (W 5) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 1 (j := 1) (k := 5) (by decide) (by decide)) ((hP 1).le) (p.vertex_edge_nonneg 1 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 6 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,5,2)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (5,9,2)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (6,9,2) true
    change 0 < sarea (W 6) (W 9) (W 2)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb16 := (Bracket.fact (6,9,2) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (7,9,0) true) := by
    have hout : ¬ InTriangle (W 0) (W 9) (W 7) (W 5) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 0).le) (p.vertex_edge_nonneg 0 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 7 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,0)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (5,9,0)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (7,9,0) true
    change 0 < sarea (W 7) (W 9) (W 0)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb17 := (Bracket.fact (7,9,0) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (7,9,2) true) := by
    have hout : ¬ InTriangle (W 2) (W 9) (W 7) (W 5) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 1 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 1).le) (p.vertex_edge_nonneg 1 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 7 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,2)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (5,9,2)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (7,9,2) true
    change 0 < sarea (W 7) (W 9) (W 2)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb18 := (Bracket.fact (7,9,2) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (6,9,3) false) := by
    have hout : ¬ InTriangle (W 3) (W 6) (W 9) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        ((hP 2)) (p.vertex_edge_nonneg 2 6) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,3)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (1,6,3)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (6,9,3) false
    exact h
  let tb19 := (Bracket.fact (6,9,3) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (6,9,8) false) := by
    have hout : ¬ InTriangle (W 8) (W 6) (W 9) (W 1) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hP 3)) (p.vertex_edge_nonneg 3 6) (p.vertex_edge_nonneg 3 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,8)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (1,6,8)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (6,9,8) false
    exact h
  let tb20 := (Bracket.fact (6,9,8) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (6,9,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 6) (W 9) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        ((hP 4)) (p.vertex_edge_nonneg 4 6) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,4)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (1,6,4)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (6,9,4) false
    exact h
  let tb21 := (Bracket.fact (6,9,4) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (7,9,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 7) (W 9) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        ((hQ 4)) (p.vertex_edge_nonneg 4 6) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 9 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,4)) (sg := true) ht21 (by decide)) (Bracket.read_sound (b := (1,7,4)) (sg := true) ht21 (by decide))
    apply Bracket.fact_intro (7,9,4) false
    exact h
  let tb22 := (Bracket.fact (7,9,4) false) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  have hf22 : SFact.Holds W (Bracket.fact (2,4,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 1) (V 4) (V 5) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 1) (j := 4) (k := 5) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht22 (by decide)) (Bracket.read_sound (b := (5,2,6)) (sg := true) ht22 (by decide))
    apply Bracket.fact_intro (2,4,6) false
    exact h
  let tb23 := (Bracket.fact (2,4,6) false) :: tb22
  have ht23 : AllHold (SFact.Holds W) tb23 :=
    List.forall_mem_cons.mpr ⟨hf22,ht22⟩
  exact ht23

def seeds : List Endpoint := [⟨areaIndex (5,1,8), false, (2908323117/3465055000)⟩, ⟨areaIndex (3,5,1), false, (220/251)⟩, ⟨areaIndex (2,5,8), false, (2908323117/3465055000)⟩, ⟨areaIndex (2,4,8), false, (41580/63001)⟩, ⟨areaIndex (2,4,1), false, (220/251)⟩, ⟨areaIndex (2,4,5), false, (69/100)⟩, ⟨areaIndex (2,3,1), false, (41580/63001)⟩, ⟨areaIndex (2,3,5), false, (189/251)⟩, ⟨areaIndex (2,3,4), false, (41580/63001)⟩, ⟨areaIndex (0,5,8), false, (220/251)⟩, ⟨areaIndex (0,4,5), false, (69/100)⟩, ⟨areaIndex (0,3,5), false, (220/251)⟩, ⟨areaIndex (0,2,4), false, (69/100)⟩, ⟨areaIndex (0,2,3), false, (5983173/13805000)⟩, ⟨areaIndex (5,6,8), true, (279/1000)⟩, ⟨areaIndex (5,6,7), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (4,7,9), true, (93/1000)⟩, ⟨areaIndex (4,7,8), true, (93/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,9), true, (93/1000)⟩, ⟨areaIndex (4,5,8), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,6), true, (279/1000)⟩, ⟨areaIndex (3,7,8), true, (93/1000)⟩, ⟨areaIndex (3,6,8), true, (93/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,9), true, (93/1000)⟩, ⟨areaIndex (3,5,7), true, (93/1000)⟩, ⟨areaIndex (3,5,6), true, (279/1000)⟩, ⟨areaIndex (3,5,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,5), true, (31/251)⟩, ⟨areaIndex (2,7,8), true, (279/1000)⟩, ⟨areaIndex (2,6,8), true, (93/1000)⟩, ⟨areaIndex (2,5,8), true, (347/500)⟩, ⟨areaIndex (2,5,6), true, (93/1000)⟩, ⟨areaIndex (2,5,1), true, (190743992899/759275000000)⟩, ⟨areaIndex (2,4,8), true, (279/1000)⟩, ⟨areaIndex (2,4,6), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (23343/55000)⟩, ⟨areaIndex (2,4,5), true, (279/1000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (2,3,1), true, (279/1000)⟩, ⟨areaIndex (2,3,5), true, (347/500)⟩, ⟨areaIndex (2,3,4), true, (279/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,5,9), true, (93/1000)⟩, ⟨areaIndex (0,4,9), true, (279/1000)⟩, ⟨areaIndex (0,4,8), true, (93/1000)⟩, ⟨areaIndex (0,4,7), true, (93/1000)⟩, ⟨areaIndex (0,4,1), true, (279/1000)⟩, ⟨areaIndex (0,4,5), true, (279/1000)⟩, ⟨areaIndex (0,3,8), true, (93/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,5), true, (23343/55000)⟩, ⟨areaIndex (0,3,4), true, (190743992899/759275000000)⟩, ⟨areaIndex (0,2,9), true, (93/1000)⟩, ⟨areaIndex (0,2,8), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,3), true, (279/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((41580/63001))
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
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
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
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,3) true (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((5983173/13805000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (5,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-23343/55000))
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
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (190743992899/759275000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-190743992899/759275000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (190743992899/759275000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-190743992899/759275000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,4,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,4,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,0,3,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,0,3,5,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,3,4,5,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨2,3,5,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨2,4,1,6,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,2,4,5,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,4,1,6,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,0,2,5,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,0,2,3,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,0,2,3,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨5,0,2,4,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨5,2,3,4,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨5,2,3,1,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨5,2,3,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨5,2,3,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨5,2,3,7,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨5,2,4,8,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨5,2,1,8,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨6,2,4,5,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C24

namespace C25
def rel : Relation := Relation.six 0 9 2 3 4 1
def clause : Clause := [(rel.index facts false).getD []]
end C25

namespace C26
def rel : Relation := Relation.six 2 5 0 3 6 8
def clause : Clause := [(rel.index facts false).getD []]
end C26

namespace C27
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def rel : Relation := Relation.six 2 5 0 4 7 8
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def rel : Relation := Relation.six 2 5 0 4 7 9
def clause : Clause := [(rel.index facts false).getD []]
end C29

namespace C30
def rel : Relation := Relation.six 2 6 0 4 5 8
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def rel : Relation := Relation.six 2 8 3 4 5 6
def clause : Clause := [(rel.index facts false).getD []]
end C31

namespace C32
def rel : Relation := Relation.six 3 6 0 2 4 1
def clause : Clause := [(rel.index facts false).getD []]
end C32

namespace C33
def rel : Relation := Relation.six 4 7 0 2 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C33

namespace C34
def rel : Relation := Relation.six 4 7 2 3 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C34

namespace C35
def rel : Relation := Relation.six 1 6 2 3 5 8
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.six 7 8 0 2 3 6
def clause : Clause := [(rel.index facts false).getD []]
end C36

namespace C37
def rel : Relation := Relation.affine (0,2,3,5)
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [(rel.index facts false).getD []]
end C38

namespace C39
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C41

namespace C42
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C45

namespace C46
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [(rel.index facts false).getD []]
end C48

namespace C49
def rel : Relation := Relation.supportPent (5,1,0,6,3) true
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.supportPent (5,4,8,3,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def terms : SignedPoly := [((249/1000),[]), (-1,[(8,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C52

namespace C53
def terms : SignedPoly := earSupportTerms (3,5,1,0,2) true (1585081/1000000)
def clause : Clause := [(terms.index facts).getD []]
end C53

namespace C54
def rel : Relation := Relation.fan (0,2,3) 6
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C59

namespace C60
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C60

namespace C61
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [(rel.index facts true).getD []]
end C61

namespace C62
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [(rel.index facts true).getD []]
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨2,3,5,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨2,3,5,6,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨3,0,5,6,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨7,2,3,5,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C66

namespace C67
def rel : Relation := Relation.six 3 6 2 4 5 8
def clause : Clause := [(rel.index facts true).getD []]
end C67

namespace C68
def rel : Relation := Relation.six 4 7 0 2 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C68

namespace C69
def rel : Relation := Relation.six 4 8 2 3 5 6
def clause : Clause := [(rel.index facts false).getD []]
end C69

namespace C70
def rel : Relation := Relation.affine (0,2,3,6)
def clause : Clause := [(rel.index facts true).getD []]
end C70

namespace C71
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C71

namespace C72
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨2,3,5,1,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C74

namespace C75
def rel : Relation := Relation.six 4 7 0 2 3 1
def clause : Clause := [(rel.index facts true).getD []]
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨2,0,3,5,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨2,3,1,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨3,0,2,1,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C79

namespace C80
def rel : Relation := Relation.affine (2,4,5,8)
def clause : Clause := [(rel.index facts false).getD []]
end C80

namespace C81
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [(rel.index facts true).getD []]
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨2,0,6,7,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨7,2,3,5,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C83

namespace C84
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [(rel.index facts false).getD []]
end C84

namespace C85
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [(rel.index facts true).getD []]
end C85

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel true (by decide) (by decide +kernel),
    equation_clause hs C2.rel false (by decide) (by decide +kernel),
    equation_clause hs C3.rel false (by decide) (by decide +kernel),
    equation_clause hs C4.rel true (by decide) (by decide +kernel),
    equation_clause hs C5.rel true (by decide) (by decide +kernel),
    equation_clause hs C6.rel false (by decide) (by decide +kernel),
    equation_clause hs C7.rel false (by decide) (by decide +kernel),
    equation_clause hs C8.rel false (by decide) (by decide +kernel),
    equation_clause hs C9.rel true (by decide) (by decide +kernel),
    equation_clause hs C10.rel true (by decide) (by decide +kernel),
    equation_clause hs C11.rel true (by decide) (by decide +kernel),
    equation_clause hs C12.rel false (by decide) (by decide +kernel),
    equation_clause hs C13.rel true (by decide) (by decide +kernel),
    equation_clause hs C14.rel true (by decide) (by decide +kernel),
    equation_clause hs C15.rel true (by decide) (by decide +kernel),
    equation_clause hs C16.rel false (by decide) (by decide +kernel),
    equation_clause hs C17.rel true (by decide) (by decide +kernel),
    equation_clause hs C18.rel true (by decide) (by decide +kernel),
    equation_clause hs C19.rel true (by decide) (by decide +kernel),
    equation_clause hs C20.rel false (by decide) (by decide +kernel),
    equation_clause hs C21.rel true (by decide) (by decide +kernel),
    equation_clause hs C22.rel false (by decide) (by decide +kernel),
    equation_clause hs C23.rel false (by decide) (by decide +kernel),
    equation_clause hs C24.rel false (by decide) (by decide +kernel),
    equation_clause hs C25.rel false (by decide) (by decide +kernel),
    equation_clause hs C26.rel false (by decide) (by decide +kernel),
    equation_clause hs C27.rel true (by decide) (by decide +kernel),
    equation_clause hs C28.rel true (by decide) (by decide +kernel),
    equation_clause hs C29.rel false (by decide) (by decide +kernel),
    equation_clause hs C30.rel true (by decide) (by decide +kernel),
    equation_clause hs C31.rel false (by decide) (by decide +kernel),
    equation_clause hs C32.rel false (by decide) (by decide +kernel),
    equation_clause hs C33.rel false (by decide) (by decide +kernel),
    equation_clause hs C34.rel false (by decide) (by decide +kernel),
    equation_clause hs C35.rel true (by decide) (by decide +kernel),
    equation_clause hs C36.rel false (by decide) (by decide +kernel),
    equation_clause hs C37.rel true (by decide) (by decide +kernel),
    equation_clause hs C38.rel false (by decide) (by decide +kernel),
    equation_clause hs C39.rel true (by decide) (by decide +kernel),
    equation_clause hs C40.rel true (by decide) (by decide +kernel),
    equation_clause hs C41.rel false (by decide) (by decide +kernel),
    equation_clause hs C42.rel true (by decide) (by decide +kernel),
    equation_clause hs C43.rel true (by decide) (by decide +kernel),
    equation_clause hs C44.rel true (by decide) (by decide +kernel),
    equation_clause hs C45.rel true (by decide) (by decide +kernel),
    equation_clause hs C46.rel true (by decide) (by decide +kernel),
    equation_clause hs C47.rel true (by decide) (by decide +kernel),
    equation_clause hs C48.rel false (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (5,1,0,6,3) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,4,8,3,6) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C52.terms (by
      have hO := p.occupied_ear 0 0 (by decide) (triangleTests_sound (a := 0) (b := 2) (c := 3) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 0) (j := 3) (by decide) hO
      change sarea (W 8) (W 4) (W 5) < 249/1000 at hcap
      norm_num [C52.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 3 5 1 0 2 true (651/1000) (38/125) (38/125) (1585081/1000000) (by decide +kernel) (by norm_num)
      (square_floor hs (3,5,1) true (651/1000) (23343/55000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (3,5,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (5,1,0) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,1,0) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,0,2) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,0,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    equation_clause hs C54.rel true (by decide) (by decide +kernel),
    equation_clause hs C55.rel true (by decide) (by decide +kernel),
    equation_clause hs C56.rel true (by decide) (by decide +kernel),
    equation_clause hs C57.rel true (by decide) (by decide +kernel),
    equation_clause hs C58.rel true (by decide) (by decide +kernel),
    equation_clause hs C59.rel false (by decide) (by decide +kernel),
    equation_clause hs C60.rel false (by decide) (by decide +kernel),
    equation_clause hs C61.rel true (by decide) (by decide +kernel),
    equation_clause hs C62.rel true (by decide) (by decide +kernel),
    equation_clause hs C63.rel false (by decide) (by decide +kernel),
    equation_clause hs C64.rel true (by decide) (by decide +kernel),
    equation_clause hs C65.rel false (by decide) (by decide +kernel),
    equation_clause hs C66.rel false (by decide) (by decide +kernel),
    equation_clause hs C67.rel true (by decide) (by decide +kernel),
    equation_clause hs C68.rel false (by decide) (by decide +kernel),
    equation_clause hs C69.rel false (by decide) (by decide +kernel),
    equation_clause hs C70.rel true (by decide) (by decide +kernel),
    equation_clause hs C71.rel true (by decide) (by decide +kernel),
    signed_clause hs C72.terms (by simpa [C72.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    equation_clause hs C73.rel false (by decide) (by decide +kernel),
    equation_clause hs C74.rel true (by decide) (by decide +kernel),
    equation_clause hs C75.rel true (by decide) (by decide +kernel),
    equation_clause hs C76.rel false (by decide) (by decide +kernel),
    equation_clause hs C77.rel false (by decide) (by decide +kernel),
    equation_clause hs C78.rel true (by decide) (by decide +kernel),
    equation_clause hs C79.rel true (by decide) (by decide +kernel),
    equation_clause hs C80.rel false (by decide) (by decide +kernel),
    equation_clause hs C81.rel true (by decide) (by decide +kernel),
    equation_clause hs C82.rel true (by decide) (by decide +kernel),
    equation_clause hs C83.rel false (by decide) (by decide +kernel),
    equation_clause hs C84.rel false (by decide) (by decide +kernel),
    equation_clause hs C85.rel true (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [8, 44, 40], ⟨areaIndex (3,4,6), false, (47399/100000)⟩⟩, ⟨.polynomial 1, [8, 45, 30], ⟨areaIndex (2,5,6), false, (380989/1000000)⟩⟩, ⟨.polynomial 1, [9, 46, 39], ⟨areaIndex (3,5,6), false, (566989/1000000)⟩⟩, ⟨.polynomial 2, [66, 56, 65, 61, 15], ⟨areaIndex (0,3,1), true, (9167/62500)⟩⟩, ⟨.polynomial 3, [66, 55, 64, 57, 16], ⟨areaIndex (0,1,8), true, (125347/1000000)⟩⟩, ⟨.polynomial 4, [68, 46, 67, 52, 11], ⟨areaIndex (0,2,4), true, (21873/100000)⟩⟩, ⟨.polynomial 5, [69, 44, 68, 52, 12], ⟨areaIndex (0,2,5), true, (203991/1000000)⟩⟩, ⟨.polynomial 6, [70, 43, 0, 50, 14], ⟨areaIndex (0,2,8), true, (141169/500000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (0,2,8), true, (141169/500000)⟩, ⟨areaIndex (0,2,5), true, (203991/1000000)⟩, ⟨areaIndex (0,2,4), true, (21873/100000)⟩, ⟨areaIndex (0,1,8), true, (125347/1000000)⟩, ⟨areaIndex (0,3,1), true, (9167/62500)⟩, ⟨areaIndex (3,5,6), false, (566989/1000000)⟩, ⟨areaIndex (2,5,6), false, (380989/1000000)⟩, ⟨areaIndex (3,4,6), false, (47399/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [54, 48, 52, 50, 16], ⟨areaIndex (2,5,6), true, (68553/500000)⟩⟩, ⟨.polynomial 8, [54, 45, 52, 47, 16], ⟨areaIndex (2,1,8), true, (288171/1000000)⟩⟩, ⟨.polynomial 9, [51, 45, 50, 0, 13], ⟨areaIndex (2,1,6), true, (100411/1000000)⟩⟩, ⟨.polynomial 10, [57, 42, 54, 44, 19], ⟨areaIndex (3,5,8), true, (23039/200000)⟩⟩, ⟨.polynomial 11, [44, 37, 43, 38, 11], ⟨areaIndex (3,1,8), true, (1269/12500)⟩⟩, ⟨.polynomial 12, [7, 34, 67, 52, 18], ⟨areaIndex (0,4,8), true, (71147/500000)⟩⟩, ⟨.polynomial 13, [7, 43, 71, 5, 21], ⟨areaIndex (0,5,6), true, (76431/500000)⟩⟩, ⟨.polynomial 14, [8, 42, 64, 61, 26], ⟨areaIndex (2,5,9), true, (1191/12500)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (2,5,9), true, (1191/12500)⟩, ⟨areaIndex (0,5,6), true, (76431/500000)⟩, ⟨areaIndex (0,4,8), true, (71147/500000)⟩, ⟨areaIndex (3,1,8), true, (1269/12500)⟩, ⟨areaIndex (3,5,8), true, (23039/200000)⟩, ⟨areaIndex (2,1,6), true, (100411/1000000)⟩, ⟨areaIndex (2,1,8), true, (288171/1000000)⟩, ⟨areaIndex (2,5,6), true, (68553/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [9, 37, 70, 52, 21], ⟨areaIndex (0,5,8), true, (308111/1000000)⟩⟩, ⟨.polynomial 16, [74, 32, 2, 45, 14], ⟨areaIndex (0,5,7), true, (2959/31250)⟩⟩, ⟨.polynomial 17, [64, 38, 2, 51, 23], ⟨areaIndex (3,5,9), true, (110593/1000000)⟩⟩, ⟨.polynomial 18, [57, 48, 10, 49, 26], ⟨areaIndex (5,1,6), true, (170361/1000000)⟩⟩, ⟨.polynomial 19, [66, 36, 58, 1, 21], ⟨areaIndex (2,5,9), true, (52667/500000)⟩⟩, ⟨.polynomial 20, [67, 36, 12, 49, 18], ⟨areaIndex (2,5,7), true, (136321/1000000)⟩⟩, ⟨.polynomial 21, [0, 10, 58, 50, 29], ⟨areaIndex (5,7,8), true, (106569/1000000)⟩⟩, ⟨.polynomial 22, [59, 43, 2, 44, 28], ⟨areaIndex (5,8,9), true, (13467/125000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (5,8,9), true, (13467/125000)⟩, ⟨areaIndex (5,7,8), true, (106569/1000000)⟩, ⟨areaIndex (2,5,7), true, (136321/1000000)⟩, ⟨areaIndex (2,5,9), true, (52667/500000)⟩, ⟨areaIndex (5,1,6), true, (170361/1000000)⟩, ⟨areaIndex (3,5,9), true, (110593/1000000)⟩, ⟨areaIndex (0,5,7), true, (2959/31250)⟩, ⟨areaIndex (0,5,8), true, (308111/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [62, 0, 60, 40, 24], ⟨areaIndex (2,5,9), true, (109143/1000000)⟩⟩, ⟨.polynomial 24, [65, 39, 60, 48, 23], ⟨areaIndex (4,6,8), true, (8513/62500)⟩⟩, ⟨.polynomial 25, [73, 74, 58, 85, 71, 76, 30], ⟨areaIndex (0,3,9), true, (32689/200000)⟩⟩, ⟨.polynomial 26, [83, 63, 52, 20, 82, 18, 34], ⟨areaIndex (0,6,8), true, (63921/500000)⟩⟩, ⟨.polynomial 27, [81, 6, 47, 21, 80, 66, 33], ⟨areaIndex (0,1,7), true, (4659/40000)⟩⟩, ⟨.polynomial 28, [81, 65, 47, 22, 15, 7, 34], ⟨areaIndex (0,7,8), true, (74573/500000)⟩⟩, ⟨.polynomial 29, [82, 5, 47, 23, 80, 8, 35], ⟨areaIndex (0,7,9), true, (48663/500000)⟩⟩, ⟨.polynomial 30, [85, 66, 52, 92, 14, 71, 29], ⟨areaIndex (0,4,8), true, (2594/15625)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (0,4,8), true, (2594/15625)⟩, ⟨areaIndex (0,7,9), true, (48663/500000)⟩, ⟨areaIndex (0,7,8), true, (74573/500000)⟩, ⟨areaIndex (0,1,7), true, (4659/40000)⟩, ⟨areaIndex (0,6,8), true, (63921/500000)⟩, ⟨areaIndex (0,3,9), true, (32689/200000)⟩, ⟨areaIndex (4,6,8), true, (8513/62500)⟩, ⟨areaIndex (2,5,9), true, (109143/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [65, 67, 55, 75, 61, 71, 34], ⟨areaIndex (3,4,6), true, (6867/50000)⟩⟩, ⟨.polynomial 32, [74, 89, 86, 77, 95, 0, 45], ⟨areaIndex (3,1,6), true, (113319/1000000)⟩⟩, ⟨.polynomial 33, [27, 52, 70, 86, 26, 56, 43], ⟨areaIndex (2,4,7), true, (62619/500000)⟩⟩, ⟨.polynomial 34, [81, 53, 23, 0, 78, 57, 37], ⟨areaIndex (3,4,7), true, (10439/100000)⟩⟩, ⟨.polynomial 35, [24, 25, 72, 2, 79, 16, 43], ⟨areaIndex (1,6,8), true, (140843/1000000)⟩⟩, ⟨.polynomial 36, [81, 7, 93, 71, 98, 61, 50], ⟨areaIndex (6,7,8), true, (111827/1000000)⟩⟩, ⟨.polynomial 37, [51, 31, 84], ⟨areaIndex (0,3,5), true, (58073/125000)⟩⟩, ⟨.polynomial 38, [100, 11, 74], ⟨areaIndex (0,2,8), true, (156921/500000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (0,2,8), true, (156921/500000)⟩, ⟨areaIndex (0,3,5), true, (58073/125000)⟩, ⟨areaIndex (6,7,8), true, (111827/1000000)⟩, ⟨areaIndex (1,6,8), true, (140843/1000000)⟩, ⟨areaIndex (3,4,7), true, (10439/100000)⟩, ⟨areaIndex (2,4,7), true, (62619/500000)⟩, ⟨areaIndex (3,1,6), true, (113319/1000000)⟩, ⟨areaIndex (3,4,6), true, (6867/50000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [92, 22, 62], ⟨areaIndex (0,4,5), true, (17543/62500)⟩⟩, ⟨.polynomial 40, [93, 12, 60], ⟨areaIndex (0,4,1), true, (12099/40000)⟩⟩, ⟨.polynomial 41, [94, 11, 59], ⟨areaIndex (0,4,9), true, (141663/500000)⟩⟩, ⟨.polynomial 42, [87, 83, 10], ⟨areaIndex (2,3,4), true, (16167/50000)⟩⟩, ⟨.polynomial 43, [51, 88, 35], ⟨areaIndex (3,5,6), false, (522883/1000000)⟩⟩, ⟨.polynomial 44, [52, 23, 73], ⟨areaIndex (2,3,7), false, (130917/250000)⟩⟩, ⟨.polynomial 45, [11, 24, 68], ⟨areaIndex (2,4,5), true, (354559/1000000)⟩⟩, ⟨.polynomial 46, [87, 82, 21], ⟨areaIndex (2,4,8), true, (10069/31250)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (2,4,8), true, (10069/31250)⟩, ⟨areaIndex (2,4,5), true, (354559/1000000)⟩, ⟨areaIndex (2,3,7), false, (130917/250000)⟩, ⟨areaIndex (3,5,6), false, (522883/1000000)⟩, ⟨areaIndex (2,3,4), true, (16167/50000)⟩, ⟨areaIndex (0,4,9), true, (141663/500000)⟩, ⟨areaIndex (0,4,1), true, (12099/40000)⟩, ⟨areaIndex (0,4,5), true, (17543/62500)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [37, 83, 11], ⟨areaIndex (2,1,8), true, (167127/500000)⟩⟩, ⟨.polynomial 48, [64, 26, 11], ⟨areaIndex (5,6,8), true, (77849/250000)⟩⟩, ⟨.polynomial 49, [80, 5], ⟨areaIndex (5,1,6), true, (103743/500000)⟩⟩, ⟨.polynomial 50, [9, 61], ⟨areaIndex (0,5,1), true, (98459/1000000)⟩⟩, ⟨.polynomial 51, [75, 7], ⟨areaIndex (3,4,5), true, (27279/200000)⟩⟩, ⟨.polynomial 52, [], ⟨areaIndex (4,5,8), false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [67, 98, 110, 115, 106, 19, 18], ⟨areaIndex (4,6,7), true, (102361/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,8, true⟩, [68, 99, 111, 116, 23, 7, 86], ⟨areaIndex (4,6,8), true, (157851/1000000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (4,6,8), true, (157851/1000000)⟩, ⟨areaIndex (4,6,7), true, (102361/1000000)⟩, ⟨areaIndex (4,5,8), false, (249/1000)⟩, ⟨areaIndex (3,4,5), true, (27279/200000)⟩, ⟨areaIndex (0,5,1), true, (98459/1000000)⟩, ⟨areaIndex (5,1,6), true, (103743/500000)⟩, ⟨areaIndex (5,6,8), true, (77849/250000)⟩, ⟨areaIndex (2,1,8), true, (167127/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 1,8, true⟩, [69, 100, 112, 117, 51, 7, 43], ⟨areaIndex (1,6,8), true, (39143/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [67, 79, 39, 109, 120, 13, 103], ⟨areaIndex (2,3,7), true, (341019/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [68, 80, 40, 110, 119, 98, 49], ⟨areaIndex (2,6,7), true, (1546/15625)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [69, 81, 41, 111, 31, 3, 9], ⟨areaIndex (6,7,8), true, (156699/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,6, true⟩, [69, 37, 30, 42, 116, 89, 85], ⟨areaIndex (3,6,7), true, (2493/20000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [69, 28, 101, 105, 54, 22, 20], ⟨areaIndex (0,5,6), true, (125759/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [70, 29, 102, 106, 124, 58, 20], ⟨areaIndex (0,1,6), true, (813/6250)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [71, 30, 103, 107, 122, 36, 20], ⟨areaIndex (0,6,9), true, (25949/200000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (0,6,9), true, (25949/200000)⟩, ⟨areaIndex (0,1,6), true, (813/6250)⟩, ⟨areaIndex (0,5,6), true, (125759/500000)⟩, ⟨areaIndex (3,6,7), true, (2493/20000)⟩, ⟨areaIndex (6,7,8), true, (156699/1000000)⟩, ⟨areaIndex (2,6,7), true, (1546/15625)⟩, ⟨areaIndex (2,3,7), true, (341019/1000000)⟩, ⟨areaIndex (1,6,8), true, (39143/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 2,5, true⟩, [72, 31, 104, 108, 110, 17], ⟨areaIndex (2,5,6), true, (147753/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 4,8, true⟩, [72, 94, 0, 109, 17, 96, 86], ⟨areaIndex (4,6,8), true, (177927/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,5, false⟩, [73, 94, 44, 8, 73], ⟨areaIndex (2,5,7), false, (31897/100000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 4,8, true⟩, [74, 95, 45, 9, 19, 98, 88], ⟨areaIndex (4,7,8), true, (121309/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 2,5, true⟩, [22, 7, 9, 112, 114, 46], ⟨areaIndex (2,5,6), true, (19417/125000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [72, 3, 104, 109, 110, 20], ⟨areaIndex (2,1,6), true, (21381/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 3,4, true⟩, [73, 4, 105, 110, 78, 101], ⟨areaIndex (3,4,6), false, (92177/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 3,5, true⟩, [74, 5, 106, 111, 78, 18, 59], ⟨areaIndex (3,5,6), false, (31583/62500)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (3,5,6), false, (31583/62500)⟩, ⟨areaIndex (3,4,6), false, (92177/200000)⟩, ⟨areaIndex (2,1,6), true, (21381/200000)⟩, ⟨areaIndex (2,5,6), true, (19417/125000)⟩, ⟨areaIndex (4,7,8), true, (121309/1000000)⟩, ⟨areaIndex (2,5,7), false, (31897/100000)⟩, ⟨areaIndex (4,6,8), true, (177927/1000000)⟩, ⟨areaIndex (2,5,6), true, (147753/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 4,5, true⟩, [75, 6, 107, 112, 77, 18], ⟨areaIndex (4,5,6), false, (53063/100000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 2,3, false⟩, [75, 23, 108, 4, 119, 116], ⟨areaIndex (2,3,6), true, (23527/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 2,4, true⟩, [2, 89, 13, 102, 30, 79, 114], ⟨areaIndex (2,4,7), false, (89851/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 2,5, true⟩, [3, 90, 14, 103, 121, 6], ⟨areaIndex (2,5,7), true, (15631/100000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [3, 91, 21, 98, 34, 24, 13], ⟨areaIndex (0,1,7), true, (139757/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,9, true⟩, [4, 92, 22, 99, 34, 126, 13], ⟨areaIndex (0,7,9), true, (132797/1000000)⟩⟩, ⟨.polynomial 53, [124, 91], ⟨areaIndex (0,3,5), true, (6303/12500)⟩⟩, ⟨.polynomial 54, [140, 135, 5], ⟨areaIndex (0,2,3), true, (70027/250000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (0,2,3), true, (70027/250000)⟩, ⟨areaIndex (0,3,5), true, (6303/12500)⟩, ⟨areaIndex (0,7,9), true, (132797/1000000)⟩, ⟨areaIndex (0,1,7), true, (139757/1000000)⟩, ⟨areaIndex (2,5,7), true, (15631/100000)⟩, ⟨areaIndex (2,4,7), false, (89851/250000)⟩, ⟨areaIndex (2,3,6), true, (23527/250000)⟩, ⟨areaIndex (4,5,6), false, (53063/100000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 55, [132, 3, 99], ⟨areaIndex (0,4,1), true, (325757/1000000)⟩⟩, ⟨.polynomial 56, [133, 3, 98], ⟨areaIndex (0,4,9), true, (318797/1000000)⟩⟩, ⟨.polynomial 1, [89, 8, 13], ⟨areaIndex (3,5,6), false, (100709/200000)⟩⟩, ⟨.polynomial 57, [90, 7, 111], ⟨areaIndex (2,3,7), false, (503679/1000000)⟩⟩, ⟨.polynomial 58, [49, 8, 106], ⟨areaIndex (2,4,5), true, (93637/250000)⟩⟩, ⟨.polynomial 59, [125, 120, 19], ⟨areaIndex (2,4,8), true, (363927/1000000)⟩⟩, ⟨.polynomial 60, [16, 121, 29], ⟨areaIndex (2,1,8), true, (356477/1000000)⟩⟩, ⟨.polynomial 61, [115, 26, 102], ⟨areaIndex (3,5,6), true, (6213/20000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (3,5,6), true, (6213/20000)⟩, ⟨areaIndex (2,1,8), true, (356477/1000000)⟩, ⟨areaIndex (2,4,8), true, (363927/1000000)⟩, ⟨areaIndex (2,4,5), true, (93637/250000)⟩, ⟨areaIndex (2,3,7), false, (503679/1000000)⟩, ⟨areaIndex (3,5,6), false, (100709/200000)⟩, ⟨areaIndex (0,4,9), true, (318797/1000000)⟩, ⟨areaIndex (0,4,1), true, (325757/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 62, [110, 33, 103], ⟨areaIndex (4,5,6), true, (288361/1000000)⟩⟩, ⟨.polynomial 5, [9, 127, 151, 135, 95], ⟨areaIndex (0,2,5), true, (51103/250000)⟩⟩, ⟨.polynomial 63, [136, 31, 16, 14, 6], ⟨areaIndex (2,5,6), true, (5173/31250)⟩⟩, ⟨.polynomial 64, [137, 126, 134, 0, 93], ⟨areaIndex (2,3,6), true, (47619/500000)⟩⟩, ⟨.polynomial 9, [133, 127, 132, 5, 95], ⟨areaIndex (2,1,6), true, (27509/250000)⟩⟩, ⟨.polynomial 65, [14, 118, 149, 81, 10], ⟨areaIndex (0,3,8), true, (114403/1000000)⟩⟩, ⟨.polynomial 10, [140, 125, 137, 41, 102], ⟨areaIndex (3,5,8), true, (29253/250000)⟩⟩, ⟨.polynomial 11, [127, 120, 126, 61, 24], ⟨areaIndex (3,1,8), true, (108507/1000000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (3,1,8), true, (108507/1000000)⟩, ⟨areaIndex (3,5,8), true, (29253/250000)⟩, ⟨areaIndex (0,3,8), true, (114403/1000000)⟩, ⟨areaIndex (2,1,6), true, (27509/250000)⟩, ⟨areaIndex (2,3,6), true, (47619/500000)⟩, ⟨areaIndex (2,5,6), true, (5173/31250)⟩, ⟨areaIndex (0,2,5), true, (51103/250000)⟩, ⟨areaIndex (4,5,6), true, (288361/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 16, [17, 111, 34, 124, 13], ⟨areaIndex (0,5,7), true, (139581/1000000)⟩⟩, ⟨.polynomial 20, [143, 112, 6, 125, 14], ⟨areaIndex (2,5,7), true, (39687/250000)⟩⟩, ⟨.polynomial 21, [0, 3, 134, 126, 105], ⟨areaIndex (5,7,8), true, (110383/1000000)⟩⟩, ⟨.polynomial 66, [41, 114, 40, 127, 32], ⟨areaIndex (3,6,7), true, (128277/1000000)⟩⟩, ⟨.polynomial 26, [156, 136, 125, 10, 6, 9, 107], ⟨areaIndex (0,6,8), true, (136111/1000000)⟩⟩, ⟨.polynomial 31, [48, 136, 12, 144, 13, 15, 103], ⟨areaIndex (3,4,6), true, (181759/1000000)⟩⟩, ⟨.polynomial 32, [143, 158, 21, 10, 164, 0, 114], ⟨areaIndex (3,1,6), true, (25333/200000)⟩⟩, ⟨.polynomial 67, [18, 128, 124, 11, 17, 15, 105], ⟨areaIndex (3,4,6), true, (186749/1000000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (3,4,6), true, (186749/1000000)⟩, ⟨areaIndex (3,1,6), true, (25333/200000)⟩, ⟨areaIndex (3,4,6), true, (181759/1000000)⟩, ⟨areaIndex (0,6,8), true, (136111/1000000)⟩, ⟨areaIndex (3,6,7), true, (128277/1000000)⟩, ⟨areaIndex (5,7,8), true, (110383/1000000)⟩, ⟨areaIndex (2,5,7), true, (39687/250000)⟩, ⟨areaIndex (0,5,7), true, (139581/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 33, [14, 36, 140, 156, 64, 126, 113], ⟨areaIndex (2,4,7), true, (135227/1000000)⟩⟩, ⟨.polynomial 68, [167, 37, 18, 157, 65, 124, 30], ⟨areaIndex (0,1,8), true, (204843/1000000)⟩⟩, ⟨.polynomial 34, [152, 38, 11, 1, 149, 128, 108], ⟨areaIndex (3,4,7), true, (129461/1000000)⟩⟩, ⟨.polynomial 69, [19, 21, 16, 138, 15, 128, 114], ⟨areaIndex (4,6,8), true, (45587/250000)⟩⟩, ⟨.polynomial 35, [13, 15, 144, 5, 151, 57, 115], ⟨areaIndex (1,6,8), true, (159467/1000000)⟩⟩, ⟨.polynomial 70, [170, 165, 17], ⟨areaIndex (0,2,3), true, (140619/500000)⟩⟩, ⟨.polynomial 38, [171, 9, 145], ⟨areaIndex (0,2,8), true, (322111/1000000)⟩⟩, ⟨.polynomial 39, [163, 14, 133], ⟨areaIndex (0,4,5), true, (325581/1000000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (0,4,5), true, (325581/1000000)⟩, ⟨areaIndex (0,2,8), true, (322111/1000000)⟩, ⟨areaIndex (0,2,3), true, (140619/500000)⟩, ⟨areaIndex (1,6,8), true, (159467/1000000)⟩, ⟨areaIndex (4,6,8), true, (45587/250000)⟩, ⟨areaIndex (3,4,7), true, (129461/1000000)⟩, ⟨areaIndex (0,1,8), true, (204843/1000000)⟩, ⟨areaIndex (2,4,7), true, (135227/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 42, [20, 152, 8], ⟨areaIndex (2,3,4), true, (374987/1000000)⟩⟩, ⟨.polynomial 43, [120, 21, 22], ⟨areaIndex (3,5,6), false, (98443/200000)⟩⟩, ⟨.polynomial 44, [121, 16, 142], ⟨areaIndex (2,3,7), false, (501241/1000000)⟩⟩, ⟨.polynomial 46, [155, 150, 7], ⟨areaIndex (2,4,8), true, (92087/250000)⟩⟩, ⟨.polynomial 47, [23, 151, 7], ⟨areaIndex (2,1,8), true, (362503/1000000)⟩⟩, ⟨.polynomial 71, [145, 17, 132], ⟨areaIndex (3,5,6), true, (314277/1000000)⟩⟩, ⟨.polynomial 48, [133, 19, 58], ⟨areaIndex (5,6,8), true, (180041/500000)⟩⟩, ⟨.polynomial 50, [38, 129], ⟨areaIndex (0,5,1), true, (53019/500000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (0,5,1), true, (53019/500000)⟩, ⟨areaIndex (5,6,8), true, (180041/500000)⟩, ⟨areaIndex (3,5,6), true, (314277/1000000)⟩, ⟨areaIndex (2,1,8), true, (362503/1000000)⟩, ⟨areaIndex (2,4,8), true, (92087/250000)⟩, ⟨areaIndex (2,3,7), false, (501241/1000000)⟩, ⟨areaIndex (3,5,6), false, (98443/200000)⟩, ⟨areaIndex (2,3,4), true, (374987/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 51, [31, 6], ⟨areaIndex (3,4,5), true, (9351/62500)⟩⟩, ⟨.polynomial 72, [8], ⟨areaIndex (2,3,1), true, (374987/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [135, 30, 178, 183, 174, 17, 15], ⟨areaIndex (4,6,7), true, (27471/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,8, true⟩, [136, 31, 179, 184, 17, 6, 27], ⟨areaIndex (1,6,8), true, (92089/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [134, 146, 27, 176, 14, 11, 170], ⟨areaIndex (2,3,7), true, (71167/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [135, 147, 28, 177, 186, 165, 34], ⟨areaIndex (2,6,7), true, (12847/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,6, true⟩, [136, 148, 29, 178, 182, 22, 8], ⟨areaIndex (3,6,7), true, (35447/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [137, 149, 30, 179, 26, 19, 8], ⟨areaIndex (6,7,8), true, (175651/1000000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (6,7,8), true, (175651/1000000)⟩, ⟨areaIndex (3,6,7), true, (35447/250000)⟩, ⟨areaIndex (2,6,7), true, (12847/125000)⟩, ⟨areaIndex (2,3,7), true, (71167/200000)⟩, ⟨areaIndex (1,6,8), true, (92089/500000)⟩, ⟨areaIndex (4,6,7), true, (27471/250000)⟩, ⟨areaIndex (2,3,1), true, (374987/1000000)⟩, ⟨areaIndex (3,4,5), true, (9351/62500)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [136, 24, 168, 36, 38, 49, 16], ⟨areaIndex (0,5,6), true, (132073/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 4,8, true⟩, [136, 11, 38, 37, 13, 160, 150], ⟨areaIndex (4,6,8), true, (103961/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,1, true⟩, [137, 158, 32, 5, 8, 168], ⟨areaIndex (2,1,7), true, (197773/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 4,8, true⟩, [138, 159, 33, 6, 15, 162, 152], ⟨areaIndex (4,7,8), true, (127007/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 2,5, true⟩, [17, 5, 6, 40, 178, 34], ⟨areaIndex (2,5,6), true, (86231/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 2,1, true⟩, [18, 6, 7, 41, 11, 2], ⟨areaIndex (2,1,6), true, (57233/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [139, 156, 36, 29, 193, 52, 183], ⟨areaIndex (0,7,9), true, (144949/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,1, true⟩, [138, 5, 170, 175, 197, 54, 29], ⟨areaIndex (0,1,6), true, (70779/500000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (0,1,6), true, (70779/500000)⟩, ⟨areaIndex (0,7,9), true, (144949/1000000)⟩, ⟨areaIndex (2,1,6), true, (57233/500000)⟩, ⟨areaIndex (2,5,6), true, (86231/500000)⟩, ⟨areaIndex (4,7,8), true, (127007/1000000)⟩, ⟨areaIndex (2,1,7), true, (197773/1000000)⟩, ⟨areaIndex (4,6,8), true, (103961/500000)⟩, ⟨areaIndex (0,5,6), true, (132073/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,8,5), 6, 2,3, false⟩, [138, 17, 171, 3, 182, 179], ⟨areaIndex (2,3,6), true, (48003/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 3,5, true⟩, [139, 18, 172, 4, 144, 42], ⟨areaIndex (3,5,6), false, (490791/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 4,5, true⟩, [140, 19, 173, 5, 143, 84], ⟨areaIndex (4,5,6), false, (130733/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 2,4, true⟩, [1, 154, 12, 167, 26, 144, 179], ⟨areaIndex (2,4,7), false, (13593/40000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 2,5, true⟩, [2, 155, 13, 168, 186, 7], ⟨areaIndex (2,5,7), true, (32837/200000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [2, 156, 18, 163, 60, 21, 5], ⟨areaIndex (0,1,7), true, (15143/100000)⟩⟩, ⟨.polynomial 54, [203, 198, 5], ⟨areaIndex (0,2,3), true, (141003/500000)⟩⟩, ⟨.polynomial 55, [195, 1, 162], ⟨areaIndex (0,4,1), true, (33743/100000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (0,4,1), true, (33743/100000)⟩, ⟨areaIndex (0,2,3), true, (141003/500000)⟩, ⟨areaIndex (0,1,7), true, (15143/100000)⟩, ⟨areaIndex (2,5,7), true, (32837/200000)⟩, ⟨areaIndex (2,4,7), false, (13593/40000)⟩, ⟨areaIndex (4,5,6), false, (130733/250000)⟩, ⟨areaIndex (3,5,6), false, (490791/1000000)⟩, ⟨areaIndex (2,3,6), true, (48003/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 56, [196, 9, 161], ⟨areaIndex (0,4,9), true, (330949/1000000)⟩⟩, ⟨.polynomial 1, [152, 8, 12], ⟨areaIndex (3,5,6), false, (484521/1000000)⟩⟩, ⟨.polynomial 57, [153, 5, 174], ⟨areaIndex (2,3,7), false, (123951/250000)⟩⟩, ⟨.polynomial 58, [42, 6, 169], ⟨areaIndex (2,4,5), true, (98103/250000)⟩⟩, ⟨.polynomial 59, [188, 183, 18], ⟨areaIndex (2,4,8), true, (196961/500000)⟩⟩, ⟨.polynomial 60, [15, 184, 25], ⟨areaIndex (2,1,8), true, (97911/250000)⟩⟩, ⟨.polynomial 61, [178, 23, 165], ⟨areaIndex (3,5,6), true, (81947/250000)⟩⟩, ⟨.polynomial 62, [173, 28, 166], ⟨areaIndex (4,5,6), true, (73971/250000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (4,5,6), true, (73971/250000)⟩, ⟨areaIndex (3,5,6), true, (81947/250000)⟩, ⟨areaIndex (2,1,8), true, (97911/250000)⟩, ⟨areaIndex (2,4,8), true, (196961/500000)⟩, ⟨areaIndex (2,4,5), true, (98103/250000)⟩, ⟨areaIndex (2,3,7), false, (123951/250000)⟩, ⟨areaIndex (3,5,6), false, (484521/1000000)⟩, ⟨areaIndex (0,4,9), true, (330949/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 5, [9, 190, 214, 198, 158], ⟨areaIndex (0,2,5), true, (41027/200000)⟩⟩, ⟨.polynomial 73, [31, 20, 16, 191, 160], ⟨areaIndex (2,1,6), true, (29479/250000)⟩⟩, ⟨.polynomial 63, [200, 28, 17, 13, 7], ⟨areaIndex (2,5,6), true, (43913/250000)⟩⟩, ⟨.polynomial 64, [201, 190, 198, 0, 157], ⟨areaIndex (2,3,6), true, (96359/1000000)⟩⟩, ⟨.polynomial 65, [77, 181, 212, 61, 10], ⟨areaIndex (0,3,8), true, (29811/250000)⟩⟩, ⟨.polynomial 10, [203, 188, 200, 36, 165], ⟨areaIndex (3,5,8), true, (951/8000)⟩⟩, ⟨.polynomial 74, [36, 189, 201, 190, 166], ⟨areaIndex (3,1,8), true, (22529/200000)⟩⟩, ⟨.polynomial 16, [80, 174, 30, 187, 13], ⟨areaIndex (0,5,7), true, (29497/200000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (0,5,7), true, (29497/200000)⟩, ⟨areaIndex (3,1,8), true, (22529/200000)⟩, ⟨areaIndex (3,5,8), true, (951/8000)⟩, ⟨areaIndex (0,3,8), true, (29811/250000)⟩, ⟨areaIndex (2,3,6), true, (96359/1000000)⟩, ⟨areaIndex (2,5,6), true, (43913/250000)⟩, ⟨areaIndex (2,1,6), true, (29479/250000)⟩, ⟨areaIndex (0,2,5), true, (41027/200000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 20, [206, 175, 5, 188, 14], ⟨areaIndex (2,5,7), true, (83461/500000)⟩⟩, ⟨.polynomial 21, [0, 3, 197, 189, 168], ⟨areaIndex (5,7,8), true, (56033/500000)⟩⟩, ⟨.polynomial 26, [218, 198, 187, 9, 5, 7, 169], ⟨areaIndex (0,6,8), true, (69433/500000)⟩⟩, ⟨.polynomial 67, [15, 188, 184, 7, 14, 12, 165], ⟨areaIndex (3,4,6), true, (207997/1000000)⟩⟩, ⟨.polynomial 75, [21, 183, 42, 216, 226, 57, 24], ⟨areaIndex (0,3,1), true, (215229/1000000)⟩⟩, ⟨.polynomial 33, [12, 33, 201, 217, 54, 187, 174], ⟨areaIndex (2,4,7), true, (68769/500000)⟩⟩, ⟨.polynomial 68, [228, 34, 16, 218, 55, 185, 26], ⟨areaIndex (0,1,8), true, (230091/1000000)⟩⟩, ⟨.polynomial 34, [213, 35, 9, 1, 210, 189, 169], ⟨areaIndex (3,4,7), true, (337/2500)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (3,4,7), true, (337/2500)⟩, ⟨areaIndex (0,1,8), true, (230091/1000000)⟩, ⟨areaIndex (2,4,7), true, (68769/500000)⟩, ⟨areaIndex (0,3,1), true, (215229/1000000)⟩, ⟨areaIndex (3,4,6), true, (207997/1000000)⟩, ⟨areaIndex (0,6,8), true, (69433/500000)⟩, ⟨areaIndex (5,7,8), true, (56033/500000)⟩, ⟨areaIndex (2,5,7), true, (83461/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 70, [229, 224, 12], ⟨areaIndex (0,2,3), true, (282359/1000000)⟩⟩, ⟨.polynomial 38, [230, 6, 204], ⟨areaIndex (0,2,8), true, (162433/500000)⟩⟩, ⟨.polynomial 39, [222, 10, 192], ⟨areaIndex (0,4,5), true, (66697/200000)⟩⟩, ⟨.polynomial 42, [15, 211, 7], ⟨areaIndex (2,3,4), true, (99339/250000)⟩⟩, ⟨.polynomial 43, [179, 16, 17], ⟨areaIndex (3,5,6), false, (240489/500000)⟩⟩, ⟨.polynomial 44, [180, 12, 201], ⟨areaIndex (2,3,7), false, (493067/1000000)⟩⟩, ⟨.polynomial 47, [20, 209, 50], ⟨areaIndex (2,1,8), true, (197547/500000)⟩⟩, ⟨.polynomial 48, [190, 13, 47], ⟨areaIndex (5,6,8), true, (380717/1000000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (5,6,8), true, (380717/1000000)⟩, ⟨areaIndex (2,1,8), true, (197547/500000)⟩, ⟨areaIndex (2,3,7), false, (493067/1000000)⟩, ⟨areaIndex (3,5,6), false, (240489/500000)⟩, ⟨areaIndex (2,3,4), true, (99339/250000)⟩, ⟨areaIndex (0,4,5), true, (66697/200000)⟩, ⟨areaIndex (0,2,8), true, (162433/500000)⟩, ⟨areaIndex (0,2,3), true, (282359/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 50, [32, 186], ⟨areaIndex (0,5,1), true, (109837/1000000)⟩⟩, ⟨.polynomial 51, [25, 4], ⟨areaIndex (3,4,5), true, (156769/1000000)⟩⟩, ⟨.polynomial 72, [6], ⟨areaIndex (2,3,1), true, (99339/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [192, 23, 235, 240, 231, 13, 11], ⟨areaIndex (4,6,7), true, (55763/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,8, true⟩, [193, 24, 236, 241, 13, 5, 21], ⟨areaIndex (1,6,8), true, (49841/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [191, 203, 21, 233, 12, 9, 227], ⟨areaIndex (2,3,7), true, (362421/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [192, 204, 22, 234, 243, 222, 27], ⟨areaIndex (2,6,7), true, (5207/50000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,6, true⟩, [193, 205, 23, 235, 239, 19, 32], ⟨areaIndex (3,6,7), true, (5969/40000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (3,6,7), true, (5969/40000)⟩, ⟨areaIndex (2,6,7), true, (5207/50000)⟩, ⟨areaIndex (2,3,7), true, (362421/1000000)⟩, ⟨areaIndex (1,6,8), true, (49841/250000)⟩, ⟨areaIndex (4,6,7), true, (55763/500000)⟩, ⟨areaIndex (2,3,1), true, (99339/250000)⟩, ⟨areaIndex (3,4,5), true, (156769/1000000)⟩, ⟨areaIndex (0,5,1), true, (109837/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [194, 206, 24, 236, 21, 54, 8], ⟨areaIndex (6,7,8), true, (186223/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [193, 21, 225, 29, 32, 106, 14], ⟨areaIndex (0,5,6), true, (266021/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 2,1, true⟩, [193, 35, 31, 30, 7, 224], ⟨areaIndex (2,1,6), true, (3121/25000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 4,8, true⟩, [194, 36, 32, 31, 38, 218, 208], ⟨areaIndex (4,6,8), true, (55999/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 4,8, true⟩, [195, 216, 27, 6, 39, 219, 209], ⟨areaIndex (4,7,8), true, (65083/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 2,5, true⟩, [15, 5, 6, 33, 235, 28], ⟨areaIndex (2,5,6), true, (179199/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [195, 212, 29, 24, 249, 45, 239], ⟨areaIndex (0,7,9), true, (150563/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,1, true⟩, [194, 3, 226, 231, 253, 47, 24], ⟨areaIndex (0,1,6), true, (3669/25000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (0,1,6), true, (3669/25000)⟩, ⟨areaIndex (0,7,9), true, (150563/1000000)⟩, ⟨areaIndex (2,5,6), true, (179199/1000000)⟩, ⟨areaIndex (4,7,8), true, (65083/500000)⟩, ⟨areaIndex (4,6,8), true, (55999/250000)⟩, ⟨areaIndex (2,1,6), true, (3121/25000)⟩, ⟨areaIndex (0,5,6), true, (266021/1000000)⟩, ⟨areaIndex (6,7,8), true, (186223/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,8,5), 6, 2,3, false⟩, [194, 16, 227, 2, 238, 235], ⟨areaIndex (2,3,6), true, (6047/62500)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 4,5, true⟩, [195, 17, 228, 3, 198, 139], ⟨areaIndex (4,5,6), false, (16231/31250)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 5,8, false⟩, [196, 18, 229, 4, 196], ⟨areaIndex (5,6,8), false, (567131/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 2,4, true⟩, [22, 210, 11, 223, 23, 200, 235], ⟨areaIndex (2,4,7), false, (82089/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 2,5, true⟩, [23, 211, 12, 224, 242, 6], ⟨areaIndex (2,5,7), true, (84419/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 2,1, true⟩, [24, 212, 13, 225, 18, 235, 10], ⟨areaIndex (2,1,7), true, (216741/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [4, 213, 18, 220, 54, 21, 6], ⟨areaIndex (0,1,7), true, (393/2500)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,2, false⟩, [4, 14, 37, 214, 46, 260, 29], ⟨areaIndex (0,2,7), true, (83921/500000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (0,2,7), true, (83921/500000)⟩, ⟨areaIndex (0,1,7), true, (393/2500)⟩, ⟨areaIndex (2,1,7), true, (216741/1000000)⟩, ⟨areaIndex (2,5,7), true, (84419/500000)⟩, ⟨areaIndex (2,4,7), false, (82089/250000)⟩, ⟨areaIndex (5,6,8), false, (567131/1000000)⟩, ⟨areaIndex (4,5,6), false, (16231/31250)⟩, ⟨areaIndex (2,3,6), true, (6047/62500)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 54, [261, 256, 7], ⟨areaIndex (0,2,3), true, (4418/15625)⟩⟩, ⟨.polynomial 55, [253, 2, 220], ⟨areaIndex (0,4,1), true, (429/1250)⟩⟩, ⟨.polynomial 56, [254, 11, 219], ⟨areaIndex (0,4,9), true, (336563/1000000)⟩⟩, ⟨.polynomial 1, [210, 10, 13], ⟨areaIndex (3,5,6), false, (238519/500000)⟩⟩, ⟨.polynomial 57, [211, 7, 232], ⟨areaIndex (2,3,7), false, (491151/1000000)⟩⟩, ⟨.polynomial 58, [39, 8, 227], ⟨areaIndex (2,4,5), true, (24961/62500)⟩⟩, ⟨.polynomial 59, [246, 241, 18], ⟨areaIndex (2,4,8), true, (102499/250000)⟩⟩, ⟨.polynomial 60, [20, 242, 26], ⟨areaIndex (2,1,8), true, (104301/250000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (2,1,8), true, (104301/250000)⟩, ⟨areaIndex (2,4,8), true, (102499/250000)⟩, ⟨areaIndex (2,4,5), true, (24961/62500)⟩, ⟨areaIndex (2,3,7), false, (491151/1000000)⟩, ⟨areaIndex (3,5,6), false, (238519/500000)⟩, ⟨areaIndex (0,4,9), true, (336563/1000000)⟩, ⟨areaIndex (0,4,1), true, (429/1250)⟩, ⟨areaIndex (0,2,3), true, (4418/15625)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 61, [236, 24, 223], ⟨areaIndex (3,5,6), true, (13409/40000)⟩⟩, ⟨.polynomial 62, [231, 29, 224], ⟨areaIndex (4,5,6), true, (148763/500000)⟩⟩, ⟨.polynomial 5, [9, 248, 272, 256, 216], ⟨areaIndex (0,2,5), true, (205419/1000000)⟩⟩, ⟨.polynomial 76, [10, 21, 0, 18, 218], ⟨areaIndex (0,2,6), true, (23421/250000)⟩⟩, ⟨.polynomial 63, [258, 29, 19, 15, 7], ⟨areaIndex (2,5,6), true, (18041/100000)⟩⟩, ⟨.polynomial 64, [259, 248, 256, 0, 215], ⟨areaIndex (2,3,6), true, (96887/1000000)⟩⟩, ⟨.polynomial 77, [35, 31, 0, 16, 9], ⟨areaIndex (2,1,6), true, (127007/1000000)⟩⟩, ⟨.polynomial 78, [50, 1, 271, 36, 228], ⟨areaIndex (3,1,6), true, (66689/500000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (3,1,6), true, (66689/500000)⟩, ⟨areaIndex (2,1,6), true, (127007/1000000)⟩, ⟨areaIndex (2,3,6), true, (96887/1000000)⟩, ⟨areaIndex (2,5,6), true, (18041/100000)⟩, ⟨areaIndex (0,2,6), true, (23421/250000)⟩, ⟨areaIndex (0,2,5), true, (205419/1000000)⟩, ⟨areaIndex (4,5,6), true, (148763/500000)⟩, ⟨areaIndex (3,5,6), true, (13409/40000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 65, [137, 241, 272, 58, 12], ⟨areaIndex (0,3,8), true, (60739/500000)⟩⟩, ⟨.polynomial 10, [263, 248, 260, 39, 225], ⟨areaIndex (3,5,8), true, (59941/500000)⟩⟩, ⟨.polynomial 79, [248, 243, 0, 2, 14], ⟨areaIndex (3,1,8), true, (5813/50000)⟩⟩, ⟨.polynomial 16, [140, 234, 33, 247, 15], ⟨areaIndex (0,5,7), true, (37541/250000)⟩⟩, ⟨.polynomial 20, [266, 235, 7, 248, 16], ⟨areaIndex (2,5,7), true, (42617/250000)⟩⟩, ⟨.polynomial 21, [0, 3, 257, 249, 228], ⟨areaIndex (5,7,8), true, (56427/500000)⟩⟩, ⟨.polynomial 26, [278, 258, 247, 11, 5, 9, 229], ⟨areaIndex (0,6,8), true, (14019/100000)⟩⟩, ⟨.polynomial 67, [17, 248, 244, 9, 16, 14, 225], ⟨areaIndex (3,4,6), true, (109369/500000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (3,4,6), true, (109369/500000)⟩, ⟨areaIndex (0,6,8), true, (14019/100000)⟩, ⟨areaIndex (5,7,8), true, (56427/500000)⟩, ⟨areaIndex (2,5,7), true, (42617/250000)⟩, ⟨areaIndex (0,5,7), true, (37541/250000)⟩, ⟨areaIndex (3,1,8), true, (5813/50000)⟩, ⟨areaIndex (3,5,8), true, (59941/500000)⟩, ⟨areaIndex (0,3,8), true, (60739/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 75, [23, 243, 45, 276, 286, 56, 28], ⟨areaIndex (0,3,1), true, (46161/200000)⟩⟩, ⟨.polynomial 33, [14, 36, 261, 277, 55, 247, 234], ⟨areaIndex (2,4,7), true, (34653/250000)⟩⟩, ⟨.polynomial 68, [288, 37, 18, 278, 56, 245, 30], ⟨areaIndex (0,1,8), true, (123521/500000)⟩⟩, ⟨.polynomial 34, [273, 38, 9, 1, 270, 249, 229], ⟨areaIndex (3,4,7), true, (13773/100000)⟩⟩, ⟨.polynomial 70, [16, 284, 14], ⟨areaIndex (0,2,3), true, (283571/1000000)⟩⟩, ⟨.polynomial 38, [17, 6, 264], ⟨areaIndex (0,2,8), true, (163437/500000)⟩⟩, ⟨.polynomial 39, [282, 10, 252], ⟨areaIndex (0,4,5), true, (84041/250000)⟩⟩, ⟨.polynomial 42, [17, 271, 7], ⟨areaIndex (2,3,4), true, (3269/8000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (2,3,4), true, (3269/8000)⟩, ⟨areaIndex (0,4,5), true, (84041/250000)⟩, ⟨areaIndex (0,2,8), true, (163437/500000)⟩, ⟨areaIndex (0,2,3), true, (283571/1000000)⟩, ⟨areaIndex (3,4,7), true, (13773/100000)⟩, ⟨areaIndex (0,1,8), true, (123521/500000)⟩, ⟨areaIndex (2,4,7), true, (34653/250000)⟩, ⟨areaIndex (0,3,1), true, (46161/200000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 43, [239, 18, 19], ⟨areaIndex (3,5,6), false, (118923/250000)⟩⟩, ⟨.polynomial 44, [240, 12, 261], ⟨areaIndex (2,3,7), false, (489521/1000000)⟩⟩, ⟨.polynomial 80, [27, 236, 180], ⟨areaIndex (2,4,5), false, (339167/500000)⟩⟩, ⟨.polynomial 47, [20, 270, 54], ⟨areaIndex (2,1,8), true, (419371/1000000)⟩⟩, ⟨.polynomial 48, [251, 14, 51], ⟨areaIndex (5,6,8), true, (392077/1000000)⟩⟩, ⟨.polynomial 50, [35, 247], ⟨areaIndex (0,5,1), true, (27929/250000)⟩⟩, ⟨.polynomial 51, [28, 5], ⟨areaIndex (3,4,5), true, (159177/1000000)⟩⟩, ⟨.polynomial 72, [7], ⟨areaIndex (2,3,1), true, (3269/8000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (2,3,1), true, (3269/8000)⟩, ⟨areaIndex (3,4,5), true, (159177/1000000)⟩, ⟨areaIndex (0,5,1), true, (27929/250000)⟩, ⟨areaIndex (5,6,8), true, (392077/1000000)⟩, ⟨areaIndex (2,1,8), true, (419371/1000000)⟩, ⟨areaIndex (2,4,5), false, (339167/500000)⟩, ⟨areaIndex (2,3,7), false, (489521/1000000)⟩, ⟨areaIndex (3,5,6), false, (118923/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [253, 26, 296, 28, 292, 14, 12], ⟨areaIndex (4,6,7), true, (14057/125000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,8, true⟩, [254, 27, 297, 29, 14, 5, 22], ⟨areaIndex (1,6,8), true, (210537/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [252, 264, 22, 294, 13, 10, 288], ⟨areaIndex (2,3,7), true, (73221/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [253, 265, 23, 295, 31, 283, 30], ⟨areaIndex (2,6,7), true, (104873/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,6, true⟩, [254, 266, 24, 296, 300, 20, 35], ⟨areaIndex (3,6,7), true, (153011/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [255, 267, 25, 297, 22, 57, 8], ⟨areaIndex (6,7,8), true, (96189/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [254, 22, 286, 32, 35, 167, 15], ⟨areaIndex (0,5,6), true, (266719/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 4,8, true⟩, [254, 38, 34, 33, 40, 278, 268], ⟨areaIndex (4,6,8), true, (58531/250000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (4,6,8), true, (58531/250000)⟩, ⟨areaIndex (0,5,6), true, (266719/1000000)⟩, ⟨areaIndex (6,7,8), true, (96189/500000)⟩, ⟨areaIndex (3,6,7), true, (153011/1000000)⟩, ⟨areaIndex (2,6,7), true, (104873/1000000)⟩, ⟨areaIndex (2,3,7), true, (73221/200000)⟩, ⟨areaIndex (1,6,8), true, (210537/1000000)⟩, ⟨areaIndex (4,6,7), true, (14057/125000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 2,8, true⟩, [255, 276, 27, 5, 291, 250], ⟨areaIndex (2,7,8), false, (524597/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 4,8, true⟩, [256, 277, 28, 6, 42, 280, 270], ⟨areaIndex (4,7,8), true, (132151/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 2,5, true⟩, [16, 5, 6, 36, 296, 29], ⟨areaIndex (2,5,6), true, (182419/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 2,1, true⟩, [17, 6, 7, 37, 11, 53], ⟨areaIndex (2,1,6), true, (130439/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [17, 274, 31, 26, 311, 49, 301], ⟨areaIndex (0,7,9), true, (4819/31250)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,1, true⟩, [256, 5, 288, 293, 315, 51, 26], ⟨areaIndex (0,1,6), true, (74981/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 2,3, false⟩, [256, 17, 289, 3, 300, 297], ⟨areaIndex (2,3,6), true, (97109/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 4,5, true⟩, [257, 18, 290, 4, 20, 201], ⟨areaIndex (4,5,6), false, (254931/500000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (4,5,6), false, (254931/500000)⟩, ⟨areaIndex (2,3,6), true, (97109/1000000)⟩, ⟨areaIndex (0,1,6), true, (74981/500000)⟩, ⟨areaIndex (0,7,9), true, (4819/31250)⟩, ⟨areaIndex (2,1,6), true, (130439/1000000)⟩, ⟨areaIndex (2,5,6), true, (182419/1000000)⟩, ⟨areaIndex (4,7,8), true, (132151/1000000)⟩, ⟨areaIndex (2,7,8), false, (524597/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,8,5), 6, 5,8, false⟩, [258, 19, 291, 5, 258], ⟨areaIndex (5,6,8), false, (563911/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,2, false⟩, [8, 11, 292, 13, 57, 27], ⟨areaIndex (0,2,6), true, (951/10000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 2,4, true⟩, [25, 273, 13, 286, 26, 23, 298], ⟨areaIndex (2,4,7), false, (31503/100000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 2,5, true⟩, [26, 274, 14, 287, 305, 8], ⟨areaIndex (2,5,7), true, (171343/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 2,1, true⟩, [27, 275, 15, 288, 20, 298, 8], ⟨areaIndex (2,1,7), true, (8947/40000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [5, 276, 20, 283, 59, 23, 7], ⟨areaIndex (0,1,7), true, (32183/200000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,2, false⟩, [5, 16, 40, 277, 51, 4, 32], ⟨areaIndex (0,2,7), true, (170959/1000000)⟩⟩, ⟨.polynomial 54, [5, 319, 8], ⟨areaIndex (0,2,3), true, (285209/1000000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (0,2,3), true, (285209/1000000)⟩, ⟨areaIndex (0,2,7), true, (170959/1000000)⟩, ⟨areaIndex (0,1,7), true, (32183/200000)⟩, ⟨areaIndex (2,1,7), true, (8947/40000)⟩, ⟨areaIndex (2,5,7), true, (171343/1000000)⟩, ⟨areaIndex (2,4,7), false, (31503/100000)⟩, ⟨areaIndex (0,2,6), true, (951/10000)⟩, ⟨areaIndex (5,6,8), false, (563911/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 81, [6, 41, 299], ⟨areaIndex (0,2,8), true, (32829/100000)⟩⟩, ⟨.polynomial 55, [317, 3, 284], ⟨areaIndex (0,4,1), true, (69383/200000)⟩⟩, ⟨.polynomial 56, [318, 13, 283], ⟨areaIndex (0,4,9), true, (21263/62500)⟩⟩, ⟨.polynomial 1, [274, 12, 16], ⟨areaIndex (3,5,6), false, (473461/1000000)⟩⟩, ⟨.polynomial 57, [275, 8, 296], ⟨areaIndex (2,3,7), false, (244323/500000)⟩⟩, ⟨.polynomial 58, [43, 9, 291], ⟨areaIndex (2,4,5), true, (80591/200000)⟩⟩, ⟨.polynomial 59, [310, 305, 22], ⟨areaIndex (2,4,8), true, (105031/250000)⟩⟩, ⟨.polynomial 60, [19, 306, 29], ⟨areaIndex (2,1,8), true, (54247/125000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (2,1,8), true, (54247/125000)⟩, ⟨areaIndex (2,4,8), true, (105031/250000)⟩, ⟨areaIndex (2,4,5), true, (80591/200000)⟩, ⟨areaIndex (2,3,7), false, (244323/500000)⟩, ⟨areaIndex (3,5,6), false, (473461/1000000)⟩, ⟨areaIndex (0,4,9), true, (21263/62500)⟩, ⟨areaIndex (0,4,1), true, (69383/200000)⟩, ⟨areaIndex (0,2,8), true, (32829/100000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 61, [300, 27, 287], ⟨areaIndex (3,5,6), true, (339011/1000000)⟩⟩, ⟨.polynomial 62, [295, 32, 288], ⟨areaIndex (4,5,6), true, (37307/125000)⟩⟩, ⟨.polynomial 5, [10, 312, 336, 320, 280], ⟨areaIndex (0,2,5), true, (103177/500000)⟩⟩, ⟨.polynomial 82, [12, 310, 10, 31, 26], ⟨areaIndex (0,2,6), true, (1499/15625)⟩⟩, ⟨.polynomial 63, [322, 32, 21, 16, 7], ⟨areaIndex (2,5,6), true, (182997/1000000)⟩⟩, ⟨.polynomial 64, [323, 312, 320, 0, 279], ⟨areaIndex (2,3,6), true, (97173/1000000)⟩⟩, ⟨.polynomial 77, [38, 34, 0, 17, 9], ⟨areaIndex (2,1,6), true, (132179/1000000)⟩⟩, ⟨.polynomial 78, [54, 1, 335, 39, 292], ⟨areaIndex (3,1,6), true, (13943/100000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (3,1,6), true, (13943/100000)⟩, ⟨areaIndex (2,1,6), true, (132179/1000000)⟩, ⟨areaIndex (2,3,6), true, (97173/1000000)⟩, ⟨areaIndex (2,5,6), true, (182997/1000000)⟩, ⟨areaIndex (0,2,6), true, (1499/15625)⟩, ⟨areaIndex (0,2,5), true, (103177/500000)⟩, ⟨areaIndex (4,5,6), true, (37307/125000)⟩, ⟨areaIndex (3,5,6), true, (339011/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 65, [201, 305, 336, 62, 12], ⟨areaIndex (0,3,8), true, (122593/1000000)⟩⟩, ⟨.polynomial 10, [327, 312, 324, 42, 289], ⟨areaIndex (3,5,8), true, (60111/500000)⟩⟩, ⟨.polynomial 79, [312, 307, 0, 2, 14], ⟨areaIndex (3,1,8), true, (118771/1000000)⟩⟩, ⟨.polynomial 16, [204, 298, 36, 311, 15], ⟨areaIndex (0,5,7), true, (37859/250000)⟩⟩, ⟨.polynomial 20, [330, 299, 7, 312, 16], ⟨areaIndex (2,5,7), true, (21533/125000)⟩⟩, ⟨.polynomial 21, [0, 3, 321, 313, 292], ⟨areaIndex (5,7,8), true, (56609/500000)⟩⟩, ⟨.polynomial 26, [342, 322, 311, 11, 5, 9, 293], ⟨areaIndex (0,6,8), true, (70497/500000)⟩⟩, ⟨.polynomial 67, [17, 312, 308, 9, 16, 14, 289], ⟨areaIndex (3,4,6), true, (112553/500000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (3,4,6), true, (112553/500000)⟩, ⟨areaIndex (0,6,8), true, (70497/500000)⟩, ⟨areaIndex (5,7,8), true, (56609/500000)⟩, ⟨areaIndex (2,5,7), true, (21533/125000)⟩, ⟨areaIndex (0,5,7), true, (37859/250000)⟩, ⟨areaIndex (3,1,8), true, (118771/1000000)⟩, ⟨areaIndex (3,5,8), true, (60111/500000)⟩, ⟨areaIndex (0,3,8), true, (122593/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 75, [24, 307, 48, 340, 350, 60, 29], ⟨areaIndex (0,3,1), true, (49097/200000)⟩⟩, ⟨.polynomial 33, [14, 39, 325, 341, 24, 311, 298], ⟨areaIndex (2,4,7), true, (69791/500000)⟩⟩, ⟨.polynomial 68, [352, 40, 18, 342, 25, 309, 31], ⟨areaIndex (0,1,8), true, (6601/25000)⟩⟩, ⟨.polynomial 34, [337, 41, 9, 1, 334, 313, 293], ⟨areaIndex (3,4,7), true, (69783/500000)⟩⟩, ⟨.polynomial 70, [16, 348, 14], ⟨areaIndex (0,2,3), true, (286109/1000000)⟩⟩, ⟨.polynomial 38, [17, 6, 328], ⟨areaIndex (0,2,8), true, (32993/100000)⟩⟩, ⟨.polynomial 39, [346, 10, 316], ⟨areaIndex (0,4,5), true, (84359/250000)⟩⟩, ⟨.polynomial 42, [17, 335, 7], ⟨areaIndex (2,3,4), true, (415279/1000000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (2,3,4), true, (415279/1000000)⟩, ⟨areaIndex (0,4,5), true, (84359/250000)⟩, ⟨areaIndex (0,2,8), true, (32993/100000)⟩, ⟨areaIndex (0,2,3), true, (286109/1000000)⟩, ⟨areaIndex (3,4,7), true, (69783/500000)⟩, ⟨areaIndex (0,1,8), true, (6601/25000)⟩, ⟨areaIndex (2,4,7), true, (69791/500000)⟩, ⟨areaIndex (0,3,1), true, (49097/200000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 43, [303, 18, 19], ⟨areaIndex (3,5,6), false, (472819/1000000)⟩⟩, ⟨.polynomial 44, [304, 12, 325], ⟨areaIndex (2,3,7), false, (19509/40000)⟩⟩, ⟨.polynomial 80, [27, 300, 244], ⟨areaIndex (2,4,5), false, (334103/500000)⟩⟩, ⟨.polynomial 47, [20, 334, 57], ⟨areaIndex (2,1,8), true, (108929/250000)⟩⟩, ⟨.polynomial 48, [315, 14, 54], ⟨areaIndex (5,6,8), true, (99649/250000)⟩⟩, ⟨.polynomial 50, [35, 311], ⟨areaIndex (0,5,1), true, (4517/40000)⟩⟩, ⟨.polynomial 51, [28, 5], ⟨areaIndex (3,4,5), true, (160513/1000000)⟩⟩, ⟨.polynomial 72, [7], ⟨areaIndex (2,3,1), true, (415279/1000000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (2,3,1), true, (415279/1000000)⟩, ⟨areaIndex (3,4,5), true, (160513/1000000)⟩, ⟨areaIndex (0,5,1), true, (4517/40000)⟩, ⟨areaIndex (5,6,8), true, (99649/250000)⟩, ⟨areaIndex (2,1,8), true, (108929/250000)⟩, ⟨areaIndex (2,4,5), false, (334103/500000)⟩, ⟨areaIndex (2,3,7), false, (19509/40000)⟩, ⟨areaIndex (3,5,6), false, (472819/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [317, 26, 360, 28, 356, 14, 12], ⟨areaIndex (4,6,7), true, (113303/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,8, true⟩, [318, 27, 361, 29, 14, 5, 22], ⟨areaIndex (1,6,8), true, (219351/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [316, 328, 22, 358, 13, 10, 352], ⟨areaIndex (2,3,7), true, (184717/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [317, 329, 23, 359, 31, 347, 30], ⟨areaIndex (2,6,7), true, (4221/40000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,6, true⟩, [318, 330, 24, 360, 364, 20, 35], ⟨areaIndex (3,6,7), true, (155151/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [319, 331, 25, 361, 22, 61, 8], ⟨areaIndex (6,7,8), true, (196153/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [318, 22, 350, 32, 35, 231, 15], ⟨areaIndex (0,5,6), true, (267629/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 4,8, true⟩, [318, 38, 34, 33, 40, 342, 332], ⟨areaIndex (4,6,8), true, (120139/500000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (4,6,8), true, (120139/500000)⟩, ⟨areaIndex (0,5,6), true, (267629/1000000)⟩, ⟨areaIndex (6,7,8), true, (196153/1000000)⟩, ⟨areaIndex (3,6,7), true, (155151/1000000)⟩, ⟨areaIndex (2,6,7), true, (4221/40000)⟩, ⟨areaIndex (2,3,7), true, (184717/500000)⟩, ⟨areaIndex (1,6,8), true, (219351/1000000)⟩, ⟨areaIndex (4,6,7), true, (113303/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 2,8, true⟩, [319, 340, 27, 5, 355, 314], ⟨areaIndex (2,7,8), false, (261187/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 4,8, true⟩, [320, 341, 28, 6, 42, 344, 334], ⟨areaIndex (4,7,8), true, (66701/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 2,5, true⟩, [16, 5, 6, 36, 360, 29], ⟨areaIndex (2,5,6), true, (46119/250000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 2,1, true⟩, [17, 6, 7, 37, 11, 54], ⟨areaIndex (2,1,6), true, (67207/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [17, 338, 31, 26, 375, 49, 365], ⟨areaIndex (0,7,9), true, (15673/100000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,1, true⟩, [320, 5, 352, 357, 379, 51, 26], ⟨areaIndex (0,1,6), true, (1911/12500)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 2,3, false⟩, [320, 17, 353, 3, 364, 361], ⟨areaIndex (2,3,6), true, (97337/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 4,5, true⟩, [321, 18, 354, 4, 20, 265], ⟨areaIndex (4,5,6), false, (50203/100000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (4,5,6), false, (50203/100000)⟩, ⟨areaIndex (2,3,6), true, (97337/1000000)⟩, ⟨areaIndex (0,1,6), true, (1911/12500)⟩, ⟨areaIndex (0,7,9), true, (15673/100000)⟩, ⟨areaIndex (2,1,6), true, (67207/500000)⟩, ⟨areaIndex (2,5,6), true, (46119/250000)⟩, ⟨areaIndex (4,7,8), true, (66701/500000)⟩, ⟨areaIndex (2,7,8), false, (261187/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(2,8,5), 6, 5,8, false⟩, [322, 19, 355, 5, 322], ⟨areaIndex (5,6,8), false, (280927/500000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,2, false⟩, [8, 11, 356, 13, 58, 27], ⟨areaIndex (0,2,6), true, (19417/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 2,4, true⟩, [25, 337, 13, 350, 26, 23, 362], ⟨areaIndex (2,4,7), false, (305369/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 2,5, true⟩, [26, 338, 14, 351, 369, 8], ⟨areaIndex (2,5,7), true, (172789/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 2,1, true⟩, [27, 339, 15, 352, 20, 362, 8], ⟨areaIndex (2,1,7), true, (113993/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [5, 340, 20, 347, 59, 23, 7], ⟨areaIndex (0,1,7), true, (20459/125000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,2, false⟩, [5, 16, 40, 341, 51, 4, 32], ⟨areaIndex (0,2,7), true, (86887/500000)⟩⟩, ⟨.polynomial 54, [5, 383, 8], ⟨areaIndex (0,2,3), true, (143711/500000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (0,2,3), true, (143711/500000)⟩, ⟨areaIndex (0,2,7), true, (86887/500000)⟩, ⟨areaIndex (0,1,7), true, (20459/125000)⟩, ⟨areaIndex (2,1,7), true, (113993/500000)⟩, ⟨areaIndex (2,5,7), true, (172789/1000000)⟩, ⟨areaIndex (2,4,7), false, (305369/1000000)⟩, ⟨areaIndex (0,2,6), true, (19417/200000)⟩, ⟨areaIndex (5,6,8), false, (280927/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 81, [6, 41, 363], ⟨areaIndex (0,2,8), true, (331079/1000000)⟩⟩, ⟨.polynomial 55, [381, 3, 348], ⟨areaIndex (0,4,1), true, (43709/125000)⟩⟩, ⟨.polynomial 56, [382, 13, 347], ⟨areaIndex (0,4,9), true, (34273/100000)⟩⟩, ⟨.polynomial 1, [338, 12, 16], ⟨areaIndex (3,5,6), false, (58897/125000)⟩⟩, ⟨.polynomial 57, [339, 8, 360], ⟨areaIndex (2,3,7), false, (609/1250)⟩⟩, ⟨.polynomial 58, [43, 9, 355], ⟨areaIndex (2,4,5), true, (405371/1000000)⟩⟩, ⟨.polynomial 59, [374, 369, 22], ⟨areaIndex (2,4,8), true, (213139/500000)⟩⟩, ⟨.polynomial 60, [19, 370, 29], ⟨areaIndex (2,1,8), true, (89353/200000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (2,1,8), true, (89353/200000)⟩, ⟨areaIndex (2,4,8), true, (213139/500000)⟩, ⟨areaIndex (2,4,5), true, (405371/1000000)⟩, ⟨areaIndex (2,3,7), false, (609/1250)⟩, ⟨areaIndex (3,5,6), false, (58897/125000)⟩, ⟨areaIndex (0,4,9), true, (34273/100000)⟩, ⟨areaIndex (0,4,1), true, (43709/125000)⟩, ⟨areaIndex (0,2,8), true, (331079/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 61, [364, 27, 351], ⟨areaIndex (3,5,6), true, (341151/1000000)⟩⟩, ⟨.polynomial 62, [359, 32, 352], ⟨areaIndex (4,5,6), true, (299303/1000000)⟩⟩, ⟨.polynomial 5, [10, 376, 400, 384, 344], ⟨areaIndex (0,2,5), true, (51799/250000)⟩⟩, ⟨.polynomial 82, [12, 374, 10, 31, 26], ⟨areaIndex (0,2,6), true, (48909/500000)⟩⟩, ⟨.polynomial 63, [386, 32, 21, 16, 7], ⟨areaIndex (2,5,6), true, (92419/500000)⟩⟩, ⟨.polynomial 64, [387, 376, 384, 0, 343], ⟨areaIndex (2,3,6), true, (97377/1000000)⟩⟩, ⟨.polynomial 77, [38, 34, 0, 17, 9], ⟨areaIndex (2,1,6), true, (27103/200000)⟩⟩, ⟨.polynomial 78, [54, 1, 399, 39, 356], ⟨areaIndex (3,1,6), true, (28853/200000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (3,1,6), true, (28853/200000)⟩, ⟨areaIndex (2,1,6), true, (27103/200000)⟩, ⟨areaIndex (2,3,6), true, (97377/1000000)⟩, ⟨areaIndex (2,5,6), true, (92419/500000)⟩, ⟨areaIndex (0,2,6), true, (48909/500000)⟩, ⟨areaIndex (0,2,5), true, (51799/250000)⟩, ⟨areaIndex (4,5,6), true, (299303/1000000)⟩, ⟨areaIndex (3,5,6), true, (341151/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 65, [265, 369, 400, 62, 12], ⟨areaIndex (0,3,8), true, (24651/200000)⟩⟩, ⟨.polynomial 10, [391, 376, 388, 42, 353], ⟨areaIndex (3,5,8), true, (12041/100000)⟩⟩, ⟨.polynomial 79, [376, 371, 0, 2, 14], ⟨areaIndex (3,1,8), true, (60319/500000)⟩⟩, ⟨.polynomial 16, [268, 362, 36, 375, 15], ⟨areaIndex (0,5,7), true, (3047/20000)⟩⟩, ⟨.polynomial 20, [394, 363, 7, 376, 16], ⟨areaIndex (2,5,7), true, (173463/1000000)⟩⟩, ⟨.polynomial 21, [0, 3, 385, 377, 356], ⟨areaIndex (5,7,8), true, (28363/250000)⟩⟩, ⟨.polynomial 26, [406, 386, 375, 11, 5, 9, 357], ⟨areaIndex (0,6,8), true, (3539/25000)⟩⟩, ⟨.polynomial 67, [17, 376, 372, 9, 16, 14, 353], ⟨areaIndex (3,4,6), true, (228969/1000000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (3,4,6), true, (228969/1000000)⟩, ⟨areaIndex (0,6,8), true, (3539/25000)⟩, ⟨areaIndex (5,7,8), true, (28363/250000)⟩, ⟨areaIndex (2,5,7), true, (173463/1000000)⟩, ⟨areaIndex (0,5,7), true, (3047/20000)⟩, ⟨areaIndex (3,1,8), true, (60319/500000)⟩, ⟨areaIndex (3,5,8), true, (12041/100000)⟩, ⟨areaIndex (0,3,8), true, (24651/200000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 75, [24, 371, 48, 404, 414, 60, 29], ⟨areaIndex (0,3,1), true, (4008/15625)⟩⟩, ⟨.polynomial 33, [14, 39, 389, 405, 24, 375, 362], ⟨areaIndex (2,4,7), true, (1403/10000)⟩⟩, ⟨.polynomial 68, [416, 40, 18, 406, 25, 373, 31], ⟨areaIndex (0,1,8), true, (277519/1000000)⟩⟩, ⟨.polynomial 34, [401, 41, 9, 1, 398, 377, 357], ⟨areaIndex (3,4,7), true, (28147/200000)⟩⟩, ⟨.polynomial 70, [16, 412, 14], ⟨areaIndex (0,2,3), true, (57639/200000)⟩⟩, ⟨.polynomial 38, [17, 6, 392], ⟨areaIndex (0,2,8), true, (166189/500000)⟩⟩, ⟨.polynomial 39, [410, 10, 380], ⟨areaIndex (0,4,5), true, (6767/20000)⟩⟩, ⟨.polynomial 42, [17, 399, 7], ⟨areaIndex (2,3,4), true, (209673/500000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (2,3,4), true, (209673/500000)⟩, ⟨areaIndex (0,4,5), true, (6767/20000)⟩, ⟨areaIndex (0,2,8), true, (166189/500000)⟩, ⟨areaIndex (0,2,3), true, (57639/200000)⟩, ⟨areaIndex (3,4,7), true, (28147/200000)⟩, ⟨areaIndex (0,1,8), true, (277519/1000000)⟩, ⟨areaIndex (2,4,7), true, (1403/10000)⟩, ⟨areaIndex (0,3,1), true, (4008/15625)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 43, [367, 18, 19], ⟨areaIndex (3,5,6), false, (235387/500000)⟩⟩, ⟨.polynomial 44, [368, 12, 389], ⟨areaIndex (2,3,7), false, (243263/500000)⟩⟩, ⟨.polynomial 80, [27, 364, 308], ⟨areaIndex (2,4,5), false, (165513/250000)⟩⟩, ⟨.polynomial 47, [20, 398, 57], ⟨areaIndex (2,1,8), true, (223933/500000)⟩⟩, ⟨.polynomial 48, [379, 14, 54], ⟨areaIndex (5,6,8), true, (80521/200000)⟩⟩, ⟨.polynomial 50, [35, 375], ⟨areaIndex (0,5,1), true, (56911/500000)⟩⟩, ⟨.polynomial 51, [28, 5], ⟨areaIndex (3,4,5), true, (80783/500000)⟩⟩, ⟨.polynomial 72, [7], ⟨areaIndex (2,3,1), true, (209673/500000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (2,3,1), true, (209673/500000)⟩, ⟨areaIndex (3,4,5), true, (80783/500000)⟩, ⟨areaIndex (0,5,1), true, (56911/500000)⟩, ⟨areaIndex (5,6,8), true, (80521/200000)⟩, ⟨areaIndex (2,1,8), true, (223933/500000)⟩, ⟨areaIndex (2,4,5), false, (165513/250000)⟩, ⟨areaIndex (2,3,7), false, (243263/500000)⟩, ⟨areaIndex (3,5,6), false, (235387/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [381, 26, 424, 28, 420, 14, 12], ⟨areaIndex (4,6,7), true, (113923/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,8, true⟩, [382, 27, 425, 29, 14, 5, 22], ⟨areaIndex (1,6,8), true, (113051/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [380, 392, 22, 422, 13, 10, 416], ⟨areaIndex (2,3,7), true, (46481/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [381, 393, 23, 423, 31, 411, 30], ⟨areaIndex (2,6,7), true, (106027/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,6, true⟩, [382, 394, 24, 424, 428, 20, 35], ⟨areaIndex (3,6,7), true, (39117/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [383, 395, 25, 425, 22, 61, 8], ⟨areaIndex (6,7,8), true, (9927/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [382, 22, 414, 32, 35, 295, 15], ⟨areaIndex (0,5,6), true, (268403/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 4,8, true⟩, [382, 38, 34, 33, 40, 406, 396], ⟨areaIndex (4,6,8), true, (48799/200000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (4,6,8), true, (48799/200000)⟩, ⟨areaIndex (0,5,6), true, (268403/1000000)⟩, ⟨areaIndex (6,7,8), true, (9927/50000)⟩, ⟨areaIndex (3,6,7), true, (39117/250000)⟩, ⟨areaIndex (2,6,7), true, (106027/1000000)⟩, ⟨areaIndex (2,3,7), true, (46481/125000)⟩, ⟨areaIndex (1,6,8), true, (113051/500000)⟩, ⟨areaIndex (4,6,7), true, (113923/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 2,8, true⟩, [383, 404, 27, 5, 419, 378], ⟨areaIndex (2,7,8), false, (520889/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 4,8, true⟩, [384, 405, 28, 6, 42, 408, 398], ⟨areaIndex (4,7,8), true, (67081/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 2,5, true⟩, [16, 5, 6, 36, 424, 29], ⟨areaIndex (2,5,6), true, (185959/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 2,1, true⟩, [17, 6, 7, 37, 11, 54], ⟨areaIndex (2,1,6), true, (137017/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [17, 402, 31, 26, 439, 49, 429], ⟨areaIndex (0,7,9), true, (158431/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,1, true⟩, [384, 5, 416, 421, 443, 51, 26], ⟨areaIndex (0,1,6), true, (4849/31250)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 2,3, false⟩, [384, 17, 417, 3, 428, 425], ⟨areaIndex (2,3,6), true, (97501/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 4,5, true⟩, [385, 18, 418, 4, 20, 329], ⟨areaIndex (4,5,6), false, (497181/1000000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (4,5,6), false, (497181/1000000)⟩, ⟨areaIndex (2,3,6), true, (97501/1000000)⟩, ⟨areaIndex (0,1,6), true, (4849/31250)⟩, ⟨areaIndex (0,7,9), true, (158431/1000000)⟩, ⟨areaIndex (2,1,6), true, (137017/1000000)⟩, ⟨areaIndex (2,5,6), true, (185959/1000000)⟩, ⟨areaIndex (4,7,8), true, (67081/500000)⟩, ⟨areaIndex (2,7,8), false, (520889/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(2,8,5), 6, 5,8, false⟩, [386, 19, 419, 5, 386], ⟨areaIndex (5,6,8), false, (560371/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,2, false⟩, [8, 11, 420, 13, 58, 27], ⟨areaIndex (0,2,6), true, (98681/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 2,4, true⟩, [25, 401, 13, 414, 26, 23, 426], ⟨areaIndex (2,4,7), false, (299267/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 2,5, true⟩, [26, 402, 14, 415, 433, 8], ⟨areaIndex (2,5,7), true, (173833/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 2,1, true⟩, [27, 403, 15, 416, 20, 426, 8], ⟨areaIndex (2,1,7), true, (115373/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [5, 404, 20, 411, 59, 23, 7], ⟨areaIndex (0,1,7), true, (20709/125000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,2, false⟩, [5, 16, 40, 405, 51, 4, 32], ⟨areaIndex (0,2,7), true, (21989/125000)⟩⟩, ⟨.polynomial 54, [5, 447, 8], ⟨areaIndex (0,2,3), true, (144591/500000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (0,2,3), true, (144591/500000)⟩, ⟨areaIndex (0,2,7), true, (21989/125000)⟩, ⟨areaIndex (0,1,7), true, (20709/125000)⟩, ⟨areaIndex (2,1,7), true, (115373/500000)⟩, ⟨areaIndex (2,5,7), true, (173833/1000000)⟩, ⟨areaIndex (2,4,7), false, (299267/1000000)⟩, ⟨areaIndex (0,2,6), true, (98681/1000000)⟩, ⟨areaIndex (5,6,8), false, (560371/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 81, [6, 41, 427], ⟨areaIndex (0,2,8), true, (333241/1000000)⟩⟩, ⟨.polynomial 55, [445, 3, 412], ⟨areaIndex (0,4,1), true, (43959/125000)⟩⟩, ⟨.polynomial 56, [446, 13, 411], ⟨areaIndex (0,4,9), true, (344431/1000000)⟩⟩, ⟨.polynomial 1, [402, 12, 16], ⟨areaIndex (3,5,6), false, (469529/1000000)⟩⟩, ⟨.polynomial 57, [403, 8, 424], ⟨areaIndex (2,3,7), false, (121539/250000)⟩⟩, ⟨.polynomial 58, [43, 9, 419], ⟨areaIndex (2,4,5), true, (407133/1000000)⟩⟩, ⟨.polynomial 59, [438, 433, 22], ⟨areaIndex (2,4,8), true, (85999/200000)⟩⟩, ⟨.polynomial 60, [19, 434, 29], ⟨areaIndex (2,1,8), true, (456119/1000000)⟩⟩]
def state49 : List Endpoint := [⟨areaIndex (2,1,8), true, (456119/1000000)⟩, ⟨areaIndex (2,4,8), true, (85999/200000)⟩, ⟨areaIndex (2,4,5), true, (407133/1000000)⟩, ⟨areaIndex (2,3,7), false, (121539/250000)⟩, ⟨areaIndex (3,5,6), false, (469529/1000000)⟩, ⟨areaIndex (0,4,9), true, (344431/1000000)⟩, ⟨areaIndex (0,4,1), true, (43959/125000)⟩, ⟨areaIndex (0,2,8), true, (333241/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 61, [428, 27, 415], ⟨areaIndex (3,5,6), true, (85617/250000)⟩⟩, ⟨.polynomial 62, [423, 32, 416], ⟨areaIndex (4,5,6), true, (299923/1000000)⟩⟩, ⟨.polynomial 5, [10, 440, 464, 448, 408], ⟨areaIndex (0,2,5), true, (103933/500000)⟩⟩, ⟨.polynomial 82, [12, 438, 10, 31, 26], ⟨areaIndex (0,2,6), true, (49619/500000)⟩⟩, ⟨.polynomial 63, [450, 32, 21, 16, 7], ⟨areaIndex (2,5,6), true, (186219/1000000)⟩⟩, ⟨.polynomial 64, [451, 440, 448, 0, 407], ⟨areaIndex (2,3,6), true, (9753/100000)⟩⟩, ⟨.polynomial 77, [38, 34, 0, 17, 9], ⟨areaIndex (2,1,6), true, (137747/1000000)⟩⟩, ⟨.polynomial 78, [54, 1, 463, 39, 420], ⟨areaIndex (3,1,6), true, (73853/500000)⟩⟩]
def state50 : List Endpoint := [⟨areaIndex (3,1,6), true, (73853/500000)⟩, ⟨areaIndex (2,1,6), true, (137747/1000000)⟩, ⟨areaIndex (2,3,6), true, (9753/100000)⟩, ⟨areaIndex (2,5,6), true, (186219/1000000)⟩, ⟨areaIndex (0,2,6), true, (49619/500000)⟩, ⟨areaIndex (0,2,5), true, (103933/500000)⟩, ⟨areaIndex (4,5,6), true, (299923/1000000)⟩, ⟨areaIndex (3,5,6), true, (85617/250000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 65, [329, 433, 464, 62, 12], ⟨areaIndex (0,3,8), true, (30931/250000)⟩⟩, ⟨.polynomial 10, [455, 440, 452, 42, 417], ⟨areaIndex (3,5,8), true, (60279/500000)⟩⟩, ⟨.polynomial 79, [440, 435, 0, 2, 14], ⟨areaIndex (3,1,8), true, (12199/100000)⟩⟩, ⟨.polynomial 16, [332, 426, 36, 439, 15], ⟨areaIndex (0,5,7), true, (76519/500000)⟩⟩, ⟨.polynomial 20, [458, 427, 7, 440, 16], ⟨areaIndex (2,5,7), true, (34869/200000)⟩⟩, ⟨.polynomial 21, [0, 3, 449, 441, 420], ⟨areaIndex (5,7,8), true, (28407/250000)⟩⟩, ⟨.polynomial 26, [470, 450, 439, 11, 5, 9, 421], ⟨areaIndex (0,6,8), true, (28397/200000)⟩⟩, ⟨.polynomial 67, [17, 440, 436, 9, 16, 14, 417], ⟨areaIndex (3,4,6), true, (231367/1000000)⟩⟩]
def state51 : List Endpoint := [⟨areaIndex (3,4,6), true, (231367/1000000)⟩, ⟨areaIndex (0,6,8), true, (28397/200000)⟩, ⟨areaIndex (5,7,8), true, (28407/250000)⟩, ⟨areaIndex (2,5,7), true, (34869/200000)⟩, ⟨areaIndex (0,5,7), true, (76519/500000)⟩, ⟨areaIndex (3,1,8), true, (12199/100000)⟩, ⟨areaIndex (3,5,8), true, (60279/500000)⟩, ⟨areaIndex (0,3,8), true, (30931/250000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 75, [24, 435, 48, 468, 478, 60, 29], ⟨areaIndex (0,3,1), true, (65979/250000)⟩⟩, ⟨.polynomial 33, [14, 39, 453, 469, 24, 439, 426], ⟨areaIndex (2,4,7), true, (35203/250000)⟩⟩, ⟨.polynomial 68, [480, 40, 18, 470, 25, 437, 31], ⟨areaIndex (0,1,8), true, (286993/1000000)⟩⟩, ⟨.polynomial 34, [465, 41, 9, 1, 462, 441, 421], ⟨areaIndex (3,4,7), true, (70731/500000)⟩⟩, ⟨.polynomial 70, [16, 476, 14], ⟨areaIndex (0,2,3), true, (36221/125000)⟩⟩, ⟨.polynomial 38, [17, 6, 456], ⟨areaIndex (0,2,8), true, (334223/1000000)⟩⟩, ⟨.polynomial 39, [474, 10, 444], ⟨areaIndex (0,4,5), true, (169519/500000)⟩⟩, ⟨.polynomial 42, [17, 463, 7], ⟨areaIndex (2,3,4), true, (421897/1000000)⟩⟩]
def state52 : List Endpoint := [⟨areaIndex (2,3,4), true, (421897/1000000)⟩, ⟨areaIndex (0,4,5), true, (169519/500000)⟩, ⟨areaIndex (0,2,8), true, (334223/1000000)⟩, ⟨areaIndex (0,2,3), true, (36221/125000)⟩, ⟨areaIndex (3,4,7), true, (70731/500000)⟩, ⟨areaIndex (0,1,8), true, (286993/1000000)⟩, ⟨areaIndex (2,4,7), true, (35203/250000)⟩, ⟨areaIndex (0,3,1), true, (65979/250000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 43, [431, 18, 19], ⟨areaIndex (3,5,6), false, (11731/25000)⟩⟩, ⟨.polynomial 44, [432, 12, 453], ⟨areaIndex (2,3,7), false, (121411/250000)⟩⟩, ⟨.polynomial 80, [27, 428, 372], ⟨areaIndex (2,4,5), false, (131667/200000)⟩⟩, ⟨.polynomial 47, [20, 462, 57], ⟨areaIndex (2,1,8), true, (456849/1000000)⟩⟩, ⟨.polynomial 48, [443, 14, 54], ⟨areaIndex (5,6,8), true, (25323/62500)⟩⟩, ⟨.polynomial 50, [35, 439], ⟨areaIndex (0,5,1), true, (114473/1000000)⟩⟩, ⟨.polynomial 51, [28, 5], ⟨areaIndex (3,4,5), true, (162351/1000000)⟩⟩, ⟨.polynomial 72, [7], ⟨areaIndex (2,3,1), true, (421897/1000000)⟩⟩]
def state53 : List Endpoint := [⟨areaIndex (2,3,1), true, (421897/1000000)⟩, ⟨areaIndex (3,4,5), true, (162351/1000000)⟩, ⟨areaIndex (0,5,1), true, (114473/1000000)⟩, ⟨areaIndex (5,6,8), true, (25323/62500)⟩, ⟨areaIndex (2,1,8), true, (456849/1000000)⟩, ⟨areaIndex (2,4,5), false, (131667/200000)⟩, ⟨areaIndex (2,3,7), false, (121411/250000)⟩, ⟨areaIndex (3,5,6), false, (11731/25000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [445, 26, 488, 28, 484, 14, 12], ⟨areaIndex (4,6,7), true, (22871/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,8, true⟩, [446, 27, 489, 29, 14, 5, 22], ⟨areaIndex (1,6,8), true, (115487/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [444, 456, 22, 486, 13, 10, 480], ⟨areaIndex (2,3,7), true, (93389/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [445, 457, 23, 487, 31, 475, 30], ⟨areaIndex (2,6,7), true, (21281/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [446, 458, 24, 488, 14, 37, 472], ⟨areaIndex (2,7,8), true, (100989/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,6, true⟩, [447, 459, 25, 489, 493, 21, 36], ⟨areaIndex (3,6,7), true, (2458/15625)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [448, 460, 26, 490, 29, 469, 28], ⟨areaIndex (3,7,8), true, (20171/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [449, 461, 27, 491, 24, 63, 10], ⟨areaIndex (6,7,8), true, (100041/500000)⟩⟩]
def state54 : List Endpoint := [⟨areaIndex (6,7,8), true, (100041/500000)⟩, ⟨areaIndex (3,7,8), true, (20171/200000)⟩, ⟨areaIndex (3,6,7), true, (2458/15625)⟩, ⟨areaIndex (2,7,8), true, (100989/250000)⟩, ⟨areaIndex (2,6,7), true, (21281/200000)⟩, ⟨areaIndex (2,3,7), true, (93389/250000)⟩, ⟨areaIndex (1,6,8), true, (115487/500000)⟩, ⟨areaIndex (4,6,7), true, (22871/200000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [448, 24, 480, 34, 37, 361, 17], ⟨areaIndex (0,5,6), true, (67253/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 4,8, true⟩, [448, 40, 36, 35, 42, 472, 462], ⟨areaIndex (4,6,8), true, (246269/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,8, true⟩, [449, 470, 29, 7, 485, 444], ⟨areaIndex (2,7,8), false, (519797/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 4,8, true⟩, [450, 471, 30, 8, 44, 474, 464], ⟨areaIndex (4,7,8), true, (134621/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 2,5, true⟩, [18, 6, 8, 38, 490, 31], ⟨areaIndex (2,5,6), true, (187069/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 2,1, true⟩, [19, 7, 9, 39, 13, 56], ⟨areaIndex (2,1,6), true, (138777/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [19, 468, 33, 28, 505, 51, 495], ⟨areaIndex (0,7,9), true, (31917/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,1, true⟩, [450, 5, 482, 487, 509, 53, 28], ⟨areaIndex (0,1,6), true, (31357/200000)⟩⟩]
def state55 : List Endpoint := [⟨areaIndex (0,1,6), true, (31357/200000)⟩, ⟨areaIndex (0,7,9), true, (31917/200000)⟩, ⟨areaIndex (2,1,6), true, (138777/1000000)⟩, ⟨areaIndex (2,5,6), true, (187069/1000000)⟩, ⟨areaIndex (4,7,8), true, (134621/1000000)⟩, ⟨areaIndex (2,7,8), false, (519797/1000000)⟩, ⟨areaIndex (4,6,8), true, (246269/1000000)⟩, ⟨areaIndex (0,5,6), true, (67253/250000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(2,8,5), 6, 2,3, false⟩, [450, 19, 483, 3, 494, 491], ⟨areaIndex (2,3,6), true, (12203/125000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 4,5, true⟩, [451, 20, 484, 4, 22, 395], ⟨areaIndex (4,5,6), false, (247079/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 5,8, false⟩, [452, 21, 485, 5, 452], ⟨areaIndex (5,6,8), false, (559261/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,2, false⟩, [8, 11, 486, 15, 60, 29], ⟨areaIndex (0,2,6), true, (9989/100000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 2,4, true⟩, [27, 467, 14, 480, 28, 25, 492], ⟨areaIndex (2,4,7), false, (73833/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 2,5, true⟩, [28, 468, 15, 481, 499, 8], ⟨areaIndex (2,5,7), true, (174621/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 2,1, true⟩, [29, 469, 16, 482, 22, 492, 8], ⟨areaIndex (2,1,7), true, (46517/200000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [5, 470, 22, 477, 61, 25, 7], ⟨areaIndex (0,1,7), true, (41769/250000)⟩⟩]
def state56 : List Endpoint := [⟨areaIndex (0,1,7), true, (41769/250000)⟩, ⟨areaIndex (2,1,7), true, (46517/200000)⟩, ⟨areaIndex (2,5,7), true, (174621/1000000)⟩, ⟨areaIndex (2,4,7), false, (73833/250000)⟩, ⟨areaIndex (0,2,6), true, (9989/100000)⟩, ⟨areaIndex (5,6,8), false, (559261/1000000)⟩, ⟨areaIndex (4,5,6), false, (247079/500000)⟩, ⟨areaIndex (2,3,6), true, (12203/125000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 0,2, false⟩, [5, 16, 42, 471, 53, 4, 34], ⟨areaIndex (0,2,7), true, (177487/1000000)⟩⟩, ⟨.polynomial 54, [5, 513, 8], ⟨areaIndex (0,2,3), true, (145257/500000)⟩⟩, ⟨.polynomial 81, [6, 43, 493], ⟨areaIndex (0,2,8), true, (2679/8000)⟩⟩, ⟨.polynomial 55, [511, 3, 478], ⟨areaIndex (0,4,1), true, (88269/250000)⟩⟩, ⟨.polynomial 56, [512, 13, 477], ⟨areaIndex (0,4,9), true, (69117/200000)⟩⟩, ⟨.polynomial 1, [468, 12, 16], ⟨areaIndex (3,5,6), false, (58537/125000)⟩⟩, ⟨.polynomial 57, [469, 8, 490], ⟨areaIndex (2,3,7), false, (60671/125000)⟩⟩, ⟨.polynomial 58, [45, 9, 485], ⟨areaIndex (2,4,5), true, (408433/1000000)⟩⟩]
def state57 : List Endpoint := [⟨areaIndex (2,4,5), true, (408433/1000000)⟩, ⟨areaIndex (2,3,7), false, (60671/125000)⟩, ⟨areaIndex (3,5,6), false, (58537/125000)⟩, ⟨areaIndex (0,4,9), true, (69117/200000)⟩, ⟨areaIndex (0,4,1), true, (88269/250000)⟩, ⟨areaIndex (0,2,8), true, (2679/8000)⟩, ⟨areaIndex (0,2,3), true, (145257/500000)⟩, ⟨areaIndex (0,2,7), true, (177487/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 59, [504, 499, 22], ⟨areaIndex (2,4,8), true, (432269/1000000)⟩⟩, ⟨.polynomial 60, [19, 500, 31], ⟨areaIndex (2,1,8), true, (462751/1000000)⟩⟩, ⟨.polynomial 61, [494, 28, 481], ⟨areaIndex (3,5,6), true, (21457/62500)⟩⟩, ⟨.polynomial 62, [489, 34, 482], ⟨areaIndex (4,5,6), true, (60071/200000)⟩⟩, ⟨.polynomial 5, [10, 506, 530, 514, 474], ⟨areaIndex (0,2,5), true, (208373/1000000)⟩⟩, ⟨.polynomial 82, [12, 504, 10, 33, 26], ⟨areaIndex (0,2,6), true, (20061/200000)⟩⟩, ⟨.polynomial 63, [516, 34, 21, 16, 7], ⟨areaIndex (2,5,6), true, (2926/15625)⟩⟩, ⟨.polynomial 64, [517, 506, 514, 0, 473], ⟨areaIndex (2,3,6), true, (48823/500000)⟩⟩]
def state58 : List Endpoint := [⟨areaIndex (2,3,6), true, (48823/500000)⟩, ⟨areaIndex (2,5,6), true, (2926/15625)⟩, ⟨areaIndex (0,2,6), true, (20061/200000)⟩, ⟨areaIndex (0,2,5), true, (208373/1000000)⟩, ⟨areaIndex (4,5,6), true, (60071/200000)⟩, ⟨areaIndex (3,5,6), true, (21457/62500)⟩, ⟨areaIndex (2,1,8), true, (462751/1000000)⟩, ⟨areaIndex (2,4,8), true, (432269/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 77, [40, 36, 0, 17, 9], ⟨areaIndex (2,1,6), true, (139281/1000000)⟩⟩, ⟨.polynomial 78, [56, 1, 529, 41, 486], ⟨areaIndex (3,1,6), true, (14999/100000)⟩⟩, ⟨.polynomial 65, [395, 499, 530, 64, 12], ⟨areaIndex (0,3,8), true, (1551/12500)⟩⟩, ⟨.polynomial 10, [521, 506, 518, 44, 483], ⟨areaIndex (3,5,8), true, (120669/1000000)⟩⟩, ⟨.polynomial 79, [506, 501, 0, 2, 14], ⟨areaIndex (3,1,8), true, (24587/200000)⟩⟩, ⟨.polynomial 16, [398, 492, 36, 505, 15], ⟨areaIndex (0,5,7), true, (153561/1000000)⟩⟩, ⟨.polynomial 20, [524, 493, 7, 506, 16], ⟨areaIndex (2,5,7), true, (43753/250000)⟩⟩, ⟨.polynomial 83, [0, 40, 42, 507, 16], ⟨areaIndex (5,7,8), true, (56883/500000)⟩⟩]
def state59 : List Endpoint := [⟨areaIndex (5,7,8), true, (56883/500000)⟩, ⟨areaIndex (2,5,7), true, (43753/250000)⟩, ⟨areaIndex (0,5,7), true, (153561/1000000)⟩, ⟨areaIndex (3,1,8), true, (24587/200000)⟩, ⟨areaIndex (3,5,8), true, (120669/1000000)⟩, ⟨areaIndex (0,3,8), true, (1551/12500)⟩, ⟨areaIndex (3,1,6), true, (14999/100000)⟩, ⟨areaIndex (2,1,6), true, (139281/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 26, [536, 516, 505, 11, 5, 9, 487], ⟨areaIndex (0,6,8), true, (35577/250000)⟩⟩, ⟨.polynomial 67, [17, 506, 502, 9, 16, 14, 483], ⟨areaIndex (3,4,6), true, (116443/500000)⟩⟩, ⟨.polynomial 75, [24, 501, 50, 534, 544, 62, 29], ⟨areaIndex (0,3,1), true, (67221/250000)⟩⟩, ⟨.polynomial 33, [14, 39, 519, 535, 24, 505, 492], ⟨areaIndex (2,4,7), true, (35293/250000)⟩⟩, ⟨.polynomial 68, [546, 40, 18, 536, 25, 503, 31], ⟨areaIndex (0,1,8), true, (73391/250000)⟩⟩, ⟨.polynomial 34, [531, 41, 9, 1, 528, 507, 487], ⟨areaIndex (3,4,7), true, (17739/125000)⟩⟩, ⟨.polynomial 70, [16, 542, 14], ⟨areaIndex (0,2,3), true, (290951/1000000)⟩⟩, ⟨.polynomial 38, [17, 6, 522], ⟨areaIndex (0,2,8), true, (335613/1000000)⟩⟩]
def state60 : List Endpoint := [⟨areaIndex (0,2,8), true, (335613/1000000)⟩, ⟨areaIndex (0,2,3), true, (290951/1000000)⟩, ⟨areaIndex (3,4,7), true, (17739/125000)⟩, ⟨areaIndex (0,1,8), true, (73391/250000)⟩, ⟨areaIndex (2,4,7), true, (35293/250000)⟩, ⟨areaIndex (0,3,1), true, (67221/250000)⟩, ⟨areaIndex (3,4,6), true, (116443/500000)⟩, ⟨areaIndex (0,6,8), true, (35577/250000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 39, [540, 10, 510], ⟨areaIndex (0,4,5), true, (339561/1000000)⟩⟩, ⟨.polynomial 42, [17, 529, 7], ⟨areaIndex (2,3,4), true, (105883/250000)⟩⟩, ⟨.polynomial 43, [497, 18, 19], ⟨areaIndex (3,5,6), false, (468079/1000000)⟩⟩, ⟨.polynomial 44, [498, 12, 519], ⟨areaIndex (2,3,7), false, (484977/1000000)⟩⟩, ⟨.polynomial 80, [27, 494, 438], ⟨areaIndex (2,4,5), false, (656061/1000000)⟩⟩, ⟨.polynomial 47, [20, 528, 59], ⟨areaIndex (2,1,8), true, (92651/200000)⟩⟩, ⟨.polynomial 48, [509, 14, 54], ⟨areaIndex (5,6,8), true, (6357/15625)⟩⟩, ⟨.polynomial 50, [35, 505], ⟨areaIndex (0,5,1), true, (11493/100000)⟩⟩]
def state61 : List Endpoint := [⟨areaIndex (0,5,1), true, (11493/100000)⟩, ⟨areaIndex (5,6,8), true, (6357/15625)⟩, ⟨areaIndex (2,1,8), true, (92651/200000)⟩, ⟨areaIndex (2,4,5), false, (656061/1000000)⟩, ⟨areaIndex (2,3,7), false, (484977/1000000)⟩, ⟨areaIndex (3,5,6), false, (468079/1000000)⟩, ⟨areaIndex (2,3,4), true, (105883/250000)⟩, ⟨areaIndex (0,4,5), true, (339561/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 51, [28, 5], ⟨areaIndex (3,4,5), true, (6517/40000)⟩⟩, ⟨.polynomial 72, [7], ⟨areaIndex (2,3,1), true, (105883/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [511, 26, 554, 28, 550, 14, 12], ⟨areaIndex (4,6,7), true, (3583/31250)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,8, true⟩, [512, 27, 555, 29, 14, 5, 22], ⟨areaIndex (1,6,8), true, (234403/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [510, 522, 22, 552, 13, 10, 546], ⟨areaIndex (2,3,7), true, (374781/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [511, 523, 23, 553, 31, 541, 30], ⟨areaIndex (2,6,7), true, (106689/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [512, 524, 24, 554, 14, 37, 538], ⟨areaIndex (2,7,8), true, (101357/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,6, true⟩, [513, 525, 25, 555, 559, 21, 36], ⟨areaIndex (3,6,7), true, (157869/1000000)⟩⟩]
def state62 : List Endpoint := [⟨areaIndex (3,6,7), true, (157869/1000000)⟩, ⟨areaIndex (2,7,8), true, (101357/250000)⟩, ⟨areaIndex (2,6,7), true, (106689/1000000)⟩, ⟨areaIndex (2,3,7), true, (374781/1000000)⟩, ⟨areaIndex (1,6,8), true, (234403/1000000)⟩, ⟨areaIndex (4,6,7), true, (3583/31250)⟩, ⟨areaIndex (2,3,1), true, (105883/250000)⟩, ⟨areaIndex (3,4,5), true, (6517/40000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [514, 526, 26, 556, 29, 535, 28], ⟨areaIndex (3,7,8), true, (50459/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [515, 527, 27, 557, 24, 63, 10], ⟨areaIndex (6,7,8), true, (2011/10000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [514, 24, 546, 34, 37, 427, 17], ⟨areaIndex (0,5,6), true, (269473/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 4,8, true⟩, [514, 40, 36, 35, 42, 538, 528], ⟨areaIndex (4,6,8), true, (247683/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,8, true⟩, [515, 536, 29, 7, 551, 510], ⟨areaIndex (2,7,8), false, (518971/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 4,8, true⟩, [516, 537, 30, 8, 44, 540, 530], ⟨areaIndex (4,7,8), true, (67451/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 2,5, true⟩, [18, 6, 8, 38, 556, 31], ⟨areaIndex (2,5,6), true, (46977/250000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 2,1, true⟩, [19, 7, 9, 39, 13, 56], ⟨areaIndex (2,1,6), true, (7/50)⟩⟩]
def state63 : List Endpoint := [⟨areaIndex (2,1,6), true, (7/50)⟩, ⟨areaIndex (2,5,6), true, (46977/250000)⟩, ⟨areaIndex (4,7,8), true, (67451/500000)⟩, ⟨areaIndex (2,7,8), false, (518971/1000000)⟩, ⟨areaIndex (4,6,8), true, (247683/1000000)⟩, ⟨areaIndex (0,5,6), true, (269473/1000000)⟩, ⟨areaIndex (6,7,8), true, (2011/10000)⟩, ⟨areaIndex (3,7,8), true, (50459/500000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [19, 534, 33, 28, 571, 51, 561], ⟨areaIndex (0,7,9), true, (8019/50000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,1, true⟩, [516, 5, 548, 553, 575, 53, 28], ⟨areaIndex (0,1,6), true, (157909/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 2,3, false⟩, [516, 19, 549, 3, 560, 557], ⟨areaIndex (2,3,6), true, (97717/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 4,5, true⟩, [517, 20, 550, 4, 22, 461], ⟨areaIndex (4,5,6), false, (123059/250000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 5,8, false⟩, [518, 21, 551, 5, 518], ⟨areaIndex (5,6,8), false, (279211/500000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,2, false⟩, [8, 11, 552, 15, 60, 29], ⟨areaIndex (0,2,6), true, (63/625)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 2,4, true⟩, [27, 533, 14, 546, 28, 25, 558], ⟨areaIndex (2,4,7), false, (4574/15625)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 2,5, true⟩, [28, 534, 15, 547, 565, 8], ⟨areaIndex (2,5,7), true, (175221/1000000)⟩⟩]
def state64 : List Endpoint := [⟨areaIndex (2,5,7), true, (175221/1000000)⟩, ⟨areaIndex (2,4,7), false, (4574/15625)⟩, ⟨areaIndex (0,2,6), true, (63/625)⟩, ⟨areaIndex (5,6,8), false, (279211/500000)⟩, ⟨areaIndex (4,5,6), false, (123059/250000)⟩, ⟨areaIndex (2,3,6), true, (97717/1000000)⟩, ⟨areaIndex (0,1,6), true, (157909/1000000)⟩, ⟨areaIndex (0,7,9), true, (8019/50000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [4, 535, 21, 542, 60, 24, 6], ⟨areaIndex (0,1,7), true, (42011/250000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,2, false⟩, [4, 15, 41, 536, 52, 3, 33], ⟨areaIndex (0,2,7), true, (35729/200000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,1, true⟩, [5, 16, 42, 537, 560, 10, 28], ⟨areaIndex (2,1,7), true, (233887/1000000)⟩⟩, ⟨.polynomial 54, [5, 579, 8], ⟨areaIndex (0,2,3), true, (291517/1000000)⟩⟩, ⟨.polynomial 81, [6, 43, 559], ⟨areaIndex (0,2,8), true, (84027/250000)⟩⟩, ⟨.polynomial 55, [577, 4, 544], ⟨areaIndex (0,4,1), true, (88511/250000)⟩⟩, ⟨.polynomial 56, [578, 13, 543], ⟨areaIndex (0,4,9), true, (17319/50000)⟩⟩, ⟨.polynomial 1, [534, 12, 16], ⟨areaIndex (3,5,6), false, (116841/250000)⟩⟩]
def state65 : List Endpoint := [⟨areaIndex (3,5,6), false, (116841/250000)⟩, ⟨areaIndex (0,4,9), true, (17319/50000)⟩, ⟨areaIndex (0,4,1), true, (88511/250000)⟩, ⟨areaIndex (0,2,8), true, (84027/250000)⟩, ⟨areaIndex (0,2,3), true, (291517/1000000)⟩, ⟨areaIndex (2,1,7), true, (233887/1000000)⟩, ⟨areaIndex (0,2,7), true, (35729/200000)⟩, ⟨areaIndex (0,1,7), true, (42011/250000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 57, [535, 8, 556], ⟨areaIndex (2,3,7), false, (15149/31250)⟩⟩, ⟨.polynomial 58, [45, 9, 551], ⟨areaIndex (2,4,5), true, (409393/1000000)⟩⟩, ⟨.polynomial 59, [570, 565, 22], ⟨areaIndex (2,4,8), true, (433683/1000000)⟩⟩, ⟨.polynomial 84, [11, 28, 51], ⟨areaIndex (2,5,8), true, (138883/200000)⟩⟩, ⟨.polynomial 60, [20, 567, 32], ⟨areaIndex (2,1,8), true, (467403/1000000)⟩⟩, ⟨.polynomial 61, [561, 29, 548], ⟨areaIndex (3,5,6), true, (343869/1000000)⟩⟩, ⟨.polynomial 5, [10, 572, 596, 580, 540], ⟨areaIndex (0,2,5), true, (41751/200000)⟩⟩, ⟨.polynomial 82, [13, 570, 10, 33, 26], ⟨areaIndex (0,2,6), true, (101109/1000000)⟩⟩]
def state66 : List Endpoint := [⟨areaIndex (0,2,6), true, (101109/1000000)⟩, ⟨areaIndex (0,2,5), true, (41751/200000)⟩, ⟨areaIndex (3,5,6), true, (343869/1000000)⟩, ⟨areaIndex (2,1,8), true, (467403/1000000)⟩, ⟨areaIndex (2,5,8), true, (138883/200000)⟩, ⟨areaIndex (2,4,8), true, (433683/1000000)⟩, ⟨areaIndex (2,4,5), true, (409393/1000000)⟩, ⟨areaIndex (2,3,7), false, (15149/31250)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 63, [582, 34, 21, 16, 7], ⟨areaIndex (2,5,6), true, (188057/1000000)⟩⟩, ⟨.polynomial 64, [583, 572, 580, 0, 539], ⟨areaIndex (2,3,6), true, (48867/500000)⟩⟩, ⟨.polynomial 77, [40, 36, 0, 15, 9], ⟨areaIndex (2,1,6), true, (28073/200000)⟩⟩, ⟨.polynomial 78, [56, 1, 595, 41, 552], ⟨areaIndex (3,1,6), true, (30303/200000)⟩⟩, ⟨.polynomial 65, [461, 565, 596, 64, 12], ⟨areaIndex (0,3,8), true, (124349/1000000)⟩⟩, ⟨.polynomial 10, [587, 572, 584, 44, 549], ⟨areaIndex (3,5,8), true, (483/4000)⟩⟩, ⟨.polynomial 79, [572, 567, 0, 2, 14], ⟨areaIndex (3,1,8), true, (309/2500)⟩⟩, ⟨.polynomial 16, [464, 558, 36, 571, 15], ⟨areaIndex (0,5,7), true, (153959/1000000)⟩⟩]
def state67 : List Endpoint := [⟨areaIndex (0,5,7), true, (153959/1000000)⟩, ⟨areaIndex (3,1,8), true, (309/2500)⟩, ⟨areaIndex (3,5,8), true, (483/4000)⟩, ⟨areaIndex (0,3,8), true, (124349/1000000)⟩, ⟨areaIndex (3,1,6), true, (30303/200000)⟩, ⟨areaIndex (2,1,6), true, (28073/200000)⟩, ⟨areaIndex (2,3,6), true, (48867/500000)⟩, ⟨areaIndex (2,5,6), true, (188057/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 20, [590, 559, 7, 572, 16], ⟨areaIndex (2,5,7), true, (175519/1000000)⟩⟩, ⟨.polynomial 83, [0, 40, 42, 573, 16], ⟨areaIndex (5,7,8), true, (57159/500000)⟩⟩, ⟨.polynomial 26, [602, 14, 571, 11, 5, 9, 553], ⟨areaIndex (0,6,8), true, (35651/250000)⟩⟩, ⟨.polynomial 67, [17, 572, 568, 9, 16, 13, 549], ⟨areaIndex (3,4,6), true, (58467/250000)⟩⟩, ⟨.polynomial 33, [13, 38, 16, 600, 23, 570, 557], ⟨areaIndex (2,4,7), true, (4421/31250)⟩⟩, ⟨.polynomial 68, [611, 39, 16, 601, 24, 568, 30], ⟨areaIndex (0,1,8), true, (149063/500000)⟩⟩, ⟨.polynomial 34, [596, 40, 8, 1, 593, 572, 552], ⟨areaIndex (3,4,7), true, (142201/1000000)⟩⟩, ⟨.polynomial 70, [15, 607, 13], ⟨areaIndex (0,2,3), true, (291843/1000000)⟩⟩]
def state68 : List Endpoint := [⟨areaIndex (0,2,3), true, (291843/1000000)⟩, ⟨areaIndex (3,4,7), true, (142201/1000000)⟩, ⟨areaIndex (0,1,8), true, (149063/500000)⟩, ⟨areaIndex (2,4,7), true, (4421/31250)⟩, ⟨areaIndex (3,4,6), true, (58467/250000)⟩, ⟨areaIndex (0,6,8), true, (35651/250000)⟩, ⟨areaIndex (5,7,8), true, (57159/500000)⟩, ⟨areaIndex (2,5,7), true, (175519/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 38, [16, 5, 587], ⟨areaIndex (0,2,8), true, (336713/1000000)⟩⟩, ⟨.polynomial 42, [15, 593, 5], ⟨areaIndex (2,3,4), true, (212301/500000)⟩⟩, ⟨.polynomial 43, [561, 16, 17], ⟨areaIndex (3,5,6), false, (233599/500000)⟩⟩, ⟨.polynomial 44, [562, 10, 583], ⟨areaIndex (2,3,7), false, (48447/100000)⟩⟩, ⟨.polynomial 80, [25, 558, 502], ⟨areaIndex (2,4,5), false, (654647/1000000)⟩⟩, ⟨.polynomial 85, [12, 54, 11], ⟨areaIndex (2,5,8), true, (139053/200000)⟩⟩, ⟨.polynomial 47, [19, 593, 58], ⟨areaIndex (2,1,8), true, (58471/125000)⟩⟩, ⟨.polynomial 48, [574, 13, 53], ⟨areaIndex (5,6,8), true, (204209/500000)⟩⟩]
def state69 : List Endpoint := [⟨areaIndex (5,6,8), true, (204209/500000)⟩, ⟨areaIndex (2,1,8), true, (58471/125000)⟩, ⟨areaIndex (2,5,8), true, (139053/200000)⟩, ⟨areaIndex (2,4,5), false, (654647/1000000)⟩, ⟨areaIndex (2,3,7), false, (48447/100000)⟩, ⟨areaIndex (3,5,6), false, (233599/500000)⟩, ⟨areaIndex (2,3,4), true, (212301/500000)⟩, ⟨areaIndex (0,2,8), true, (336713/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 50, [34, 570], ⟨areaIndex (0,5,1), true, (23049/200000)⟩⟩, ⟨.polynomial 72, [7], ⟨areaIndex (2,3,1), true, (212301/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [575, 24, 618, 26, 614, 13, 11], ⟨areaIndex (4,6,7), true, (114879/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,8, true⟩, [576, 25, 619, 27, 13, 4, 20], ⟨areaIndex (1,6,8), true, (236807/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [574, 586, 20, 616, 12, 10, 610], ⟨areaIndex (2,3,7), true, (375669/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [575, 587, 21, 617, 29, 605, 28], ⟨areaIndex (2,6,7), true, (13363/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [576, 588, 22, 618, 13, 35, 8], ⟨areaIndex (2,7,8), true, (101669/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,6, true⟩, [577, 589, 23, 619, 623, 19, 33], ⟨areaIndex (3,6,7), true, (39561/250000)⟩⟩]
def state70 : List Endpoint := [⟨areaIndex (3,6,7), true, (39561/250000)⟩, ⟨areaIndex (2,7,8), true, (101669/250000)⟩, ⟨areaIndex (2,6,7), true, (13363/125000)⟩, ⟨areaIndex (2,3,7), true, (375669/1000000)⟩, ⟨areaIndex (1,6,8), true, (236807/1000000)⟩, ⟨areaIndex (4,6,7), true, (114879/1000000)⟩, ⟨areaIndex (2,3,1), true, (212301/500000)⟩, ⟨areaIndex (0,5,1), true, (23049/200000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [578, 590, 24, 620, 21, 60, 8], ⟨areaIndex (6,7,8), true, (201877/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 4,8, true⟩, [576, 35, 32, 31, 38, 600, 590], ⟨areaIndex (4,6,8), true, (12429/50000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,8, true⟩, [577, 598, 25, 5, 613, 572], ⟨areaIndex (2,7,8), false, (518343/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 4,8, true⟩, [578, 599, 26, 6, 40, 602, 592], ⟨areaIndex (4,7,8), true, (135077/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 2,5, true⟩, [16, 4, 6, 34, 618, 27], ⟨areaIndex (2,5,6), true, (188547/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 2,1, true⟩, [17, 5, 7, 35, 11, 50], ⟨areaIndex (2,1,6), true, (35219/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [17, 596, 29, 25, 633, 47, 623], ⟨areaIndex (0,7,9), true, (80467/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,1, true⟩, [578, 5, 610, 615, 637, 49, 25], ⟨areaIndex (0,1,6), true, (4959/31250)⟩⟩]
def state71 : List Endpoint := [⟨areaIndex (0,1,6), true, (4959/31250)⟩, ⟨areaIndex (0,7,9), true, (80467/500000)⟩, ⟨areaIndex (2,1,6), true, (35219/250000)⟩, ⟨areaIndex (2,5,6), true, (188547/1000000)⟩, ⟨areaIndex (4,7,8), true, (135077/1000000)⟩, ⟨areaIndex (2,7,8), false, (518343/1000000)⟩, ⟨areaIndex (4,6,8), true, (12429/50000)⟩, ⟨areaIndex (6,7,8), true, (201877/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(2,8,5), 6, 2,3, false⟩, [578, 16, 611, 3, 622, 619], ⟨areaIndex (2,3,6), true, (24447/250000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 4,5, true⟩, [579, 17, 612, 4, 20, 523], ⟨areaIndex (4,5,6), false, (245493/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 5,8, false⟩, [580, 18, 613, 5, 580], ⟨areaIndex (5,6,8), false, (557783/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,2, false⟩, [8, 10, 614, 13, 57, 26], ⟨areaIndex (0,2,6), true, (12687/125000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 2,4, true⟩, [25, 595, 12, 608, 26, 23, 620], ⟨areaIndex (2,4,7), false, (290987/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 2,5, true⟩, [26, 596, 13, 609, 627, 8], ⟨areaIndex (2,5,7), true, (87839/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [4, 597, 19, 604, 56, 21, 6], ⟨areaIndex (0,1,7), true, (33741/200000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,2, false⟩, [4, 14, 37, 598, 48, 3, 30], ⟨areaIndex (0,2,7), true, (89767/500000)⟩⟩]
def state72 : List Endpoint := [⟨areaIndex (0,2,7), true, (89767/500000)⟩, ⟨areaIndex (0,1,7), true, (33741/200000)⟩, ⟨areaIndex (2,5,7), true, (87839/500000)⟩, ⟨areaIndex (2,4,7), false, (290987/1000000)⟩, ⟨areaIndex (0,2,6), true, (12687/125000)⟩, ⟨areaIndex (5,6,8), false, (557783/1000000)⟩, ⟨areaIndex (4,5,6), false, (245493/500000)⟩, ⟨areaIndex (2,3,6), true, (24447/250000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 54, [4, 640, 7], ⟨areaIndex (0,2,3), true, (73071/250000)⟩⟩, ⟨.polynomial 81, [5, 38, 620], ⟨areaIndex (0,2,8), true, (3371/10000)⟩⟩, ⟨.polynomial 55, [638, 3, 605], ⟨areaIndex (0,4,1), true, (70941/200000)⟩⟩, ⟨.polynomial 56, [639, 12, 604], ⟨areaIndex (0,4,9), true, (173467/500000)⟩⟩, ⟨.polynomial 1, [595, 11, 15], ⟨areaIndex (3,5,6), false, (233327/500000)⟩⟩, ⟨.polynomial 57, [596, 7, 617], ⟨areaIndex (2,3,7), false, (484311/1000000)⟩⟩, ⟨.polynomial 58, [41, 8, 612], ⟨areaIndex (2,4,5), true, (8203/20000)⟩⟩, ⟨.polynomial 59, [631, 626, 21], ⟨areaIndex (2,4,8), true, (21729/50000)⟩⟩]
def state73 : List Endpoint := [⟨areaIndex (2,4,8), true, (21729/50000)⟩, ⟨areaIndex (2,4,5), true, (8203/20000)⟩, ⟨areaIndex (2,3,7), false, (484311/1000000)⟩, ⟨areaIndex (3,5,6), false, (233327/500000)⟩, ⟨areaIndex (0,4,9), true, (173467/500000)⟩, ⟨areaIndex (0,4,1), true, (70941/200000)⟩, ⟨areaIndex (0,2,8), true, (3371/10000)⟩, ⟨areaIndex (0,2,3), true, (73071/250000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 84, [10, 25, 46], ⟨areaIndex (2,5,8), true, (21771/31250)⟩⟩, ⟨.polynomial 60, [19, 628, 29], ⟨areaIndex (2,1,8), true, (470683/1000000)⟩⟩, ⟨.polynomial 61, [622, 26, 609], ⟨areaIndex (3,5,6), true, (86061/250000)⟩⟩, ⟨.polynomial 5, [10, 633, 657, 641, 601], ⟨areaIndex (0,2,5), true, (209047/1000000)⟩⟩, ⟨.polynomial 82, [12, 631, 10, 30, 25], ⟨areaIndex (0,2,6), true, (20347/200000)⟩⟩, ⟨.polynomial 63, [643, 31, 20, 15, 7], ⟨areaIndex (2,5,6), true, (9433/50000)⟩⟩, ⟨.polynomial 64, [644, 633, 641, 0, 600], ⟨areaIndex (2,3,6), true, (97801/1000000)⟩⟩, ⟨.polynomial 65, [520, 624, 655, 57, 10], ⟨areaIndex (0,3,8), true, (62277/500000)⟩⟩]
def state74 : List Endpoint := [⟨areaIndex (0,3,8), true, (62277/500000)⟩, ⟨areaIndex (2,3,6), true, (97801/1000000)⟩, ⟨areaIndex (2,5,6), true, (9433/50000)⟩, ⟨areaIndex (0,2,6), true, (20347/200000)⟩, ⟨areaIndex (0,2,5), true, (209047/1000000)⟩, ⟨areaIndex (3,5,6), true, (86061/250000)⟩, ⟨areaIndex (2,1,8), true, (470683/1000000)⟩, ⟨areaIndex (2,5,8), true, (21771/31250)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 26, [656, 7, 625, 4, 0, 2, 607], ⟨areaIndex (0,6,8), true, (14307/100000)⟩⟩, ⟨.polynomial 67, [10, 626, 622, 2, 9, 6, 603], ⟨areaIndex (3,4,6), true, (234521/1000000)⟩⟩, ⟨.polynomial 75, [17, 621, 40, 654, 664, 51, 21], ⟨areaIndex (0,3,1), true, (54913/200000)⟩⟩, ⟨.polynomial 68, [665, 31, 9, 655, 17, 622, 22], ⟨areaIndex (0,1,8), true, (301339/1000000)⟩⟩, ⟨.polynomial 70, [7, 660, 5], ⟨areaIndex (0,2,3), true, (36567/125000)⟩⟩, ⟨.polynomial 38, [8, 4, 640], ⟨areaIndex (0,2,8), true, (67561/200000)⟩⟩, ⟨.polynomial 42, [7, 646, 4], ⟨areaIndex (2,3,4), true, (212661/500000)⟩⟩]
def state75 : List Endpoint := [⟨areaIndex (2,3,4), true, (212661/500000)⟩, ⟨areaIndex (0,2,8), true, (67561/200000)⟩, ⟨areaIndex (0,2,3), true, (36567/125000)⟩, ⟨areaIndex (0,1,8), true, (301339/1000000)⟩, ⟨areaIndex (0,3,1), true, (54913/200000)⟩, ⟨areaIndex (3,4,6), true, (234521/1000000)⟩, ⟨areaIndex (0,6,8), true, (14307/100000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-36567/125000),[])]
def factor1 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-67561/200000),[])]
def factor2 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-54913/200000),[])]
def factor4 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-301339/1000000),[])]
def factor5 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-173467/500000),[])]
def factor6 : Polynomial := [(1,[5]), (-1,[0]), ((-70941/200000),[])]
def factor7 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-212661/500000),[])]
def factor10 : Polynomial := [(1,[2]), (-1,[1]), ((-347/500),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10]
theorem coordinateFactors_hold (_p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state75, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨areaIndex (0,2,3), true, (36567/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((36567/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,2,8), true, (67561/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((67561/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,2,1), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,3,1), true, (54913/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((54913/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,8), true, (301339/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((301339/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,9), true, (173467/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((173467/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,1), true, (70941/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((70941/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,4), true, (212661/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((212661/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,5), true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((777/2000),(52179/100000)), ((11911/62500),(368251/1000000)), ((675829/1000000),(220/251)), ((620077/1000000),(220/251)), ((23343/55000),(220/251)), ((148641/200000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((123501/200000),1), ((4237/31250),(31657/55000)), ((11911/62500),(31657/55000)), ((73987/100000),1)]

def box0 : Box := [((777/2000),(563241/1000000)), ((11911/62500),(368251/1000000)), ((631749/1000000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((701753/1000000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((586893/1000000),1), ((31/251),(31657/55000)), ((31/251),(31657/55000)), ((23343/44000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(777/2000)⟩, ⟨0,1,false,(368251/1000000)⟩, ⟨0,2,true,(631749/1000000)⟩, ⟨1,10,true,(586893/1000000)⟩, ⟨2,1,true,(11911/62500)⟩, ⟨2,5,true,(128209/200000)⟩, ⟨3,0,false,(563241/1000000)⟩, ⟨3,5,true,(701753/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def cutGroup1 : List Cut := [⟨4,10,true,(123501/200000)⟩, ⟨5,13,true,(73987/100000)⟩, ⟨6,0,false,(52179/100000)⟩, ⟨6,5,true,(148641/200000)⟩, ⟨7,12,true,(11911/62500)⟩, ⟨8,11,true,(4237/31250)⟩, ⟨9,2,true,(675829/1000000)⟩, ⟨9,3,true,(620077/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state75, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  exact hbox

theorem coordinate_false (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state75, e.Holds (areaVars W)) : False := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hs hb
  exact factor10.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor10 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds false (Bracket.eval W (0,3,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7))) : False := by
  have hs := signs_hold p hc hEHQ hACP hAEQ hBPR hCFQ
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
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  exact coordinate_false p hs hstate75

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_EF.Rpmpmp
