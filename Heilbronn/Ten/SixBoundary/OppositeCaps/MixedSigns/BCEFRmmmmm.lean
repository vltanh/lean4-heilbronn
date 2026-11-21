module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCEF
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal

/-! The scalar contradiction of the BC/EF route rmmmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_EF.Rmmmmm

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

def facts : List SFact := [Bracket.fact (2,4,6) false, Bracket.fact (6,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,9,3) true, Bracket.fact (7,9,2) true, Bracket.fact (7,9,0) true, Bracket.fact (6,9,2) true, Bracket.fact (6,9,0) true, Bracket.fact (7,8,1) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,1) true, Bracket.fact (6,8,5) true, Bracket.fact (6,8,0) true, Bracket.fact (4,6,1) false, Bracket.fact (4,6,0) false, Bracket.fact (7,2,4) true, Bracket.fact (7,2,1) false, Bracket.fact (7,0,4) true, Bracket.fact (7,0,3) true, Bracket.fact (5,6,3) true, Bracket.fact (7,0,5) false, Bracket.fact (6,0,5) false, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) false, Bracket.fact (2,6,8) false, Bracket.fact (3,5,7) false, Bracket.fact (4,7,9) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds false (Bracket.eval W (0,3,6)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) false :: Bracket.fact (2,6,8) false :: Bracket.fact (3,5,7) false :: Bracket.fact (4,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) false hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) false hBPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, base_holds p hc⟩⟩⟩⟩⟩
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
  have hf1 : SFact.Holds W (Bracket.fact (7,0,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 7) (W 0) (W 2) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        ((hQ 5)) (p.vertex_edge_nonneg 5 0) (p.vertex_edge_nonneg 5 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 0 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,5)) (sg := true) ht1 (by decide)) (Bracket.read_sound (b := (2,7,5)) (sg := true) ht1 (by decide))
    apply Bracket.fact_intro (7,0,5) false
    exact h
  let tb2 := (Bracket.fact (7,0,5) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (5,6,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 6) (W 5) (W 0) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        ((hP 2)) (p.vertex_edge_nonneg 2 5) (p.vertex_edge_nonneg 2 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 5 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,3)) (sg := true) ht2 (by decide)) (Bracket.read_sound (b := (0,6,3)) (sg := true) ht2 (by decide))
    apply Bracket.fact_intro (5,6,3) true
    change 0 < sarea (W 5) (W 6) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb3 := (Bracket.fact (5,6,3) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (7,0,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 0) (W 7) (W 5) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 2 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 2).le) (p.vertex_edge_nonneg 2 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 7 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,3)) (sg := true) ht3 (by decide)) (Bracket.read_sound (b := (5,0,3)) (sg := true) ht3 (by decide))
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
  have hf6 : SFact.Holds W (Bracket.fact (7,2,4) true) := by
    have hout : ¬ InTriangle (W 4) (W 2) (W 7) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 4 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 4).le) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 2 7 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,1,4)) (sg := true) ht6 (by decide)) (Bracket.read_sound (b := (1,2,4)) (sg := true) ht6 (by decide))
    apply Bracket.fact_intro (7,2,4) true
    change 0 < sarea (W 7) (W 2) (W 4)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb7 := (Bracket.fact (7,2,4) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (4,6,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 4) (W 6) (W 3) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 4) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 4 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,0)) (sg := true) ht7 (by decide)) (Bracket.read_sound (b := (3,4,0)) (sg := true) ht7 (by decide))
    apply Bracket.fact_intro (4,6,0) false
    exact h
  let tb8 := (Bracket.fact (4,6,0) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,6,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 4) (W 6) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 7 (j := 1) (k := 5) (by decide) (by decide)) ((hP 7).le) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 4 6 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,1)) (sg := true) ht8 (by decide)) (Bracket.read_sound (b := (3,4,1)) (sg := true) ht8 (by decide))
    apply Bracket.fact_intro (4,6,1) false
    exact h
  let tb9 := (Bracket.fact (4,6,1) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (6,8,0) true) := by
    have hout : ¬ InTriangle (W 0) (W 8) (W 6) (W 3) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 3) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,0)) (sg := true) ht9 (by decide)) (Bracket.read_sound (b := (3,8,0)) (sg := true) ht9 (by decide))
    apply Bracket.fact_intro (6,8,0) true
    change 0 < sarea (W 6) (W 8) (W 0)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb10 := (Bracket.fact (6,8,0) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (6,8,5) true) := by
    have hout : ¬ InTriangle (W 5) (W 8) (W 6) (W 3) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 6) (by decide) (by decide)) ((hP 5).le) (p.vertex_edge_nonneg 5 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,5)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (3,8,5)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (6,8,5) true
    change 0 < sarea (W 6) (W 8) (W 5)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb11 := (Bracket.fact (6,8,5) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (6,8,1) true) := by
    have hout : ¬ InTriangle (W 1) (W 8) (W 6) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 7 (j := 1) (k := 4) (by decide) (by decide)) ((hP 7).le) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,1)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (3,8,1)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (6,8,1) true
    change 0 < sarea (W 6) (W 8) (W 1)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb12 := (Bracket.fact (6,8,1) true) :: tb11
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
  have hf14 : SFact.Holds W (Bracket.fact (7,8,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hQ 7)) (p.vertex_edge_nonneg 7 3) (p.vertex_edge_nonneg 7 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,1)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (4,7,1)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (7,8,1) false
    exact h
  let tb15 := (Bracket.fact (7,8,1) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (6,9,0) true) := by
    have hout : ¬ InTriangle (W 0) (W 9) (W 6) (W 5) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 6) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,5,0)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (5,9,0)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (6,9,0) true
    change 0 < sarea (W 6) (W 9) (W 0)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb16 := (Bracket.fact (6,9,0) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (6,9,2) true) := by
    have hout : ¬ InTriangle (W 2) (W 9) (W 6) (W 5) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 1 (j := 1) (k := 5) (by decide) (by decide)) ((hP 1).le) (p.vertex_edge_nonneg 1 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 6 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,5,2)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (5,9,2)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (6,9,2) true
    change 0 < sarea (W 6) (W 9) (W 2)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb17 := (Bracket.fact (6,9,2) true) :: tb16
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
  have hf18 : SFact.Holds W (Bracket.fact (7,9,2) true) := by
    have hout : ¬ InTriangle (W 2) (W 9) (W 7) (W 5) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 1 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 1).le) (p.vertex_edge_nonneg 1 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 7 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,2)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (5,9,2)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (7,9,2) true
    change 0 < sarea (W 7) (W 9) (W 2)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb19 := (Bracket.fact (7,9,2) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (7,9,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 9) (W 7) (W 5) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 2 (j := 1) (k := 4) (by decide) (by decide)) ((hQ 2).le) (p.vertex_edge_nonneg 2 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 7 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,3)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (5,9,3)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (7,9,3) true
    change 0 < sarea (W 7) (W 9) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb20 := (Bracket.fact (7,9,3) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (6,9,3) false) := by
    have hout : ¬ InTriangle (W 3) (W 6) (W 9) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        ((hP 2)) (p.vertex_edge_nonneg 2 6) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,3)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (1,6,3)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (6,9,3) false
    exact h
  let tb21 := (Bracket.fact (6,9,3) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (6,9,8) false) := by
    have hout : ¬ InTriangle (W 8) (W 6) (W 9) (W 1) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hP 3)) (p.vertex_edge_nonneg 3 6) (p.vertex_edge_nonneg 3 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,8)) (sg := true) ht21 (by decide)) (Bracket.read_sound (b := (1,6,8)) (sg := true) ht21 (by decide))
    apply Bracket.fact_intro (6,9,8) false
    exact h
  let tb22 := (Bracket.fact (6,9,8) false) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  have hf22 : SFact.Holds W (Bracket.fact (6,9,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 6) (W 9) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        ((hP 4)) (p.vertex_edge_nonneg 4 6) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,4)) (sg := true) ht22 (by decide)) (Bracket.read_sound (b := (1,6,4)) (sg := true) ht22 (by decide))
    apply Bracket.fact_intro (6,9,4) false
    exact h
  let tb23 := (Bracket.fact (6,9,4) false) :: tb22
  have ht23 : AllHold (SFact.Holds W) tb23 :=
    List.forall_mem_cons.mpr ⟨hf22,ht22⟩
  have hf23 : SFact.Holds W (Bracket.fact (2,4,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 1) (V 4) (V 5) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 1) (j := 4) (k := 5) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht23 (by decide)) (Bracket.read_sound (b := (5,2,6)) (sg := true) ht23 (by decide))
    apply Bracket.fact_intro (2,4,6) false
    exact h
  let tb24 := (Bracket.fact (2,4,6) false) :: tb23
  have ht24 : AllHold (SFact.Holds W) tb24 :=
    List.forall_mem_cons.mpr ⟨hf23,ht23⟩
  exact ht24

def seeds : List Endpoint := [⟨areaIndex (4,8,9), false, (1990252117/2772044000)⟩, ⟨areaIndex (4,1,9), false, (31657/55000)⟩, ⟨areaIndex (4,5,1), false, (31657/55000)⟩, ⟨areaIndex (3,4,1), false, (220/251)⟩, ⟨areaIndex (3,4,5), false, (31657/55000)⟩, ⟨areaIndex (2,1,9), false, (31657/55000)⟩, ⟨areaIndex (2,5,8), false, (2908323117/3465055000)⟩, ⟨areaIndex (2,4,9), false, (220/251)⟩, ⟨areaIndex (2,4,8), false, (41580/63001)⟩, ⟨areaIndex (2,4,1), false, (220/251)⟩, ⟨areaIndex (2,4,5), false, (69/100)⟩, ⟨areaIndex (2,3,1), false, (41580/63001)⟩, ⟨areaIndex (2,3,5), false, (189/251)⟩, ⟨areaIndex (2,3,4), false, (41580/63001)⟩, ⟨areaIndex (0,4,9), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,4,1), false, (189/251)⟩, ⟨areaIndex (0,3,4), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,2,8), false, (31657/55000)⟩, ⟨areaIndex (0,2,5), false, (69/100)⟩, ⟨areaIndex (0,2,4), false, (69/100)⟩, ⟨areaIndex (0,2,3), false, (5983173/13805000)⟩, ⟨areaIndex (5,8,9), true, (93/1000)⟩, ⟨areaIndex (5,7,9), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (4,7,9), true, (93/1000)⟩, ⟨areaIndex (4,7,8), true, (93/1000)⟩, ⟨areaIndex (4,1,9), true, (279/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,9), true, (93/1000)⟩, ⟨areaIndex (4,5,8), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,1), true, (279/1000)⟩, ⟨areaIndex (3,8,9), true, (93/1000)⟩, ⟨areaIndex (3,6,8), true, (93/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,8), true, (93/1000)⟩, ⟨areaIndex (3,5,7), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,5), true, (279/1000)⟩, ⟨areaIndex (2,8,9), true, (279/1000)⟩, ⟨areaIndex (2,6,9), true, (93/1000)⟩, ⟨areaIndex (2,6,8), true, (93/1000)⟩, ⟨areaIndex (2,1,9), true, (93/1000)⟩, ⟨areaIndex (2,5,9), true, (93/1000)⟩, ⟨areaIndex (2,5,1), true, (190743992899/759275000000)⟩, ⟨areaIndex (2,4,8), true, (279/1000)⟩, ⟨areaIndex (2,4,6), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (23343/55000)⟩, ⟨areaIndex (2,4,5), true, (279/1000)⟩, ⟨areaIndex (2,3,9), true, (279/1000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (2,3,1), true, (279/1000)⟩, ⟨areaIndex (2,3,5), true, (279/1000)⟩, ⟨areaIndex (2,3,4), true, (279/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,1,8), true, (93/1000)⟩, ⟨areaIndex (0,5,9), true, (93/1000)⟩, ⟨areaIndex (0,5,1), true, (93/1000)⟩, ⟨areaIndex (0,4,9), true, (279/1000)⟩, ⟨areaIndex (0,4,7), true, (93/1000)⟩, ⟨areaIndex (0,4,5), true, (279/1000)⟩, ⟨areaIndex (0,3,8), true, (93/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,5), true, (23343/55000)⟩, ⟨areaIndex (0,3,4), true, (190743992899/759275000000)⟩, ⟨areaIndex (0,2,9), true, (93/1000)⟩, ⟨areaIndex (0,2,8), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,5), true, (556731883/3465055000)⟩, ⟨areaIndex (0,2,3), true, (279/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,8,9) false (1990252117/2772044000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((1990252117/2772044000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((31657/55000))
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
    cap_seed hs (2,5,8) false (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((2908323117/3465055000))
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
    cap_seed hs (0,4,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((2908323117/3465055000))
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
    cap_seed hs (0,3,4) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((2908323117/3465055000))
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
    cap_seed hs (0,2,3) true (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((5983173/13805000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (0,2,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C1

namespace C2
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,4,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,3,4,1,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,2,4,5⟩
def clause : Clause := [(rel.index facts false).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,2,4,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,2,5,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,4,1,6,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,0,2,5,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,2,5,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨4,2,5,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨4,3,5,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨5,0,3,4,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨5,3,4,1,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨5,3,1,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨1,2,3,4,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C19

namespace C20
def rel : Relation := Relation.six 0 3 2 4 6 8
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def rel : Relation := Relation.six 0 3 2 6 8 9
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def rel : Relation := Relation.six 2 4 3 1 6 8
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def rel : Relation := Relation.six 2 8 0 3 4 5
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def rel : Relation := Relation.six 3 5 0 4 7 9
def clause : Clause := [(rel.index facts false).getD []]
end C25

namespace C26
def rel : Relation := Relation.six 3 5 4 1 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def rel : Relation := Relation.six 4 1 0 2 3 9
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def rel : Relation := Relation.six 4 1 0 2 8 9
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def rel : Relation := Relation.six 4 1 3 5 7 9
def clause : Clause := [(rel.index facts false).getD []]
end C29

namespace C30
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def rel : Relation := Relation.six 7 9 2 3 4 1
def clause : Clause := [(rel.index facts false).getD []]
end C31

namespace C32
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C33

namespace C34
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C38

namespace C39
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C42

namespace C43
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C46

namespace C47
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C47

namespace C48
def terms : SignedPoly := [((249/1000),[]), (-1,[(8,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C48

namespace C49
def terms : SignedPoly := [((249/1000),[]), (-1,[(9,1,0)])]
def clause : Clause := [(terms.index facts).getD []]
end C49

namespace C50
def terms : SignedPoly := earSupportTerms (8,4,5,0,2) true (23716/15625)
def clause : Clause := [(terms.index facts).getD []]
end C50

namespace C51
def terms : SignedPoly := earSupportTerms (5,0,2,8,4) true (33124/15625)
def clause : Clause := [(terms.index facts).getD []]
end C51

namespace C52
def terms : SignedPoly := earSupportTerms (9,0,2,8,4) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C52

namespace C53
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C56

namespace C57
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C58

namespace C59
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C60

namespace C61
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [(rel.index facts false).getD []]
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨2,4,1,6,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨3,0,5,6,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨4,3,1,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C64

namespace C65
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C65

namespace C66
def rel : Relation := Relation.six 2 6 3 4 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C66

namespace C67
def rel : Relation := Relation.six 2 8 3 4 5 6
def clause : Clause := [(rel.index facts false).getD []]
end C67

namespace C68
def rel : Relation := Relation.six 3 6 0 2 4 9
def clause : Clause := [(rel.index facts false).getD []]
end C68

namespace C69
def rel : Relation := Relation.six 4 7 2 3 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C69

namespace C70
def rel : Relation := Relation.six 4 7 2 1 8 9
def clause : Clause := [(rel.index facts false).getD []]
end C70

namespace C71
def rel : Relation := Relation.six 6 8 3 4 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C71

namespace C72
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C72

namespace C73
def rel : Relation := Relation.quad (2,8,4,5) [6, 7] true
def clause : Clause := [(rel.index facts true).getD []]
end C73

namespace C74
def rel : Relation := Relation.quad (3,8,4,5) [7] true
def clause : Clause := [(rel.index facts true).getD []]
end C74

namespace C75
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨2,0,3,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨3,2,5,8,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C79

namespace C80
def rel : Relation := Relation.six 0 9 2 3 4 1
def clause : Clause := [(rel.index facts false).getD []]
end C80

namespace C81
def rel : Relation := Relation.six 2 8 0 3 5 6
def clause : Clause := [(rel.index facts false).getD []]
end C81

namespace C82
def rel : Relation := Relation.six 4 7 2 3 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C82

namespace C83
def rel : Relation := Relation.affine (0,4,1,9)
def clause : Clause := [(rel.index facts false).getD []]
end C83

namespace C84
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨8,2,3,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C85

namespace C86
def rel : Relation := Relation.affine (0,4,5,8)
def clause : Clause := [(rel.index facts false).getD []]
end C86

namespace C87
def rel : Relation := Relation.six 4 9 2 5 1 7
def clause : Clause := [(rel.index facts false).getD []]
end C87

namespace C88
def rel : Relation := Relation.six 3 6 0 2 4 1
def clause : Clause := [(rel.index facts false).getD []]
end C88

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel true (by decide) (by decide +kernel),
    equation_clause hs C2.rel true (by decide) (by decide +kernel),
    equation_clause hs C3.rel false (by decide) (by decide +kernel),
    equation_clause hs C4.rel false (by decide) (by decide +kernel),
    equation_clause hs C5.rel true (by decide) (by decide +kernel),
    equation_clause hs C6.rel false (by decide) (by decide +kernel),
    equation_clause hs C7.rel false (by decide) (by decide +kernel),
    equation_clause hs C8.rel true (by decide) (by decide +kernel),
    equation_clause hs C9.rel true (by decide) (by decide +kernel),
    equation_clause hs C10.rel true (by decide) (by decide +kernel),
    equation_clause hs C11.rel false (by decide) (by decide +kernel),
    equation_clause hs C12.rel false (by decide) (by decide +kernel),
    equation_clause hs C13.rel false (by decide) (by decide +kernel),
    equation_clause hs C14.rel false (by decide) (by decide +kernel),
    equation_clause hs C15.rel true (by decide) (by decide +kernel),
    equation_clause hs C16.rel true (by decide) (by decide +kernel),
    equation_clause hs C17.rel false (by decide) (by decide +kernel),
    equation_clause hs C18.rel false (by decide) (by decide +kernel),
    equation_clause hs C19.rel false (by decide) (by decide +kernel),
    equation_clause hs C20.rel true (by decide) (by decide +kernel),
    equation_clause hs C21.rel true (by decide) (by decide +kernel),
    equation_clause hs C22.rel true (by decide) (by decide +kernel),
    equation_clause hs C23.rel true (by decide) (by decide +kernel),
    equation_clause hs C24.rel true (by decide) (by decide +kernel),
    equation_clause hs C25.rel false (by decide) (by decide +kernel),
    equation_clause hs C26.rel true (by decide) (by decide +kernel),
    equation_clause hs C27.rel true (by decide) (by decide +kernel),
    equation_clause hs C28.rel true (by decide) (by decide +kernel),
    equation_clause hs C29.rel false (by decide) (by decide +kernel),
    equation_clause hs C30.rel true (by decide) (by decide +kernel),
    equation_clause hs C31.rel false (by decide) (by decide +kernel),
    equation_clause hs C32.rel true (by decide) (by decide +kernel),
    equation_clause hs C33.rel false (by decide) (by decide +kernel),
    equation_clause hs C34.rel true (by decide) (by decide +kernel),
    equation_clause hs C35.rel true (by decide) (by decide +kernel),
    equation_clause hs C36.rel true (by decide) (by decide +kernel),
    equation_clause hs C37.rel true (by decide) (by decide +kernel),
    equation_clause hs C38.rel false (by decide) (by decide +kernel),
    equation_clause hs C39.rel true (by decide) (by decide +kernel),
    equation_clause hs C40.rel true (by decide) (by decide +kernel),
    equation_clause hs C41.rel true (by decide) (by decide +kernel),
    equation_clause hs C42.rel false (by decide) (by decide +kernel),
    equation_clause hs C43.rel true (by decide) (by decide +kernel),
    equation_clause hs C44.rel true (by decide) (by decide +kernel),
    signed_clause hs C45.terms (by simpa [C45.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C46.terms (by
      have h := p.upper_area.1
      norm_num [C46.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C47.terms (by
      have h := p.upper_area.2
      norm_num [C47.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C48.terms (by
      have hO := p.occupied_ear 0 0 (by decide) (triangleTests_sound (a := 0) (b := 2) (c := 3) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 0) (j := 3) (by decide) hO
      change sarea (W 8) (W 4) (W 5) < 249/1000 at hcap
      norm_num [C48.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C49.terms (by
      have hO := p.occupied_ear 0 0 (by decide) (triangleTests_sound (a := 0) (b := 2) (c := 3) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 0) (j := 6) (by decide) hO
      change sarea (W 9) (W 1) (W 0) < 249/1000 at hcap
      norm_num [C49.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 8 4 5 0 2 true (38/125) (66/125) (2/5) (23716/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (8,4,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,0) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,0) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,0,2) true (2/5) (556731883/3465055000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (5,0,2) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 5 0 2 false
              [(1,[0, 1]), (-1,[0, 4]), (-1,[1])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]))) (by decide +kernel),
    ear_support_clause hs 5 0 2 8 4 true (2/5) (66/125) (66/125) (33124/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (5,0,2) true (2/5) (556731883/3465055000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (5,0,2) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 5 0 2 false
              [(1,[0, 1]), (-1,[0, 4]), (-1,[1])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (0,2,8) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (2,8,4) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,8,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 9 0 2 8 4 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (9,0,2) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,0,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,2,8) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (2,8,4) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,8,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    equation_clause hs C53.rel true (by decide) (by decide +kernel),
    equation_clause hs C54.rel true (by decide) (by decide +kernel),
    equation_clause hs C55.rel true (by decide) (by decide +kernel),
    equation_clause hs C56.rel false (by decide) (by decide +kernel),
    equation_clause hs C57.rel true (by decide) (by decide +kernel),
    equation_clause hs C58.rel false (by decide) (by decide +kernel),
    equation_clause hs C59.rel true (by decide) (by decide +kernel),
    equation_clause hs C60.rel true (by decide) (by decide +kernel),
    equation_clause hs C61.rel false (by decide) (by decide +kernel),
    equation_clause hs C62.rel true (by decide) (by decide +kernel),
    equation_clause hs C63.rel false (by decide) (by decide +kernel),
    equation_clause hs C64.rel false (by decide) (by decide +kernel),
    equation_clause hs C65.rel false (by decide) (by decide +kernel),
    equation_clause hs C66.rel true (by decide) (by decide +kernel),
    equation_clause hs C67.rel false (by decide) (by decide +kernel),
    equation_clause hs C68.rel false (by decide) (by decide +kernel),
    equation_clause hs C69.rel false (by decide) (by decide +kernel),
    equation_clause hs C70.rel false (by decide) (by decide +kernel),
    equation_clause hs C71.rel true (by decide) (by decide +kernel),
    equation_clause hs C72.rel false (by decide) (by decide +kernel),
    quad_cost_clause p.domain hs (2,8,4,5) [6, 7] true (by decide +kernel),
    quad_cost_clause p.domain hs (3,8,4,5) [7] true (by decide +kernel),
    equation_clause hs C75.rel false (by decide) (by decide +kernel),
    equation_clause hs C76.rel true (by decide) (by decide +kernel),
    equation_clause hs C77.rel true (by decide) (by decide +kernel),
    equation_clause hs C78.rel true (by decide) (by decide +kernel),
    equation_clause hs C79.rel false (by decide) (by decide +kernel),
    equation_clause hs C80.rel false (by decide) (by decide +kernel),
    equation_clause hs C81.rel false (by decide) (by decide +kernel),
    equation_clause hs C82.rel true (by decide) (by decide +kernel),
    equation_clause hs C83.rel false (by decide) (by decide +kernel),
    equation_clause hs C84.rel true (by decide) (by decide +kernel),
    equation_clause hs C85.rel false (by decide) (by decide +kernel),
    equation_clause hs C86.rel false (by decide) (by decide +kernel),
    equation_clause hs C87.rel false (by decide) (by decide +kernel),
    equation_clause hs C88.rel false (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [13, 53, 48], ⟨areaIndex (3,4,6), false, (47399/100000)⟩⟩, ⟨.polynomial 1, [5, 37, 31], ⟨areaIndex (3,4,7), false, (194791/500000)⟩⟩, ⟨.polynomial 2, [4, 32, 29], ⟨areaIndex (5,1,7), false, (194791/500000)⟩⟩, ⟨.polynomial 3, [76, 64, 71, 70, 22], ⟨areaIndex (0,3,9), true, (9167/62500)⟩⟩, ⟨.polynomial 4, [77, 64, 75, 70, 22], ⟨areaIndex (0,3,1), true, (11851/125000)⟩⟩, ⟨.polynomial 5, [78, 54, 76, 61, 16], ⟨areaIndex (0,2,4), true, (21873/100000)⟩⟩, ⟨.polynomial 6, [60, 54, 59, 55, 19], ⟨areaIndex (2,1,6), true, (99119/1000000)⟩⟩, ⟨.polynomial 7, [80, 47, 73, 63, 19], ⟨areaIndex (0,3,4), true, (260633/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (0,3,4), true, (260633/1000000)⟩, ⟨areaIndex (2,1,6), true, (99119/1000000)⟩, ⟨areaIndex (0,2,4), true, (21873/100000)⟩, ⟨areaIndex (0,3,1), true, (11851/125000)⟩, ⟨areaIndex (0,3,9), true, (9167/62500)⟩, ⟨areaIndex (5,1,7), false, (194791/500000)⟩, ⟨areaIndex (3,4,7), false, (194791/500000)⟩, ⟨areaIndex (3,4,6), false, (47399/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [0, 61, 73, 64, 28], ⟨areaIndex (3,4,6), true, (57897/500000)⟩⟩, ⟨.polynomial 9, [75, 62, 74, 64, 29], ⟨areaIndex (3,5,6), true, (75469/500000)⟩⟩, ⟨.polynomial 10, [49, 43, 48, 44, 9], ⟨areaIndex (3,1,8), true, (1269/12500)⟩⟩, ⟨.polynomial 11, [5, 40, 74, 58, 21], ⟨areaIndex (0,4,8), true, (71147/500000)⟩⟩, ⟨.polynomial 12, [62, 39, 61, 42, 14], ⟨areaIndex (2,4,7), true, (22731/200000)⟩⟩, ⟨.polynomial 13, [62, 42, 60, 44, 23], ⟨areaIndex (4,1,8), true, (170017/1000000)⟩⟩, ⟨.polynomial 14, [54, 41, 53, 44, 16], ⟨areaIndex (3,4,7), true, (22731/200000)⟩⟩, ⟨.polynomial 15, [81, 45, 78, 51, 19], ⟨areaIndex (0,5,7), true, (22731/200000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (0,5,7), true, (22731/200000)⟩, ⟨areaIndex (3,4,7), true, (22731/200000)⟩, ⟨areaIndex (4,1,8), true, (170017/1000000)⟩, ⟨areaIndex (2,4,7), true, (22731/200000)⟩, ⟨areaIndex (0,4,8), true, (71147/500000)⟩, ⟨areaIndex (3,1,8), true, (1269/12500)⟩, ⟨areaIndex (3,5,6), true, (75469/500000)⟩, ⟨areaIndex (3,4,6), true, (57897/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [53, 46, 52, 47, 20], ⟨areaIndex (5,1,7), true, (22731/200000)⟩⟩, ⟨.polynomial 17, [54, 39, 53, 40, 14], ⟨areaIndex (3,5,9), true, (30879/250000)⟩⟩, ⟨.polynomial 18, [89, 44, 75, 67, 23], ⟨areaIndex (0,4,1), true, (22731/200000)⟩⟩, ⟨.polynomial 19, [73, 45, 63, 58, 28], ⟨areaIndex (3,1,9), true, (66921/500000)⟩⟩, ⟨.polynomial 20, [68, 84, 63, 12, 67, 85, 40], ⟨areaIndex (4,6,8), true, (135749/1000000)⟩⟩, ⟨.polynomial 21, [64, 17, 62, 86, 63, 85, 41], ⟨areaIndex (6,8,9), true, (1739/15625)⟩⟩, ⟨.polynomial 22, [56, 69, 55, 71, 11, 70, 35], ⟨areaIndex (1,6,8), true, (7089/62500)⟩⟩, ⟨.polynomial 23, [63, 93, 86, 76, 89, 71, 39], ⟨areaIndex (2,5,6), true, (54427/500000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (2,5,6), true, (54427/500000)⟩, ⟨areaIndex (1,6,8), true, (7089/62500)⟩, ⟨areaIndex (6,8,9), true, (1739/15625)⟩, ⟨areaIndex (4,6,8), true, (135749/1000000)⟩, ⟨areaIndex (3,1,9), true, (66921/500000)⟩, ⟨areaIndex (0,4,1), true, (22731/200000)⟩, ⟨areaIndex (3,5,9), true, (30879/250000)⟩, ⟨areaIndex (5,1,7), true, (22731/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [64, 93, 87, 76, 90, 71, 30], ⟨areaIndex (0,3,4), true, (52947/200000)⟩⟩, ⟨.polynomial 25, [87, 7, 49, 91, 86, 61, 29], ⟨areaIndex (0,7,9), true, (33403/250000)⟩⟩, ⟨.polynomial 26, [53, 8, 50, 63, 52, 62, 30], ⟨areaIndex (1,7,9), true, (33403/250000)⟩⟩, ⟨.polynomial 27, [100, 53, 78, 8, 95, 66, 36], ⟨areaIndex (0,3,9), true, (8501/50000)⟩⟩, ⟨.polynomial 28, [97, 54, 69, 9, 96, 14, 37], ⟨areaIndex (0,8,9), true, (143027/1000000)⟩⟩, ⟨.polynomial 29, [65, 55, 51, 68, 11, 56, 31], ⟨areaIndex (3,7,9), true, (33403/250000)⟩⟩, ⟨.polynomial 30, [86, 13, 79, 66, 84, 60, 33], ⟨areaIndex (2,5,7), true, (110813/1000000)⟩⟩, ⟨.polynomial 31, [87, 4, 80, 1, 85, 55, 34], ⟨areaIndex (2,7,9), true, (136831/1000000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (2,7,9), true, (136831/1000000)⟩, ⟨areaIndex (2,5,7), true, (110813/1000000)⟩, ⟨areaIndex (3,7,9), true, (33403/250000)⟩, ⟨areaIndex (0,8,9), true, (143027/1000000)⟩, ⟨areaIndex (0,3,9), true, (8501/50000)⟩, ⟨areaIndex (1,7,9), true, (33403/250000)⟩, ⟨areaIndex (0,7,9), true, (33403/250000)⟩, ⟨areaIndex (0,3,4), true, (52947/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [94, 16, 62], ⟨areaIndex (0,4,5), true, (59931/200000)⟩⟩, ⟨.polynomial 33, [95, 7, 57], ⟨areaIndex (0,4,9), true, (79903/250000)⟩⟩, ⟨.polynomial 34, [87, 82, 25], ⟨areaIndex (2,3,4), true, (150897/500000)⟩⟩, ⟨.polynomial 35, [88, 11, 25], ⟨areaIndex (2,3,5), true, (44099/125000)⟩⟩, ⟨.polynomial 36, [23, 5, 66], ⟨areaIndex (2,4,5), true, (79367/250000)⟩⟩, ⟨.polynomial 37, [85, 80, 16], ⟨areaIndex (2,4,8), true, (321749/1000000)⟩⟩, ⟨.polynomial 38, [25, 6, 62], ⟨areaIndex (2,4,9), true, (171743/500000)⟩⟩, ⟨.polynomial 39, [32, 82, 16], ⟨areaIndex (2,1,8), true, (305543/1000000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (2,1,8), true, (305543/1000000)⟩, ⟨areaIndex (2,4,9), true, (171743/500000)⟩, ⟨areaIndex (2,4,8), true, (321749/1000000)⟩, ⟨areaIndex (2,4,5), true, (79367/250000)⟩, ⟨areaIndex (2,3,5), true, (44099/125000)⟩, ⟨areaIndex (2,3,4), true, (150897/500000)⟩, ⟨areaIndex (0,4,9), true, (79903/250000)⟩, ⟨areaIndex (0,4,5), true, (59931/200000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [83, 82, 18], ⟨areaIndex (2,8,9), true, (18581/62500)⟩⟩, ⟨.polynomial 41, [26, 77, 71], ⟨areaIndex (3,4,5), true, (59931/200000)⟩⟩, ⟨.polynomial 42, [27, 12, 66], ⟨areaIndex (3,4,9), true, (340267/1000000)⟩⟩, ⟨.polynomial 43, [73, 70, 26], ⟨areaIndex (4,5,1), true, (59931/200000)⟩⟩, ⟨.polynomial 44, [71, 68, 17], ⟨areaIndex (4,1,9), true, (79903/250000)⟩⟩, ⟨.polynomial 45, [10], ⟨areaIndex (2,3,1), true, (150897/500000)⟩⟩, ⟨.polynomial 46, [2], ⟨areaIndex (3,4,1), false, (140069/200000)⟩⟩, ⟨.polynomial 47, [5], ⟨areaIndex (3,5,1), false, (140069/200000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (3,5,1), false, (140069/200000)⟩, ⟨areaIndex (3,4,1), false, (140069/200000)⟩, ⟨areaIndex (2,3,1), true, (150897/500000)⟩, ⟨areaIndex (4,1,9), true, (79903/250000)⟩, ⟨areaIndex (4,5,1), true, (59931/200000)⟩, ⟨areaIndex (3,4,9), true, (340267/1000000)⟩, ⟨areaIndex (3,4,5), true, (59931/200000)⟩, ⟨areaIndex (2,8,9), true, (18581/62500)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [], ⟨areaIndex (4,5,8), false, (249/1000)⟩⟩, ⟨.polynomial 49, [], ⟨areaIndex (0,1,9), false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,4, false⟩, [70, 103, 115, 120, 25, 15], ⟨areaIndex (3,4,6), true, (24313/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,5, false⟩, [71, 104, 116, 121, 117, 15], ⟨areaIndex (3,5,6), true, (166773/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,5, false⟩, [72, 105, 117, 122, 19, 15, 10], ⟨areaIndex (4,5,6), true, (303477/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [73, 106, 118, 123, 115, 40, 38], ⟨areaIndex (4,6,7), true, (12733/125000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,8, true⟩, [74, 107, 119, 124, 42, 16, 92], ⟨areaIndex (4,6,8), true, (76331/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,7, true⟩, [75, 108, 120, 125, 39, 24, 91], ⟨areaIndex (5,6,7), true, (50627/500000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (5,6,7), true, (50627/500000)⟩, ⟨areaIndex (4,6,8), true, (76331/500000)⟩, ⟨areaIndex (4,6,7), true, (12733/125000)⟩, ⟨areaIndex (4,5,6), true, (303477/1000000)⟩, ⟨areaIndex (3,5,6), true, (166773/1000000)⟩, ⟨areaIndex (3,4,6), true, (24313/200000)⟩, ⟨areaIndex (0,1,9), false, (249/1000)⟩, ⟨areaIndex (4,5,8), false, (249/1000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 1,8, true⟩, [76, 109, 121, 126, 114, 16, 45], ⟨areaIndex (1,6,8), true, (28087/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 8,9, false⟩, [77, 110, 122, 127, 28, 16, 89], ⟨areaIndex (6,8,9), true, (36893/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [71, 7, 106, 111, 126, 30, 24], ⟨areaIndex (0,6,9), true, (27157/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,9, true⟩, [72, 8, 107, 112, 103, 39, 14], ⟨areaIndex (1,6,9), true, (130687/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [68, 5, 103, 108, 109, 20], ⟨areaIndex (2,1,6), true, (102859/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 3,4, true⟩, [69, 6, 104, 109, 74, 99], ⟨areaIndex (3,4,6), false, (92177/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 3,5, true⟩, [70, 7, 105, 110, 74, 20, 97], ⟨areaIndex (3,5,6), false, (9709/20000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 4,5, true⟩, [71, 8, 106, 111, 73, 14], ⟨areaIndex (4,5,6), false, (53063/100000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (4,5,6), false, (53063/100000)⟩, ⟨areaIndex (3,5,6), false, (9709/20000)⟩, ⟨areaIndex (3,4,6), false, (92177/200000)⟩, ⟨areaIndex (2,1,6), true, (102859/1000000)⟩, ⟨areaIndex (1,6,9), true, (130687/1000000)⟩, ⟨areaIndex (0,6,9), true, (27157/200000)⟩, ⟨areaIndex (6,8,9), true, (36893/250000)⟩, ⟨areaIndex (1,6,8), true, (28087/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [68, 94, 100, 49, 130, 31], ⟨areaIndex (0,5,7), true, (1828/15625)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,4, true⟩, [69, 95, 101, 50, 30, 75], ⟨areaIndex (2,4,7), false, (52283/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [70, 96, 102, 51, 117, 27, 111], ⟨areaIndex (2,7,9), true, (6541/40000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [71, 97, 103, 52, 104, 23], ⟨areaIndex (5,1,7), true, (1828/15625)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,9, true⟩, [4, 12, 14, 98, 34, 127, 9], ⟨areaIndex (0,7,9), true, (7187/50000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 1,9, true⟩, [5, 13, 15, 99, 24, 92, 9], ⟨areaIndex (1,7,9), true, (71423/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [71, 0, 94, 97, 119, 31], ⟨areaIndex (2,4,7), true, (62037/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [72, 1, 95, 98, 110, 28], ⟨areaIndex (3,4,7), true, (61777/500000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (3,4,7), true, (61777/500000)⟩, ⟨areaIndex (2,4,7), true, (62037/500000)⟩, ⟨areaIndex (1,7,9), true, (71423/500000)⟩, ⟨areaIndex (0,7,9), true, (7187/50000)⟩, ⟨areaIndex (5,1,7), true, (1828/15625)⟩, ⟨areaIndex (2,7,9), true, (6541/40000)⟩, ⟨areaIndex (2,4,7), false, (52283/125000)⟩, ⟨areaIndex (0,5,7), true, (1828/15625)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 5,1, true⟩, [73, 2, 96, 99, 74, 95], ⟨areaIndex (5,1,7), false, (93639/250000)⟩⟩, ⟨.polynomial 50, [35, 90], ⟨areaIndex (0,4,8), true, (24967/125000)⟩⟩, ⟨.polynomial 51, [41, 25], ⟨areaIndex (0,5,8), true, (132229/500000)⟩⟩, ⟨.polynomial 52, [41, 75], ⟨areaIndex (0,8,9), true, (39109/200000)⟩⟩, ⟨.polynomial 53, [138, 11, 106], ⟨areaIndex (0,4,5), true, (18937/62500)⟩⟩, ⟨.polynomial 54, [139, 8, 101], ⟨areaIndex (0,4,9), true, (16487/50000)⟩⟩, ⟨.polynomial 0, [131, 126, 27], ⟨areaIndex (2,3,4), true, (61513/200000)⟩⟩, ⟨.polynomial 55, [132, 55, 27], ⟨areaIndex (2,3,5), true, (368627/1000000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (2,3,5), true, (368627/1000000)⟩, ⟨areaIndex (2,3,4), true, (61513/200000)⟩, ⟨areaIndex (0,4,9), true, (16487/50000)⟩, ⟨areaIndex (0,4,5), true, (18937/62500)⟩, ⟨areaIndex (0,8,9), true, (39109/200000)⟩, ⟨areaIndex (0,5,8), true, (132229/500000)⟩, ⟨areaIndex (0,4,8), true, (24967/125000)⟩, ⟨areaIndex (5,1,7), false, (93639/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 56, [128, 123, 25], ⟨areaIndex (2,4,8), true, (169331/500000)⟩⟩, ⟨.polynomial 57, [10, 14, 105], ⟨areaIndex (2,4,9), true, (380599/1000000)⟩⟩, ⟨.polynomial 58, [21, 125, 25], ⟨areaIndex (2,1,8), true, (168147/500000)⟩⟩, ⟨.polynomial 59, [126, 125, 25], ⟨areaIndex (2,8,9), true, (83393/250000)⟩⟩, ⟨.polynomial 1, [12, 120, 114], ⟨areaIndex (3,4,5), true, (154777/500000)⟩⟩, ⟨.polynomial 60, [13, 55, 109], ⟨areaIndex (3,4,9), true, (175083/500000)⟩⟩, ⟨.polynomial 2, [116, 113, 18], ⟨areaIndex (4,5,1), true, (18937/62500)⟩⟩, ⟨.polynomial 61, [114, 111, 17], ⟨areaIndex (4,1,9), true, (164423/500000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (4,1,9), true, (164423/500000)⟩, ⟨areaIndex (4,5,1), true, (18937/62500)⟩, ⟨areaIndex (3,4,9), true, (175083/500000)⟩, ⟨areaIndex (3,4,5), true, (154777/500000)⟩, ⟨areaIndex (2,8,9), true, (83393/250000)⟩, ⟨areaIndex (2,1,8), true, (168147/500000)⟩, ⟨areaIndex (2,4,9), true, (380599/1000000)⟩, ⟨areaIndex (2,4,8), true, (169331/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 62, [137, 131, 136, 5, 96], ⟨areaIndex (2,1,6), true, (13399/125000)⟩⟩, ⟨.polynomial 7, [162, 4, 155, 10, 101], ⟨areaIndex (0,3,4), true, (144027/500000)⟩⟩, ⟨.polynomial 9, [156, 143, 155, 10, 110], ⟨areaIndex (3,5,6), true, (170171/1000000)⟩⟩, ⟨.polynomial 63, [157, 124, 156, 126, 28], ⟨areaIndex (0,3,8), true, (24781/250000)⟩⟩, ⟨.polynomial 10, [131, 125, 130, 126, 30], ⟨areaIndex (3,1,8), true, (104407/1000000)⟩⟩, ⟨.polynomial 64, [132, 117, 7, 120, 94], ⟨areaIndex (3,4,7), true, (125153/1000000)⟩⟩, ⟨.polynomial 15, [160, 124, 17, 130, 98], ⟨areaIndex (0,5,7), true, (117531/1000000)⟩⟩, ⟨.polynomial 16, [132, 125, 131, 8, 99], ⟨areaIndex (5,1,7), true, (117531/1000000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (5,1,7), true, (117531/1000000)⟩, ⟨areaIndex (0,5,7), true, (117531/1000000)⟩, ⟨areaIndex (3,4,7), true, (125153/1000000)⟩, ⟨areaIndex (3,1,8), true, (104407/1000000)⟩, ⟨areaIndex (0,3,8), true, (24781/250000)⟩, ⟨areaIndex (3,5,6), true, (170171/1000000)⟩, ⟨areaIndex (0,3,4), true, (144027/500000)⟩, ⟨areaIndex (2,1,6), true, (13399/125000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 17, [133, 118, 132, 119, 23], ⟨areaIndex (3,5,9), true, (128471/1000000)⟩⟩, ⟨.polynomial 18, [168, 9, 154, 146, 112], ⟨areaIndex (2,1,9), true, (46517/500000)⟩⟩, ⟨.polynomial 19, [52, 10, 0, 137, 107], ⟨areaIndex (3,1,9), true, (158277/1000000)⟩⟩, ⟨.polynomial 20, [147, 7, 142, 9, 18, 164, 119], ⟨areaIndex (4,6,8), true, (623/4000)⟩⟩, ⟨.polynomial 65, [15, 11, 13, 153, 137, 148, 53], ⟨areaIndex (2,5,6), true, (143973/1000000)⟩⟩, ⟨.polynomial 66, [13, 154, 2, 149, 15, 12, 54], ⟨areaIndex (2,6,9), true, (2957/25000)⟩⟩, ⟨.polynomial 24, [17, 171, 25, 154, 168, 21, 108], ⟨areaIndex (0,3,4), true, (307719/1000000)⟩⟩, ⟨.polynomial 67, [18, 146, 50, 155, 12, 22, 109], ⟨areaIndex (3,4,6), true, (136587/1000000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (3,4,6), true, (136587/1000000)⟩, ⟨areaIndex (0,3,4), true, (307719/1000000)⟩, ⟨areaIndex (2,6,9), true, (2957/25000)⟩, ⟨areaIndex (2,5,6), true, (143973/1000000)⟩, ⟨areaIndex (4,6,8), true, (623/4000)⟩, ⟨areaIndex (3,1,9), true, (158277/1000000)⟩, ⟨areaIndex (2,1,9), true, (46517/500000)⟩, ⟨areaIndex (3,5,9), true, (128471/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 68, [22, 169, 26, 157, 172, 0, 123], ⟨areaIndex (3,6,9), true, (2283/20000)⟩⟩, ⟨.polynomial 29, [141, 17, 127, 144, 8, 132, 107], ⟨areaIndex (3,7,9), true, (71233/500000)⟩⟩, ⟨.polynomial 69, [26, 133, 152, 12, 60, 136, 58], ⟨areaIndex (2,4,7), true, (133919/1000000)⟩⟩, ⟨.polynomial 70, [24, 131, 23, 134, 9, 132, 41], ⟨areaIndex (1,8,9), true, (42407/250000)⟩⟩, ⟨.polynomial 30, [29, 12, 157, 144, 62, 138, 61], ⟨areaIndex (2,5,7), true, (2961/20000)⟩⟩, ⟨.polynomial 71, [21, 142, 10, 9, 23, 52, 62], ⟨areaIndex (6,8,9), true, (149083/1000000)⟩⟩, ⟨.polynomial 31, [31, 40, 159, 4, 64, 134, 63], ⟨areaIndex (2,7,9), true, (23643/125000)⟩⟩, ⟨.polynomial 32, [173, 16, 141], ⟨areaIndex (0,4,5), true, (303531/1000000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (0,4,5), true, (303531/1000000)⟩, ⟨areaIndex (2,7,9), true, (23643/125000)⟩, ⟨areaIndex (6,8,9), true, (149083/1000000)⟩, ⟨areaIndex (2,5,7), true, (2961/20000)⟩, ⟨areaIndex (1,8,9), true, (42407/250000)⟩, ⟨areaIndex (2,4,7), true, (133919/1000000)⟩, ⟨areaIndex (3,7,9), true, (71233/500000)⟩, ⟨areaIndex (3,6,9), true, (2283/20000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 34, [165, 160, 8], ⟨areaIndex (2,3,4), true, (322587/1000000)⟩⟩, ⟨.polynomial 35, [166, 12, 22], ⟨areaIndex (2,3,5), true, (50893/125000)⟩⟩, ⟨.polynomial 72, [167, 12, 9], ⟨areaIndex (2,3,9), true, (32543/100000)⟩⟩, ⟨.polynomial 36, [8, 6, 145], ⟨areaIndex (2,4,5), true, (374969/1000000)⟩⟩, ⟨.polynomial 37, [164, 159, 16], ⟨areaIndex (2,4,8), true, (1367/4000)⟩⟩, ⟨.polynomial 38, [10, 6, 141], ⟨areaIndex (2,4,9), true, (416063/1000000)⟩⟩, ⟨.polynomial 39, [29, 161, 61], ⟨areaIndex (2,1,8), true, (340627/1000000)⟩⟩, ⟨.polynomial 40, [162, 17, 9], ⟨areaIndex (2,8,9), true, (360363/1000000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (2,8,9), true, (360363/1000000)⟩, ⟨areaIndex (2,1,8), true, (340627/1000000)⟩, ⟨areaIndex (2,4,9), true, (416063/1000000)⟩, ⟨areaIndex (2,4,8), true, (1367/4000)⟩, ⟨areaIndex (2,4,5), true, (374969/1000000)⟩, ⟨areaIndex (2,3,9), true, (32543/100000)⟩, ⟨areaIndex (2,3,5), true, (50893/125000)⟩, ⟨areaIndex (2,3,4), true, (322587/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 41, [26, 156, 150], ⟨areaIndex (3,4,5), true, (311153/1000000)⟩⟩, ⟨.polynomial 42, [27, 15, 145], ⟨areaIndex (3,4,9), true, (360619/1000000)⟩⟩, ⟨.polynomial 43, [152, 149, 26], ⟨areaIndex (4,5,1), true, (303531/1000000)⟩⟩, ⟨.polynomial 73, [74], ⟨areaIndex (2,5,8), true, (99/200)⟩⟩, ⟨.polynomial 74, [75], ⟨areaIndex (3,5,8), true, (1/5)⟩⟩, ⟨.polynomial 45, [12], ⟨areaIndex (2,3,1), true, (322587/1000000)⟩⟩, ⟨.polynomial 46, [3], ⟨areaIndex (3,4,1), false, (696469/1000000)⟩⟩, ⟨.polynomial 47, [6], ⟨areaIndex (3,5,1), false, (688847/1000000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (3,5,1), false, (688847/1000000)⟩, ⟨areaIndex (3,4,1), false, (696469/1000000)⟩, ⟨areaIndex (2,3,1), true, (322587/1000000)⟩, ⟨areaIndex (3,5,8), true, (1/5)⟩, ⟨areaIndex (2,5,8), true, (99/200)⟩, ⟨areaIndex (4,5,1), true, (303531/1000000)⟩, ⟨areaIndex (3,4,9), true, (360619/1000000)⟩, ⟨areaIndex (3,4,5), true, (311153/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 3,5, false⟩, [148, 181, 193, 198, 194, 14], ⟨areaIndex (3,5,6), true, (44609/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,5, false⟩, [149, 182, 194, 199, 17, 13, 8], ⟨areaIndex (4,5,6), true, (64099/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [150, 183, 195, 200, 192, 23, 36], ⟨areaIndex (4,6,7), true, (108679/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,8, true⟩, [151, 184, 196, 201, 57, 14, 169], ⟨areaIndex (4,6,8), true, (169279/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,7, true⟩, [152, 185, 197, 202, 37, 23, 168], ⟨areaIndex (5,6,7), true, (27519/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,8, true⟩, [153, 186, 198, 203, 58, 9, 8], ⟨areaIndex (5,6,8), true, (69283/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,8, true⟩, [154, 187, 199, 204, 192, 15, 41], ⟨areaIndex (1,6,8), true, (148583/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 8,9, false⟩, [155, 188, 200, 205, 59, 15, 167], ⟨areaIndex (6,8,9), true, (86187/500000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (6,8,9), true, (86187/500000)⟩, ⟨areaIndex (1,6,8), true, (148583/1000000)⟩, ⟨areaIndex (5,6,8), true, (69283/250000)⟩, ⟨areaIndex (5,6,7), true, (27519/250000)⟩, ⟨areaIndex (4,6,8), true, (169279/1000000)⟩, ⟨areaIndex (4,6,7), true, (108679/1000000)⟩, ⟨areaIndex (4,5,6), true, (64099/200000)⟩, ⟨areaIndex (3,5,6), true, (44609/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [149, 32, 184, 189, 208, 202, 24], ⟨areaIndex (0,5,6), true, (108983/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,9, true⟩, [145, 5, 180, 185, 205, 59, 61], ⟨areaIndex (0,6,9), true, (140809/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [146, 6, 181, 186, 187, 19], ⟨areaIndex (2,1,6), true, (107803/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 1,9, true⟩, [147, 7, 182, 187, 41, 51, 31], ⟨areaIndex (1,6,9), true, (27411/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [144, 170, 176, 46, 206, 28], ⟨areaIndex (0,5,7), true, (58809/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [145, 171, 177, 47, 178, 18], ⟨areaIndex (5,1,7), true, (58809/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,9, true⟩, [78, 9, 11, 172, 64, 201, 4], ⟨areaIndex (0,7,9), true, (150489/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,4, true⟩, [79, 10, 12, 173, 153, 191], ⟨areaIndex (2,4,7), false, (409633/1000000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (2,4,7), false, (409633/1000000)⟩, ⟨areaIndex (0,7,9), true, (150489/1000000)⟩, ⟨areaIndex (5,1,7), true, (58809/500000)⟩, ⟨areaIndex (0,5,7), true, (58809/500000)⟩, ⟨areaIndex (1,6,9), true, (27411/200000)⟩, ⟨areaIndex (2,1,6), true, (107803/1000000)⟩, ⟨areaIndex (0,6,9), true, (140809/1000000)⟩, ⟨areaIndex (0,5,6), true, (108983/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 1,9, true⟩, [80, 11, 13, 174, 56, 167, 4], ⟨areaIndex (1,7,9), true, (74823/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [146, 0, 169, 172, 194, 27], ⟨areaIndex (2,4,7), true, (135801/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [147, 1, 170, 173, 185, 24], ⟨areaIndex (3,4,7), true, (63421/500000)⟩⟩, ⟨.polynomial 50, [30, 164], ⟨areaIndex (0,4,8), true, (212153/1000000)⟩⟩, ⟨.polynomial 51, [36, 99], ⟨areaIndex (0,5,8), true, (267879/1000000)⟩⟩, ⟨.polynomial 52, [71, 149], ⟨areaIndex (0,8,9), true, (100871/500000)⟩⟩, ⟨.polynomial 53, [212, 9, 180], ⟨areaIndex (0,4,5), true, (151809/500000)⟩⟩, ⟨.polynomial 54, [213, 8, 175], ⟨areaIndex (0,4,9), true, (336489/1000000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (0,4,9), true, (336489/1000000)⟩, ⟨areaIndex (0,4,5), true, (151809/500000)⟩, ⟨areaIndex (0,8,9), true, (100871/500000)⟩, ⟨areaIndex (0,5,8), true, (267879/1000000)⟩, ⟨areaIndex (0,4,8), true, (212153/1000000)⟩, ⟨areaIndex (3,4,7), true, (63421/500000)⟩, ⟨areaIndex (2,4,7), true, (135801/1000000)⟩, ⟨areaIndex (1,7,9), true, (74823/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 55, [205, 51, 23], ⟨areaIndex (2,3,5), true, (415409/1000000)⟩⟩, ⟨.polynomial 56, [201, 196, 21], ⟨areaIndex (2,4,8), true, (355279/1000000)⟩⟩, ⟨.polynomial 57, [8, 43, 178], ⟨areaIndex (2,4,9), true, (83589/200000)⟩⟩, ⟨.polynomial 75, [54, 198, 21], ⟨areaIndex (2,5,8), true, (102821/200000)⟩⟩, ⟨.polynomial 58, [17, 199, 21], ⟨areaIndex (2,1,8), true, (174693/500000)⟩⟩, ⟨.polynomial 59, [200, 55, 21], ⟨areaIndex (2,8,9), true, (191827/500000)⟩⟩, ⟨.polynomial 1, [11, 194, 188], ⟨areaIndex (3,4,5), true, (156421/500000)⟩⟩, ⟨.polynomial 60, [12, 53, 183], ⟨areaIndex (3,4,9), true, (90577/250000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (3,4,9), true, (90577/250000)⟩, ⟨areaIndex (3,4,5), true, (156421/500000)⟩, ⟨areaIndex (2,8,9), true, (191827/500000)⟩, ⟨areaIndex (2,1,8), true, (174693/500000)⟩, ⟨areaIndex (2,5,8), true, (102821/200000)⟩, ⟨areaIndex (2,4,9), true, (83589/200000)⟩, ⟨areaIndex (2,4,8), true, (355279/1000000)⟩, ⟨areaIndex (2,3,5), true, (415409/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 2, [190, 187, 18], ⟨areaIndex (4,5,1), true, (151809/500000)⟩⟩, ⟨.polynomial 61, [188, 185, 16], ⟨areaIndex (4,1,9), true, (167823/500000)⟩⟩, ⟨.polynomial 76, [235, 208, 233, 9, 173], ⟨areaIndex (0,2,5), true, (82367/500000)⟩⟩, ⟨.polynomial 62, [212, 206, 211, 6, 171], ⟨areaIndex (2,1,6), true, (109037/1000000)⟩⟩, ⟨.polynomial 77, [237, 39, 230, 216, 176], ⟨areaIndex (0,3,8), true, (126523/1000000)⟩⟩, ⟨.polynomial 78, [39, 40, 217, 202, 177], ⟨areaIndex (3,1,8), true, (1381/10000)⟩⟩, ⟨.polynomial 79, [218, 69, 51, 41, 178], ⟨areaIndex (3,8,9), true, (3197/31250)⟩⟩, ⟨.polynomial 64, [206, 191, 7, 194, 168], ⟨areaIndex (3,4,7), true, (25423/200000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (3,4,7), true, (25423/200000)⟩, ⟨areaIndex (3,8,9), true, (3197/31250)⟩, ⟨areaIndex (3,1,8), true, (1381/10000)⟩, ⟨areaIndex (0,3,8), true, (126523/1000000)⟩, ⟨areaIndex (2,1,6), true, (109037/1000000)⟩, ⟨areaIndex (0,2,5), true, (82367/500000)⟩, ⟨areaIndex (4,1,9), true, (167823/500000)⟩, ⟨areaIndex (4,5,1), true, (151809/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 15, [234, 198, 17, 204, 172], ⟨areaIndex (0,5,7), true, (1838/15625)⟩⟩, ⟨.polynomial 16, [206, 199, 205, 8, 173], ⟨areaIndex (5,1,7), true, (1838/15625)⟩⟩, ⟨.polynomial 18, [241, 8, 227, 219, 185], ⟨areaIndex (2,1,9), true, (93873/1000000)⟩⟩, ⟨.polynomial 19, [45, 9, 0, 210, 180], ⟨areaIndex (3,1,9), true, (168987/1000000)⟩⟩, ⟨.polynomial 20, [220, 7, 215, 69, 18, 237, 192], ⟨areaIndex (4,6,8), true, (84707/500000)⟩⟩, ⟨.polynomial 80, [60, 230, 212, 241, 47, 21, 182], ⟨areaIndex (0,3,9), true, (101551/500000)⟩⟩, ⟨.polynomial 65, [15, 10, 13, 227, 211, 222, 47], ⟨areaIndex (2,5,6), true, (9137/62500)⟩⟩, ⟨.polynomial 66, [13, 228, 3, 223, 15, 11, 48], ⟨areaIndex (2,6,9), true, (24821/200000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (2,6,9), true, (24821/200000)⟩, ⟨areaIndex (2,5,6), true, (9137/62500)⟩, ⟨areaIndex (0,3,9), true, (101551/500000)⟩, ⟨areaIndex (4,6,8), true, (84707/500000)⟩, ⟨areaIndex (3,1,9), true, (168987/1000000)⟩, ⟨areaIndex (2,1,9), true, (93873/1000000)⟩, ⟨areaIndex (5,1,7), true, (1838/15625)⟩, ⟨areaIndex (0,5,7), true, (1838/15625)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 81, [242, 219, 39, 228, 241, 20, 193], ⟨areaIndex (3,5,6), true, (9343/50000)⟩⟩, ⟨.polynomial 67, [18, 220, 47, 229, 0, 23, 183], ⟨areaIndex (3,4,6), true, (149271/1000000)⟩⟩, ⟨.polynomial 68, [23, 243, 26, 231, 246, 0, 197], ⟨areaIndex (3,6,9), true, (121803/1000000)⟩⟩, ⟨.polynomial 29, [215, 17, 201, 218, 82, 206, 181], ⟨areaIndex (3,7,9), true, (28713/200000)⟩⟩, ⟨.polynomial 69, [27, 207, 226, 12, 54, 210, 52], ⟨areaIndex (2,4,7), true, (145993/1000000)⟩⟩, ⟨.polynomial 82, [55, 205, 10, 13, 66, 208, 37], ⟨areaIndex (3,1,9), true, (176251/1000000)⟩⟩, ⟨.polynomial 70, [25, 206, 24, 209, 11, 207, 38], ⟨areaIndex (1,8,9), true, (23467/125000)⟩⟩, ⟨.polynomial 30, [70, 13, 232, 219, 57, 213, 56], ⟨areaIndex (2,5,7), true, (19279/125000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (2,5,7), true, (19279/125000)⟩, ⟨areaIndex (1,8,9), true, (23467/125000)⟩, ⟨areaIndex (3,1,9), true, (176251/1000000)⟩, ⟨areaIndex (2,4,7), true, (145993/1000000)⟩, ⟨areaIndex (3,7,9), true, (28713/200000)⟩, ⟨areaIndex (3,6,9), true, (121803/1000000)⟩, ⟨areaIndex (3,4,6), true, (149271/1000000)⟩, ⟨areaIndex (3,5,6), true, (9343/50000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 31, [71, 39, 233, 4, 58, 208, 57], ⟨areaIndex (2,7,9), true, (199873/1000000)⟩⟩, ⟨.polynomial 32, [247, 16, 215], ⟨areaIndex (0,4,5), true, (18977/62500)⟩⟩, ⟨.polynomial 83, [200, 136, 24], ⟨areaIndex (0,4,1), false, (188171/250000)⟩⟩, ⟨.polynomial 34, [240, 235, 9], ⟨areaIndex (2,3,4), true, (335271/1000000)⟩⟩, ⟨.polynomial 35, [241, 13, 11], ⟨areaIndex (2,3,5), true, (106513/250000)⟩⟩, ⟨.polynomial 72, [242, 13, 10], ⟨areaIndex (2,3,9), true, (84727/250000)⟩⟩, ⟨.polynomial 36, [9, 6, 220], ⟨areaIndex (2,4,5), true, (15729/40000)⟩⟩, ⟨.polynomial 37, [239, 234, 18], ⟨areaIndex (2,4,8), true, (177707/500000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (2,4,8), true, (177707/500000)⟩, ⟨areaIndex (2,4,5), true, (15729/40000)⟩, ⟨areaIndex (2,3,9), true, (84727/250000)⟩, ⟨areaIndex (2,3,5), true, (106513/250000)⟩, ⟨areaIndex (2,3,4), true, (335271/1000000)⟩, ⟨areaIndex (0,4,1), false, (188171/250000)⟩, ⟨areaIndex (0,4,5), true, (18977/62500)⟩, ⟨areaIndex (2,7,9), true, (199873/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 38, [11, 7, 216], ⟨areaIndex (2,4,9), true, (219433/500000)⟩⟩, ⟨.polynomial 84, [18, 236, 59], ⟨areaIndex (2,5,8), true, (129081/250000)⟩⟩, ⟨.polynomial 39, [30, 237, 59], ⟨areaIndex (2,1,8), true, (17531/50000)⟩⟩, ⟨.polynomial 40, [238, 19, 59], ⟨areaIndex (2,8,9), true, (389479/1000000)⟩⟩, ⟨.polynomial 41, [28, 232, 226], ⟨areaIndex (3,4,5), true, (62623/200000)⟩⟩, ⟨.polynomial 42, [29, 17, 221], ⟨areaIndex (3,4,9), true, (2273/6250)⟩⟩, ⟨.polynomial 43, [228, 225, 28], ⟨areaIndex (4,5,1), true, (18977/62500)⟩⟩, ⟨.polynomial 45, [11], ⟨areaIndex (2,3,1), true, (335271/1000000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (2,3,1), true, (335271/1000000)⟩, ⟨areaIndex (4,5,1), true, (18977/62500)⟩, ⟨areaIndex (3,4,9), true, (2273/6250)⟩, ⟨areaIndex (3,4,5), true, (62623/200000)⟩, ⟨areaIndex (2,8,9), true, (389479/1000000)⟩, ⟨areaIndex (2,1,8), true, (17531/50000)⟩, ⟨areaIndex (2,5,8), true, (129081/250000)⟩, ⟨areaIndex (2,4,9), true, (219433/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 46, [1], ⟨areaIndex (3,4,1), false, (43523/62500)⟩⟩, ⟨.polynomial 47, [4], ⟨areaIndex (3,5,1), false, (137377/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,5, false⟩, [222, 255, 267, 272, 16, 11, 5], ⟨areaIndex (4,5,6), true, (324891/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [223, 256, 268, 273, 265, 22, 35], ⟨areaIndex (4,6,7), true, (111691/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,8, true⟩, [224, 257, 269, 274, 56, 12, 242], ⟨areaIndex (4,6,8), true, (43719/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,7, true⟩, [225, 258, 270, 275, 36, 21, 241], ⟨areaIndex (5,6,7), true, (1741/15625)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,8, true⟩, [226, 259, 271, 276, 57, 12, 81], ⟨areaIndex (5,6,8), true, (141221/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,8, true⟩, [227, 260, 272, 277, 265, 12, 41], ⟨areaIndex (1,6,8), true, (157957/1000000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (1,6,8), true, (157957/1000000)⟩, ⟨areaIndex (5,6,8), true, (141221/500000)⟩, ⟨areaIndex (5,6,7), true, (1741/15625)⟩, ⟨areaIndex (4,6,8), true, (43719/250000)⟩, ⟨areaIndex (4,6,7), true, (111691/1000000)⟩, ⟨areaIndex (4,5,6), true, (324891/1000000)⟩, ⟨areaIndex (3,5,1), false, (137377/200000)⟩, ⟨areaIndex (3,4,1), false, (43523/62500)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 8,9, false⟩, [228, 261, 273, 278, 58, 12, 41], ⟨areaIndex (6,8,9), true, (185263/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [222, 31, 257, 262, 46, 275, 23], ⟨areaIndex (0,5,6), true, (110449/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [223, 32, 258, 263, 278, 36, 58], ⟨areaIndex (0,6,9), true, (17853/125000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [219, 6, 254, 259, 260, 16], ⟨areaIndex (2,1,6), true, (109211/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 1,9, true⟩, [220, 7, 255, 260, 41, 50, 29], ⟨areaIndex (1,6,9), true, (141167/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [217, 243, 249, 45, 279, 27], ⟨areaIndex (0,5,7), true, (23527/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [218, 244, 250, 46, 251, 15], ⟨areaIndex (5,1,7), true, (23527/200000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,9, true⟩, [151, 9, 11, 245, 63, 274, 4], ⟨areaIndex (0,7,9), true, (152861/1000000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (0,7,9), true, (152861/1000000)⟩, ⟨areaIndex (5,1,7), true, (23527/200000)⟩, ⟨areaIndex (0,5,7), true, (23527/200000)⟩, ⟨areaIndex (1,6,9), true, (141167/1000000)⟩, ⟨areaIndex (2,1,6), true, (109211/1000000)⟩, ⟨areaIndex (0,6,9), true, (17853/125000)⟩, ⟨areaIndex (0,5,6), true, (110449/500000)⟩, ⟨areaIndex (6,8,9), true, (185263/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 2,4, true⟩, [152, 10, 12, 246, 226, 264], ⟨areaIndex (2,4,7), false, (10197/25000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 1,9, true⟩, [153, 11, 13, 247, 55, 240, 4], ⟨areaIndex (1,7,9), true, (152393/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [219, 0, 242, 245, 257, 20], ⟨areaIndex (3,4,7), true, (127337/1000000)⟩⟩, ⟨.polynomial 50, [27, 236], ⟨areaIndex (0,4,8), true, (44127/200000)⟩⟩, ⟨.polynomial 52, [68, 220], ⟨areaIndex (0,8,9), true, (205871/1000000)⟩⟩, ⟨.polynomial 53, [283, 7, 251], ⟨areaIndex (0,4,5), true, (60727/200000)⟩⟩, ⟨.polynomial 54, [284, 6, 246], ⟨areaIndex (0,4,9), true, (338861/1000000)⟩⟩, ⟨.polynomial 56, [271, 266, 18], ⟨areaIndex (2,4,8), true, (90219/250000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (2,4,8), true, (90219/250000)⟩, ⟨areaIndex (0,4,9), true, (338861/1000000)⟩, ⟨areaIndex (0,4,5), true, (60727/200000)⟩, ⟨areaIndex (0,8,9), true, (205871/1000000)⟩, ⟨areaIndex (0,4,8), true, (44127/200000)⟩, ⟨areaIndex (3,4,7), true, (127337/1000000)⟩, ⟨areaIndex (1,7,9), true, (152393/1000000)⟩, ⟨areaIndex (2,4,7), false, (10197/25000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 75, [49, 267, 17], ⟨areaIndex (2,5,8), true, (260817/500000)⟩⟩, ⟨.polynomial 58, [13, 268, 17], ⟨areaIndex (2,1,8), true, (45021/125000)⟩⟩, ⟨.polynomial 59, [269, 50, 17], ⟨areaIndex (2,8,9), true, (6287/15625)⟩⟩, ⟨.polynomial 1, [8, 263, 257], ⟨areaIndex (3,4,5), true, (313337/1000000)⟩⟩, ⟨.polynomial 60, [9, 48, 252], ⟨areaIndex (3,4,9), true, (181951/500000)⟩⟩, ⟨.polynomial 2, [259, 256, 14], ⟨areaIndex (4,5,1), true, (60727/200000)⟩⟩, ⟨.polynomial 61, [257, 254, 12], ⟨areaIndex (4,1,9), true, (338393/1000000)⟩⟩, ⟨.polynomial 76, [304, 277, 302, 42, 242], ⟨areaIndex (0,2,5), true, (83117/500000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (0,2,5), true, (83117/500000)⟩, ⟨areaIndex (4,1,9), true, (338393/1000000)⟩, ⟨areaIndex (4,5,1), true, (60727/200000)⟩, ⟨areaIndex (3,4,9), true, (181951/500000)⟩, ⟨areaIndex (3,4,5), true, (313337/1000000)⟩, ⟨areaIndex (2,8,9), true, (6287/15625)⟩, ⟨areaIndex (2,1,8), true, (45021/125000)⟩, ⟨areaIndex (2,5,8), true, (260817/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 62, [281, 275, 280, 6, 240], ⟨areaIndex (2,1,6), true, (110557/1000000)⟩⟩, ⟨.polynomial 78, [33, 108, 285, 270, 245], ⟨areaIndex (3,1,8), true, (141469/1000000)⟩⟩, ⟨.polynomial 64, [273, 258, 5, 261, 235], ⟨areaIndex (3,4,7), true, (127373/1000000)⟩⟩, ⟨.polynomial 18, [306, 4, 292, 284, 48], ⟨areaIndex (2,1,9), true, (94251/1000000)⟩⟩, ⟨.polynomial 85, [288, 257, 9, 111, 242], ⟨areaIndex (3,8,9), true, (106183/1000000)⟩⟩, ⟨.polynomial 80, [49, 294, 276, 305, 37, 14, 246], ⟨areaIndex (0,3,9), true, (8409/40000)⟩⟩, ⟨.polynomial 65, [10, 5, 8, 291, 275, 286, 37], ⟨areaIndex (2,5,6), true, (146977/1000000)⟩⟩, ⟨.polynomial 66, [8, 292, 57, 287, 10, 6, 38], ⟨areaIndex (2,6,9), true, (15813/125000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (2,6,9), true, (15813/125000)⟩, ⟨areaIndex (2,5,6), true, (146977/1000000)⟩, ⟨areaIndex (0,3,9), true, (8409/40000)⟩, ⟨areaIndex (3,8,9), true, (106183/1000000)⟩, ⟨areaIndex (2,1,9), true, (94251/1000000)⟩, ⟨areaIndex (3,4,7), true, (127373/1000000)⟩, ⟨areaIndex (3,1,8), true, (141469/1000000)⟩, ⟨areaIndex (2,1,6), true, (110557/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 81, [306, 283, 30, 292, 305, 15, 257], ⟨areaIndex (3,5,6), true, (3771/20000)⟩⟩, ⟨.polynomial 67, [13, 284, 38, 293, 0, 17, 247], ⟨areaIndex (3,4,6), true, (30357/200000)⟩⟩, ⟨.polynomial 68, [49, 307, 19, 295, 310, 0, 261], ⟨areaIndex (3,6,9), true, (62641/500000)⟩⟩, ⟨.polynomial 29, [279, 12, 265, 282, 146, 270, 245], ⟨areaIndex (3,7,9), true, (144009/1000000)⟩⟩, ⟨.polynomial 69, [55, 271, 290, 9, 44, 274, 42], ⟨areaIndex (2,4,7), true, (149663/1000000)⟩⟩, ⟨.polynomial 82, [45, 269, 9, 10, 55, 272, 28], ⟨areaIndex (3,1,9), true, (183151/1000000)⟩⟩, ⟨.polynomial 70, [20, 270, 19, 273, 10, 271, 29], ⟨areaIndex (1,8,9), true, (97677/500000)⟩⟩, ⟨.polynomial 30, [59, 32, 296, 283, 47, 277, 46], ⟨areaIndex (2,5,7), true, (39523/250000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (2,5,7), true, (39523/250000)⟩, ⟨areaIndex (1,8,9), true, (97677/500000)⟩, ⟨areaIndex (3,1,9), true, (183151/1000000)⟩, ⟨areaIndex (2,4,7), true, (149663/1000000)⟩, ⟨areaIndex (3,7,9), true, (144009/1000000)⟩, ⟨areaIndex (3,6,9), true, (62641/500000)⟩, ⟨areaIndex (3,4,6), true, (30357/200000)⟩, ⟨areaIndex (3,5,6), true, (3771/20000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 31, [60, 30, 297, 4, 48, 272, 47], ⟨areaIndex (2,7,9), true, (41183/200000)⟩⟩, ⟨.polynomial 86, [27, 29, 200], ⟨areaIndex (0,5,8), true, (27527/100000)⟩⟩, ⟨.polynomial 83, [264, 200, 19], ⟨areaIndex (0,4,1), false, (749937/1000000)⟩⟩, ⟨.polynomial 34, [304, 299, 9], ⟨areaIndex (2,3,4), true, (67557/200000)⟩⟩, ⟨.polynomial 35, [305, 13, 11], ⟨areaIndex (2,3,5), true, (428527/1000000)⟩⟩, ⟨.polynomial 72, [306, 13, 10], ⟨areaIndex (2,3,9), true, (172393/500000)⟩⟩, ⟨.polynomial 36, [9, 6, 284], ⟨areaIndex (2,4,5), true, (80151/200000)⟩⟩, ⟨.polynomial 38, [10, 6, 279], ⟨areaIndex (2,4,9), true, (224289/500000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (2,4,9), true, (224289/500000)⟩, ⟨areaIndex (2,4,5), true, (80151/200000)⟩, ⟨areaIndex (2,3,9), true, (172393/500000)⟩, ⟨areaIndex (2,3,5), true, (428527/1000000)⟩, ⟨areaIndex (2,3,4), true, (67557/200000)⟩, ⟨areaIndex (0,4,1), false, (749937/1000000)⟩, ⟨areaIndex (0,5,8), true, (27527/100000)⟩, ⟨areaIndex (2,7,9), true, (41183/200000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 84, [17, 299, 49], ⟨areaIndex (2,5,8), true, (522419/1000000)⟩⟩, ⟨.polynomial 39, [24, 300, 49], ⟨areaIndex (2,1,8), true, (180757/500000)⟩⟩, ⟨.polynomial 40, [301, 18, 49], ⟨areaIndex (2,8,9), true, (404767/1000000)⟩⟩, ⟨.polynomial 41, [24, 295, 289], ⟨areaIndex (3,4,5), true, (313373/1000000)⟩⟩, ⟨.polynomial 42, [25, 16, 284], ⟨areaIndex (3,4,9), true, (182191/500000)⟩⟩, ⟨.polynomial 45, [9], ⟨areaIndex (2,3,1), true, (67557/200000)⟩⟩, ⟨.polynomial 46, [32], ⟨areaIndex (3,4,1), false, (139273/200000)⟩⟩, ⟨.polynomial 47, [3], ⟨areaIndex (3,5,1), false, (686627/1000000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (3,5,1), false, (686627/1000000)⟩, ⟨areaIndex (3,4,1), false, (139273/200000)⟩, ⟨areaIndex (2,3,1), true, (67557/200000)⟩, ⟨areaIndex (3,4,9), true, (182191/500000)⟩, ⟨areaIndex (3,4,5), true, (313373/1000000)⟩, ⟨areaIndex (2,8,9), true, (404767/1000000)⟩, ⟨areaIndex (2,1,8), true, (180757/500000)⟩, ⟨areaIndex (2,5,8), true, (522419/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 4,5, false⟩, [284, 317, 329, 334, 42, 9, 4], ⟨areaIndex (4,5,6), true, (81641/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [285, 318, 330, 335, 327, 20, 30], ⟨areaIndex (4,6,7), true, (56267/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,8, true⟩, [286, 319, 331, 336, 46, 42, 304], ⟨areaIndex (4,6,8), true, (44467/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,7, true⟩, [287, 320, 332, 337, 53, 19, 303], ⟨areaIndex (5,6,7), true, (112253/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,8, true⟩, [288, 321, 333, 338, 18, 11, 143], ⟨areaIndex (5,6,8), true, (57067/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,8, true⟩, [289, 322, 334, 339, 327, 11, 35], ⟨areaIndex (1,6,8), true, (161017/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 8,9, false⟩, [290, 323, 335, 340, 49, 11, 33], ⟨areaIndex (6,8,9), true, (191643/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [284, 29, 319, 324, 39, 337, 49], ⟨areaIndex (0,5,6), true, (27747/125000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (0,5,6), true, (27747/125000)⟩, ⟨areaIndex (6,8,9), true, (191643/1000000)⟩, ⟨areaIndex (1,6,8), true, (161017/1000000)⟩, ⟨areaIndex (5,6,8), true, (57067/200000)⟩, ⟨areaIndex (5,6,7), true, (112253/1000000)⟩, ⟨areaIndex (4,6,8), true, (44467/250000)⟩, ⟨areaIndex (4,6,7), true, (56267/500000)⟩, ⟨areaIndex (4,5,6), true, (81641/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [285, 30, 320, 325, 340, 34, 49], ⟨areaIndex (0,6,9), true, (72081/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [281, 6, 316, 321, 322, 15], ⟨areaIndex (2,1,6), true, (55373/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 1,9, true⟩, [282, 7, 317, 322, 38, 43, 27], ⟨areaIndex (1,6,9), true, (142899/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [279, 305, 311, 40, 13, 324, 321], ⟨areaIndex (2,1,7), true, (29319/100000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,9, true⟩, [212, 8, 10, 306, 53, 335, 3], ⟨areaIndex (0,7,9), true, (153977/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,4, true⟩, [213, 9, 11, 307, 287, 325], ⟨areaIndex (2,4,7), false, (203401/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 1,9, true⟩, [214, 10, 12, 308, 47, 301, 3], ⟨areaIndex (1,7,9), true, (153657/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [280, 0, 303, 306, 318, 18], ⟨areaIndex (3,4,7), true, (2549/20000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (3,4,7), true, (2549/20000)⟩, ⟨areaIndex (1,7,9), true, (153657/1000000)⟩, ⟨areaIndex (2,4,7), false, (203401/500000)⟩, ⟨areaIndex (0,7,9), true, (153977/1000000)⟩, ⟨areaIndex (2,1,7), true, (29319/100000)⟩, ⟨areaIndex (1,6,9), true, (142899/1000000)⟩, ⟨areaIndex (2,1,6), true, (55373/500000)⟩, ⟨areaIndex (0,6,9), true, (72081/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 50, [56, 297], ⟨areaIndex (0,4,8), true, (112013/500000)⟩⟩, ⟨.polynomial 52, [58, 281], ⟨areaIndex (0,8,9), true, (103661/500000)⟩⟩, ⟨.polynomial 54, [344, 5, 306], ⟨areaIndex (0,4,9), true, (339977/1000000)⟩⟩, ⟨.polynomial 56, [331, 326, 16], ⟨areaIndex (2,4,8), true, (90967/250000)⟩⟩, ⟨.polynomial 75, [45, 327, 15], ⟨areaIndex (2,5,8), true, (8208/15625)⟩⟩, ⟨.polynomial 58, [11, 328, 15], ⟨areaIndex (2,1,8), true, (364763/1000000)⟩⟩, ⟨.polynomial 59, [329, 46, 15], ⟨areaIndex (2,8,9), true, (411147/1000000)⟩⟩, ⟨.polynomial 1, [7, 323, 317], ⟨areaIndex (3,4,5), true, (6269/20000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (3,4,5), true, (6269/20000)⟩, ⟨areaIndex (2,8,9), true, (411147/1000000)⟩, ⟨areaIndex (2,1,8), true, (364763/1000000)⟩, ⟨areaIndex (2,5,8), true, (8208/15625)⟩, ⟨areaIndex (2,4,8), true, (90967/250000)⟩, ⟨areaIndex (0,4,9), true, (339977/1000000)⟩, ⟨areaIndex (0,8,9), true, (103661/500000)⟩, ⟨areaIndex (0,4,8), true, (112013/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 60, [8, 44, 312], ⟨areaIndex (3,4,9), true, (364459/1000000)⟩⟩, ⟨.polynomial 61, [316, 313, 10], ⟨areaIndex (4,1,9), true, (339657/1000000)⟩⟩, ⟨.polynomial 76, [363, 336, 361, 37, 301], ⟨areaIndex (0,2,5), true, (83291/500000)⟩⟩, ⟨.polynomial 62, [340, 334, 339, 5, 299], ⟨areaIndex (2,1,6), true, (27801/250000)⟩⟩, ⟨.polynomial 78, [30, 167, 344, 329, 304], ⟨areaIndex (3,1,8), true, (142137/1000000)⟩⟩, ⟨.polynomial 64, [332, 317, 4, 320, 294], ⟨areaIndex (3,4,7), true, (127463/1000000)⟩⟩, ⟨.polynomial 18, [365, 4, 351, 343, 43], ⟨areaIndex (2,1,9), true, (94753/1000000)⟩⟩, ⟨.polynomial 85, [347, 316, 8, 170, 301], ⟨areaIndex (3,8,9), true, (54137/500000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (3,8,9), true, (54137/500000)⟩, ⟨areaIndex (2,1,9), true, (94753/1000000)⟩, ⟨areaIndex (3,4,7), true, (127463/1000000)⟩, ⟨areaIndex (3,1,8), true, (142137/1000000)⟩, ⟨areaIndex (2,1,6), true, (27801/250000)⟩, ⟨areaIndex (0,2,5), true, (83291/500000)⟩, ⟨areaIndex (4,1,9), true, (339657/1000000)⟩, ⟨areaIndex (3,4,9), true, (364459/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 80, [44, 353, 335, 364, 34, 13, 305], ⟨areaIndex (0,3,9), true, (105947/500000)⟩⟩, ⟨.polynomial 65, [9, 5, 67, 350, 334, 345, 34], ⟨areaIndex (2,5,6), true, (147287/1000000)⟩⟩, ⟨.polynomial 66, [8, 351, 52, 346, 9, 6, 35], ⟨areaIndex (2,6,9), true, (64011/500000)⟩⟩, ⟨.polynomial 81, [365, 342, 27, 351, 364, 14, 316], ⟨areaIndex (3,5,6), true, (189319/1000000)⟩⟩, ⟨.polynomial 67, [12, 343, 35, 352, 0, 16, 306], ⟨areaIndex (3,4,6), true, (152989/1000000)⟩⟩, ⟨.polynomial 68, [45, 366, 18, 354, 369, 0, 320], ⟨areaIndex (3,6,9), true, (126903/1000000)⟩⟩, ⟨.polynomial 29, [338, 12, 324, 341, 205, 329, 304], ⟨areaIndex (3,7,9), true, (144213/1000000)⟩⟩, ⟨.polynomial 69, [50, 330, 349, 9, 41, 333, 39], ⟨areaIndex (2,4,7), true, (37607/250000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (2,4,7), true, (37607/250000)⟩, ⟨areaIndex (3,7,9), true, (144213/1000000)⟩, ⟨areaIndex (3,6,9), true, (126903/1000000)⟩, ⟨areaIndex (3,4,6), true, (152989/1000000)⟩, ⟨areaIndex (3,5,6), true, (189319/1000000)⟩, ⟨areaIndex (2,6,9), true, (64011/500000)⟩, ⟨areaIndex (2,5,6), true, (147287/1000000)⟩, ⟨areaIndex (0,3,9), true, (105947/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 82, [42, 328, 9, 10, 50, 331, 26], ⟨areaIndex (3,1,9), true, (185733/1000000)⟩⟩, ⟨.polynomial 70, [19, 329, 18, 332, 10, 330, 27], ⟨areaIndex (1,8,9), true, (49761/250000)⟩⟩, ⟨.polynomial 87, [352, 330, 30, 334, 58, 16, 313], ⟨areaIndex (5,1,7), true, (119027/1000000)⟩⟩, ⟨.polynomial 30, [55, 0, 356, 343, 45, 337, 44], ⟨areaIndex (2,5,7), true, (159529/1000000)⟩⟩, ⟨.polynomial 31, [56, 29, 357, 5, 46, 332, 45], ⟨areaIndex (2,7,9), true, (10377/50000)⟩⟩, ⟨.polynomial 86, [87, 28, 260], ⟨areaIndex (0,5,8), true, (278661/1000000)⟩⟩, ⟨.polynomial 83, [324, 260, 20], ⟨areaIndex (0,4,1), false, (748673/1000000)⟩⟩, ⟨.polynomial 34, [364, 359, 10], ⟨areaIndex (2,3,4), true, (338989/1000000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (2,3,4), true, (338989/1000000)⟩, ⟨areaIndex (0,4,1), false, (748673/1000000)⟩, ⟨areaIndex (0,5,8), true, (278661/1000000)⟩, ⟨areaIndex (2,7,9), true, (10377/50000)⟩, ⟨areaIndex (2,5,7), true, (159529/1000000)⟩, ⟨areaIndex (5,1,7), true, (119027/1000000)⟩, ⟨areaIndex (1,8,9), true, (49761/250000)⟩, ⟨areaIndex (3,1,9), true, (185733/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 35, [365, 14, 12], ⟨areaIndex (2,3,5), true, (214803/500000)⟩⟩, ⟨.polynomial 72, [366, 14, 11], ⟨areaIndex (2,3,9), true, (13917/40000)⟩⟩, ⟨.polynomial 36, [10, 6, 344], ⟨areaIndex (2,4,5), true, (402957/1000000)⟩⟩, ⟨.polynomial 38, [11, 6, 339], ⟨areaIndex (2,4,9), true, (56371/125000)⟩⟩, ⟨.polynomial 84, [18, 359, 47], ⟨areaIndex (2,5,8), true, (262811/500000)⟩⟩, ⟨.polynomial 39, [25, 360, 47], ⟨areaIndex (2,1,8), true, (365221/1000000)⟩⟩, ⟨.polynomial 40, [361, 19, 47], ⟨areaIndex (2,8,9), true, (82533/200000)⟩⟩, ⟨.polynomial 41, [25, 355, 349], ⟨areaIndex (3,4,5), true, (313463/1000000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (3,4,5), true, (313463/1000000)⟩, ⟨areaIndex (2,8,9), true, (82533/200000)⟩, ⟨areaIndex (2,1,8), true, (365221/1000000)⟩, ⟨areaIndex (2,5,8), true, (262811/500000)⟩, ⟨areaIndex (2,4,9), true, (56371/125000)⟩, ⟨areaIndex (2,4,5), true, (402957/1000000)⟩, ⟨areaIndex (2,3,9), true, (13917/40000)⟩, ⟨areaIndex (2,3,5), true, (214803/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 42, [26, 17, 344], ⟨areaIndex (3,4,9), true, (91169/250000)⟩⟩, ⟨.polynomial 43, [351, 348, 14], ⟨areaIndex (4,5,1), true, (305027/1000000)⟩⟩, ⟨.polynomial 45, [10], ⟨areaIndex (2,3,1), true, (338989/1000000)⟩⟩, ⟨.polynomial 46, [1], ⟨areaIndex (3,4,1), false, (694973/1000000)⟩⟩, ⟨.polynomial 47, [4], ⟨areaIndex (3,5,1), false, (686537/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,5, false⟩, [345, 378, 390, 395, 103, 10, 5], ⟨areaIndex (4,5,6), true, (20441/62500)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [346, 379, 391, 396, 388, 22, 32], ⟨areaIndex (4,6,7), true, (112717/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,8, true⟩, [347, 380, 392, 397, 46, 43, 365], ⟨areaIndex (4,6,8), true, (89619/500000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (4,6,8), true, (89619/500000)⟩, ⟨areaIndex (4,6,7), true, (112717/1000000)⟩, ⟨areaIndex (4,5,6), true, (20441/62500)⟩, ⟨areaIndex (3,5,1), false, (686537/1000000)⟩, ⟨areaIndex (3,4,1), false, (694973/1000000)⟩, ⟨areaIndex (2,3,1), true, (338989/1000000)⟩, ⟨areaIndex (4,5,1), true, (305027/1000000)⟩, ⟨areaIndex (3,4,9), true, (91169/250000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 5,7, true⟩, [348, 381, 393, 398, 114, 20, 364], ⟨areaIndex (5,6,7), true, (112561/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,8, true⟩, [349, 382, 394, 399, 19, 12, 204], ⟨areaIndex (5,6,8), true, (1147/4000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,8, true⟩, [350, 383, 395, 400, 388, 12, 37], ⟨areaIndex (1,6,8), true, (40489/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 8,9, false⟩, [351, 384, 396, 401, 49, 12, 35], ⟨areaIndex (6,8,9), true, (194843/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [345, 31, 380, 385, 41, 398, 110], ⟨areaIndex (0,5,6), true, (111113/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [346, 32, 381, 386, 401, 36, 50], ⟨areaIndex (0,6,9), true, (28911/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [342, 6, 377, 382, 383, 16], ⟨areaIndex (2,1,6), true, (111269/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 1,9, true⟩, [343, 7, 378, 383, 40, 45, 29], ⟨areaIndex (1,6,9), true, (71979/500000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (1,6,9), true, (71979/500000)⟩, ⟨areaIndex (2,1,6), true, (111269/1000000)⟩, ⟨areaIndex (0,6,9), true, (28911/200000)⟩, ⟨areaIndex (0,5,6), true, (111113/500000)⟩, ⟨areaIndex (6,8,9), true, (194843/1000000)⟩, ⟨areaIndex (1,6,8), true, (40489/250000)⟩, ⟨areaIndex (5,6,8), true, (1147/4000)⟩, ⟨areaIndex (5,6,7), true, (112561/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [340, 366, 372, 42, 13, 385, 382], ⟨areaIndex (2,1,7), true, (36673/125000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,9, true⟩, [273, 8, 10, 367, 54, 396, 3], ⟨areaIndex (0,7,9), true, (77213/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,4, true⟩, [274, 9, 11, 368, 348, 386], ⟨areaIndex (2,4,7), false, (203201/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 1,9, true⟩, [275, 10, 12, 369, 49, 362, 3], ⟨areaIndex (1,7,9), true, (154253/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [341, 0, 364, 367, 379, 19], ⟨areaIndex (3,4,7), true, (63749/500000)⟩⟩, ⟨.polynomial 50, [57, 358], ⟨areaIndex (0,4,8), true, (225883/1000000)⟩⟩, ⟨.polynomial 52, [59, 342], ⟨areaIndex (0,8,9), true, (41601/200000)⟩⟩, ⟨.polynomial 54, [405, 5, 367], ⟨areaIndex (0,4,9), true, (170213/500000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (0,4,9), true, (170213/500000)⟩, ⟨areaIndex (0,8,9), true, (41601/200000)⟩, ⟨areaIndex (0,4,8), true, (225883/1000000)⟩, ⟨areaIndex (3,4,7), true, (63749/500000)⟩, ⟨areaIndex (1,7,9), true, (154253/1000000)⟩, ⟨areaIndex (2,4,7), false, (203201/500000)⟩, ⟨areaIndex (0,7,9), true, (77213/500000)⟩, ⟨areaIndex (2,1,7), true, (36673/125000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 56, [392, 387, 16], ⟨areaIndex (2,4,8), true, (182619/500000)⟩⟩, ⟨.polynomial 75, [47, 388, 15], ⟨areaIndex (2,5,8), true, (527037/1000000)⟩⟩, ⟨.polynomial 58, [11, 389, 15], ⟨areaIndex (2,1,8), true, (14649/40000)⟩⟩, ⟨.polynomial 59, [390, 48, 15], ⟨areaIndex (2,8,9), true, (83173/200000)⟩⟩, ⟨.polynomial 1, [7, 384, 378], ⟨areaIndex (3,4,5), true, (156749/500000)⟩⟩, ⟨.polynomial 60, [8, 46, 373], ⟨areaIndex (3,4,9), true, (364711/1000000)⟩⟩, ⟨.polynomial 61, [377, 374, 10], ⟨areaIndex (4,1,9), true, (340253/1000000)⟩⟩, ⟨.polynomial 76, [424, 397, 422, 38, 362], ⟨areaIndex (0,2,5), true, (83367/500000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (0,2,5), true, (83367/500000)⟩, ⟨areaIndex (4,1,9), true, (340253/1000000)⟩, ⟨areaIndex (3,4,9), true, (364711/1000000)⟩, ⟨areaIndex (3,4,5), true, (156749/500000)⟩, ⟨areaIndex (2,8,9), true, (83173/200000)⟩, ⟨areaIndex (2,1,8), true, (14649/40000)⟩, ⟨areaIndex (2,5,8), true, (527037/1000000)⟩, ⟨areaIndex (2,4,8), true, (182619/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 62, [401, 395, 400, 5, 360], ⟨areaIndex (2,1,6), true, (11141/100000)⟩⟩, ⟨.polynomial 78, [30, 228, 405, 390, 365], ⟨areaIndex (3,1,8), true, (142457/1000000)⟩⟩, ⟨.polynomial 64, [393, 378, 4, 381, 355], ⟨areaIndex (3,4,7), true, (7969/62500)⟩⟩, ⟨.polynomial 18, [426, 4, 412, 404, 44], ⟨areaIndex (2,1,9), true, (94987/1000000)⟩⟩, ⟨.polynomial 85, [408, 377, 8, 231, 362], ⟨areaIndex (3,8,9), true, (109399/1000000)⟩⟩, ⟨.polynomial 80, [45, 414, 396, 425, 34, 13, 366], ⟨areaIndex (0,3,9), true, (106331/500000)⟩⟩, ⟨.polynomial 65, [9, 5, 36, 411, 395, 406, 34], ⟨areaIndex (2,5,6), true, (147869/1000000)⟩⟩, ⟨.polynomial 66, [8, 412, 54, 407, 9, 6, 35], ⟨areaIndex (2,6,9), true, (32213/250000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (2,6,9), true, (32213/250000)⟩, ⟨areaIndex (2,5,6), true, (147869/1000000)⟩, ⟨areaIndex (0,3,9), true, (106331/500000)⟩, ⟨areaIndex (3,8,9), true, (109399/1000000)⟩, ⟨areaIndex (2,1,9), true, (94987/1000000)⟩, ⟨areaIndex (3,4,7), true, (7969/62500)⟩, ⟨areaIndex (3,1,8), true, (142457/1000000)⟩, ⟨areaIndex (2,1,6), true, (11141/100000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 81, [426, 403, 27, 412, 425, 14, 377], ⟨areaIndex (3,5,6), true, (94819/500000)⟩⟩, ⟨.polynomial 67, [12, 404, 35, 413, 0, 16, 367], ⟨areaIndex (3,4,6), true, (19187/125000)⟩⟩, ⟨.polynomial 68, [46, 427, 18, 415, 430, 0, 381], ⟨areaIndex (3,6,9), true, (63677/500000)⟩⟩, ⟨.polynomial 29, [399, 12, 385, 402, 266, 390, 365], ⟨areaIndex (3,7,9), true, (14431/100000)⟩⟩, ⟨.polynomial 69, [51, 391, 410, 9, 41, 394, 39], ⟨areaIndex (2,4,7), true, (37693/250000)⟩⟩, ⟨.polynomial 82, [42, 389, 9, 10, 51, 392, 26], ⟨areaIndex (3,1,9), true, (11687/62500)⟩⟩, ⟨.polynomial 70, [19, 390, 18, 393, 10, 391, 27], ⟨areaIndex (1,8,9), true, (50177/250000)⟩⟩, ⟨.polynomial 87, [413, 391, 30, 395, 59, 16, 374], ⟨areaIndex (5,1,7), true, (119713/1000000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (5,1,7), true, (119713/1000000)⟩, ⟨areaIndex (1,8,9), true, (50177/250000)⟩, ⟨areaIndex (3,1,9), true, (11687/62500)⟩, ⟨areaIndex (2,4,7), true, (37693/250000)⟩, ⟨areaIndex (3,7,9), true, (14431/100000)⟩, ⟨areaIndex (3,6,9), true, (63677/500000)⟩, ⟨areaIndex (3,4,6), true, (19187/125000)⟩, ⟨areaIndex (3,5,6), true, (94819/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 30, [56, 0, 417, 404, 45, 398, 44], ⟨areaIndex (2,5,7), true, (3211/20000)⟩⟩, ⟨.polynomial 31, [57, 29, 418, 5, 46, 393, 45], ⟨areaIndex (2,7,9), true, (208733/1000000)⟩⟩, ⟨.polynomial 86, [148, 28, 321], ⟨areaIndex (0,5,8), true, (140259/500000)⟩⟩, ⟨.polynomial 83, [385, 321, 20], ⟨areaIndex (0,4,1), false, (748077/1000000)⟩⟩, ⟨.polynomial 34, [425, 420, 10], ⟨areaIndex (2,3,4), true, (42437/125000)⟩⟩, ⟨.polynomial 35, [426, 14, 12], ⟨areaIndex (2,3,5), true, (430507/1000000)⟩⟩, ⟨.polynomial 72, [427, 14, 11], ⟨areaIndex (2,3,9), true, (174603/500000)⟩⟩, ⟨.polynomial 36, [10, 6, 405], ⟨areaIndex (2,4,5), true, (202161/500000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (2,4,5), true, (202161/500000)⟩, ⟨areaIndex (2,3,9), true, (174603/500000)⟩, ⟨areaIndex (2,3,5), true, (430507/1000000)⟩, ⟨areaIndex (2,3,4), true, (42437/125000)⟩, ⟨areaIndex (0,4,1), false, (748077/1000000)⟩, ⟨areaIndex (0,5,8), true, (140259/500000)⟩, ⟨areaIndex (2,7,9), true, (208733/1000000)⟩, ⟨areaIndex (2,5,7), true, (3211/20000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 38, [11, 6, 400], ⟨areaIndex (2,4,9), true, (90501/200000)⟩⟩, ⟨.polynomial 84, [18, 420, 47], ⟨areaIndex (2,5,8), true, (527619/1000000)⟩⟩, ⟨.polynomial 39, [25, 421, 47], ⟨areaIndex (2,1,8), true, (183183/500000)⟩⟩, ⟨.polynomial 40, [422, 19, 47], ⟨areaIndex (2,8,9), true, (83339/200000)⟩⟩, ⟨.polynomial 41, [25, 416, 410], ⟨areaIndex (3,4,5), true, (9797/31250)⟩⟩, ⟨.polynomial 42, [26, 17, 405], ⟨areaIndex (3,4,9), true, (182407/500000)⟩⟩, ⟨.polynomial 43, [412, 409, 14], ⟨areaIndex (4,5,1), true, (305713/1000000)⟩⟩, ⟨.polynomial 45, [10], ⟨areaIndex (2,3,1), true, (42437/125000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (2,3,1), true, (42437/125000)⟩, ⟨areaIndex (4,5,1), true, (305713/1000000)⟩, ⟨areaIndex (3,4,9), true, (182407/500000)⟩, ⟨areaIndex (3,4,5), true, (9797/31250)⟩, ⟨areaIndex (2,8,9), true, (83339/200000)⟩, ⟨areaIndex (2,1,8), true, (183183/500000)⟩, ⟨areaIndex (2,5,8), true, (527619/1000000)⟩, ⟨areaIndex (2,4,9), true, (90501/200000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 46, [1], ⟨areaIndex (3,4,1), false, (694287/1000000)⟩⟩, ⟨.polynomial 47, [4], ⟨areaIndex (3,5,1), false, (21453/31250)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,5, false⟩, [406, 439, 451, 456, 164, 10, 5], ⟨areaIndex (4,5,6), true, (163679/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [407, 440, 452, 457, 449, 22, 32], ⟨areaIndex (4,6,7), true, (141/1250)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,8, true⟩, [408, 441, 453, 458, 46, 43, 426], ⟨areaIndex (4,6,8), true, (17993/100000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,7, true⟩, [409, 442, 454, 459, 175, 20, 425], ⟨areaIndex (5,6,7), true, (5639/50000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,8, true⟩, [410, 443, 455, 460, 19, 12, 265], ⟨areaIndex (5,6,8), true, (287577/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,8, true⟩, [411, 444, 456, 461, 449, 12, 37], ⟨areaIndex (1,6,8), true, (162271/1000000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (1,6,8), true, (162271/1000000)⟩, ⟨areaIndex (5,6,8), true, (287577/1000000)⟩, ⟨areaIndex (5,6,7), true, (5639/50000)⟩, ⟨areaIndex (4,6,8), true, (17993/100000)⟩, ⟨areaIndex (4,6,7), true, (141/1250)⟩, ⟨areaIndex (4,5,6), true, (163679/500000)⟩, ⟨areaIndex (3,5,1), false, (21453/31250)⟩, ⟨areaIndex (3,4,1), false, (694287/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 8,9, false⟩, [412, 445, 457, 462, 49, 12, 35], ⟨areaIndex (6,8,9), true, (196497/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [406, 31, 441, 446, 41, 459, 171], ⟨areaIndex (0,5,6), true, (44467/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [407, 32, 442, 447, 462, 36, 50], ⟨areaIndex (0,6,9), true, (72363/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [403, 6, 438, 443, 444, 16], ⟨areaIndex (2,1,6), true, (11143/100000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 1,9, true⟩, [404, 7, 439, 444, 40, 45, 29], ⟨areaIndex (1,6,9), true, (28889/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [401, 427, 433, 42, 13, 446, 443], ⟨areaIndex (2,1,7), true, (146733/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,9, true⟩, [334, 8, 10, 428, 54, 457, 3], ⟨areaIndex (0,7,9), true, (154653/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,4, true⟩, [335, 9, 11, 429, 409, 447], ⟨areaIndex (2,4,7), false, (406117/1000000)⟩⟩]
def state49 : List Endpoint := [⟨areaIndex (2,4,7), false, (406117/1000000)⟩, ⟨areaIndex (0,7,9), true, (154653/1000000)⟩, ⟨areaIndex (2,1,7), true, (146733/500000)⟩, ⟨areaIndex (1,6,9), true, (28889/200000)⟩, ⟨areaIndex (2,1,6), true, (11143/100000)⟩, ⟨areaIndex (0,6,9), true, (72363/500000)⟩, ⟨areaIndex (0,5,6), true, (44467/200000)⟩, ⟨areaIndex (6,8,9), true, (196497/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 1,9, true⟩, [336, 10, 12, 430, 49, 423, 3], ⟨areaIndex (1,7,9), true, (154567/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [402, 0, 425, 428, 440, 19], ⟨areaIndex (3,4,7), true, (797/6250)⟩⟩, ⟨.polynomial 50, [57, 419], ⟨areaIndex (0,4,8), true, (113367/500000)⟩⟩, ⟨.polynomial 52, [59, 403], ⟨areaIndex (0,8,9), true, (5207/25000)⟩⟩, ⟨.polynomial 54, [466, 5, 428], ⟨areaIndex (0,4,9), true, (340653/1000000)⟩⟩, ⟨.polynomial 56, [453, 448, 16], ⟨areaIndex (2,4,8), true, (36593/100000)⟩⟩, ⟨.polynomial 75, [47, 449, 15], ⟨areaIndex (2,5,8), true, (264223/500000)⟩⟩, ⟨.polynomial 58, [11, 450, 15], ⟨areaIndex (2,1,8), true, (366701/1000000)⟩⟩]
def state50 : List Endpoint := [⟨areaIndex (2,1,8), true, (366701/1000000)⟩, ⟨areaIndex (2,5,8), true, (264223/500000)⟩, ⟨areaIndex (2,4,8), true, (36593/100000)⟩, ⟨areaIndex (0,4,9), true, (340653/1000000)⟩, ⟨areaIndex (0,8,9), true, (5207/25000)⟩, ⟨areaIndex (0,4,8), true, (113367/500000)⟩, ⟨areaIndex (3,4,7), true, (797/6250)⟩, ⟨areaIndex (1,7,9), true, (154567/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 59, [451, 48, 15], ⟨areaIndex (2,8,9), true, (418349/1000000)⟩⟩, ⟨.polynomial 1, [7, 445, 439], ⟨areaIndex (3,4,5), true, (3919/12500)⟩⟩, ⟨.polynomial 60, [8, 46, 434], ⟨areaIndex (3,4,9), true, (36483/100000)⟩⟩, ⟨.polynomial 61, [438, 435, 10], ⟨areaIndex (4,1,9), true, (340567/1000000)⟩⟩, ⟨.polynomial 76, [485, 458, 483, 38, 423], ⟨areaIndex (0,2,5), true, (166861/1000000)⟩⟩, ⟨.polynomial 62, [462, 456, 461, 5, 421], ⟨areaIndex (2,1,6), true, (111477/1000000)⟩⟩, ⟨.polynomial 78, [30, 289, 466, 451, 426], ⟨areaIndex (3,1,8), true, (2228/15625)⟩⟩, ⟨.polynomial 64, [454, 439, 4, 442, 416], ⟨areaIndex (3,4,7), true, (127523/1000000)⟩⟩]
def state51 : List Endpoint := [⟨areaIndex (3,4,7), true, (127523/1000000)⟩, ⟨areaIndex (3,1,8), true, (2228/15625)⟩, ⟨areaIndex (2,1,6), true, (111477/1000000)⟩, ⟨areaIndex (0,2,5), true, (166861/1000000)⟩, ⟨areaIndex (4,1,9), true, (340567/1000000)⟩, ⟨areaIndex (3,4,9), true, (36483/100000)⟩, ⟨areaIndex (3,4,5), true, (3919/12500)⟩, ⟨areaIndex (2,8,9), true, (418349/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 18, [487, 4, 473, 465, 44], ⟨areaIndex (2,1,9), true, (47551/500000)⟩⟩, ⟨.polynomial 85, [469, 438, 8, 292, 423], ⟨areaIndex (3,8,9), true, (109991/1000000)⟩⟩, ⟨.polynomial 80, [45, 475, 457, 486, 34, 13, 427], ⟨areaIndex (0,3,9), true, (213001/1000000)⟩⟩, ⟨.polynomial 65, [9, 5, 36, 472, 456, 467, 34], ⟨areaIndex (2,5,6), true, (148141/1000000)⟩⟩, ⟨.polynomial 66, [8, 473, 54, 468, 9, 6, 35], ⟨areaIndex (2,6,9), true, (25849/200000)⟩⟩, ⟨.polynomial 81, [487, 464, 27, 473, 486, 14, 438], ⟨areaIndex (3,5,6), true, (189883/1000000)⟩⟩, ⟨.polynomial 67, [12, 465, 35, 474, 0, 16, 428], ⟨areaIndex (3,4,6), true, (38449/250000)⟩⟩, ⟨.polynomial 68, [46, 488, 18, 476, 491, 0, 442], ⟨areaIndex (3,6,9), true, (7977/62500)⟩⟩]
def state52 : List Endpoint := [⟨areaIndex (3,6,9), true, (7977/62500)⟩, ⟨areaIndex (3,4,6), true, (38449/250000)⟩, ⟨areaIndex (3,5,6), true, (189883/1000000)⟩, ⟨areaIndex (2,6,9), true, (25849/200000)⟩, ⟨areaIndex (2,5,6), true, (148141/1000000)⟩, ⟨areaIndex (0,3,9), true, (213001/1000000)⟩, ⟨areaIndex (3,8,9), true, (109991/1000000)⟩, ⟨areaIndex (2,1,9), true, (47551/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 29, [460, 12, 446, 463, 327, 451, 426], ⟨areaIndex (3,7,9), true, (3609/25000)⟩⟩, ⟨.polynomial 69, [51, 452, 471, 9, 41, 455, 39], ⟨areaIndex (2,4,7), true, (75489/500000)⟩⟩, ⟨.polynomial 82, [42, 450, 9, 10, 51, 453, 26], ⟨areaIndex (3,1,9), true, (187573/1000000)⟩⟩, ⟨.polynomial 70, [19, 451, 18, 454, 10, 452, 27], ⟨areaIndex (1,8,9), true, (201553/1000000)⟩⟩, ⟨.polynomial 87, [474, 452, 30, 456, 59, 16, 435], ⟨areaIndex (5,1,7), true, (7511/62500)⟩⟩, ⟨.polynomial 30, [56, 0, 478, 465, 45, 459, 44], ⟨areaIndex (2,5,7), true, (16109/100000)⟩⟩, ⟨.polynomial 86, [208, 27, 381], ⟨areaIndex (0,5,8), true, (281369/1000000)⟩⟩, ⟨.polynomial 83, [445, 381, 19], ⟨areaIndex (0,4,1), false, (747763/1000000)⟩⟩]
def state53 : List Endpoint := [⟨areaIndex (0,4,1), false, (747763/1000000)⟩, ⟨areaIndex (0,5,8), true, (281369/1000000)⟩, ⟨areaIndex (2,5,7), true, (16109/100000)⟩, ⟨areaIndex (5,1,7), true, (7511/62500)⟩, ⟨areaIndex (1,8,9), true, (201553/1000000)⟩, ⟨areaIndex (3,1,9), true, (187573/1000000)⟩, ⟨areaIndex (2,4,7), true, (75489/500000)⟩, ⟨areaIndex (3,7,9), true, (3609/25000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 34, [485, 480, 9], ⟨areaIndex (2,3,4), true, (84949/250000)⟩⟩, ⟨.polynomial 35, [486, 13, 11], ⟨areaIndex (2,3,5), true, (26939/62500)⟩⟩, ⟨.polynomial 72, [487, 13, 10], ⟨areaIndex (2,3,9), true, (349877/1000000)⟩⟩, ⟨.polynomial 36, [9, 5, 465], ⟨areaIndex (2,4,5), true, (101267/250000)⟩⟩, ⟨.polynomial 84, [16, 479, 45], ⟨areaIndex (2,5,8), true, (264359/500000)⟩⟩, ⟨.polynomial 39, [23, 480, 45], ⟨areaIndex (2,1,8), true, (91687/250000)⟩⟩, ⟨.polynomial 40, [481, 17, 45], ⟨areaIndex (2,8,9), true, (209371/500000)⟩⟩, ⟨.polynomial 41, [23, 475, 469], ⟨areaIndex (3,4,5), true, (313523/1000000)⟩⟩]
def state54 : List Endpoint := [⟨areaIndex (3,4,5), true, (313523/1000000)⟩, ⟨areaIndex (2,8,9), true, (209371/500000)⟩, ⟨areaIndex (2,1,8), true, (91687/250000)⟩, ⟨areaIndex (2,5,8), true, (264359/500000)⟩, ⟨areaIndex (2,4,5), true, (101267/250000)⟩, ⟨areaIndex (2,3,9), true, (349877/1000000)⟩, ⟨areaIndex (2,3,5), true, (26939/62500)⟩, ⟨areaIndex (2,3,4), true, (84949/250000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 42, [24, 15, 464], ⟨areaIndex (3,4,9), true, (364883/1000000)⟩⟩, ⟨.polynomial 43, [471, 468, 12], ⟨areaIndex (4,5,1), true, (4784/15625)⟩⟩, ⟨.polynomial 45, [9], ⟨areaIndex (2,3,1), true, (84949/250000)⟩⟩, ⟨.polynomial 46, [1], ⟨areaIndex (3,4,1), false, (10841/15625)⟩⟩, ⟨.polynomial 47, [4], ⟨areaIndex (3,5,1), false, (686477/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,5, false⟩, [465, 498, 510, 515, 223, 9, 5], ⟨areaIndex (4,5,6), true, (163761/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [466, 499, 511, 516, 508, 20, 30], ⟨areaIndex (4,6,7), true, (7053/62500)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,8, true⟩, [467, 500, 512, 517, 44, 41, 485], ⟨areaIndex (4,6,8), true, (180261/1000000)⟩⟩]
def state55 : List Endpoint := [⟨areaIndex (4,6,8), true, (180261/1000000)⟩, ⟨areaIndex (4,6,7), true, (7053/62500)⟩, ⟨areaIndex (4,5,6), true, (163761/500000)⟩, ⟨areaIndex (3,5,1), false, (686477/1000000)⟩, ⟨areaIndex (3,4,1), false, (10841/15625)⟩, ⟨areaIndex (2,3,1), true, (84949/250000)⟩, ⟨areaIndex (4,5,1), true, (4784/15625)⟩, ⟨areaIndex (3,4,9), true, (364883/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 5,7, true⟩, [468, 501, 513, 518, 234, 18, 484], ⟨areaIndex (5,6,7), true, (1764/15625)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,8, true⟩, [469, 502, 514, 519, 18, 12, 324], ⟨areaIndex (5,6,8), true, (71999/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,8, true⟩, [470, 503, 515, 520, 508, 12, 35], ⟨areaIndex (1,6,8), true, (81191/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 8,9, false⟩, [471, 504, 516, 521, 47, 12, 33], ⟨areaIndex (6,8,9), true, (197333/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [465, 29, 500, 505, 39, 518, 230], ⟨areaIndex (0,5,6), true, (111213/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [466, 30, 501, 506, 521, 34, 48], ⟨areaIndex (0,6,9), true, (72403/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [462, 6, 497, 502, 503, 16], ⟨areaIndex (2,1,6), true, (27871/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 1,9, true⟩, [463, 7, 498, 503, 38, 43, 27], ⟨areaIndex (1,6,9), true, (14469/100000)⟩⟩]
def state56 : List Endpoint := [⟨areaIndex (1,6,9), true, (14469/100000)⟩, ⟨areaIndex (2,1,6), true, (27871/250000)⟩, ⟨areaIndex (0,6,9), true, (72403/500000)⟩, ⟨areaIndex (0,5,6), true, (111213/500000)⟩, ⟨areaIndex (6,8,9), true, (197333/1000000)⟩, ⟨areaIndex (1,6,8), true, (81191/500000)⟩, ⟨areaIndex (5,6,8), true, (71999/250000)⟩, ⟨areaIndex (5,6,7), true, (1764/15625)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [460, 486, 492, 40, 13, 505, 502], ⟨areaIndex (2,1,7), true, (58703/200000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,9, true⟩, [393, 8, 10, 487, 52, 516, 3], ⟨areaIndex (0,7,9), true, (154769/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,4, true⟩, [394, 9, 11, 488, 468, 506], ⟨areaIndex (2,4,7), false, (202983/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 1,9, true⟩, [395, 10, 12, 489, 47, 482, 3], ⟨areaIndex (1,7,9), true, (154731/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [461, 0, 484, 487, 499, 19], ⟨areaIndex (3,4,7), true, (127531/1000000)⟩⟩, ⟨.polynomial 50, [55, 478], ⟨areaIndex (0,4,8), true, (227163/1000000)⟩⟩, ⟨.polynomial 52, [57, 462], ⟨areaIndex (0,8,9), true, (208419/1000000)⟩⟩, ⟨.polynomial 54, [525, 5, 487], ⟨areaIndex (0,4,9), true, (340769/1000000)⟩⟩]
def state57 : List Endpoint := [⟨areaIndex (0,4,9), true, (340769/1000000)⟩, ⟨areaIndex (0,8,9), true, (208419/1000000)⟩, ⟨areaIndex (0,4,8), true, (227163/1000000)⟩, ⟨areaIndex (3,4,7), true, (127531/1000000)⟩, ⟨areaIndex (1,7,9), true, (154731/1000000)⟩, ⟨areaIndex (2,4,7), false, (202983/500000)⟩, ⟨areaIndex (0,7,9), true, (154769/1000000)⟩, ⟨areaIndex (2,1,7), true, (58703/200000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 56, [512, 507, 16], ⟨areaIndex (2,4,8), true, (366261/1000000)⟩⟩, ⟨.polynomial 75, [45, 508, 15], ⟨areaIndex (2,5,8), true, (529137/1000000)⟩⟩, ⟨.polynomial 58, [11, 509, 15], ⟨areaIndex (2,1,8), true, (183433/500000)⟩⟩, ⟨.polynomial 59, [510, 46, 15], ⟨areaIndex (2,8,9), true, (209789/500000)⟩⟩, ⟨.polynomial 1, [7, 504, 498], ⟨areaIndex (3,4,5), true, (313531/1000000)⟩⟩, ⟨.polynomial 60, [8, 44, 493], ⟨areaIndex (3,4,9), true, (364891/1000000)⟩⟩, ⟨.polynomial 61, [497, 494, 10], ⟨areaIndex (4,1,9), true, (340731/1000000)⟩⟩, ⟨.polynomial 76, [544, 517, 542, 37, 482], ⟨areaIndex (0,2,5), true, (83467/500000)⟩⟩]
def state58 : List Endpoint := [⟨areaIndex (0,2,5), true, (83467/500000)⟩, ⟨areaIndex (4,1,9), true, (340731/1000000)⟩, ⟨areaIndex (3,4,9), true, (364891/1000000)⟩, ⟨areaIndex (3,4,5), true, (313531/1000000)⟩, ⟨areaIndex (2,8,9), true, (209789/500000)⟩, ⟨areaIndex (2,1,8), true, (183433/500000)⟩, ⟨areaIndex (2,5,8), true, (529137/1000000)⟩, ⟨areaIndex (2,4,8), true, (366261/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 62, [521, 515, 520, 5, 480], ⟨areaIndex (2,1,6), true, (223/2000)⟩⟩, ⟨.polynomial 78, [30, 348, 525, 510, 485], ⟨areaIndex (3,1,8), true, (142671/1000000)⟩⟩, ⟨.polynomial 64, [513, 498, 4, 501, 475], ⟨areaIndex (3,4,7), true, (127533/1000000)⟩⟩, ⟨.polynomial 18, [546, 4, 532, 524, 43], ⟨areaIndex (2,1,9), true, (47581/500000)⟩⟩, ⟨.polynomial 85, [528, 497, 8, 351, 482], ⟨areaIndex (3,8,9), true, (110283/1000000)⟩⟩, ⟨.polynomial 80, [44, 534, 516, 545, 34, 13, 486], ⟨areaIndex (0,3,9), true, (106597/500000)⟩⟩, ⟨.polynomial 65, [9, 5, 36, 531, 515, 526, 34], ⟨areaIndex (2,5,6), true, (74157/500000)⟩⟩, ⟨.polynomial 66, [8, 532, 52, 527, 9, 6, 35], ⟨areaIndex (2,6,9), true, (129453/1000000)⟩⟩]
def state59 : List Endpoint := [⟨areaIndex (2,6,9), true, (129453/1000000)⟩, ⟨areaIndex (2,5,6), true, (74157/500000)⟩, ⟨areaIndex (0,3,9), true, (106597/500000)⟩, ⟨areaIndex (3,8,9), true, (110283/1000000)⟩, ⟨areaIndex (2,1,9), true, (47581/500000)⟩, ⟨areaIndex (3,4,7), true, (127533/1000000)⟩, ⟨areaIndex (3,1,8), true, (142671/1000000)⟩, ⟨areaIndex (2,1,6), true, (223/2000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 81, [546, 523, 27, 532, 545, 14, 497], ⟨areaIndex (3,5,6), true, (190009/1000000)⟩⟩, ⟨.polynomial 67, [12, 524, 35, 533, 0, 16, 487], ⟨areaIndex (3,4,6), true, (30789/200000)⟩⟩, ⟨.polynomial 29, [518, 11, 504, 521, 385, 509, 484], ⟨areaIndex (3,7,9), true, (144387/1000000)⟩⟩, ⟨.polynomial 69, [49, 510, 529, 8, 40, 513, 38], ⟨areaIndex (2,4,7), true, (151097/1000000)⟩⟩, ⟨.polynomial 82, [41, 508, 8, 9, 49, 511, 25], ⟨areaIndex (3,1,9), true, (187887/1000000)⟩⟩, ⟨.polynomial 70, [18, 509, 17, 512, 9, 510, 26], ⟨areaIndex (1,8,9), true, (201961/1000000)⟩⟩, ⟨.polynomial 87, [532, 510, 29, 514, 56, 15, 493], ⟨areaIndex (5,1,7), true, (120421/1000000)⟩⟩, ⟨.polynomial 30, [54, 0, 536, 523, 44, 517, 43], ⟨areaIndex (2,5,7), true, (16141/100000)⟩⟩]
def state60 : List Endpoint := [⟨areaIndex (2,5,7), true, (16141/100000)⟩, ⟨areaIndex (5,1,7), true, (120421/1000000)⟩, ⟨areaIndex (1,8,9), true, (201961/1000000)⟩, ⟨areaIndex (3,1,9), true, (187887/1000000)⟩, ⟨areaIndex (2,4,7), true, (151097/1000000)⟩, ⟨areaIndex (3,7,9), true, (144387/1000000)⟩, ⟨areaIndex (3,4,6), true, (30789/200000)⟩, ⟨areaIndex (3,5,6), true, (190009/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 86, [266, 26, 439], ⟨areaIndex (0,5,8), true, (140899/500000)⟩⟩, ⟨.polynomial 83, [503, 439, 18], ⟨areaIndex (0,4,1), false, (747599/1000000)⟩⟩, ⟨.polynomial 34, [543, 538, 8], ⟨areaIndex (2,3,4), true, (67989/200000)⟩⟩, ⟨.polynomial 35, [544, 12, 10], ⟨areaIndex (2,3,5), true, (431323/1000000)⟩⟩, ⟨.polynomial 36, [8, 4, 522], ⟨areaIndex (2,4,5), true, (405507/1000000)⟩⟩, ⟨.polynomial 84, [14, 536, 43], ⟨areaIndex (2,5,8), true, (52931/100000)⟩⟩, ⟨.polynomial 39, [21, 537, 43], ⟨areaIndex (2,1,8), true, (183441/500000)⟩⟩, ⟨.polynomial 40, [538, 15, 43], ⟨areaIndex (2,8,9), true, (209893/500000)⟩⟩]
def state61 : List Endpoint := [⟨areaIndex (2,8,9), true, (209893/500000)⟩, ⟨areaIndex (2,1,8), true, (183441/500000)⟩, ⟨areaIndex (2,5,8), true, (52931/100000)⟩, ⟨areaIndex (2,4,5), true, (405507/1000000)⟩, ⟨areaIndex (2,3,5), true, (431323/1000000)⟩, ⟨areaIndex (2,3,4), true, (67989/200000)⟩, ⟨areaIndex (0,4,1), false, (747599/1000000)⟩, ⟨areaIndex (0,5,8), true, (140899/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 41, [21, 532, 526], ⟨areaIndex (3,4,5), true, (313533/1000000)⟩⟩, ⟨.polynomial 42, [22, 14, 521], ⟨areaIndex (3,4,9), true, (9123/25000)⟩⟩, ⟨.polynomial 43, [528, 525, 11], ⟨areaIndex (4,5,1), true, (306421/1000000)⟩⟩, ⟨.polynomial 45, [8], ⟨areaIndex (2,3,1), true, (67989/200000)⟩⟩, ⟨.polynomial 46, [1], ⟨areaIndex (3,4,1), false, (693579/1000000)⟩⟩, ⟨.polynomial 47, [4], ⟨areaIndex (3,5,1), false, (686467/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,5, false⟩, [522, 555, 567, 572, 280, 9, 5], ⟨areaIndex (4,5,6), true, (163809/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [523, 556, 568, 573, 565, 19, 28], ⟨areaIndex (4,6,7), true, (28219/250000)⟩⟩]
def state62 : List Endpoint := [⟨areaIndex (4,6,7), true, (28219/250000)⟩, ⟨areaIndex (4,5,6), true, (163809/500000)⟩, ⟨areaIndex (3,5,1), false, (686467/1000000)⟩, ⟨areaIndex (3,4,1), false, (693579/1000000)⟩, ⟨areaIndex (2,3,1), true, (67989/200000)⟩, ⟨areaIndex (4,5,1), true, (306421/1000000)⟩, ⟨areaIndex (3,4,9), true, (9123/25000)⟩, ⟨areaIndex (3,4,5), true, (313533/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 4,8, true⟩, [524, 557, 569, 574, 42, 39, 542], ⟨areaIndex (4,6,8), true, (22553/125000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,7, true⟩, [525, 558, 570, 575, 291, 17, 541], ⟨areaIndex (5,6,7), true, (22593/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,8, true⟩, [526, 559, 571, 576, 17, 12, 381], ⟨areaIndex (5,6,8), true, (57643/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,8, true⟩, [527, 560, 572, 577, 565, 12, 33], ⟨areaIndex (1,6,8), true, (162427/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 8,9, false⟩, [528, 561, 573, 578, 45, 12, 31], ⟨areaIndex (6,8,9), true, (197753/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [522, 27, 557, 562, 37, 575, 287], ⟨areaIndex (0,5,6), true, (222479/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [523, 28, 558, 563, 578, 32, 46], ⟨areaIndex (0,6,9), true, (2897/20000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [519, 6, 554, 559, 560, 16], ⟨areaIndex (2,1,6), true, (111503/1000000)⟩⟩]
def state63 : List Endpoint := [⟨areaIndex (2,1,6), true, (111503/1000000)⟩, ⟨areaIndex (0,6,9), true, (2897/20000)⟩, ⟨areaIndex (0,5,6), true, (222479/1000000)⟩, ⟨areaIndex (6,8,9), true, (197753/1000000)⟩, ⟨areaIndex (1,6,8), true, (162427/1000000)⟩, ⟨areaIndex (5,6,8), true, (57643/200000)⟩, ⟨areaIndex (5,6,7), true, (22593/200000)⟩, ⟨areaIndex (4,6,8), true, (22553/125000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 1,9, true⟩, [520, 7, 555, 560, 36, 41, 26], ⟨areaIndex (1,6,9), true, (72407/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [517, 543, 549, 38, 13, 562, 559], ⟨areaIndex (2,1,7), true, (293539/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,9, true⟩, [450, 8, 10, 544, 50, 573, 3], ⟨areaIndex (0,7,9), true, (77417/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,4, true⟩, [451, 9, 11, 545, 525, 563], ⟨areaIndex (2,4,7), false, (101469/250000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 1,9, true⟩, [452, 10, 12, 546, 45, 539, 3], ⟨areaIndex (1,7,9), true, (7741/50000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [518, 0, 541, 544, 556, 19], ⟨areaIndex (3,4,7), true, (127537/1000000)⟩⟩, ⟨.polynomial 50, [53, 535], ⟨areaIndex (0,4,8), true, (227369/1000000)⟩⟩, ⟨.polynomial 52, [55, 519], ⟨areaIndex (0,8,9), true, (20849/100000)⟩⟩]
def state64 : List Endpoint := [⟨areaIndex (0,8,9), true, (20849/100000)⟩, ⟨areaIndex (0,4,8), true, (227369/1000000)⟩, ⟨areaIndex (3,4,7), true, (127537/1000000)⟩, ⟨areaIndex (1,7,9), true, (7741/50000)⟩, ⟨areaIndex (2,4,7), false, (101469/250000)⟩, ⟨areaIndex (0,7,9), true, (77417/500000)⟩, ⟨areaIndex (2,1,7), true, (293539/1000000)⟩, ⟨areaIndex (1,6,9), true, (72407/500000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 54, [582, 5, 544], ⟨areaIndex (0,4,9), true, (170417/500000)⟩⟩, ⟨.polynomial 56, [569, 564, 16], ⟨areaIndex (2,4,8), true, (45803/125000)⟩⟩, ⟨.polynomial 75, [43, 565, 15], ⟨areaIndex (2,5,8), true, (529529/1000000)⟩⟩, ⟨.polynomial 58, [11, 566, 15], ⟨areaIndex (2,1,8), true, (36693/100000)⟩⟩, ⟨.polynomial 59, [567, 44, 15], ⟨areaIndex (2,8,9), true, (210103/500000)⟩⟩, ⟨.polynomial 1, [7, 561, 555], ⟨areaIndex (3,4,5), true, (313537/1000000)⟩⟩, ⟨.polynomial 60, [8, 43, 550], ⟨areaIndex (3,4,9), true, (91231/250000)⟩⟩, ⟨.polynomial 61, [554, 551, 10], ⟨areaIndex (4,1,9), true, (17041/50000)⟩⟩]
def state65 : List Endpoint := [⟨areaIndex (4,1,9), true, (17041/50000)⟩, ⟨areaIndex (3,4,9), true, (91231/250000)⟩, ⟨areaIndex (3,4,5), true, (313537/1000000)⟩, ⟨areaIndex (2,8,9), true, (210103/500000)⟩, ⟨areaIndex (2,1,8), true, (36693/100000)⟩, ⟨areaIndex (2,5,8), true, (529529/1000000)⟩, ⟨areaIndex (2,4,8), true, (45803/125000)⟩, ⟨areaIndex (0,4,9), true, (170417/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 76, [601, 574, 599, 36, 539], ⟨areaIndex (0,2,5), true, (2609/15625)⟩⟩, ⟨.polynomial 62, [578, 572, 577, 5, 537], ⟨areaIndex (2,1,6), true, (111509/1000000)⟩⟩, ⟨.polynomial 78, [30, 405, 582, 567, 542], ⟨areaIndex (3,1,8), true, (142711/1000000)⟩⟩, ⟨.polynomial 64, [570, 555, 4, 558, 532], ⟨areaIndex (3,4,7), true, (63769/500000)⟩⟩, ⟨.polynomial 18, [603, 4, 589, 581, 42], ⟨areaIndex (2,1,9), true, (47597/500000)⟩⟩, ⟨.polynomial 85, [585, 554, 8, 408, 539], ⟨areaIndex (3,8,9), true, (110433/1000000)⟩⟩, ⟨.polynomial 80, [43, 591, 573, 602, 34, 13, 543], ⟨areaIndex (0,3,9), true, (213293/1000000)⟩⟩, ⟨.polynomial 65, [9, 5, 36, 588, 572, 583, 34], ⟨areaIndex (2,5,6), true, (37101/250000)⟩⟩]
def state66 : List Endpoint := [⟨areaIndex (2,5,6), true, (37101/250000)⟩, ⟨areaIndex (0,3,9), true, (213293/1000000)⟩, ⟨areaIndex (3,8,9), true, (110433/1000000)⟩, ⟨areaIndex (2,1,9), true, (47597/500000)⟩, ⟨areaIndex (3,4,7), true, (63769/500000)⟩, ⟨areaIndex (3,1,8), true, (142711/1000000)⟩, ⟨areaIndex (2,1,6), true, (111509/1000000)⟩, ⟨areaIndex (0,2,5), true, (2609/15625)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 66, [8, 589, 51, 584, 9, 6, 35], ⟨areaIndex (2,6,9), true, (64781/500000)⟩⟩, ⟨.polynomial 81, [603, 580, 27, 589, 602, 14, 554], ⟨areaIndex (3,5,6), true, (190081/1000000)⟩⟩, ⟨.polynomial 67, [12, 581, 35, 590, 0, 16, 544], ⟨areaIndex (3,4,6), true, (19253/125000)⟩⟩, ⟨.polynomial 29, [575, 11, 561, 578, 442, 566, 541], ⟨areaIndex (3,7,9), true, (144401/1000000)⟩⟩, ⟨.polynomial 69, [48, 567, 586, 8, 40, 570, 38], ⟨areaIndex (2,4,7), true, (75581/500000)⟩⟩, ⟨.polynomial 70, [17, 565, 16, 568, 8, 566, 25], ⟨areaIndex (1,8,9), true, (202171/1000000)⟩⟩, ⟨.polynomial 87, [588, 566, 28, 570, 54, 14, 549], ⟨areaIndex (5,1,7), true, (30141/250000)⟩⟩, ⟨.polynomial 30, [52, 0, 592, 579, 43, 573, 42], ⟨areaIndex (2,5,7), true, (161583/1000000)⟩⟩]
def state67 : List Endpoint := [⟨areaIndex (2,5,7), true, (161583/1000000)⟩, ⟨areaIndex (5,1,7), true, (30141/250000)⟩, ⟨areaIndex (1,8,9), true, (202171/1000000)⟩, ⟨areaIndex (2,4,7), true, (75581/500000)⟩, ⟨areaIndex (3,7,9), true, (144401/1000000)⟩, ⟨areaIndex (3,4,6), true, (19253/125000)⟩, ⟨areaIndex (3,5,6), true, (190081/1000000)⟩, ⟨areaIndex (2,6,9), true, (64781/500000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 86, [322, 25, 495], ⟨areaIndex (0,5,8), true, (70501/250000)⟩⟩, ⟨.polynomial 83, [559, 495, 17], ⟨areaIndex (0,4,1), false, (74751/100000)⟩⟩, ⟨.polynomial 34, [599, 594, 7], ⟨areaIndex (2,3,4), true, (42503/125000)⟩⟩, ⟨.polynomial 35, [600, 11, 9], ⟨areaIndex (2,3,5), true, (86297/200000)⟩⟩, ⟨.polynomial 36, [7, 4, 578], ⟨areaIndex (2,4,5), true, (81149/200000)⟩⟩, ⟨.polynomial 84, [13, 592, 42], ⟨areaIndex (2,5,8), true, (529619/1000000)⟩⟩, ⟨.polynomial 39, [20, 593, 42], ⟨areaIndex (2,1,8), true, (45867/125000)⟩⟩, ⟨.polynomial 40, [594, 14, 42], ⟨areaIndex (2,8,9), true, (84063/200000)⟩⟩]
def state68 : List Endpoint := [⟨areaIndex (2,8,9), true, (84063/200000)⟩, ⟨areaIndex (2,1,8), true, (45867/125000)⟩, ⟨areaIndex (2,5,8), true, (529619/1000000)⟩, ⟨areaIndex (2,4,5), true, (81149/200000)⟩, ⟨areaIndex (2,3,5), true, (86297/200000)⟩, ⟨areaIndex (2,3,4), true, (42503/125000)⟩, ⟨areaIndex (0,4,1), false, (74751/100000)⟩, ⟨areaIndex (0,5,8), true, (70501/250000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 41, [20, 588, 582], ⟨areaIndex (3,4,5), true, (156769/500000)⟩⟩, ⟨.polynomial 42, [21, 13, 577], ⟨areaIndex (3,4,9), true, (364939/1000000)⟩⟩, ⟨.polynomial 43, [584, 581, 11], ⟨areaIndex (4,5,1), true, (76641/250000)⟩⟩, ⟨.polynomial 45, [8], ⟨areaIndex (2,3,1), true, (42503/125000)⟩⟩, ⟨.polynomial 46, [1], ⟨areaIndex (3,4,1), false, (173359/250000)⟩⟩, ⟨.polynomial 47, [4], ⟨areaIndex (3,5,1), false, (343231/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,5, false⟩, [578, 611, 623, 628, 336, 9, 5], ⟨areaIndex (4,5,6), true, (32767/100000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [579, 612, 624, 629, 621, 18, 27], ⟨areaIndex (4,6,7), true, (112891/1000000)⟩⟩]
def state69 : List Endpoint := [⟨areaIndex (4,6,7), true, (112891/1000000)⟩, ⟨areaIndex (4,5,6), true, (32767/100000)⟩, ⟨areaIndex (3,5,1), false, (343231/500000)⟩, ⟨areaIndex (3,4,1), false, (173359/250000)⟩, ⟨areaIndex (2,3,1), true, (42503/125000)⟩, ⟨areaIndex (4,5,1), true, (76641/250000)⟩, ⟨areaIndex (3,4,9), true, (364939/1000000)⟩, ⟨areaIndex (3,4,5), true, (156769/500000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 4,8, true⟩, [580, 613, 625, 630, 41, 38, 598], ⟨areaIndex (4,6,8), true, (180503/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,7, true⟩, [581, 614, 626, 631, 347, 17, 597], ⟨areaIndex (5,6,7), true, (56501/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,8, true⟩, [582, 615, 627, 632, 17, 12, 437], ⟨areaIndex (5,6,8), true, (11533/40000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,8, true⟩, [583, 616, 628, 633, 621, 12, 32], ⟨areaIndex (1,6,8), true, (162447/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 8,9, false⟩, [584, 617, 629, 634, 44, 12, 30], ⟨areaIndex (6,8,9), true, (12373/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [578, 26, 613, 618, 36, 631, 343], ⟨areaIndex (0,5,6), true, (222509/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [579, 27, 614, 619, 634, 31, 45], ⟨areaIndex (0,6,9), true, (144873/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [575, 6, 610, 615, 616, 16], ⟨areaIndex (2,1,6), true, (11151/100000)⟩⟩]
def state70 : List Endpoint := [⟨areaIndex (2,1,6), true, (11151/100000)⟩, ⟨areaIndex (0,6,9), true, (144873/1000000)⟩, ⟨areaIndex (0,5,6), true, (222509/1000000)⟩, ⟨areaIndex (6,8,9), true, (12373/62500)⟩, ⟨areaIndex (1,6,8), true, (162447/1000000)⟩, ⟨areaIndex (5,6,8), true, (11533/40000)⟩, ⟨areaIndex (5,6,7), true, (56501/500000)⟩, ⟨areaIndex (4,6,8), true, (180503/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 1,9, true⟩, [576, 7, 611, 616, 35, 40, 26], ⟨areaIndex (1,6,9), true, (144879/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [573, 599, 605, 37, 13, 618, 615], ⟨areaIndex (2,1,7), true, (18347/62500)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,9, true⟩, [506, 8, 10, 600, 49, 629, 3], ⟨areaIndex (0,7,9), true, (154869/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,4, true⟩, [507, 9, 11, 601, 581, 619], ⟨areaIndex (2,4,7), false, (101457/250000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 1,9, true⟩, [508, 10, 12, 602, 44, 595, 3], ⟨areaIndex (1,7,9), true, (154867/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [574, 0, 597, 600, 612, 19], ⟨areaIndex (3,4,7), true, (6377/50000)⟩⟩, ⟨.polynomial 50, [52, 591], ⟨areaIndex (0,4,8), true, (22747/100000)⟩⟩, ⟨.polynomial 54, [637, 4, 599], ⟨areaIndex (0,4,9), true, (340869/1000000)⟩⟩]
def state71 : List Endpoint := [⟨areaIndex (0,4,9), true, (340869/1000000)⟩, ⟨areaIndex (0,4,8), true, (22747/100000)⟩, ⟨areaIndex (3,4,7), true, (6377/50000)⟩, ⟨areaIndex (1,7,9), true, (154867/1000000)⟩, ⟨areaIndex (2,4,7), false, (101457/250000)⟩, ⟨areaIndex (0,7,9), true, (154869/1000000)⟩, ⟨areaIndex (2,1,7), true, (18347/62500)⟩, ⟨areaIndex (1,6,9), true, (144879/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 56, [624, 619, 15], ⟨areaIndex (2,4,8), true, (366503/1000000)⟩⟩, ⟨.polynomial 75, [41, 620, 14], ⟨areaIndex (2,5,8), true, (529729/1000000)⟩⟩, ⟨.polynomial 58, [10, 621, 14], ⟨areaIndex (2,1,8), true, (366957/1000000)⟩⟩, ⟨.polynomial 59, [622, 42, 14], ⟨areaIndex (2,8,9), true, (42053/100000)⟩⟩, ⟨.polynomial 1, [6, 616, 610], ⟨areaIndex (3,4,5), true, (15677/50000)⟩⟩, ⟨.polynomial 60, [7, 41, 605], ⟨areaIndex (3,4,9), true, (364941/1000000)⟩⟩, ⟨.polynomial 61, [609, 606, 9], ⟨areaIndex (4,1,9), true, (340867/1000000)⟩⟩, ⟨.polynomial 62, [632, 626, 631, 4, 591], ⟨areaIndex (2,1,6), true, (111513/1000000)⟩⟩]
def state72 : List Endpoint := [⟨areaIndex (2,1,6), true, (111513/1000000)⟩, ⟨areaIndex (4,1,9), true, (340867/1000000)⟩, ⟨areaIndex (3,4,9), true, (364941/1000000)⟩, ⟨areaIndex (3,4,5), true, (15677/50000)⟩, ⟨areaIndex (2,8,9), true, (42053/100000)⟩, ⟨areaIndex (2,1,8), true, (366957/1000000)⟩, ⟨areaIndex (2,5,8), true, (529729/1000000)⟩, ⟨areaIndex (2,4,8), true, (366503/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 64, [623, 608, 2, 611, 585], ⟨areaIndex (3,4,7), true, (127541/1000000)⟩⟩, ⟨.polynomial 18, [656, 2, 642, 634, 590], ⟨areaIndex (0,4,1), true, (123651/1000000)⟩⟩, ⟨.polynomial 18, [657, 3, 643, 635, 40], ⟨areaIndex (2,1,9), true, (95211/1000000)⟩⟩, ⟨.polynomial 65, [6, 3, 32, 640, 624, 635, 30], ⟨areaIndex (2,5,6), true, (18557/125000)⟩⟩, ⟨.polynomial 81, [654, 631, 22, 640, 653, 10, 605], ⟨areaIndex (3,5,6), true, (95059/500000)⟩⟩, ⟨.polynomial 67, [8, 632, 30, 641, 0, 12, 595], ⟨areaIndex (3,4,6), true, (30813/200000)⟩⟩, ⟨.polynomial 88, [639, 655, 4, 643, 661, 0, 609], ⟨areaIndex (3,1,6), true, (18927/200000)⟩⟩, ⟨.polynomial 29, [627, 8, 613, 630, 494, 618, 593], ⟨areaIndex (3,7,9), true, (144409/1000000)⟩⟩]
def state73 : List Endpoint := [⟨areaIndex (3,7,9), true, (144409/1000000)⟩, ⟨areaIndex (3,1,6), true, (18927/200000)⟩, ⟨areaIndex (3,4,6), true, (30813/200000)⟩, ⟨areaIndex (3,5,6), true, (95059/500000)⟩, ⟨areaIndex (2,5,6), true, (18557/125000)⟩, ⟨areaIndex (2,1,9), true, (95211/1000000)⟩, ⟨areaIndex (0,4,1), true, (123651/1000000)⟩, ⟨areaIndex (3,4,7), true, (127541/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 69, [44, 619, 638, 7, 36, 622, 34], ⟨areaIndex (2,4,7), true, (151197/1000000)⟩⟩, ⟨.polynomial 70, [14, 617, 13, 620, 6, 618, 21], ⟨areaIndex (1,8,9), true, (5057/25000)⟩⟩, ⟨.polynomial 87, [640, 618, 24, 622, 50, 11, 601], ⟨areaIndex (5,1,7), true, (120641/1000000)⟩⟩, ⟨.polynomial 30, [48, 0, 644, 631, 39, 625, 38], ⟨areaIndex (2,5,7), true, (80839/500000)⟩⟩, ⟨.polynomial 31, [49, 23, 645, 4, 40, 620, 39], ⟨areaIndex (2,7,9), true, (104963/500000)⟩⟩, ⟨.polynomial 34, [650, 645, 7], ⟨areaIndex (2,3,4), true, (68013/200000)⟩⟩, ⟨.polynomial 35, [651, 10, 9], ⟨areaIndex (2,3,5), true, (215787/500000)⟩⟩, ⟨.polynomial 36, [6, 3, 629], ⟨areaIndex (2,4,5), true, (3247/8000)⟩⟩]
def state74 : List Endpoint := [⟨areaIndex (2,4,5), true, (3247/8000)⟩, ⟨areaIndex (2,3,5), true, (215787/500000)⟩, ⟨areaIndex (2,3,4), true, (68013/200000)⟩, ⟨areaIndex (2,7,9), true, (104963/500000)⟩, ⟨areaIndex (2,5,7), true, (80839/500000)⟩, ⟨areaIndex (5,1,7), true, (120641/1000000)⟩, ⟨areaIndex (1,8,9), true, (5057/25000)⟩, ⟨areaIndex (2,4,7), true, (151197/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 84, [12, 643, 37], ⟨areaIndex (2,5,8), true, (529781/1000000)⟩⟩, ⟨.polynomial 41, [16, 637, 631], ⟨areaIndex (3,4,5), true, (313541/1000000)⟩⟩, ⟨.polynomial 43, [632, 629, 7], ⟨areaIndex (4,5,1), true, (306641/1000000)⟩⟩, ⟨.polynomial 45, [5], ⟨areaIndex (2,3,1), true, (68013/200000)⟩⟩, ⟨.polynomial 46, [1], ⟨areaIndex (3,4,1), false, (693359/1000000)⟩⟩, ⟨.polynomial 47, [3], ⟨areaIndex (3,5,1), false, (686459/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,5, false⟩, [626, 659, 671, 676, 384, 6, 4], ⟨areaIndex (4,5,6), true, (327699/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [627, 660, 672, 677, 669, 14, 22], ⟨areaIndex (4,6,7), true, (112899/1000000)⟩⟩]
def state75 : List Endpoint := [⟨areaIndex (4,6,7), true, (112899/1000000)⟩, ⟨areaIndex (4,5,6), true, (327699/1000000)⟩, ⟨areaIndex (3,5,1), false, (686459/1000000)⟩, ⟨areaIndex (3,4,1), false, (693359/1000000)⟩, ⟨areaIndex (2,3,1), true, (68013/200000)⟩, ⟨areaIndex (4,5,1), true, (306641/1000000)⟩, ⟨areaIndex (3,4,5), true, (313541/1000000)⟩, ⟨areaIndex (2,5,8), true, (529781/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 4,8, true⟩, [628, 661, 673, 678, 33, 31, 646], ⟨areaIndex (4,6,8), true, (90271/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,7, true⟩, [629, 662, 674, 679, 395, 13, 645], ⟨areaIndex (5,6,7), true, (113023/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [623, 20, 658, 663, 681, 605, 24], ⟨areaIndex (0,1,6), true, (97573/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 1,9, true⟩, [619, 2, 654, 659, 24, 28, 17], ⟨areaIndex (1,6,9), true, (144913/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [619, 636, 15, 19, 683, 26, 669], ⟨areaIndex (0,1,7), true, (100341/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [615, 18, 640, 643, 15, 14, 9], ⟨areaIndex (2,3,7), true, (7097/20000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 1,9, true⟩, [550, 4, 6, 644, 31, 637, 2], ⟨areaIndex (1,7,9), true, (154893/1000000)⟩⟩]
def state76 : List Endpoint := [⟨areaIndex (1,7,9), true, (154893/1000000)⟩, ⟨areaIndex (2,3,7), true, (7097/20000)⟩, ⟨areaIndex (0,1,7), true, (100341/1000000)⟩, ⟨areaIndex (1,6,9), true, (144913/1000000)⟩, ⟨areaIndex (0,1,6), true, (97573/1000000)⟩, ⟨areaIndex (5,6,7), true, (113023/1000000)⟩, ⟨areaIndex (4,6,8), true, (90271/500000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-279/1000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-340869/1000000),[])]
def factor3 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-68013/200000),[])]
def factor6 : Polynomial := [(1,[2]), (-1,[1]), ((-215787/500000),[])]
def factor7 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-366503/1000000),[])]
def factor8 : Polynomial := [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1]), ((-529781/1000000),[])]
def factor9 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor10 : Polynomial := [((686459/1000000),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor11 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((693359/1000000),[])]
def factor12 : Polynomial := [(-1,[4, 5]), (1,[2, 5]), (-1,[2]), ((686459/1000000),[])]
def factor13 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-340867/1000000),[])]
def factor14 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-90271/500000),[])]
def factor17 : Polynomial := [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), ((672301/1000000),[]), (1,[3, 6])]
def factor18 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-97573/1000000),[])]
def factor19 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-18927/200000),[])]
def factor20 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-18557/125000),[])]
def factor21 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-7097/20000),[])]
def factor22 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12]), ((-154893/1000000),[])]
def factor24 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-100341/1000000),[])]
def factor25 : Polynomial := [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3]), ((194791/500000),[])]
def factor26 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-80839/500000),[])]
def factor27 : Polynomial := [(1,[6, 9]), (-1,[6]), (-1,[4, 9]), (-1,[7, 8]), (1,[4, 7]), (1,[8]), ((-113023/1000000),[])]
def factor28 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor29 : Polynomial := [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6]), ((-93/1000),[])]
def factor30 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor31 : Polynomial := [(-1,[8, 13]), (1,[3, 8]), (1,[13]), (1,[9, 12]), (-1,[9]), (-1,[3, 12]), ((-93/1000),[])]
def factor32 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[5]),(-1,[3])]
def factor34 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state76, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨areaIndex (0,2,3), true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,2,1), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,9), true, (340869/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((340869/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,4), true, (68013/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((68013/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,5), true, (215787/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((215787/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,4,8), true, (366503/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((366503/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,8), true, (529781/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)
    change (((529781/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,5), true, (313541/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((313541/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,1), false, (693359/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((693359/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,5,1), false, (686459/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((686459/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,9), true, (340867/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((340867/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,6,8), true, (90271/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((90271/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,5,6), true, (327699/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)
    change (((327699/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,6), true, (97573/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((97573/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,1,6), true, (18927/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((18927/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,6), true, (18557/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((18557/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,7), true, (7097/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((7097/20000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,7,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (1,7,9), true, (154893/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,9) true hs (by decide) (by decide +kernel)
    change (((154893/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,9)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,7), true, (100341/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((100341/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,7), false, (194791/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,7)) ≤ (((194791/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,7), true, (80839/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((80839/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,6,7), true, (113023/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)
    change (((113023/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,3,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,5,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,7,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,9)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,4,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((413173/1000000),(114009/200000)), ((45951/250000),(62147/250000)), ((171713/250000),(10601/12500)), ((124931/200000),(46673/62500)), ((53947/125000),(366153/500000)), ((124931/200000),(761981/1000000)), ((227731/500000),(63571/125000)), ((134607/1000000),(45799/250000)), ((557403/1000000),(850093/1000000)), ((135867/200000),(784559/1000000)), ((780397/1000000),1), ((134607/1000000),(427457/1000000)), ((133311/500000),(242267/500000)), ((58413/62500),1)]

def box0 : Box := [((370523/1000000),(31657/55000)), ((45951/250000),(48971/125000)), ((76029/125000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((151977/250000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((23343/44000),1), ((134259/1000000),(31657/55000)), ((45951/250000),(31657/55000)), ((22439/31250),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(370523/1000000)⟩, ⟨0,1,false,(48971/125000)⟩, ⟨0,2,true,(76029/125000)⟩, ⟨1,1,true,(45951/250000)⟩, ⟨1,5,true,(151977/250000)⟩, ⟨2,13,true,(22439/31250)⟩, ⟨3,12,true,(45951/250000)⟩, ⟨4,11,true,(134259/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((370523/1000000),(31657/55000)), ((45951/250000),(48971/125000)), ((307689/500000),(874703/1000000)), ((9114/15625),(220/251)), ((23343/55000),(220/251)), ((151977/250000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((780397/1000000),1), ((134259/1000000),(427457/1000000)), ((45951/250000),(31657/55000)), ((22439/31250),1)]
def cutGroup1 : List Cut := [⟨5,3,true,(490933/1000000)⟩, ⟨6,2,true,(307689/500000)⟩, ⟨7,3,true,(9114/15625)⟩, ⟨7,10,true,(726973/1000000)⟩, ⟨7,11,false,(427457/1000000)⟩, ⟨8,10,true,(745889/1000000)⟩, ⟨9,2,false,(874703/1000000)⟩, ⟨9,10,true,(780397/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((370523/1000000),(31657/55000)), ((45951/250000),(48971/125000)), ((307689/500000),(874703/1000000)), ((9114/15625),(46673/62500)), ((23343/55000),(366153/500000)), ((151977/250000),(761981/1000000)), ((31/251),(751753/1000000)), ((134607/1000000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((780397/1000000),1), ((134259/1000000),(427457/1000000)), ((45951/250000),(495117/1000000)), ((58413/62500),1)]
def cutGroup2 : List Cut := [⟨10,4,false,(737239/1000000)⟩, ⟨11,3,false,(46673/62500)⟩, ⟨12,4,false,(366153/500000)⟩, ⟨13,5,false,(761981/1000000)⟩, ⟨13,13,true,(58413/62500)⟩, ⟨14,12,false,(495117/1000000)⟩, ⟨15,7,true,(134607/1000000)⟩, ⟨16,6,false,(751753/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((370523/1000000),(31657/55000)), ((45951/250000),(48971/125000)), ((307689/500000),(874703/1000000)), ((9114/15625),(46673/62500)), ((23343/55000),(366153/500000)), ((151977/250000),(761981/1000000)), ((45581/125000),(148997/250000)), ((134607/1000000),(436657/1000000)), ((134099/1000000),(220/251)), ((256803/500000),(423819/500000)), ((780397/1000000),1), ((134259/1000000),(427457/1000000)), ((45951/250000),(495117/1000000)), ((58413/62500),1)]
def cutGroup3 : List Cut := [⟨17,7,false,(72353/100000)⟩, ⟨18,6,true,(49851/200000)⟩, ⟨19,6,false,(148997/250000)⟩, ⟨19,7,false,(436657/1000000)⟩, ⟨20,6,true,(45581/125000)⟩, ⟨21,9,true,(256803/500000)⟩, ⟨22,9,false,(423819/500000)⟩, ⟨23,8,true,(134099/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((413173/1000000),(31657/55000)), ((45951/250000),(48971/125000)), ((171713/250000),(874703/1000000)), ((9114/15625),(46673/62500)), ((23343/55000),(366153/500000)), ((151977/250000),(761981/1000000)), ((45581/125000),(63571/125000)), ((134607/1000000),(436657/1000000)), ((521427/1000000),(220/251)), ((135867/200000),(423819/500000)), ((780397/1000000),1), ((134259/1000000),(427457/1000000)), ((45951/250000),(495117/1000000)), ((58413/62500),1)]
def cutGroup4 : List Cut := [⟨24,8,true,(128163/500000)⟩, ⟨25,8,true,(286149/1000000)⟩, ⟨26,8,true,(234531/500000)⟩, ⟨27,8,true,(521427/1000000)⟩, ⟨28,9,true,(135867/200000)⟩, ⟨29,0,true,(413173/1000000)⟩, ⟨29,2,true,(171713/250000)⟩, ⟨29,6,false,(63571/125000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((413173/1000000),(31657/55000)), ((45951/250000),(62147/250000)), ((171713/250000),(874703/1000000)), ((124931/200000),(46673/62500)), ((23343/55000),(366153/500000)), ((151977/250000),(761981/1000000)), ((227731/500000),(63571/125000)), ((134607/1000000),(45799/250000)), ((557403/1000000),(850093/1000000)), ((135867/200000),(784559/1000000)), ((780397/1000000),1), ((134259/1000000),(427457/1000000)), ((45951/250000),(495117/1000000)), ((58413/62500),1)]
def cutGroup5 : List Cut := [⟨29,7,false,(229311/1000000)⟩, ⟨30,8,true,(557403/1000000)⟩, ⟨31,8,false,(850093/1000000)⟩, ⟨31,9,false,(784559/1000000)⟩, ⟨32,1,false,(62147/250000)⟩, ⟨32,3,true,(124931/200000)⟩, ⟨32,6,true,(227731/500000)⟩, ⟨32,7,false,(45799/250000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def cutGroup6 : List Cut := [⟨33,5,true,(124931/200000)⟩, ⟨34,11,true,(134607/1000000)⟩, ⟨35,2,false,(10601/12500)⟩, ⟨36,4,true,(53947/125000)⟩, ⟨36,12,false,(242267/500000)⟩, ⟨37,0,false,(114009/200000)⟩, ⟨37,12,true,(133311/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state76, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  have hbox := refineBox_sound hbox hf cutCheck5
  have hbox := refineBox_sound hbox hf cutCheck6
  exact hbox

theorem coordinate_false (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state76, e.Holds (areaVars W)) : False := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hs hb
  exact factor38.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor38 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds false (Bracket.eval W (0,3,6)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : False := by
  have hs := signs_hold p hc hEHQ hACP hBPR hCFQ hEQS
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
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  exact coordinate_false p hs hstate76

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_EF.Rmmmmm
