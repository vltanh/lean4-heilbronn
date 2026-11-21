module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCEF
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal

/-! The scalar contradiction of the BC/EF route rpmmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_EF.Rpmmmp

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

def facts : List SFact := [Bracket.fact (2,7,8) false, Bracket.fact (8,0,7) false, Bracket.fact (2,4,6) false, Bracket.fact (2,4,7) true, Bracket.fact (7,9,4) false, Bracket.fact (6,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,9,2) true, Bracket.fact (7,9,0) true, Bracket.fact (6,9,2) true, Bracket.fact (6,9,0) true, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,5) true, Bracket.fact (6,8,0) true, Bracket.fact (4,6,1) false, Bracket.fact (4,6,0) false, Bracket.fact (7,2,1) false, Bracket.fact (7,0,3) true, Bracket.fact (5,6,3) true, Bracket.fact (7,0,5) false, Bracket.fact (6,0,5) false, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) false, Bracket.fact (0,4,7) false, Bracket.fact (2,6,8) false, Bracket.fact (3,5,7) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds false (Bracket.eval W (0,3,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) false :: Bracket.fact (0,4,7) false :: Bracket.fact (2,6,8) false :: Bracket.fact (3,5,7) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) false hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) false hBPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, base_holds p hc⟩⟩⟩⟩⟩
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
  have hf4 : SFact.Holds W (Bracket.fact (7,2,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 7) (W 2) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hQ 7)) (p.vertex_edge_nonneg 7 1) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 2 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,1)) (sg := true) ht4 (by decide)) (Bracket.read_sound (b := (3,7,1)) (sg := true) ht4 (by decide))
    apply Bracket.fact_intro (7,2,1) false
    exact h
  let tb5 := (Bracket.fact (7,2,1) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (4,6,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 4) (W 6) (W 3) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 4) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 4 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,0)) (sg := true) ht5 (by decide)) (Bracket.read_sound (b := (3,4,0)) (sg := true) ht5 (by decide))
    apply Bracket.fact_intro (4,6,0) false
    exact h
  let tb6 := (Bracket.fact (4,6,0) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (4,6,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 4) (W 6) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 7 (j := 1) (k := 5) (by decide) (by decide)) ((hP 7).le) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 4 6 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,1)) (sg := true) ht6 (by decide)) (Bracket.read_sound (b := (3,4,1)) (sg := true) ht6 (by decide))
    apply Bracket.fact_intro (4,6,1) false
    exact h
  let tb7 := (Bracket.fact (4,6,1) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (6,8,0) true) := by
    have hout : ¬ InTriangle (W 0) (W 8) (W 6) (W 3) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 3) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,0)) (sg := true) ht7 (by decide)) (Bracket.read_sound (b := (3,8,0)) (sg := true) ht7 (by decide))
    apply Bracket.fact_intro (6,8,0) true
    change 0 < sarea (W 6) (W 8) (W 0)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb8 := (Bracket.fact (6,8,0) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (6,8,5) true) := by
    have hout : ¬ InTriangle (W 5) (W 8) (W 6) (W 3) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 6) (by decide) (by decide)) ((hP 5).le) (p.vertex_edge_nonneg 5 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,5)) (sg := true) ht8 (by decide)) (Bracket.read_sound (b := (3,8,5)) (sg := true) ht8 (by decide))
    apply Bracket.fact_intro (6,8,5) true
    change 0 < sarea (W 6) (W 8) (W 5)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb9 := (Bracket.fact (6,8,5) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (6,8,1) true) := by
    have hout : ¬ InTriangle (W 1) (W 8) (W 6) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 7 (j := 1) (k := 4) (by decide) (by decide)) ((hP 7).le) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,1)) (sg := true) ht9 (by decide)) (Bracket.read_sound (b := (3,8,1)) (sg := true) ht9 (by decide))
    apply Bracket.fact_intro (6,8,1) true
    change 0 < sarea (W 6) (W 8) (W 1)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb10 := (Bracket.fact (6,8,1) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (7,8,5) true) := by
    have hout : ¬ InTriangle (W 5) (W 8) (W 7) (W 3) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 5).le) (p.vertex_edge_nonneg 5 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 7 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,3,5)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (3,8,5)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (7,8,5) true
    change 0 < sarea (W 7) (W 8) (W 5)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb11 := (Bracket.fact (7,8,5) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (6,9,0) true) := by
    have hout : ¬ InTriangle (W 0) (W 9) (W 6) (W 5) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 6) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,5,0)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (5,9,0)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (6,9,0) true
    change 0 < sarea (W 6) (W 9) (W 0)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb12 := (Bracket.fact (6,9,0) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (6,9,2) true) := by
    have hout : ¬ InTriangle (W 2) (W 9) (W 6) (W 5) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 1 (j := 1) (k := 5) (by decide) (by decide)) ((hP 1).le) (p.vertex_edge_nonneg 1 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 6 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,5,2)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (5,9,2)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (6,9,2) true
    change 0 < sarea (W 6) (W 9) (W 2)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb13 := (Bracket.fact (6,9,2) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (7,9,0) true) := by
    have hout : ¬ InTriangle (W 0) (W 9) (W 7) (W 5) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 0).le) (p.vertex_edge_nonneg 0 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 7 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,0)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (5,9,0)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (7,9,0) true
    change 0 < sarea (W 7) (W 9) (W 0)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb14 := (Bracket.fact (7,9,0) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (7,9,2) true) := by
    have hout : ¬ InTriangle (W 2) (W 9) (W 7) (W 5) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 1 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 1).le) (p.vertex_edge_nonneg 1 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 7 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,2)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (5,9,2)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (7,9,2) true
    change 0 < sarea (W 7) (W 9) (W 2)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb15 := (Bracket.fact (7,9,2) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (6,9,3) false) := by
    have hout : ¬ InTriangle (W 3) (W 6) (W 9) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        ((hP 2)) (p.vertex_edge_nonneg 2 6) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,3)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (1,6,3)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (6,9,3) false
    exact h
  let tb16 := (Bracket.fact (6,9,3) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (6,9,8) false) := by
    have hout : ¬ InTriangle (W 8) (W 6) (W 9) (W 1) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hP 3)) (p.vertex_edge_nonneg 3 6) (p.vertex_edge_nonneg 3 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,8)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (1,6,8)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (6,9,8) false
    exact h
  let tb17 := (Bracket.fact (6,9,8) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (6,9,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 6) (W 9) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        ((hP 4)) (p.vertex_edge_nonneg 4 6) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,4)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (1,6,4)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (6,9,4) false
    exact h
  let tb18 := (Bracket.fact (6,9,4) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (7,9,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 7) (W 9) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        ((hQ 4)) (p.vertex_edge_nonneg 4 6) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 9 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,4)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (1,7,4)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (7,9,4) false
    exact h
  let tb19 := (Bracket.fact (7,9,4) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 4) (V 1) (V 2) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 2 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 1 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hnear hfar
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 4 2 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (3,4,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (2,4,7) true
    change 0 < sarea (W 2) (W 4) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb20 := (Bracket.fact (2,4,7) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (2,4,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 1) (V 4) (V 5) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 1) (j := 4) (k := 5) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (5,2,6)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (2,4,6) false
    exact h
  let tb21 := (Bracket.fact (2,4,6) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (8,0,7) false) := by
    apply Bracket.fact_intro (8,0,7) false
    change sarea (W 8) (W 0) (W 7) < 0
    by_contra! hn
    have hc := p.actual_noncollinear 8 0 7 (by decide) (by decide) (by decide)
    have hp : 0 < Bracket.eval W (8,0,7) := lt_of_le_of_ne hn hc.symm
    exact p.not_two_in_cap (p.interior 2).2.1 (p.interior 3).2.2.2 0
      ⟨Bracket.read_sound (b := (0,2,6)) (sg := true) ht21 (by decide), Bracket.read_sound (b := (2,3,6)) (sg := true) ht21 (by decide), Bracket.read_sound (b := (3,8,6)) (sg := true) ht21 (by decide), Bracket.read_sound (b := (8,0,6)) (sg := true) ht21 (by decide)⟩ ⟨Bracket.read_sound (b := (0,2,7)) (sg := true) ht21 (by decide), Bracket.read_sound (b := (2,3,7)) (sg := true) ht21 (by decide), Bracket.read_sound (b := (3,8,7)) (sg := true) ht21 (by decide), hp⟩
  let tb22 := (Bracket.fact (8,0,7) false) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  have hf22 : SFact.Holds W (Bracket.fact (2,7,8) false) :=
    Plucker.infer_sound (p := ⟨2,0,4,7,8⟩) ht22
      (by decide : Plucker.infer ⟨2,0,4,7,8⟩ tb22 = some (Bracket.fact (2,7,8) false))
  let tb23 := (Bracket.fact (2,7,8) false) :: tb22
  have ht23 : AllHold (SFact.Holds W) tb23 :=
    List.forall_mem_cons.mpr ⟨hf22,ht22⟩
  exact ht23

def seeds : List Endpoint := [⟨areaIndex (2,5,8), false, (2908323117/3465055000)⟩, ⟨areaIndex (2,4,8), false, (41580/63001)⟩, ⟨areaIndex (2,4,5), false, (69/100)⟩, ⟨areaIndex (2,3,1), false, (41580/63001)⟩, ⟨areaIndex (2,3,5), false, (189/251)⟩, ⟨areaIndex (2,3,4), false, (41580/63001)⟩, ⟨areaIndex (0,5,8), false, (220/251)⟩, ⟨areaIndex (0,2,3), false, (5983173/13805000)⟩, ⟨areaIndex (5,6,7), true, (93/1000)⟩, ⟨areaIndex (4,6,7), true, (93/1000)⟩, ⟨areaIndex (4,5,8), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,6), true, (279/1000)⟩, ⟨areaIndex (3,7,8), true, (93/1000)⟩, ⟨areaIndex (3,6,8), true, (93/1000)⟩, ⟨areaIndex (3,5,7), true, (93/1000)⟩, ⟨areaIndex (3,5,6), true, (279/1000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,5), true, (31/251)⟩, ⟨areaIndex (2,7,8), true, (279/1000)⟩, ⟨areaIndex (2,6,8), true, (93/1000)⟩, ⟨areaIndex (2,6,7), true, (93/1000)⟩, ⟨areaIndex (2,5,8), true, (347/500)⟩, ⟨areaIndex (2,5,6), true, (93/1000)⟩, ⟨areaIndex (2,5,1), true, (190743992899/759275000000)⟩, ⟨areaIndex (2,4,7), true, (93/1000)⟩, ⟨areaIndex (2,4,6), true, (93/1000)⟩, ⟨areaIndex (2,4,5), true, (279/1000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (2,3,5), true, (347/500)⟩, ⟨areaIndex (0,7,8), true, (93/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,5,9), true, (93/1000)⟩, ⟨areaIndex (0,4,8), true, (279/1000)⟩, ⟨areaIndex (0,4,7), true, (93/1000)⟩, ⟨areaIndex (0,4,6), true, (279/1000)⟩, ⟨areaIndex (0,4,5), true, (556731883/3465055000)⟩, ⟨areaIndex (0,3,8), true, (93/1000)⟩, ⟨areaIndex (0,3,7), true, (93/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,5), true, (23343/55000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,3), true, (279/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (2,5,8) false (2908323117/3465055000) (by decide) (by decide +kernel) (by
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
    cap_seed hs (0,2,3) true (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((5983173/13805000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (190743992899/759275000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-190743992899/759275000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,3) 6
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,3,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,3,4,5,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,2,4,5,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨5,0,2,3,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,2,3,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,2,3,7,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨6,0,2,3,4⟩
def clause : Clause := [(rel.index facts true).getD []]
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨6,0,2,4,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C10

namespace C11
def rel : Relation := Relation.six 0 3 2 6 7 8
def clause : Clause := [(rel.index facts false).getD []]
end C11

namespace C12
def rel : Relation := Relation.affine (0,2,3,5)
def clause : Clause := [(rel.index facts true).getD []]
end C12

namespace C13
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C13

namespace C14
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C14

namespace C15
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C15

namespace C16
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [(rel.index facts false).getD []]
end C16

namespace C17
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [(rel.index facts false).getD []]
end C17

namespace C18
def rel : Relation := Relation.supportPent (5,4,8,3,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C18

namespace C19
def terms : SignedPoly := [((249/1000),[]), (-1,[(8,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C19

namespace C20
def terms : SignedPoly := earSupportTerms (3,5,1,0,2) true (1585081/1000000)
def clause : Clause := [(terms.index facts).getD []]
end C20

namespace C21
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C23

namespace C24
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C24

namespace C25
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.plucker ⟨2,3,5,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C26

namespace C27
def rel : Relation := Relation.plucker ⟨2,3,5,6,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def rel : Relation := Relation.plucker ⟨3,0,5,6,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C28

namespace C29
def rel : Relation := Relation.six 2 5 0 3 6 8
def clause : Clause := [(rel.index facts false).getD []]
end C29

namespace C30
def rel : Relation := Relation.six 3 6 2 4 5 8
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [(rel.index facts false).getD []]
end C31

namespace C32
def rel : Relation := Relation.fan (0,2,4) 7
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def rel : Relation := Relation.plucker ⟨2,0,4,6,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C33

namespace C34
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.affine (2,4,5,8)
def clause : Clause := [(rel.index facts false).getD []]
end C35

namespace C36
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.affine (0,2,3,6)
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [(rel.index facts false).getD []]
end C39

namespace C40
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C40

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel true (by decide) (by decide +kernel),
    equation_clause hs C2.rel true (by decide) (by decide +kernel),
    equation_clause hs C3.rel false (by decide) (by decide +kernel),
    equation_clause hs C4.rel true (by decide) (by decide +kernel),
    equation_clause hs C5.rel true (by decide) (by decide +kernel),
    equation_clause hs C6.rel false (by decide) (by decide +kernel),
    equation_clause hs C7.rel false (by decide) (by decide +kernel),
    equation_clause hs C8.rel true (by decide) (by decide +kernel),
    equation_clause hs C9.rel true (by decide) (by decide +kernel),
    equation_clause hs C10.rel false (by decide) (by decide +kernel),
    equation_clause hs C11.rel false (by decide) (by decide +kernel),
    equation_clause hs C12.rel true (by decide) (by decide +kernel),
    equation_clause hs C13.rel true (by decide) (by decide +kernel),
    equation_clause hs C14.rel true (by decide) (by decide +kernel),
    equation_clause hs C15.rel true (by decide) (by decide +kernel),
    equation_clause hs C16.rel false (by decide) (by decide +kernel),
    equation_clause hs C17.rel false (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (5,4,8,3,6) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C19.terms (by
      have hO := p.occupied_ear 0 0 (by decide) (triangleTests_sound (a := 0) (b := 2) (c := 3) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 0) (j := 3) (by decide) hO
      change sarea (W 8) (W 4) (W 5) < 249/1000 at hcap
      norm_num [C19.terms,SignedPoly.evaluate,Bracket.eval]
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
    equation_clause hs C21.rel true (by decide) (by decide +kernel),
    equation_clause hs C22.rel true (by decide) (by decide +kernel),
    equation_clause hs C23.rel false (by decide) (by decide +kernel),
    equation_clause hs C24.rel false (by decide) (by decide +kernel),
    equation_clause hs C25.rel true (by decide) (by decide +kernel),
    equation_clause hs C26.rel false (by decide) (by decide +kernel),
    equation_clause hs C27.rel true (by decide) (by decide +kernel),
    equation_clause hs C28.rel false (by decide) (by decide +kernel),
    equation_clause hs C29.rel false (by decide) (by decide +kernel),
    equation_clause hs C30.rel true (by decide) (by decide +kernel),
    equation_clause hs C31.rel false (by decide) (by decide +kernel),
    equation_clause hs C32.rel true (by decide) (by decide +kernel),
    equation_clause hs C33.rel false (by decide) (by decide +kernel),
    equation_clause hs C34.rel true (by decide) (by decide +kernel),
    equation_clause hs C35.rel false (by decide) (by decide +kernel),
    equation_clause hs C36.rel true (by decide) (by decide +kernel),
    equation_clause hs C37.rel true (by decide) (by decide +kernel),
    equation_clause hs C38.rel true (by decide) (by decide +kernel),
    equation_clause hs C39.rel false (by decide) (by decide +kernel),
    equation_clause hs C40.rel true (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [7, 41, 29], ⟨areaIndex (0,2,6), false, (247407/1000000)⟩⟩, ⟨.polynomial 1, [5, 30, 24], ⟨areaIndex (3,5,6), false, (566989/1000000)⟩⟩, ⟨.polynomial 2, [47, 26, 46, 32, 5], ⟨areaIndex (0,2,5), true, (203991/1000000)⟩⟩, ⟨.polynomial 3, [33, 29, 32, 30, 8], ⟨areaIndex (2,5,6), true, (68553/500000)⟩⟩, ⟨.polynomial 4, [34, 21, 32, 22, 9], ⟨areaIndex (3,5,8), true, (23039/200000)⟩⟩, ⟨.polynomial 5, [2, 21, 47, 1, 9], ⟨areaIndex (0,5,6), true, (76431/500000)⟩⟩, ⟨.polynomial 6, [48, 14, 0, 21, 4], ⟨areaIndex (0,5,7), true, (2959/31250)⟩⟩, ⟨.polynomial 7, [37, 15, 3, 22, 5], ⟨areaIndex (2,5,7), true, (136321/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (2,5,7), true, (136321/1000000)⟩, ⟨areaIndex (0,5,7), true, (2959/31250)⟩, ⟨areaIndex (0,5,6), true, (76431/500000)⟩, ⟨areaIndex (3,5,8), true, (23039/200000)⟩, ⟨areaIndex (2,5,6), true, (68553/500000)⟩, ⟨areaIndex (0,2,5), true, (203991/1000000)⟩, ⟨areaIndex (3,5,6), false, (566989/1000000)⟩, ⟨areaIndex (0,2,6), false, (247407/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [0, 3, 30, 23, 12], ⟨areaIndex (5,7,8), true, (106569/1000000)⟩⟩, ⟨.polynomial 9, [50, 35, 46, 38, 8], ⟨areaIndex (3,4,6), true, (69917/500000)⟩⟩, ⟨.polynomial 10, [47, 30, 42, 36, 9], ⟨areaIndex (4,6,8), true, (69917/500000)⟩⟩, ⟨.polynomial 11, [32, 50, 30, 52, 31, 51, 18], ⟨areaIndex (6,7,8), true, (99779/1000000)⟩⟩, ⟨.polynomial 12, [19, 9, 42], ⟨areaIndex (0,3,5), true, (58073/125000)⟩⟩, ⟨.polynomial 13, [17, 42, 9], ⟨areaIndex (3,5,6), false, (522883/1000000)⟩⟩, ⟨.polynomial 14, [18, 6, 29], ⟨areaIndex (2,3,7), false, (130917/250000)⟩⟩, ⟨.polynomial 15, [41, 35, 4], ⟨areaIndex (2,4,8), true, (162917/500000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (2,4,8), true, (162917/500000)⟩, ⟨areaIndex (2,3,7), false, (130917/250000)⟩, ⟨areaIndex (3,5,6), false, (522883/1000000)⟩, ⟨areaIndex (0,3,5), true, (58073/125000)⟩, ⟨areaIndex (6,7,8), true, (99779/1000000)⟩, ⟨areaIndex (4,6,8), true, (69917/500000)⟩, ⟨areaIndex (3,4,6), true, (69917/500000)⟩, ⟨areaIndex (5,7,8), true, (106569/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [37, 36, 4], ⟨areaIndex (2,7,8), true, (285779/1000000)⟩⟩, ⟨.polynomial 17, [25, 8, 5], ⟨areaIndex (5,6,8), true, (74837/250000)⟩⟩, ⟨.polynomial 18, [30, 4], ⟨areaIndex (3,4,5), true, (27279/200000)⟩⟩, ⟨.polynomial 19, [], ⟨areaIndex (4,5,8), false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,8, true⟩, [27, 49, 61, 63, 55, 4, 37], ⟨areaIndex (4,6,8), true, (182873/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 7,8, true⟩, [28, 50, 62, 64, 52, 4, 34], ⟨areaIndex (6,7,8), true, (67183/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,6, true⟩, [28, 13, 53, 15, 63, 38, 36], ⟨areaIndex (3,6,7), true, (22547/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [28, 13, 49, 52, 20, 10, 61], ⟨areaIndex (0,5,6), true, (212673/1000000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (0,5,6), true, (212673/1000000)⟩, ⟨areaIndex (3,6,7), true, (22547/200000)⟩, ⟨areaIndex (6,7,8), true, (67183/500000)⟩, ⟨areaIndex (4,6,8), true, (182873/1000000)⟩, ⟨areaIndex (4,5,8), false, (249/1000)⟩, ⟨areaIndex (3,4,5), true, (27279/200000)⟩, ⟨areaIndex (5,6,8), true, (74837/250000)⟩, ⟨areaIndex (2,7,8), true, (285779/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(2,3,7), 6, 2,5, true⟩, [9, 1, 45, 53, 54, 16], ⟨areaIndex (2,5,6), true, (147459/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 3,5, true⟩, [26, 4, 45, 51, 29, 6, 20], ⟨areaIndex (3,5,6), false, (31583/62500)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 4,5, true⟩, [27, 5, 46, 52, 28, 6], ⟨areaIndex (4,5,6), false, (53063/100000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 2,3, false⟩, [27, 9, 47, 2, 57, 55], ⟨areaIndex (2,3,6), true, (18647/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 2,5, true⟩, [2, 36, 5, 43, 58, 3], ⟨areaIndex (2,5,7), true, (154861/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 3,8, false⟩, [2, 37, 38, 40, 46, 24, 43], ⟨areaIndex (3,7,8), true, (96889/1000000)⟩⟩, ⟨.polynomial 20, [60, 37], ⟨areaIndex (0,3,5), true, (6303/12500)⟩⟩, ⟨.polynomial 0, [74, 72, 3], ⟨areaIndex (0,2,3), true, (55847/200000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (0,2,3), true, (55847/200000)⟩, ⟨areaIndex (0,3,5), true, (6303/12500)⟩, ⟨areaIndex (3,7,8), true, (96889/1000000)⟩, ⟨areaIndex (2,5,7), true, (154861/1000000)⟩, ⟨areaIndex (2,3,6), true, (18647/200000)⟩, ⟨areaIndex (4,5,6), false, (53063/100000)⟩, ⟨areaIndex (3,5,6), false, (31583/62500)⟩, ⟨areaIndex (2,5,6), true, (147459/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 21, [36, 3, 47], ⟨areaIndex (2,3,7), false, (63141/125000)⟩⟩, ⟨.polynomial 22, [58, 4, 44], ⟨areaIndex (2,4,5), true, (340861/1000000)⟩⟩, ⟨.polynomial 23, [60, 54, 13], ⟨areaIndex (2,4,8), true, (368873/1000000)⟩⟩, ⟨.polynomial 24, [56, 55, 13], ⟨areaIndex (2,7,8), true, (160183/500000)⟩⟩, ⟨.polynomial 25, [51, 13, 44], ⟨areaIndex (3,5,6), true, (59747/200000)⟩⟩, ⟨.polynomial 2, [5, 61, 81, 67, 40], ⟨areaIndex (0,2,5), true, (2551/12500)⟩⟩, ⟨.polynomial 26, [68, 59, 10, 9, 5], ⟨areaIndex (2,5,6), true, (156357/1000000)⟩⟩, ⟨.polynomial 27, [69, 59, 67, 0, 39], ⟨areaIndex (2,3,6), true, (94221/1000000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (2,3,6), true, (94221/1000000)⟩, ⟨areaIndex (2,5,6), true, (156357/1000000)⟩, ⟨areaIndex (0,2,5), true, (2551/12500)⟩, ⟨areaIndex (3,5,6), true, (59747/200000)⟩, ⟨areaIndex (2,7,8), true, (160183/500000)⟩, ⟨areaIndex (2,4,8), true, (368873/1000000)⟩, ⟨areaIndex (2,4,5), true, (340861/1000000)⟩, ⟨areaIndex (2,3,7), false, (63141/125000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 28, [9, 54, 81, 35, 14], ⟨areaIndex (0,3,8), true, (57/500)⟩⟩, ⟨.polynomial 4, [71, 58, 69, 22, 46], ⟨areaIndex (3,5,8), true, (29253/250000)⟩⟩, ⟨.polynomial 6, [11, 50, 18, 57, 16], ⟨areaIndex (0,5,7), true, (131939/1000000)⟩⟩, ⟨.polynomial 7, [73, 51, 4, 58, 17], ⟨areaIndex (2,5,7), true, (78249/500000)⟩⟩, ⟨.polynomial 8, [0, 2, 66, 59, 48], ⟨areaIndex (5,7,8), true, (110033/1000000)⟩⟩, ⟨.polynomial 29, [86, 67, 59, 7, 4, 6, 49], ⟨areaIndex (0,6,8), true, (134591/1000000)⟩⟩, ⟨.polynomial 30, [12, 60, 56, 6, 11, 9, 46], ⟨areaIndex (3,4,6), true, (179497/1000000)⟩⟩, ⟨.polynomial 31, [90, 1, 67], ⟨areaIndex (0,2,8), true, (320591/1000000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (0,2,8), true, (320591/1000000)⟩, ⟨areaIndex (3,4,6), true, (179497/1000000)⟩, ⟨areaIndex (0,6,8), true, (134591/1000000)⟩, ⟨areaIndex (5,7,8), true, (110033/1000000)⟩, ⟨areaIndex (2,5,7), true, (78249/500000)⟩, ⟨areaIndex (0,5,7), true, (131939/1000000)⟩, ⟨areaIndex (3,5,8), true, (29253/250000)⟩, ⟨areaIndex (0,3,8), true, (57/500)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 13, [52, 8, 9], ⟨areaIndex (3,5,6), false, (502411/1000000)⟩⟩, ⟨.polynomial 14, [53, 5, 64], ⟨areaIndex (2,3,7), false, (503491/1000000)⟩⟩, ⟨.polynomial 17, [58, 5, 28], ⟨areaIndex (5,6,8), true, (337399/1000000)⟩⟩, ⟨.polynomial 18, [63, 2], ⟨areaIndex (3,4,5), true, (70989/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 7,8, true⟩, [59, 12, 93, 95, 83, 16, 22], ⟨areaIndex (6,7,8), true, (71311/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,6, true⟩, [59, 8, 84, 10, 94, 16, 67], ⟨areaIndex (3,6,7), true, (114829/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [59, 7, 80, 14, 16, 23, 92], ⟨areaIndex (0,5,6), true, (220889/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 4,8, true⟩, [59, 18, 16, 15, 20, 72, 65], ⟨areaIndex (4,6,8), true, (202447/1000000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (4,6,8), true, (202447/1000000)⟩, ⟨areaIndex (0,5,6), true, (220889/1000000)⟩, ⟨areaIndex (3,6,7), true, (114829/1000000)⟩, ⟨areaIndex (6,7,8), true, (71311/500000)⟩, ⟨areaIndex (3,4,5), true, (70989/500000)⟩, ⟨areaIndex (5,6,8), true, (337399/1000000)⟩, ⟨areaIndex (2,3,7), false, (503491/1000000)⟩, ⟨areaIndex (3,5,6), false, (502411/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,3,7), 6, 2,5, true⟩, [6, 2, 77, 16, 86, 12], ⟨areaIndex (2,5,6), true, (6299/40000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 2,3, false⟩, [57, 6, 77, 0, 87, 85], ⟨areaIndex (2,3,6), true, (18869/200000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 5,8, false⟩, [58, 7, 78, 1, 58], ⟨areaIndex (5,6,8), false, (117771/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 2,5, true⟩, [10, 67, 5, 74, 89, 2], ⟨areaIndex (2,5,7), true, (78807/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 3,8, false⟩, [33, 68, 69, 71, 77, 18, 74], ⟨areaIndex (3,7,8), true, (12151/125000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,2, false⟩, [2, 8, 16, 69, 23, 104, 13], ⟨areaIndex (0,2,7), true, (19481/125000)⟩⟩, ⟨.polynomial 0, [105, 103, 4], ⟨areaIndex (0,2,3), true, (56069/200000)⟩⟩, ⟨.polynomial 32, [1, 99, 88], ⟨areaIndex (0,2,4), true, (42731/125000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (0,2,4), true, (42731/125000)⟩, ⟨areaIndex (0,2,3), true, (56069/200000)⟩, ⟨areaIndex (0,2,7), true, (19481/125000)⟩, ⟨areaIndex (3,7,8), true, (12151/125000)⟩, ⟨areaIndex (2,5,7), true, (78807/500000)⟩, ⟨areaIndex (5,6,8), false, (117771/200000)⟩, ⟨areaIndex (2,3,6), true, (18869/200000)⟩, ⟨areaIndex (2,5,6), true, (6299/40000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 1, [68, 6, 7], ⟨areaIndex (3,5,6), false, (501169/1000000)⟩⟩, ⟨.polynomial 21, [69, 5, 80], ⟨areaIndex (2,3,7), false, (4019/8000)⟩⟩, ⟨.polynomial 22, [91, 6, 77], ⟨areaIndex (2,4,5), true, (171807/500000)⟩⟩, ⟨.polynomial 23, [93, 87, 11], ⟨areaIndex (2,4,8), true, (388447/1000000)⟩⟩, ⟨.polynomial 24, [89, 88, 15], ⟨areaIndex (2,7,8), true, (164311/500000)⟩⟩, ⟨.polynomial 25, [84, 15, 77], ⟨areaIndex (3,5,6), true, (300829/1000000)⟩⟩, ⟨.polynomial 2, [7, 94, 114, 100, 73], ⟨areaIndex (0,2,5), true, (204503/1000000)⟩⟩, ⟨.polynomial 33, [7, 91, 23, 97, 72], ⟨areaIndex (0,2,6), true, (18669/200000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (0,2,6), true, (18669/200000)⟩, ⟨areaIndex (0,2,5), true, (204503/1000000)⟩, ⟨areaIndex (3,5,6), true, (300829/1000000)⟩, ⟨areaIndex (2,7,8), true, (164311/500000)⟩, ⟨areaIndex (2,4,8), true, (388447/1000000)⟩, ⟨areaIndex (2,4,5), true, (171807/500000)⟩, ⟨areaIndex (2,3,7), false, (4019/8000)⟩, ⟨areaIndex (3,5,6), false, (501169/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 26, [102, 93, 14, 12, 6], ⟨areaIndex (2,5,6), true, (158073/1000000)⟩⟩, ⟨.polynomial 27, [103, 93, 101, 0, 73], ⟨areaIndex (2,3,6), true, (23603/250000)⟩⟩, ⟨.polynomial 28, [43, 88, 115, 32, 9], ⟨areaIndex (0,3,8), true, (115283/1000000)⟩⟩, ⟨.polynomial 4, [105, 92, 103, 23, 80], ⟨areaIndex (3,5,8), true, (58899/500000)⟩⟩, ⟨.polynomial 6, [45, 84, 21, 91, 11], ⟨areaIndex (0,5,7), true, (134559/1000000)⟩⟩, ⟨.polynomial 7, [107, 85, 4, 92, 12], ⟨areaIndex (2,5,7), true, (31623/200000)⟩⟩, ⟨.polynomial 8, [0, 2, 100, 93, 82], ⟨areaIndex (5,7,8), true, (2209/20000)⟩⟩, ⟨.polynomial 29, [120, 101, 93, 8, 4, 6, 83], ⟨areaIndex (0,6,8), true, (135173/1000000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (0,6,8), true, (135173/1000000)⟩, ⟨areaIndex (5,7,8), true, (2209/20000)⟩, ⟨areaIndex (2,5,7), true, (31623/200000)⟩, ⟨areaIndex (0,5,7), true, (134559/1000000)⟩, ⟨areaIndex (3,5,8), true, (58899/500000)⟩, ⟨areaIndex (0,3,8), true, (115283/1000000)⟩, ⟨areaIndex (2,3,6), true, (23603/250000)⟩, ⟨areaIndex (2,5,6), true, (158073/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 30, [13, 94, 90, 6, 12, 10, 80], ⟨areaIndex (3,4,6), true, (2347/12500)⟩⟩, ⟨.polynomial 31, [9, 1, 101], ⟨areaIndex (0,2,8), true, (160759/500000)⟩⟩, ⟨.polynomial 13, [86, 8, 9], ⟨areaIndex (3,5,6), false, (62563/125000)⟩⟩, ⟨.polynomial 14, [87, 5, 98], ⟨areaIndex (2,3,7), false, (250937/500000)⟩⟩, ⟨.polynomial 17, [92, 5, 31], ⟨areaIndex (5,6,8), true, (43259/125000)⟩⟩, ⟨.polynomial 18, [97, 2], ⟨areaIndex (3,4,5), true, (71249/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 7,8, true⟩, [93, 12, 127, 14, 117, 17, 25], ⟨areaIndex (6,7,8), true, (28893/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,6, true⟩, [93, 8, 118, 10, 128, 17, 101], ⟨areaIndex (3,6,7), true, (115051/1000000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (3,6,7), true, (115051/1000000)⟩, ⟨areaIndex (6,7,8), true, (28893/200000)⟩, ⟨areaIndex (3,4,5), true, (71249/500000)⟩, ⟨areaIndex (5,6,8), true, (43259/125000)⟩, ⟨areaIndex (2,3,7), false, (250937/500000)⟩, ⟨areaIndex (3,5,6), false, (62563/125000)⟩, ⟨areaIndex (0,2,8), true, (160759/500000)⟩, ⟨areaIndex (3,4,6), true, (2347/12500)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [93, 7, 114, 14, 17, 57, 126], ⟨areaIndex (0,5,6), true, (221553/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 4,8, true⟩, [93, 19, 16, 15, 21, 106, 99], ⟨areaIndex (4,6,8), true, (42207/200000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 2,5, true⟩, [6, 2, 111, 16, 120, 12], ⟨areaIndex (2,5,6), true, (79173/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,2, false⟩, [92, 1, 111, 117, 27, 9], ⟨areaIndex (0,2,6), true, (3739/40000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 2,3, false⟩, [92, 7, 112, 1, 122, 120], ⟨areaIndex (2,3,6), true, (47221/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 4,5, true⟩, [93, 8, 113, 2, 95, 73], ⟨areaIndex (4,5,6), false, (530349/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 5,8, false⟩, [94, 9, 114, 3, 94], ⟨areaIndex (5,6,8), false, (36749/62500)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 2,5, true⟩, [12, 103, 7, 110, 125, 4], ⟨areaIndex (2,5,7), true, (19797/125000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (2,5,7), true, (19797/125000)⟩, ⟨areaIndex (5,6,8), false, (36749/62500)⟩, ⟨areaIndex (4,5,6), false, (530349/1000000)⟩, ⟨areaIndex (2,3,6), true, (47221/500000)⟩, ⟨areaIndex (0,2,6), true, (3739/40000)⟩, ⟨areaIndex (2,5,6), true, (79173/500000)⟩, ⟨areaIndex (4,6,8), true, (42207/200000)⟩, ⟨areaIndex (0,5,6), true, (221553/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 3,8, false⟩, [2, 104, 105, 107, 113, 20, 110], ⟨areaIndex (3,7,8), true, (24337/250000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,2, false⟩, [2, 10, 18, 105, 26, 5, 15], ⟨areaIndex (0,2,7), true, (156823/1000000)⟩⟩, ⟨.polynomial 0, [6, 139, 5], ⟨areaIndex (0,2,3), true, (280917/1000000)⟩⟩, ⟨.polynomial 32, [1, 135, 124], ⟨areaIndex (0,2,4), true, (342823/1000000)⟩⟩, ⟨.polynomial 34, [8, 20, 120], ⟨areaIndex (0,2,8), true, (20103/62500)⟩⟩, ⟨.polynomial 1, [105, 8, 10], ⟨areaIndex (3,5,6), false, (500201/1000000)⟩⟩, ⟨.polynomial 21, [106, 6, 117], ⟨areaIndex (2,3,7), false, (501613/1000000)⟩⟩, ⟨.polynomial 22, [128, 7, 114], ⟨areaIndex (2,4,5), true, (43047/125000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (2,4,5), true, (43047/125000)⟩, ⟨areaIndex (2,3,7), false, (501613/1000000)⟩, ⟨areaIndex (3,5,6), false, (500201/1000000)⟩, ⟨areaIndex (0,2,8), true, (20103/62500)⟩, ⟨areaIndex (0,2,4), true, (342823/1000000)⟩, ⟨areaIndex (0,2,3), true, (280917/1000000)⟩, ⟨areaIndex (0,2,7), true, (156823/1000000)⟩, ⟨areaIndex (3,7,8), true, (24337/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 23, [130, 124, 14], ⟨areaIndex (2,4,8), true, (79407/200000)⟩⟩, ⟨.polynomial 24, [126, 125, 18], ⟨areaIndex (2,7,8), true, (66093/200000)⟩⟩, ⟨.polynomial 25, [121, 18, 114], ⟨areaIndex (3,5,6), true, (301051/1000000)⟩⟩, ⟨.polynomial 2, [8, 131, 151, 137, 110], ⟨areaIndex (0,2,5), true, (2559/12500)⟩⟩, ⟨.polynomial 33, [8, 128, 7, 134, 109], ⟨areaIndex (0,2,6), true, (93631/1000000)⟩⟩, ⟨.polynomial 26, [139, 130, 16, 13, 6], ⟨areaIndex (2,5,6), true, (158487/1000000)⟩⟩, ⟨.polynomial 27, [140, 130, 138, 0, 110], ⟨areaIndex (2,3,6), true, (94457/1000000)⟩⟩, ⟨.polynomial 28, [80, 125, 152, 35, 9], ⟨areaIndex (0,3,8), true, (28913/250000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (0,3,8), true, (28913/250000)⟩, ⟨areaIndex (2,3,6), true, (94457/1000000)⟩, ⟨areaIndex (2,5,6), true, (158487/1000000)⟩, ⟨areaIndex (0,2,6), true, (93631/1000000)⟩, ⟨areaIndex (0,2,5), true, (2559/12500)⟩, ⟨areaIndex (3,5,6), true, (301051/1000000)⟩, ⟨areaIndex (2,7,8), true, (66093/200000)⟩, ⟨areaIndex (2,4,8), true, (79407/200000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 4, [142, 129, 140, 26, 117], ⟨areaIndex (3,5,8), true, (7367/62500)⟩⟩, ⟨.polynomial 6, [82, 121, 24, 128, 11], ⟨areaIndex (0,5,7), true, (134943/1000000)⟩⟩, ⟨.polynomial 7, [144, 122, 4, 129, 12], ⟨areaIndex (2,5,7), true, (79249/500000)⟩⟩, ⟨.polynomial 8, [0, 2, 137, 130, 119], ⟨areaIndex (5,7,8), true, (4421/40000)⟩⟩, ⟨.polynomial 29, [157, 138, 130, 8, 4, 6, 120], ⟨areaIndex (0,6,8), true, (135341/1000000)⟩⟩, ⟨.polynomial 30, [13, 131, 127, 6, 12, 10, 117], ⟨areaIndex (3,4,6), true, (23879/125000)⟩⟩, ⟨.polynomial 31, [9, 1, 138], ⟨areaIndex (0,2,8), true, (80493/250000)⟩⟩, ⟨.polynomial 13, [123, 8, 9], ⟨areaIndex (3,5,6), false, (100009/200000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (3,5,6), false, (100009/200000)⟩, ⟨areaIndex (0,2,8), true, (80493/250000)⟩, ⟨areaIndex (3,4,6), true, (23879/125000)⟩, ⟨areaIndex (0,6,8), true, (135341/1000000)⟩, ⟨areaIndex (5,7,8), true, (4421/40000)⟩, ⟨areaIndex (2,5,7), true, (79249/500000)⟩, ⟨areaIndex (0,5,7), true, (134943/1000000)⟩, ⟨areaIndex (3,5,8), true, (7367/62500)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 14, [124, 5, 135], ⟨areaIndex (2,3,7), false, (501491/1000000)⟩⟩, ⟨.polynomial 17, [129, 5, 34], ⟨areaIndex (5,6,8), true, (34799/100000)⟩⟩, ⟨.polynomial 18, [134, 2], ⟨areaIndex (3,4,5), true, (4457/31250)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 7,8, true⟩, [130, 12, 164, 14, 154, 17, 26], ⟨areaIndex (6,7,8), true, (72447/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,6, true⟩, [130, 8, 155, 10, 165, 17, 138], ⟨areaIndex (3,6,7), true, (4603/40000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [130, 7, 151, 14, 17, 94, 163], ⟨areaIndex (0,5,6), true, (221833/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 4,8, true⟩, [130, 19, 16, 15, 21, 143, 136], ⟨areaIndex (4,6,8), true, (42911/200000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 2,5, true⟩, [6, 2, 148, 16, 157, 12], ⟨areaIndex (2,5,6), true, (158553/1000000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (2,5,6), true, (158553/1000000)⟩, ⟨areaIndex (4,6,8), true, (42911/200000)⟩, ⟨areaIndex (0,5,6), true, (221833/1000000)⟩, ⟨areaIndex (3,6,7), true, (4603/40000)⟩, ⟨areaIndex (6,7,8), true, (72447/500000)⟩, ⟨areaIndex (3,4,5), true, (4457/31250)⟩, ⟨areaIndex (5,6,8), true, (34799/100000)⟩, ⟨areaIndex (2,3,7), false, (501491/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 0,2, false⟩, [129, 1, 148, 154, 28, 9], ⟨areaIndex (0,2,6), true, (93677/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 2,3, false⟩, [129, 7, 149, 1, 159, 157], ⟨areaIndex (2,3,6), true, (18893/200000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 4,5, true⟩, [130, 8, 150, 2, 132, 110], ⟨areaIndex (4,5,6), false, (1657/3125)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 5,8, false⟩, [131, 9, 151, 3, 131], ⟨areaIndex (5,6,8), false, (587777/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 2,5, true⟩, [12, 140, 7, 147, 162, 4], ⟨areaIndex (2,5,7), true, (991/6250)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 3,8, false⟩, [2, 141, 142, 144, 150, 20, 147], ⟨areaIndex (3,7,8), true, (48681/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,2, false⟩, [2, 10, 18, 142, 26, 5, 15], ⟨areaIndex (0,2,7), true, (157171/1000000)⟩⟩, ⟨.polynomial 0, [6, 176, 5], ⟨areaIndex (0,2,3), true, (140571/500000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (0,2,3), true, (140571/500000)⟩, ⟨areaIndex (0,2,7), true, (157171/1000000)⟩, ⟨areaIndex (3,7,8), true, (48681/500000)⟩, ⟨areaIndex (2,5,7), true, (991/6250)⟩, ⟨areaIndex (5,6,8), false, (587777/1000000)⟩, ⟨areaIndex (4,5,6), false, (1657/3125)⟩, ⟨areaIndex (2,3,6), true, (18893/200000)⟩, ⟨areaIndex (0,2,6), true, (93677/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 32, [1, 172, 161], ⟨areaIndex (0,2,4), true, (343171/1000000)⟩⟩, ⟨.polynomial 34, [8, 20, 157], ⟨areaIndex (0,2,8), true, (161009/500000)⟩⟩, ⟨.polynomial 1, [142, 8, 10], ⟨areaIndex (3,5,6), false, (499971/1000000)⟩⟩, ⟨.polynomial 21, [143, 6, 154], ⟨areaIndex (2,3,7), false, (501429/1000000)⟩⟩, ⟨.polynomial 23, [166, 160, 13], ⟨areaIndex (2,4,8), true, (80111/200000)⟩⟩, ⟨.polynomial 24, [162, 161, 17], ⟨areaIndex (2,7,8), true, (165447/500000)⟩⟩, ⟨.polynomial 25, [157, 17, 150], ⟨areaIndex (3,5,6), true, (12043/40000)⟩⟩, ⟨.polynomial 2, [7, 167, 187, 173, 146], ⟨areaIndex (0,2,5), true, (102403/500000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (0,2,5), true, (102403/500000)⟩, ⟨areaIndex (3,5,6), true, (12043/40000)⟩, ⟨areaIndex (2,7,8), true, (165447/500000)⟩, ⟨areaIndex (2,4,8), true, (80111/200000)⟩, ⟨areaIndex (2,3,7), false, (501429/1000000)⟩, ⟨areaIndex (3,5,6), false, (499971/1000000)⟩, ⟨areaIndex (0,2,8), true, (161009/500000)⟩, ⟨areaIndex (0,2,4), true, (343171/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 33, [7, 164, 6, 170, 145], ⟨areaIndex (0,2,6), true, (23433/250000)⟩⟩, ⟨.polynomial 26, [175, 166, 15, 12, 5], ⟨areaIndex (2,5,6), true, (158587/1000000)⟩⟩, ⟨.polynomial 27, [176, 166, 174, 0, 146], ⟨areaIndex (2,3,6), true, (23617/250000)⟩⟩, ⟨.polynomial 28, [116, 161, 188, 34, 8], ⟨areaIndex (0,3,8), true, (115719/1000000)⟩⟩, ⟨.polynomial 4, [178, 165, 176, 25, 153], ⟨areaIndex (3,5,8), true, (117889/1000000)⟩⟩, ⟨.polynomial 6, [118, 157, 23, 164, 10], ⟨areaIndex (0,5,7), true, (135057/1000000)⟩⟩, ⟨.polynomial 7, [180, 158, 4, 165, 11], ⟨areaIndex (2,5,7), true, (15859/100000)⟩⟩, ⟨.polynomial 8, [0, 2, 173, 166, 155], ⟨areaIndex (5,7,8), true, (110543/1000000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (5,7,8), true, (110543/1000000)⟩, ⟨areaIndex (2,5,7), true, (15859/100000)⟩, ⟨areaIndex (0,5,7), true, (135057/1000000)⟩, ⟨areaIndex (3,5,8), true, (117889/1000000)⟩, ⟨areaIndex (0,3,8), true, (115719/1000000)⟩, ⟨areaIndex (2,3,6), true, (23617/250000)⟩, ⟨areaIndex (2,5,6), true, (158587/1000000)⟩, ⟨areaIndex (0,2,6), true, (23433/250000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 29, [193, 174, 166, 8, 4, 6, 156], ⟨areaIndex (0,6,8), true, (135381/1000000)⟩⟩, ⟨.polynomial 31, [8, 0, 173], ⟨areaIndex (0,2,8), true, (322113/1000000)⟩⟩, ⟨.polynomial 13, [158, 7, 8], ⟨areaIndex (3,5,6), false, (249967/500000)⟩⟩, ⟨.polynomial 14, [159, 4, 170], ⟨areaIndex (2,3,7), false, (501399/1000000)⟩⟩, ⟨.polynomial 35, [15, 156, 136], ⟨areaIndex (2,4,5), false, (27511/40000)⟩⟩, ⟨.polynomial 17, [165, 5, 33], ⟨areaIndex (5,6,8), true, (348437/1000000)⟩⟩, ⟨.polynomial 18, [170, 3], ⟨areaIndex (3,4,5), true, (71327/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 7,8, true⟩, [166, 12, 200, 14, 190, 17, 25], ⟨areaIndex (6,7,8), true, (14499/100000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (6,7,8), true, (14499/100000)⟩, ⟨areaIndex (3,4,5), true, (71327/500000)⟩, ⟨areaIndex (5,6,8), true, (348437/1000000)⟩, ⟨areaIndex (2,4,5), false, (27511/40000)⟩, ⟨areaIndex (2,3,7), false, (501399/1000000)⟩, ⟨areaIndex (3,5,6), false, (249967/500000)⟩, ⟨areaIndex (0,2,8), true, (322113/1000000)⟩, ⟨areaIndex (0,6,8), true, (135381/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 3,6, true⟩, [166, 8, 191, 10, 201, 17, 174], ⟨areaIndex (3,6,7), true, (115077/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 4,8, true⟩, [165, 18, 15, 14, 20, 178, 171], ⟨areaIndex (4,6,8), true, (53993/250000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 2,5, true⟩, [6, 1, 183, 15, 192, 11], ⟨areaIndex (2,5,6), true, (158603/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,2, false⟩, [164, 1, 183, 189, 26, 9], ⟨areaIndex (0,2,6), true, (46873/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 2,3, false⟩, [164, 6, 184, 1, 194, 192], ⟨areaIndex (2,3,6), true, (9447/100000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 4,5, true⟩, [165, 7, 185, 2, 8, 145], ⟨areaIndex (4,5,6), false, (33041/62500)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 5,8, false⟩, [166, 8, 186, 3, 166], ⟨areaIndex (5,6,8), false, (587727/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 2,5, true⟩, [12, 175, 6, 182, 197, 4], ⟨areaIndex (2,5,7), true, (31721/200000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (2,5,7), true, (31721/200000)⟩, ⟨areaIndex (5,6,8), false, (587727/1000000)⟩, ⟨areaIndex (4,5,6), false, (33041/62500)⟩, ⟨areaIndex (2,3,6), true, (9447/100000)⟩, ⟨areaIndex (0,2,6), true, (46873/500000)⟩, ⟨areaIndex (2,5,6), true, (158603/1000000)⟩, ⟨areaIndex (4,6,8), true, (53993/250000)⟩, ⟨areaIndex (3,6,7), true, (115077/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 3,8, false⟩, [2, 176, 177, 179, 185, 19, 182], ⟨areaIndex (3,7,8), true, (48689/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,2, false⟩, [2, 9, 17, 177, 25, 5, 15], ⟨areaIndex (0,2,7), true, (983/6250)⟩⟩, ⟨.polynomial 0, [6, 211, 5], ⟨areaIndex (0,2,3), true, (4394/15625)⟩⟩, ⟨.polynomial 32, [1, 207, 196], ⟨areaIndex (0,2,4), true, (4291/12500)⟩⟩, ⟨.polynomial 34, [8, 19, 192], ⟨areaIndex (0,2,8), true, (322127/1000000)⟩⟩, ⟨.polynomial 1, [177, 8, 10], ⟨areaIndex (3,5,6), false, (124979/250000)⟩⟩, ⟨.polynomial 21, [178, 6, 189], ⟨areaIndex (2,3,7), false, (62673/125000)⟩⟩, ⟨.polynomial 23, [201, 195, 13], ⟨areaIndex (2,4,8), true, (100493/250000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (2,4,8), true, (100493/250000)⟩, ⟨areaIndex (2,3,7), false, (62673/125000)⟩, ⟨areaIndex (3,5,6), false, (124979/250000)⟩, ⟨areaIndex (0,2,8), true, (322127/1000000)⟩, ⟨areaIndex (0,2,4), true, (4291/12500)⟩, ⟨areaIndex (0,2,3), true, (4394/15625)⟩, ⟨areaIndex (0,2,7), true, (983/6250)⟩, ⟨areaIndex (3,7,8), true, (48689/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 24, [197, 196, 16], ⟨areaIndex (2,7,8), true, (33099/100000)⟩⟩, ⟨.polynomial 25, [192, 16, 185], ⟨areaIndex (3,5,6), true, (301077/1000000)⟩⟩, ⟨.polynomial 2, [7, 202, 222, 208, 181], ⟨areaIndex (0,2,5), true, (102417/500000)⟩⟩, ⟨.polynomial 33, [7, 199, 6, 205, 180], ⟨areaIndex (0,2,6), true, (93763/1000000)⟩⟩, ⟨.polynomial 26, [210, 201, 15, 12, 5], ⟨areaIndex (2,5,6), true, (158611/1000000)⟩⟩, ⟨.polynomial 27, [211, 201, 209, 0, 181], ⟨areaIndex (2,3,6), true, (94471/1000000)⟩⟩, ⟨.polynomial 28, [151, 196, 223, 33, 8], ⟨areaIndex (0,3,8), true, (23147/200000)⟩⟩, ⟨.polynomial 4, [213, 200, 211, 24, 188], ⟨areaIndex (3,5,8), true, (58947/500000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (3,5,8), true, (58947/500000)⟩, ⟨areaIndex (0,3,8), true, (23147/200000)⟩, ⟨areaIndex (2,3,6), true, (94471/1000000)⟩, ⟨areaIndex (2,5,6), true, (158611/1000000)⟩, ⟨areaIndex (0,2,6), true, (93763/1000000)⟩, ⟨areaIndex (0,2,5), true, (102417/500000)⟩, ⟨areaIndex (3,5,6), true, (301077/1000000)⟩, ⟨areaIndex (2,7,8), true, (33099/100000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 7, [214, 192, 3, 199, 10], ⟨areaIndex (2,5,7), true, (39653/250000)⟩⟩, ⟨.polynomial 8, [0, 1, 207, 200, 189], ⟨areaIndex (5,7,8), true, (27637/250000)⟩⟩, ⟨.polynomial 29, [227, 208, 200, 7, 3, 5, 190], ⟨areaIndex (0,6,8), true, (135391/1000000)⟩⟩, ⟨.polynomial 31, [7, 0, 207], ⟨areaIndex (0,2,8), true, (161077/500000)⟩⟩, ⟨.polynomial 13, [192, 6, 7], ⟨areaIndex (3,5,6), false, (499907/1000000)⟩⟩, ⟨.polynomial 14, [193, 4, 204], ⟨areaIndex (2,3,7), false, (501377/1000000)⟩⟩, ⟨.polynomial 35, [14, 190, 170], ⟨areaIndex (2,4,5), false, (343179/500000)⟩⟩, ⟨.polynomial 17, [199, 5, 31], ⟨areaIndex (5,6,8), true, (174269/500000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (5,6,8), true, (174269/500000)⟩, ⟨areaIndex (2,4,5), false, (343179/500000)⟩, ⟨areaIndex (2,3,7), false, (501377/1000000)⟩, ⟨areaIndex (3,5,6), false, (499907/1000000)⟩, ⟨areaIndex (0,2,8), true, (161077/500000)⟩, ⟨areaIndex (0,6,8), true, (135391/1000000)⟩, ⟨areaIndex (5,7,8), true, (27637/250000)⟩, ⟨areaIndex (2,5,7), true, (39653/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 18, [204, 3], ⟨areaIndex (3,4,5), true, (142661/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 7,8, true⟩, [200, 11, 234, 13, 224, 16, 24], ⟨areaIndex (6,7,8), true, (72507/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 4,8, true⟩, [198, 16, 13, 12, 18, 211, 204], ⟨areaIndex (4,6,8), true, (10827/50000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 2,5, true⟩, [5, 34, 216, 13, 225, 10], ⟨areaIndex (2,5,6), true, (31723/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,2, false⟩, [197, 1, 216, 222, 24, 8], ⟨areaIndex (0,2,6), true, (93767/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 2,3, false⟩, [197, 5, 217, 1, 227, 225], ⟨areaIndex (2,3,6), true, (11809/125000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 4,5, true⟩, [198, 6, 218, 2, 7, 178], ⟨areaIndex (4,5,6), false, (527657/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 2,5, true⟩, [10, 207, 38, 214, 229, 3], ⟨areaIndex (2,5,7), true, (31723/200000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (2,5,7), true, (31723/200000)⟩, ⟨areaIndex (4,5,6), false, (527657/1000000)⟩, ⟨areaIndex (2,3,6), true, (11809/125000)⟩, ⟨areaIndex (0,2,6), true, (93767/1000000)⟩, ⟨areaIndex (2,5,6), true, (31723/200000)⟩, ⟨areaIndex (4,6,8), true, (10827/50000)⟩, ⟨areaIndex (6,7,8), true, (72507/500000)⟩, ⟨areaIndex (3,4,5), true, (142661/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 0,2, false⟩, [1, 208, 209, 211, 28, 21, 3], ⟨areaIndex (0,2,7), true, (157319/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 3,8, false⟩, [2, 209, 210, 212, 218, 17, 215], ⟨areaIndex (3,7,8), true, (97387/1000000)⟩⟩, ⟨.polynomial 0, [5, 243, 4], ⟨areaIndex (0,2,3), true, (281239/1000000)⟩⟩, ⟨.polynomial 32, [2, 239, 228], ⟨areaIndex (0,2,4), true, (343319/1000000)⟩⟩, ⟨.polynomial 34, [7, 17, 224], ⟨areaIndex (0,2,8), true, (161079/500000)⟩⟩, ⟨.polynomial 1, [209, 7, 9], ⟨areaIndex (3,5,6), false, (249951/500000)⟩⟩, ⟨.polynomial 21, [210, 6, 221], ⟨areaIndex (2,3,7), false, (250687/500000)⟩⟩, ⟨.polynomial 36, [9, 228, 46], ⟨areaIndex (2,3,7), true, (302549/1000000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (2,3,7), true, (302549/1000000)⟩, ⟨areaIndex (2,3,7), false, (250687/500000)⟩, ⟨areaIndex (3,5,6), false, (249951/500000)⟩, ⟨areaIndex (0,2,8), true, (161079/500000)⟩, ⟨areaIndex (0,2,4), true, (343319/1000000)⟩, ⟨areaIndex (0,2,3), true, (281239/1000000)⟩, ⟨areaIndex (3,7,8), true, (97387/1000000)⟩, ⟨areaIndex (0,2,7), true, (157319/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 23, [234, 228, 13], ⟨areaIndex (2,4,8), true, (20127/50000)⟩⟩, ⟨.polynomial 24, [230, 229, 15], ⟨areaIndex (2,7,8), true, (165507/500000)⟩⟩, ⟨.polynomial 2, [7, 234, 254, 240, 213], ⟨areaIndex (0,2,5), true, (204843/1000000)⟩⟩, ⟨.polynomial 33, [7, 231, 6, 237, 212], ⟨areaIndex (0,2,6), true, (93773/1000000)⟩⟩, ⟨.polynomial 26, [242, 233, 14, 12, 5], ⟨areaIndex (2,5,6), true, (158617/1000000)⟩⟩, ⟨.polynomial 28, [182, 227, 254, 29, 7], ⟨areaIndex (0,3,8), true, (115739/1000000)⟩⟩, ⟨.polynomial 4, [244, 231, 242, 21, 219], ⟨areaIndex (3,5,8), true, (23579/200000)⟩⟩, ⟨.polynomial 7, [245, 223, 2, 230, 9], ⟨areaIndex (2,5,7), true, (158617/1000000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (2,5,7), true, (158617/1000000)⟩, ⟨areaIndex (3,5,8), true, (23579/200000)⟩, ⟨areaIndex (0,3,8), true, (115739/1000000)⟩, ⟨areaIndex (2,5,6), true, (158617/1000000)⟩, ⟨areaIndex (0,2,6), true, (93773/1000000)⟩, ⟨areaIndex (0,2,5), true, (204843/1000000)⟩, ⟨areaIndex (2,7,8), true, (165507/500000)⟩, ⟨areaIndex (2,4,8), true, (20127/50000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 8, [0, 1, 238, 231, 220], ⟨areaIndex (5,7,8), true, (110549/1000000)⟩⟩, ⟨.polynomial 29, [258, 239, 231, 6, 3, 4, 221], ⟨areaIndex (0,6,8), true, (67697/500000)⟩⟩, ⟨.polynomial 31, [6, 0, 238], ⟨areaIndex (0,2,8), true, (322167/1000000)⟩⟩, ⟨.polynomial 13, [223, 21, 6], ⟨areaIndex (3,5,6), false, (4999/10000)⟩⟩, ⟨.polynomial 14, [224, 4, 235], ⟨areaIndex (2,3,7), false, (125343/250000)⟩⟩, ⟨.polynomial 35, [12, 221, 201], ⟨areaIndex (2,4,5), false, (68579/100000)⟩⟩, ⟨.polynomial 17, [230, 5, 28], ⟨areaIndex (5,6,8), true, (348563/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 7,8, true⟩, [230, 25, 264, 11, 254, 13, 21], ⟨areaIndex (6,7,8), true, (72511/500000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (6,7,8), true, (72511/500000)⟩, ⟨areaIndex (5,6,8), true, (348563/1000000)⟩, ⟨areaIndex (2,4,5), false, (68579/100000)⟩, ⟨areaIndex (2,3,7), false, (125343/250000)⟩, ⟨areaIndex (3,5,6), false, (4999/10000)⟩, ⟨areaIndex (0,2,8), true, (322167/1000000)⟩, ⟨areaIndex (0,6,8), true, (67697/500000)⟩, ⟨areaIndex (5,7,8), true, (110549/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 4,8, true⟩, [228, 46, 11, 26, 15, 241, 234], ⟨areaIndex (4,6,8), true, (216767/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 2,5, true⟩, [4, 64, 246, 27, 255, 9], ⟨areaIndex (2,5,6), true, (79309/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,2, false⟩, [227, 1, 246, 252, 22, 7], ⟨areaIndex (0,2,6), true, (46887/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 4,5, true⟩, [227, 4, 247, 1, 5, 207], ⟨areaIndex (4,5,6), false, (263629/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 2,5, true⟩, [8, 236, 67, 243, 258, 2], ⟨areaIndex (2,5,7), true, (79309/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,2, false⟩, [1, 237, 238, 240, 25, 18, 2], ⟨areaIndex (0,2,7), true, (7869/50000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 3,8, false⟩, [2, 238, 239, 241, 247, 15, 244], ⟨areaIndex (3,7,8), true, (97391/1000000)⟩⟩, ⟨.polynomial 0, [4, 272, 33], ⟨areaIndex (0,2,3), true, (140623/500000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (0,2,3), true, (140623/500000)⟩, ⟨areaIndex (3,7,8), true, (97391/1000000)⟩, ⟨areaIndex (0,2,7), true, (7869/50000)⟩, ⟨areaIndex (2,5,7), true, (79309/500000)⟩, ⟨areaIndex (4,5,6), false, (263629/500000)⟩, ⟨areaIndex (0,2,6), true, (46887/500000)⟩, ⟨areaIndex (2,5,6), true, (79309/500000)⟩, ⟨areaIndex (4,6,8), true, (216767/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 32, [2, 268, 257], ⟨areaIndex (0,2,4), true, (17169/50000)⟩⟩, ⟨.polynomial 34, [6, 15, 253], ⟨areaIndex (0,2,8), true, (40271/125000)⟩⟩, ⟨.polynomial 1, [238, 36, 8], ⟨areaIndex (3,5,6), false, (499899/1000000)⟩⟩, ⟨.polynomial 22, [260, 6, 246], ⟨areaIndex (2,4,5), true, (172309/500000)⟩⟩, ⟨.polynomial 23, [262, 256, 11], ⟨areaIndex (2,4,8), true, (402767/1000000)⟩⟩, ⟨.polynomial 24, [258, 257, 13], ⟨areaIndex (2,7,8), true, (165511/500000)⟩⟩, ⟨.polynomial 37, [246, 21, 14], ⟨areaIndex (5,6,8), true, (348571/1000000)⟩⟩, ⟨.polynomial 2, [7, 263, 283, 269, 242], ⟨areaIndex (0,2,5), true, (102423/500000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (0,2,5), true, (102423/500000)⟩, ⟨areaIndex (5,6,8), true, (348571/1000000)⟩, ⟨areaIndex (2,7,8), true, (165511/500000)⟩, ⟨areaIndex (2,4,8), true, (402767/1000000)⟩, ⟨areaIndex (2,4,5), true, (172309/500000)⟩, ⟨areaIndex (3,5,6), false, (499899/1000000)⟩, ⟨areaIndex (0,2,8), true, (40271/125000)⟩, ⟨areaIndex (0,2,4), true, (17169/50000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 33, [7, 260, 6, 266, 241], ⟨areaIndex (0,2,6), true, (93783/1000000)⟩⟩, ⟨.polynomial 28, [210, 255, 282, 26, 6], ⟨areaIndex (0,3,8), true, (5787/50000)⟩⟩, ⟨.polynomial 29, [283, 264, 256, 2, 0, 16, 246], ⟨areaIndex (0,6,8), true, (27079/200000)⟩⟩, ⟨.polynomial 31, [2, 0, 263], ⟨areaIndex (0,2,8), true, (161089/500000)⟩⟩, ⟨.polynomial 35, [7, 244, 224], ⟨areaIndex (2,4,5), false, (685563/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 7,8, true⟩, [252, 47, 286, 4, 276, 7, 14], ⟨areaIndex (6,7,8), true, (2266/15625)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 4,8, true⟩, [250, 68, 20, 48, 9, 263, 256], ⟨areaIndex (4,6,8), true, (108429/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,2, false⟩, [248, 0, 267, 273, 14, 3], ⟨areaIndex (0,2,6), true, (11723/125000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (0,2,6), true, (11723/125000)⟩, ⟨areaIndex (4,6,8), true, (108429/500000)⟩, ⟨areaIndex (6,7,8), true, (2266/15625)⟩, ⟨areaIndex (2,4,5), false, (685563/1000000)⟩, ⟨areaIndex (0,2,8), true, (161089/500000)⟩, ⟨areaIndex (0,6,8), true, (27079/200000)⟩, ⟨areaIndex (0,3,8), true, (5787/50000)⟩, ⟨areaIndex (0,2,6), true, (93783/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(2,8,5), 6, 4,5, true⟩, [248, 9, 268, 22, 3, 228], ⟨areaIndex (4,5,6), false, (527099/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,2, false⟩, [0, 257, 258, 260, 16, 9, 1], ⟨areaIndex (0,2,7), true, (157417/1000000)⟩⟩, ⟨.polynomial 0, [2, 291, 52], ⟨areaIndex (0,2,3), true, (35157/125000)⟩⟩, ⟨.polynomial 32, [1, 287, 276], ⟨areaIndex (0,2,4), true, (343417/1000000)⟩⟩, ⟨.polynomial 34, [4, 9, 272], ⟨areaIndex (0,2,8), true, (322179/1000000)⟩⟩, ⟨.polynomial 23, [279, 273, 6], ⟨areaIndex (2,4,8), true, (201429/500000)⟩⟩, ⟨.polynomial 37, [262, 37, 8], ⟨areaIndex (5,6,8), true, (348573/1000000)⟩⟩, ⟨.polynomial 2, [4, 279, 299, 285, 258], ⟨areaIndex (0,2,5), true, (204849/1000000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (0,2,5), true, (204849/1000000)⟩, ⟨areaIndex (5,6,8), true, (348573/1000000)⟩, ⟨areaIndex (2,4,8), true, (201429/500000)⟩, ⟨areaIndex (0,2,8), true, (322179/1000000)⟩, ⟨areaIndex (0,2,4), true, (343417/1000000)⟩, ⟨areaIndex (0,2,3), true, (35157/125000)⟩, ⟨areaIndex (0,2,7), true, (157417/1000000)⟩, ⟨areaIndex (4,5,6), false, (527099/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 33, [4, 276, 3, 282, 257], ⟨areaIndex (0,2,6), true, (9379/100000)⟩⟩, ⟨.polynomial 38, [0, 298, 59], ⟨areaIndex (0,2,3), true, (140631/500000)⟩⟩, ⟨.polynomial 31, [1, 15, 278], ⟨areaIndex (0,2,8), true, (64437/200000)⟩⟩, ⟨.polynomial 35, [5, 259, 239], ⟨areaIndex (2,4,5), false, (21421/31250)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 4,8, true⟩, [264, 82, 34, 62, 6, 277, 270], ⟨areaIndex (4,6,8), true, (108447/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 4,8, true⟩, [265, 276, 32, 53, 7, 278, 271], ⟨areaIndex (4,7,8), true, (131269/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 4,5, true⟩, [262, 7, 282, 36, 2, 242], ⟨areaIndex (4,5,6), false, (105407/200000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,2, false⟩, [0, 271, 272, 274, 11, 7, 6], ⟨areaIndex (0,2,7), true, (39359/250000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (0,2,7), true, (39359/250000)⟩, ⟨areaIndex (4,5,6), false, (105407/200000)⟩, ⟨areaIndex (4,7,8), true, (131269/1000000)⟩, ⟨areaIndex (4,6,8), true, (108447/500000)⟩, ⟨areaIndex (2,4,5), false, (21421/31250)⟩, ⟨areaIndex (0,2,8), true, (64437/200000)⟩, ⟨areaIndex (0,2,3), true, (140631/500000)⟩, ⟨areaIndex (0,2,6), true, (9379/100000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 32, [0, 300, 289], ⟨areaIndex (0,2,4), true, (85859/250000)⟩⟩, ⟨.polynomial 39, [301, 296, 3], ⟨areaIndex (0,4,8), true, (317269/1000000)⟩⟩, ⟨.polynomial 23, [292, 286, 5], ⟨areaIndex (2,4,8), true, (201447/500000)⟩⟩, ⟨.polynomial 2, [9, 291, 311, 297, 270], ⟨areaIndex (0,2,5), true, (51213/250000)⟩⟩, ⟨.polynomial 33, [3, 288, 9, 294, 269], ⟨areaIndex (0,2,6), true, (93793/1000000)⟩⟩, ⟨.polynomial 29, [310, 291, 283, 1, 27, 43, 273], ⟨areaIndex (0,6,8), true, (33849/250000)⟩⟩, ⟨.polynomial 30, [34, 284, 280, 72, 3, 92, 270], ⟨areaIndex (3,4,6), true, (96587/500000)⟩⟩, ⟨.polynomial 38, [2, 312, 73], ⟨areaIndex (0,2,3), true, (56253/200000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (0,2,3), true, (56253/200000)⟩, ⟨areaIndex (3,4,6), true, (96587/500000)⟩, ⟨areaIndex (0,6,8), true, (33849/250000)⟩, ⟨areaIndex (0,2,6), true, (93793/1000000)⟩, ⟨areaIndex (0,2,5), true, (51213/250000)⟩, ⟨areaIndex (2,4,8), true, (201447/500000)⟩, ⟨areaIndex (0,4,8), true, (317269/1000000)⟩, ⟨areaIndex (0,2,4), true, (85859/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 31, [3, 2, 292], ⟨areaIndex (0,2,8), true, (322189/1000000)⟩⟩, ⟨.polynomial 40, [75, 299, 2], ⟨areaIndex (2,3,4), true, (190323/500000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (2,3,4), true, (190323/500000)⟩, ⟨areaIndex (0,2,8), true, (322189/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-56253/200000),[])]
def factor1 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-322189/1000000),[])]
def factor2 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-317269/1000000),[])]
def factor4 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-190323/500000),[])]
def factor8 : Polynomial := [(1,[2]), (-1,[1]), ((-347/500),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8]
theorem coordinateFactors_hold (_p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state34, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨areaIndex (0,2,3), true, (56253/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((56253/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,2,8), true, (322189/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((322189/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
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
  · have he := hb (⟨areaIndex (0,4,8), true, (317269/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((317269/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,5,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,4), true, (190323/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((190323/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,5), true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((373531/1000000),(31657/55000)), ((23113/125000),(48479/125000)), ((309593/500000),(220/251)), ((68799/125000),(220/251)), ((23343/55000),(220/251)), ((24533/40000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((279881/500000),1), ((16809/125000),(279613/500000)), ((23113/125000),(31657/55000)), ((56791/100000),1)]

def box0 : Box := [((373531/1000000),(31657/55000)), ((23113/125000),(48479/125000)), ((76521/125000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((24533/40000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((279881/500000),1), ((31/251),(279613/500000)), ((31/251),(31657/55000)), ((56791/100000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(373531/1000000)⟩, ⟨0,1,false,(48479/125000)⟩, ⟨0,2,true,(76521/125000)⟩, ⟨1,10,true,(279881/500000)⟩, ⟨2,1,true,(23113/125000)⟩, ⟨2,5,true,(24533/40000)⟩, ⟨3,11,false,(279613/500000)⟩, ⟨4,13,true,(56791/100000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def cutGroup1 : List Cut := [⟨5,12,true,(23113/125000)⟩, ⟨6,11,true,(16809/125000)⟩, ⟨7,2,true,(309593/500000)⟩, ⟨7,3,true,(68799/125000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state34, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  exact hbox

theorem coordinate_false (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state34, e.Holds (areaVars W)) : False := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hs hb
  exact factor8.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor8 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds false (Bracket.eval W (0,3,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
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
  exact coordinate_false p hs hstate34

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_EF.Rpmmmp
