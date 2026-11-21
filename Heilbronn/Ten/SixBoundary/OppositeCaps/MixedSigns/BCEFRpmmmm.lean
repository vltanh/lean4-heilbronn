module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCEF
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal

/-! The scalar contradiction of the BC/EF route rpmmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_EF.Rpmmmm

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

def facts : List SFact := [Bracket.fact (2,7,8) false, Bracket.fact (8,0,7) false, Bracket.fact (2,4,6) false, Bracket.fact (2,4,7) true, Bracket.fact (7,9,4) false, Bracket.fact (6,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,9,3) true, Bracket.fact (7,9,2) true, Bracket.fact (7,9,0) true, Bracket.fact (6,9,2) true, Bracket.fact (6,9,0) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,5) true, Bracket.fact (6,8,0) true, Bracket.fact (4,6,1) false, Bracket.fact (4,6,0) false, Bracket.fact (7,2,1) false, Bracket.fact (7,0,3) true, Bracket.fact (5,6,3) true, Bracket.fact (7,0,5) false, Bracket.fact (6,0,5) false, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) false, Bracket.fact (0,4,7) false, Bracket.fact (2,6,8) false, Bracket.fact (3,5,7) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds false (Bracket.eval W (0,3,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) false :: Bracket.fact (0,4,7) false :: Bracket.fact (2,6,8) false :: Bracket.fact (3,5,7) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) false hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) false hBPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, base_holds p hc⟩⟩⟩⟩⟩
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
  have hf10 : SFact.Holds W (Bracket.fact (6,9,0) true) := by
    have hout : ¬ InTriangle (W 0) (W 9) (W 6) (W 5) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 6) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,5,0)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (5,9,0)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (6,9,0) true
    change 0 < sarea (W 6) (W 9) (W 0)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb11 := (Bracket.fact (6,9,0) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (6,9,2) true) := by
    have hout : ¬ InTriangle (W 2) (W 9) (W 6) (W 5) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 1 (j := 1) (k := 5) (by decide) (by decide)) ((hP 1).le) (p.vertex_edge_nonneg 1 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 6 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,5,2)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (5,9,2)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (6,9,2) true
    change 0 < sarea (W 6) (W 9) (W 2)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb12 := (Bracket.fact (6,9,2) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (7,9,0) true) := by
    have hout : ¬ InTriangle (W 0) (W 9) (W 7) (W 5) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 0).le) (p.vertex_edge_nonneg 0 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 7 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,0)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (5,9,0)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (7,9,0) true
    change 0 < sarea (W 7) (W 9) (W 0)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb13 := (Bracket.fact (7,9,0) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (7,9,2) true) := by
    have hout : ¬ InTriangle (W 2) (W 9) (W 7) (W 5) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 1 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 1).le) (p.vertex_edge_nonneg 1 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 7 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,2)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (5,9,2)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (7,9,2) true
    change 0 < sarea (W 7) (W 9) (W 2)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb14 := (Bracket.fact (7,9,2) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (7,9,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 9) (W 7) (W 5) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 2 (j := 1) (k := 4) (by decide) (by decide)) ((hQ 2).le) (p.vertex_edge_nonneg 2 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 7 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,3)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (5,9,3)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (7,9,3) true
    change 0 < sarea (W 7) (W 9) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb15 := (Bracket.fact (7,9,3) true) :: tb14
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

def seeds : List Endpoint := [⟨areaIndex (4,1,8), false, (189/251)⟩, ⟨areaIndex (3,4,1), false, (220/251)⟩, ⟨areaIndex (3,4,5), false, (31657/55000)⟩, ⟨areaIndex (2,1,9), false, (31657/55000)⟩, ⟨areaIndex (2,5,8), false, (2908323117/3465055000)⟩, ⟨areaIndex (2,4,8), false, (41580/63001)⟩, ⟨areaIndex (2,4,1), false, (220/251)⟩, ⟨areaIndex (2,4,5), false, (69/100)⟩, ⟨areaIndex (2,3,1), false, (41580/63001)⟩, ⟨areaIndex (2,3,5), false, (189/251)⟩, ⟨areaIndex (2,3,4), false, (41580/63001)⟩, ⟨areaIndex (0,3,4), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,2,8), false, (31657/55000)⟩, ⟨areaIndex (0,2,5), false, (69/100)⟩, ⟨areaIndex (0,2,4), false, (69/100)⟩, ⟨areaIndex (0,2,3), false, (5983173/13805000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (4,6,7), true, (93/1000)⟩, ⟨areaIndex (4,1,9), true, (93/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,1,6), true, (279/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,1), true, (31/251)⟩, ⟨areaIndex (3,7,8), true, (93/1000)⟩, ⟨areaIndex (3,6,8), true, (93/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,8), true, (93/1000)⟩, ⟨areaIndex (3,5,7), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,7), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,5), true, (279/1000)⟩, ⟨areaIndex (2,7,8), true, (279/1000)⟩, ⟨areaIndex (2,6,8), true, (93/1000)⟩, ⟨areaIndex (2,6,7), true, (93/1000)⟩, ⟨areaIndex (2,5,1), true, (190743992899/759275000000)⟩, ⟨areaIndex (2,4,8), true, (279/1000)⟩, ⟨areaIndex (2,4,7), true, (93/1000)⟩, ⟨areaIndex (2,4,6), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (23343/55000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,7), true, (279/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (2,3,1), true, (279/1000)⟩, ⟨areaIndex (2,3,5), true, (279/1000)⟩, ⟨areaIndex (0,7,8), true, (93/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,1,8), true, (93/1000)⟩, ⟨areaIndex (0,5,9), true, (93/1000)⟩, ⟨areaIndex (0,5,1), true, (93/1000)⟩, ⟨areaIndex (0,4,8), true, (279/1000)⟩, ⟨areaIndex (0,4,7), true, (93/1000)⟩, ⟨areaIndex (0,4,6), true, (279/1000)⟩, ⟨areaIndex (0,4,1), true, (93/1000)⟩, ⟨areaIndex (0,4,5), true, (556731883/3465055000)⟩, ⟨areaIndex (0,3,8), true, (93/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,5), true, (23343/55000)⟩, ⟨areaIndex (0,2,8), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,5), true, (556731883/3465055000)⟩, ⟨areaIndex (0,2,4), true, (279/1000)⟩, ⟨areaIndex (0,2,3), true, (279/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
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
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (190743992899/759275000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-190743992899/759275000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
    cost_seed p.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,3) 6
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C1

namespace C2
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,3,4,1,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,2,5,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,2,5,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,2,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,4,1,6,8⟩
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
def rel : Relation := Relation.six 2 4 3 1 6 8
def clause : Clause := [(rel.index facts true).getD []]
end C12

namespace C13
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [(rel.index facts true).getD []]
end C13

namespace C14
def rel : Relation := Relation.six 3 5 0 2 4 7
def clause : Clause := [(rel.index facts true).getD []]
end C14

namespace C15
def rel : Relation := Relation.six 3 5 0 4 6 7
def clause : Clause := [(rel.index facts false).getD []]
end C15

namespace C16
def rel : Relation := Relation.six 3 5 4 1 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C16

namespace C17
def rel : Relation := Relation.affine (0,2,4,7)
def clause : Clause := [(rel.index facts true).getD []]
end C17

namespace C18
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [(rel.index facts true).getD []]
end C18

namespace C19
def rel : Relation := Relation.affine (0,4,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C19

namespace C20
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C22

namespace C23
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [(rel.index facts false).getD []]
end C25

namespace C26
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C27

namespace C28
def terms : SignedPoly := [((249/1000),[]), (-1,[(8,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C28

namespace C29
def rel : Relation := Relation.fan (0,2,4) 7
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def rel : Relation := Relation.fan (0,4,6) 7
def clause : Clause := [(rel.index facts false).getD []]
end C31

namespace C32
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C35

namespace C36
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C36

namespace C37
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C37

namespace C38
def rel : Relation := Relation.plucker ⟨2,0,3,4,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C38

namespace C39
def rel : Relation := Relation.plucker ⟨2,4,1,6,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.plucker ⟨3,0,5,6,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C40

namespace C41
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨4,0,2,3,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C42

namespace C43
def rel : Relation := Relation.six 0 4 2 3 5 7
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.six 0 7 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C44

namespace C45
def rel : Relation := Relation.six 2 4 0 3 6 8
def clause : Clause := [(rel.index facts false).getD []]
end C45

namespace C46
def rel : Relation := Relation.six 2 6 3 5 1 7
def clause : Clause := [(rel.index facts false).getD []]
end C46

namespace C47
def rel : Relation := Relation.six 2 8 0 3 4 6
def clause : Clause := [(rel.index facts false).getD []]
end C47

namespace C48
def rel : Relation := Relation.six 2 8 0 3 5 7
def clause : Clause := [(rel.index facts false).getD []]
end C48

namespace C49
def rel : Relation := Relation.six 2 8 0 3 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.six 2 8 3 5 1 7
def clause : Clause := [(rel.index facts false).getD []]
end C50

namespace C51
def rel : Relation := Relation.six 3 6 0 2 4 1
def clause : Clause := [(rel.index facts false).getD []]
end C51

namespace C52
def rel : Relation := Relation.affine (0,2,3,6)
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [(rel.index facts false).getD []]
end C53

namespace C54
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.quad (2,8,4,5) [6, 7] true
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def rel : Relation := Relation.quad (3,8,4,5) [7] true
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨2,0,3,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨2,0,4,6,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C62

namespace C63
def rel : Relation := Relation.six 0 3 2 4 6 8
def clause : Clause := [(rel.index facts true).getD []]
end C63

namespace C64
def rel : Relation := Relation.six 2 8 0 3 5 6
def clause : Clause := [(rel.index facts false).getD []]
end C64

namespace C65
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [(rel.index facts true).getD []]
end C65

namespace C66
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [(rel.index facts true).getD []]
end C66

namespace C67
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C67

namespace C68
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C68

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel true (by decide) (by decide +kernel),
    equation_clause hs C2.rel true (by decide) (by decide +kernel),
    equation_clause hs C3.rel false (by decide) (by decide +kernel),
    equation_clause hs C4.rel false (by decide) (by decide +kernel),
    equation_clause hs C5.rel true (by decide) (by decide +kernel),
    equation_clause hs C6.rel true (by decide) (by decide +kernel),
    equation_clause hs C7.rel false (by decide) (by decide +kernel),
    equation_clause hs C8.rel true (by decide) (by decide +kernel),
    equation_clause hs C9.rel true (by decide) (by decide +kernel),
    equation_clause hs C10.rel false (by decide) (by decide +kernel),
    equation_clause hs C11.rel false (by decide) (by decide +kernel),
    equation_clause hs C12.rel true (by decide) (by decide +kernel),
    equation_clause hs C13.rel true (by decide) (by decide +kernel),
    equation_clause hs C14.rel true (by decide) (by decide +kernel),
    equation_clause hs C15.rel false (by decide) (by decide +kernel),
    equation_clause hs C16.rel true (by decide) (by decide +kernel),
    equation_clause hs C17.rel true (by decide) (by decide +kernel),
    equation_clause hs C18.rel true (by decide) (by decide +kernel),
    equation_clause hs C19.rel false (by decide) (by decide +kernel),
    equation_clause hs C20.rel true (by decide) (by decide +kernel),
    equation_clause hs C21.rel true (by decide) (by decide +kernel),
    equation_clause hs C22.rel false (by decide) (by decide +kernel),
    equation_clause hs C23.rel true (by decide) (by decide +kernel),
    equation_clause hs C24.rel true (by decide) (by decide +kernel),
    equation_clause hs C25.rel false (by decide) (by decide +kernel),
    equation_clause hs C26.rel true (by decide) (by decide +kernel),
    signed_clause hs C27.terms (by simpa [C27.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C28.terms (by
      have hO := p.occupied_ear 0 0 (by decide) (triangleTests_sound (a := 0) (b := 2) (c := 3) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 0) (j := 3) (by decide) hO
      change sarea (W 8) (W 4) (W 5) < 249/1000 at hcap
      norm_num [C28.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    equation_clause hs C29.rel true (by decide) (by decide +kernel),
    equation_clause hs C30.rel true (by decide) (by decide +kernel),
    equation_clause hs C31.rel false (by decide) (by decide +kernel),
    equation_clause hs C32.rel true (by decide) (by decide +kernel),
    equation_clause hs C33.rel true (by decide) (by decide +kernel),
    equation_clause hs C34.rel true (by decide) (by decide +kernel),
    equation_clause hs C35.rel false (by decide) (by decide +kernel),
    equation_clause hs C36.rel false (by decide) (by decide +kernel),
    equation_clause hs C37.rel false (by decide) (by decide +kernel),
    equation_clause hs C38.rel false (by decide) (by decide +kernel),
    equation_clause hs C39.rel true (by decide) (by decide +kernel),
    equation_clause hs C40.rel false (by decide) (by decide +kernel),
    equation_clause hs C41.rel true (by decide) (by decide +kernel),
    equation_clause hs C42.rel false (by decide) (by decide +kernel),
    equation_clause hs C43.rel true (by decide) (by decide +kernel),
    equation_clause hs C44.rel false (by decide) (by decide +kernel),
    equation_clause hs C45.rel false (by decide) (by decide +kernel),
    equation_clause hs C46.rel false (by decide) (by decide +kernel),
    equation_clause hs C47.rel false (by decide) (by decide +kernel),
    equation_clause hs C48.rel false (by decide) (by decide +kernel),
    equation_clause hs C49.rel true (by decide) (by decide +kernel),
    equation_clause hs C50.rel false (by decide) (by decide +kernel),
    equation_clause hs C51.rel false (by decide) (by decide +kernel),
    equation_clause hs C52.rel true (by decide) (by decide +kernel),
    equation_clause hs C53.rel false (by decide) (by decide +kernel),
    equation_clause hs C54.rel true (by decide) (by decide +kernel),
    quad_cost_clause p.domain hs (2,8,4,5) [6, 7] true (by decide +kernel),
    quad_cost_clause p.domain hs (3,8,4,5) [7] true (by decide +kernel),
    equation_clause hs C57.rel true (by decide) (by decide +kernel),
    equation_clause hs C58.rel true (by decide) (by decide +kernel),
    equation_clause hs C59.rel false (by decide) (by decide +kernel),
    equation_clause hs C60.rel true (by decide) (by decide +kernel),
    equation_clause hs C61.rel true (by decide) (by decide +kernel),
    equation_clause hs C62.rel false (by decide) (by decide +kernel),
    equation_clause hs C63.rel true (by decide) (by decide +kernel),
    equation_clause hs C64.rel false (by decide) (by decide +kernel),
    equation_clause hs C65.rel true (by decide) (by decide +kernel),
    equation_clause hs C66.rel true (by decide) (by decide +kernel),
    equation_clause hs C67.rel true (by decide) (by decide +kernel),
    signed_clause hs C68.terms (by
      have h := p.upper_area.2
      norm_num [C68.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [15, 58, 43], ⟨areaIndex (0,2,6), false, (247407/1000000)⟩⟩, ⟨.polynomial 1, [11, 44, 40], ⟨areaIndex (3,4,6), false, (47399/100000)⟩⟩, ⟨.polynomial 2, [4, 29, 23], ⟨areaIndex (3,4,7), false, (194791/500000)⟩⟩, ⟨.polynomial 3, [68, 54, 65, 62, 16], ⟨areaIndex (0,3,1), true, (11851/125000)⟩⟩, ⟨.polynomial 4, [48, 43, 47, 44, 14], ⟨areaIndex (2,1,6), true, (99119/1000000)⟩⟩, ⟨.polynomial 5, [64, 48, 63, 50, 20], ⟨areaIndex (3,5,6), true, (75469/500000)⟩⟩, ⟨.polynomial 6, [71, 33, 65, 48, 15], ⟨areaIndex (0,3,7), true, (38343/200000)⟩⟩, ⟨.polynomial 7, [65, 49, 0, 50, 22], ⟨areaIndex (3,6,7), true, (20201/200000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (3,6,7), true, (20201/200000)⟩, ⟨areaIndex (0,3,7), true, (38343/200000)⟩, ⟨areaIndex (3,5,6), true, (75469/500000)⟩, ⟨areaIndex (2,1,6), true, (99119/1000000)⟩, ⟨areaIndex (0,3,1), true, (11851/125000)⟩, ⟨areaIndex (3,4,7), false, (194791/500000)⟩, ⟨areaIndex (3,4,6), false, (47399/100000)⟩, ⟨areaIndex (0,2,6), false, (247407/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [39, 32, 37, 33, 6], ⟨areaIndex (3,1,8), true, (1269/12500)⟩⟩, ⟨.polynomial 9, [67, 48, 63, 52, 8], ⟨areaIndex (3,4,6), true, (69917/500000)⟩⟩, ⟨.polynomial 10, [64, 44, 57, 49, 9], ⟨areaIndex (4,6,8), true, (69917/500000)⟩⟩, ⟨.polynomial 11, [46, 68, 44, 69, 45, 4, 26], ⟨areaIndex (6,7,8), true, (120961/1000000)⟩⟩, ⟨.polynomial 12, [37, 49, 36, 52, 3, 51, 22], ⟨areaIndex (1,6,8), true, (7089/62500)⟩⟩, ⟨.polynomial 13, [45, 74, 69, 56, 72, 52, 24], ⟨areaIndex (2,5,6), true, (95743/1000000)⟩⟩, ⟨.polynomial 14, [78, 41, 52, 73, 67, 59, 16], ⟨areaIndex (0,2,7), true, (79367/500000)⟩⟩, ⟨.polynomial 15, [69, 42, 32, 74, 68, 9, 17], ⟨areaIndex (0,6,7), true, (138043/1000000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (0,6,7), true, (138043/1000000)⟩, ⟨areaIndex (0,2,7), true, (79367/500000)⟩, ⟨areaIndex (2,5,6), true, (95743/1000000)⟩, ⟨areaIndex (1,6,8), true, (7089/62500)⟩, ⟨areaIndex (6,7,8), true, (120961/1000000)⟩, ⟨areaIndex (4,6,8), true, (69917/500000)⟩, ⟨areaIndex (3,4,6), true, (69917/500000)⟩, ⟨areaIndex (3,1,8), true, (1269/12500)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [36, 43, 33, 44, 35, 10, 18], ⟨areaIndex (1,6,7), true, (138043/1000000)⟩⟩, ⟨.polynomial 17, [2, 70, 55], ⟨areaIndex (0,2,4), true, (172367/500000)⟩⟩, ⟨.polynomial 18, [11, 71, 48], ⟨areaIndex (0,3,4), true, (75543/200000)⟩⟩, ⟨.polynomial 19, [72, 3, 36], ⟨areaIndex (0,4,6), true, (324043/1000000)⟩⟩, ⟨.polynomial 20, [63, 59, 10], ⟨areaIndex (2,3,4), true, (162917/500000)⟩⟩, ⟨.polynomial 21, [64, 7, 15], ⟨areaIndex (2,3,5), true, (339681/1000000)⟩⟩, ⟨.polynomial 22, [65, 57, 14], ⟨areaIndex (2,3,7), true, (57401/200000)⟩⟩, ⟨.polynomial 23, [62, 57, 12], ⟨areaIndex (2,4,8), true, (162917/500000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (2,4,8), true, (162917/500000)⟩, ⟨areaIndex (2,3,7), true, (57401/200000)⟩, ⟨areaIndex (2,3,5), true, (339681/1000000)⟩, ⟨areaIndex (2,3,4), true, (162917/500000)⟩, ⟨areaIndex (0,4,6), true, (324043/1000000)⟩, ⟨areaIndex (0,3,4), true, (75543/200000)⟩, ⟨areaIndex (0,2,4), true, (172367/500000)⟩, ⟨areaIndex (1,6,7), true, (138043/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [19, 58, 11], ⟨areaIndex (2,1,8), true, (305543/1000000)⟩⟩, ⟨.polynomial 25, [60, 59, 13], ⟨areaIndex (2,7,8), true, (306961/1000000)⟩⟩, ⟨.polynomial 26, [45, 43, 9], ⟨areaIndex (4,1,6), true, (324043/1000000)⟩⟩, ⟨.polynomial 27, [6], ⟨areaIndex (2,3,1), true, (162917/500000)⟩⟩, ⟨.polynomial 28, [], ⟨areaIndex (4,5,8), false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,4, false⟩, [44, 72, 87, 90, 10, 8], ⟨areaIndex (3,4,6), true, (150967/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,5, false⟩, [45, 73, 88, 91, 89, 8], ⟨areaIndex (3,5,6), true, (163959/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,7, false⟩, [46, 74, 89, 92, 24, 8], ⟨areaIndex (3,6,7), true, (102723/1000000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (3,6,7), true, (102723/1000000)⟩, ⟨areaIndex (3,5,6), true, (163959/1000000)⟩, ⟨areaIndex (3,4,6), true, (150967/1000000)⟩, ⟨areaIndex (4,5,8), false, (249/1000)⟩, ⟨areaIndex (2,3,1), true, (162917/500000)⟩, ⟨areaIndex (4,1,6), true, (324043/1000000)⟩, ⟨areaIndex (2,7,8), true, (306961/1000000)⟩, ⟨areaIndex (2,1,8), true, (305543/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 4,8, true⟩, [47, 75, 90, 93, 84, 8, 61], ⟨areaIndex (4,6,8), true, (182873/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,8, true⟩, [48, 76, 91, 94, 82, 8, 24], ⟨areaIndex (1,6,8), true, (28087/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 7,8, true⟩, [49, 77, 92, 95, 80, 8, 57], ⟨areaIndex (6,7,8), true, (138911/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 2,3, true⟩, [49, 73, 88, 20, 50, 45], ⟨areaIndex (2,3,7), false, (108099/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 2,8, true⟩, [50, 74, 89, 21, 48, 41], ⟨areaIndex (2,7,8), false, (279829/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 3,4, false⟩, [51, 75, 90, 22, 18, 16], ⟨areaIndex (3,4,7), true, (47413/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 3,1, false⟩, [52, 76, 91, 23, 34, 10, 39], ⟨areaIndex (3,1,7), false, (583527/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [50, 1, 92, 32, 90, 67, 61], ⟨areaIndex (5,1,7), true, (13669/100000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (5,1,7), true, (13669/100000)⟩, ⟨areaIndex (3,1,7), false, (583527/1000000)⟩, ⟨areaIndex (3,4,7), true, (47413/500000)⟩, ⟨areaIndex (2,7,8), false, (279829/500000)⟩, ⟨areaIndex (2,3,7), false, (108099/200000)⟩, ⟨areaIndex (6,7,8), true, (138911/1000000)⟩, ⟨areaIndex (1,6,8), true, (28087/200000)⟩, ⟨areaIndex (4,6,8), true, (182873/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [50, 10, 79, 83, 103, 99, 96], ⟨areaIndex (0,5,6), true, (39567/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, true⟩, [51, 11, 80, 84, 13, 81], ⟨areaIndex (2,1,6), true, (105719/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 5,1, false⟩, [6, 10, 77, 85, 78, 70, 2], ⟨areaIndex (5,1,6), true, (51991/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 4,5, true⟩, [48, 10, 77, 82, 50, 14], ⟨areaIndex (4,5,6), false, (53063/100000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 4,1, true⟩, [49, 11, 78, 83, 50, 44], ⟨areaIndex (4,1,6), false, (735583/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 3,5, true⟩, [8, 10, 79, 80, 54, 72, 71], ⟨areaIndex (3,5,6), false, (117957/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,2, false⟩, [48, 67, 73, 8, 111, 28, 109], ⟨areaIndex (0,2,7), true, (209529/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [49, 68, 74, 9, 43, 102, 98], ⟨areaIndex (0,1,7), true, (23323/250000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (0,1,7), true, (23323/250000)⟩, ⟨areaIndex (0,2,7), true, (209529/1000000)⟩, ⟨areaIndex (3,5,6), false, (117957/250000)⟩, ⟨areaIndex (4,1,6), false, (735583/1000000)⟩, ⟨areaIndex (4,5,6), false, (53063/100000)⟩, ⟨areaIndex (5,1,6), true, (51991/250000)⟩, ⟨areaIndex (2,1,6), true, (105719/1000000)⟩, ⟨areaIndex (0,5,6), true, (39567/200000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 0,6, false⟩, [50, 69, 75, 10, 106, 28, 7], ⟨areaIndex (0,6,7), true, (73801/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [51, 70, 76, 11, 21, 89, 85], ⟨areaIndex (2,1,7), true, (291259/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [52, 71, 77, 12, 75, 23, 7], ⟨areaIndex (1,6,7), true, (149271/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [6, 0, 68, 70, 80, 42, 75], ⟨areaIndex (3,7,8), true, (94077/1000000)⟩⟩, ⟨.polynomial 29, [5, 105, 90], ⟨areaIndex (0,2,4), true, (395529/1000000)⟩⟩, ⟨.polynomial 30, [46, 106, 15], ⟨areaIndex (0,3,4), true, (379541/1000000)⟩⟩, ⟨.polynomial 31, [107, 5, 71], ⟨areaIndex (0,4,6), true, (166801/500000)⟩⟩, ⟨.polynomial 1, [98, 94, 25], ⟨areaIndex (2,3,4), true, (336967/1000000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (2,3,4), true, (336967/1000000)⟩, ⟨areaIndex (0,4,6), true, (166801/500000)⟩, ⟨areaIndex (0,3,4), true, (379541/1000000)⟩, ⟨areaIndex (0,2,4), true, (395529/1000000)⟩, ⟨areaIndex (3,7,8), true, (94077/1000000)⟩, ⟨areaIndex (1,6,7), true, (149271/1000000)⟩, ⟨areaIndex (2,1,7), true, (291259/1000000)⟩, ⟨areaIndex (0,6,7), true, (73801/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 32, [99, 42, 25], ⟨areaIndex (2,3,5), true, (176351/500000)⟩⟩, ⟨.polynomial 33, [100, 92, 25], ⟨areaIndex (2,3,7), true, (288723/1000000)⟩⟩, ⟨.polynomial 34, [96, 8, 77], ⟨areaIndex (2,4,1), true, (477259/1000000)⟩⟩, ⟨.polynomial 35, [98, 93, 26], ⟨areaIndex (2,4,8), true, (368873/1000000)⟩⟩, ⟨.polynomial 36, [18, 94, 26], ⟨areaIndex (2,1,8), true, (169577/500000)⟩⟩, ⟨.polynomial 37, [96, 95, 26], ⟨areaIndex (2,7,8), true, (324911/1000000)⟩⟩, ⟨.polynomial 2, [24, 89, 83], ⟨areaIndex (3,4,5), true, (140413/500000)⟩⟩, ⟨.polynomial 38, [128, 102, 10, 106, 73], ⟨areaIndex (0,2,6), true, (11881/125000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (0,2,6), true, (11881/125000)⟩, ⟨areaIndex (3,4,5), true, (140413/500000)⟩, ⟨areaIndex (2,7,8), true, (324911/1000000)⟩, ⟨areaIndex (2,1,8), true, (169577/500000)⟩, ⟨areaIndex (2,4,8), true, (368873/1000000)⟩, ⟨areaIndex (2,4,1), true, (477259/1000000)⟩, ⟨areaIndex (2,3,7), true, (288723/1000000)⟩, ⟨areaIndex (2,3,5), true, (176351/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 39, [5, 98, 103, 3, 69], ⟨areaIndex (2,1,6), true, (115041/1000000)⟩⟩, ⟨.polynomial 5, [124, 108, 123, 8, 80], ⟨areaIndex (3,5,6), true, (166753/1000000)⟩⟩, ⟨.polynomial 6, [131, 93, 125, 8, 75], ⟨areaIndex (0,3,7), true, (49299/250000)⟩⟩, ⟨.polynomial 40, [126, 91, 125, 93, 21], ⟨areaIndex (0,3,8), true, (50993/500000)⟩⟩, ⟨.polynomial 41, [40, 97, 109, 99, 78], ⟨areaIndex (3,1,8), true, (105719/1000000)⟩⟩, ⟨.polynomial 42, [15, 107, 122, 13, 83], ⟨areaIndex (3,4,7), true, (24143/250000)⟩⟩, ⟨.polynomial 43, [13, 123, 97, 17, 12, 126, 81], ⟨areaIndex (2,5,7), true, (5527/40000)⟩⟩, ⟨.polynomial 44, [8, 23, 93, 4, 99, 124, 72], ⟨areaIndex (0,5,7), true, (102709/1000000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (0,5,7), true, (102709/1000000)⟩, ⟨areaIndex (2,5,7), true, (5527/40000)⟩, ⟨areaIndex (3,4,7), true, (24143/250000)⟩, ⟨areaIndex (3,1,8), true, (105719/1000000)⟩, ⟨areaIndex (0,3,8), true, (50993/500000)⟩, ⟨areaIndex (0,3,7), true, (49299/250000)⟩, ⟨areaIndex (3,5,6), true, (166753/1000000)⟩, ⟨areaIndex (2,1,6), true, (115041/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 45, [130, 12, 96, 19, 4, 111, 82], ⟨areaIndex (0,6,8), true, (122083/1000000)⟩⟩, ⟨.polynomial 46, [101, 108, 33, 116, 100, 8, 34], ⟨areaIndex (2,5,6), true, (107761/1000000)⟩⟩, ⟨.polynomial 47, [20, 108, 19, 115, 132, 14, 86], ⟨areaIndex (3,4,6), true, (174827/1000000)⟩⟩, ⟨.polynomial 48, [134, 13, 102, 135, 3, 116, 79], ⟨areaIndex (0,3,7), true, (206589/1000000)⟩⟩, ⟨.polynomial 49, [134, 14, 27, 117, 0, 110, 88], ⟨areaIndex (3,6,7), true, (54863/500000)⟩⟩, ⟨.polynomial 50, [105, 15, 37, 118, 104, 16, 81], ⟨areaIndex (3,1,7), true, (10851/50000)⟩⟩, ⟨.polynomial 15, [23, 105, 95, 137, 131, 12, 80], ⟨areaIndex (0,6,7), true, (7471/50000)⟩⟩, ⟨.polynomial 51, [20, 137, 134, 122, 141, 4, 93], ⟨areaIndex (3,1,6), true, (12553/125000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (3,1,6), true, (12553/125000)⟩, ⟨areaIndex (0,6,7), true, (7471/50000)⟩, ⟨areaIndex (3,1,7), true, (10851/50000)⟩, ⟨areaIndex (3,6,7), true, (54863/500000)⟩, ⟨areaIndex (0,3,7), true, (206589/1000000)⟩, ⟨areaIndex (3,4,6), true, (174827/1000000)⟩, ⟨areaIndex (2,5,6), true, (107761/1000000)⟩, ⟨areaIndex (0,6,8), true, (122083/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 52, [16, 138, 123], ⟨areaIndex (0,2,3), true, (35131/125000)⟩⟩, ⟨.polynomial 53, [17, 8, 115], ⟨areaIndex (0,2,8), true, (310131/1000000)⟩⟩, ⟨.polynomial 18, [6, 135, 12], ⟨areaIndex (0,3,4), true, (396161/1000000)⟩⟩, ⟨.polynomial 19, [136, 4, 100], ⟨areaIndex (0,4,6), true, (16771/50000)⟩⟩, ⟨.polynomial 20, [127, 123, 9], ⟨areaIndex (2,3,4), true, (360827/1000000)⟩⟩, ⟨.polynomial 21, [128, 11, 19], ⟨areaIndex (2,3,5), true, (183757/500000)⟩⟩, ⟨.polynomial 54, [124, 15, 107], ⟨areaIndex (2,4,5), true, (12967/40000)⟩⟩, ⟨.polynomial 24, [22, 121, 53], ⟨areaIndex (2,1,8), true, (87119/250000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (2,1,8), true, (87119/250000)⟩, ⟨areaIndex (2,4,5), true, (12967/40000)⟩, ⟨areaIndex (2,3,5), true, (183757/500000)⟩, ⟨areaIndex (2,3,4), true, (360827/1000000)⟩, ⟨areaIndex (0,4,6), true, (16771/50000)⟩, ⟨areaIndex (0,3,4), true, (396161/1000000)⟩, ⟨areaIndex (0,2,8), true, (310131/1000000)⟩, ⟨areaIndex (0,2,3), true, (35131/125000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 55, [59], ⟨areaIndex (2,5,8), true, (99/200)⟩⟩, ⟨.polynomial 56, [60], ⟨areaIndex (3,5,8), true, (1/5)⟩⟩, ⟨.polynomial 27, [5], ⟨areaIndex (2,3,1), true, (360827/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,5, false⟩, [106, 134, 149, 27, 150, 5], ⟨areaIndex (3,5,6), true, (42483/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,8, true⟩, [107, 135, 150, 28, 144, 32, 121], ⟨areaIndex (4,6,8), true, (48027/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,8, true⟩, [108, 136, 151, 29, 142, 5, 24], ⟨areaIndex (1,6,8), true, (150609/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 7,8, true⟩, [109, 137, 152, 30, 140, 32, 42], ⟨areaIndex (6,7,8), true, (142999/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 3,4, false⟩, [109, 133, 148, 48, 12, 10], ⟨areaIndex (3,4,7), true, (25507/250000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (3,4,7), true, (25507/250000)⟩, ⟨areaIndex (6,7,8), true, (142999/1000000)⟩, ⟨areaIndex (1,6,8), true, (150609/1000000)⟩, ⟨areaIndex (4,6,8), true, (48027/250000)⟩, ⟨areaIndex (3,5,6), true, (42483/250000)⟩, ⟨areaIndex (2,3,1), true, (360827/1000000)⟩, ⟨areaIndex (3,5,8), true, (1/5)⟩, ⟨areaIndex (2,5,8), true, (99/200)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [107, 0, 149, 20, 147, 124, 118], ⟨areaIndex (5,1,7), true, (13723/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, true⟩, [107, 22, 136, 140, 6, 38], ⟨areaIndex (2,1,6), true, (23619/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,7, true⟩, [106, 18, 0, 141, 27, 125, 1], ⟨areaIndex (5,6,7), true, (53053/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [63, 22, 134, 142, 161, 95, 51], ⟨areaIndex (0,1,6), true, (93361/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,2, false⟩, [105, 7, 134, 139, 47, 18], ⟨areaIndex (0,2,6), true, (19887/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,5, true⟩, [106, 8, 135, 140, 14, 12], ⟨areaIndex (2,5,6), true, (115431/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,2, false⟩, [104, 123, 129, 6, 21, 49, 165], ⟨areaIndex (0,2,7), true, (218067/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [105, 124, 130, 7, 12, 44, 139], ⟨areaIndex (2,1,7), true, (305451/1000000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (2,1,7), true, (305451/1000000)⟩, ⟨areaIndex (0,2,7), true, (218067/1000000)⟩, ⟨areaIndex (2,5,6), true, (115431/1000000)⟩, ⟨areaIndex (0,2,6), true, (19887/200000)⟩, ⟨areaIndex (0,1,6), true, (93361/1000000)⟩, ⟨areaIndex (5,6,7), true, (53053/500000)⟩, ⟨areaIndex (2,1,6), true, (23619/200000)⟩, ⟨areaIndex (5,1,7), true, (13723/100000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 0,6, false⟩, [105, 123, 26, 8, 162, 20, 4], ⟨areaIndex (0,6,7), true, (30613/200000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 3,8, false⟩, [61, 6, 122, 126, 134, 15, 129], ⟨areaIndex (3,7,8), true, (111753/1000000)⟩⟩, ⟨.polynomial 0, [5, 164, 149], ⟨areaIndex (0,2,3), true, (57087/200000)⟩⟩, ⟨.polynomial 29, [4, 160, 145], ⟨areaIndex (0,2,4), true, (404067/1000000)⟩⟩, ⟨.polynomial 57, [7, 35, 142], ⟨areaIndex (0,2,8), true, (157259/500000)⟩⟩, ⟨.polynomial 30, [33, 162, 13], ⟨areaIndex (0,3,4), true, (401617/1000000)⟩⟩, ⟨.polynomial 31, [163, 5, 127], ⟨areaIndex (0,4,6), true, (67813/200000)⟩⟩, ⟨.polynomial 32, [154, 9, 19], ⟨areaIndex (2,3,5), true, (378363/1000000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (2,3,5), true, (378363/1000000)⟩, ⟨areaIndex (0,4,6), true, (67813/200000)⟩, ⟨areaIndex (0,3,4), true, (401617/1000000)⟩, ⟨areaIndex (0,2,8), true, (157259/500000)⟩, ⟨areaIndex (0,2,4), true, (404067/1000000)⟩, ⟨areaIndex (0,2,3), true, (57087/200000)⟩, ⟨areaIndex (3,7,8), true, (111753/1000000)⟩, ⟨areaIndex (0,6,7), true, (30613/200000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 34, [150, 8, 131], ⟨areaIndex (2,4,1), true, (491451/1000000)⟩⟩, ⟨.polynomial 35, [152, 147, 20], ⟨areaIndex (2,4,8), true, (94527/250000)⟩⟩, ⟨.polynomial 36, [16, 148, 20], ⟨areaIndex (2,1,8), true, (45213/125000)⟩⟩, ⟨.polynomial 37, [150, 149, 20], ⟨areaIndex (2,7,8), true, (328999/1000000)⟩⟩, ⟨.polynomial 2, [20, 143, 137], ⟨areaIndex (3,4,5), true, (72007/250000)⟩⟩, ⟨.polynomial 3, [10, 168, 179, 176, 130], ⟨areaIndex (0,3,1), true, (3827/40000)⟩⟩, ⟨.polynomial 58, [11, 154, 180, 6, 126], ⟨areaIndex (0,2,5), true, (161963/1000000)⟩⟩, ⟨.polynomial 59, [11, 153, 10, 158, 124], ⟨areaIndex (0,2,6), true, (12657/125000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (0,2,6), true, (12657/125000)⟩, ⟨areaIndex (0,2,5), true, (161963/1000000)⟩, ⟨areaIndex (0,3,1), true, (3827/40000)⟩, ⟨areaIndex (3,4,5), true, (72007/250000)⟩, ⟨areaIndex (2,7,8), true, (328999/1000000)⟩, ⟨areaIndex (2,1,8), true, (45213/125000)⟩, ⟨areaIndex (2,4,8), true, (94527/250000)⟩, ⟨areaIndex (2,4,1), true, (491451/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 39, [7, 154, 159, 5, 125], ⟨areaIndex (2,1,6), true, (120219/1000000)⟩⟩, ⟨.polynomial 60, [14, 31, 180, 162, 130], ⟨areaIndex (0,3,8), true, (16029/125000)⟩⟩, ⟨.polynomial 61, [31, 32, 163, 150, 131], ⟨areaIndex (3,1,8), true, (148257/1000000)⟩⟩, ⟨.polynomial 42, [13, 161, 176, 38, 137], ⟨areaIndex (3,4,7), true, (25691/250000)⟩⟩, ⟨.polynomial 62, [186, 142, 172, 11, 127], ⟨areaIndex (0,4,1), true, (94433/1000000)⟩⟩, ⟨.polynomial 63, [164, 3, 159, 15, 11, 183, 140], ⟨areaIndex (4,6,8), true, (48707/250000)⟩⟩, ⟨.polynomial 44, [9, 78, 148, 50, 154, 179, 127], ⟨areaIndex (0,5,7), true, (131/1250)⟩⟩, ⟨.polynomial 45, [185, 13, 151, 19, 5, 166, 137], ⟨areaIndex (0,6,8), true, (64143/500000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (0,6,8), true, (64143/500000)⟩, ⟨areaIndex (0,5,7), true, (131/1250)⟩, ⟨areaIndex (4,6,8), true, (48707/250000)⟩, ⟨areaIndex (0,4,1), true, (94433/1000000)⟩, ⟨areaIndex (3,4,7), true, (25691/250000)⟩, ⟨areaIndex (3,1,8), true, (148257/1000000)⟩, ⟨areaIndex (0,3,8), true, (16029/125000)⟩, ⟨areaIndex (2,1,6), true, (120219/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 47, [18, 162, 17, 169, 186, 14, 140], ⟨areaIndex (3,4,6), true, (180769/1000000)⟩⟩, ⟨.polynomial 64, [188, 163, 88, 170, 187, 40, 141], ⟨areaIndex (3,5,6), true, (4513/25000)⟩⟩, ⟨.polynomial 48, [189, 14, 157, 21, 3, 171, 134], ⟨areaIndex (0,3,7), true, (26603/125000)⟩⟩, ⟨.polynomial 50, [159, 15, 34, 172, 158, 16, 135], ⟨areaIndex (3,1,7), true, (44329/200000)⟩⟩, ⟨.polynomial 65, [47, 35, 19, 159, 41, 153, 133], ⟨areaIndex (2,5,7), true, (36731/250000)⟩⟩, ⟨.polynomial 52, [13, 191, 176], ⟨areaIndex (0,2,3), true, (35907/125000)⟩⟩, ⟨.polynomial 53, [14, 6, 168], ⟨areaIndex (0,2,8), true, (161271/500000)⟩⟩, ⟨.polynomial 18, [4, 188, 11], ⟨areaIndex (0,3,4), true, (102147/250000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (0,3,4), true, (102147/250000)⟩, ⟨areaIndex (0,2,8), true, (161271/500000)⟩, ⟨areaIndex (0,2,3), true, (35907/125000)⟩, ⟨areaIndex (2,5,7), true, (36731/250000)⟩, ⟨areaIndex (3,1,7), true, (44329/200000)⟩, ⟨areaIndex (0,3,7), true, (26603/125000)⟩, ⟨areaIndex (3,5,6), true, (4513/25000)⟩, ⟨areaIndex (3,4,6), true, (180769/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 20, [179, 175, 7], ⟨areaIndex (2,3,4), true, (366769/1000000)⟩⟩, ⟨.polynomial 54, [175, 4, 158], ⟨areaIndex (2,4,5), true, (83231/250000)⟩⟩, ⟨.polynomial 23, [177, 172, 12], ⟨areaIndex (2,4,8), true, (95207/250000)⟩⟩, ⟨.polynomial 24, [18, 173, 45], ⟨areaIndex (2,1,8), true, (90957/250000)⟩⟩, ⟨.polynomial 27, [3], ⟨areaIndex (2,3,1), true, (366769/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,8, true⟩, [156, 184, 199, 21, 190, 1, 18], ⟨areaIndex (1,6,8), true, (164023/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 7,8, true⟩, [157, 185, 200, 22, 188, 26, 36], ⟨areaIndex (6,7,8), true, (148021/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 3,4, false⟩, [157, 181, 196, 40, 7, 6], ⟨areaIndex (3,4,7), true, (13063/125000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (3,4,7), true, (13063/125000)⟩, ⟨areaIndex (6,7,8), true, (148021/1000000)⟩, ⟨areaIndex (1,6,8), true, (164023/1000000)⟩, ⟨areaIndex (2,3,1), true, (366769/1000000)⟩, ⟨areaIndex (2,1,8), true, (90957/250000)⟩, ⟨areaIndex (2,4,8), true, (95207/250000)⟩, ⟨areaIndex (2,4,5), true, (83231/250000)⟩, ⟨areaIndex (2,3,4), true, (366769/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [155, 0, 197, 13, 195, 172, 166], ⟨areaIndex (5,1,7), true, (137457/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [155, 16, 184, 188, 26, 204, 201], ⟨areaIndex (0,5,6), true, (198189/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [156, 17, 185, 189, 208, 28, 21], ⟨areaIndex (0,1,6), true, (46789/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, true⟩, [157, 18, 186, 190, 6, 34], ⟨areaIndex (2,1,6), true, (30233/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,2, false⟩, [153, 22, 182, 187, 40, 13], ⟨areaIndex (0,2,6), true, (102387/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,5, true⟩, [154, 23, 183, 188, 11, 60], ⟨areaIndex (2,5,6), true, (116663/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,2, false⟩, [152, 171, 177, 6, 16, 42, 31], ⟨areaIndex (0,2,7), true, (8853/40000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [153, 172, 178, 7, 33, 26, 202], ⟨areaIndex (0,1,7), true, (93663/1000000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (0,1,7), true, (93663/1000000)⟩, ⟨areaIndex (0,2,7), true, (8853/40000)⟩, ⟨areaIndex (2,5,6), true, (116663/1000000)⟩, ⟨areaIndex (0,2,6), true, (102387/1000000)⟩, ⟨areaIndex (2,1,6), true, (30233/250000)⟩, ⟨areaIndex (0,1,6), true, (46789/500000)⟩, ⟨areaIndex (0,5,6), true, (198189/1000000)⟩, ⟨areaIndex (5,1,7), true, (137457/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [154, 173, 179, 8, 11, 39, 188], ⟨areaIndex (2,1,7), true, (9647/31250)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,6, false⟩, [154, 172, 21, 9, 211, 42, 6], ⟨areaIndex (0,6,7), true, (155293/1000000)⟩⟩, ⟨.polynomial 0, [5, 212, 197], ⟨areaIndex (0,2,3), true, (288387/1000000)⟩⟩, ⟨.polynomial 29, [4, 208, 193], ⟨areaIndex (0,2,4), true, (16293/40000)⟩⟩, ⟨.polynomial 57, [7, 28, 190], ⟨areaIndex (0,2,8), true, (323673/1000000)⟩⟩, ⟨.polynomial 30, [26, 210, 13], ⟨areaIndex (0,3,4), true, (51291/125000)⟩⟩, ⟨.polynomial 31, [211, 4, 175], ⟨areaIndex (0,4,6), true, (341293/1000000)⟩⟩, ⟨.polynomial 32, [202, 9, 29], ⟨areaIndex (2,3,5), true, (390183/1000000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (2,3,5), true, (390183/1000000)⟩, ⟨areaIndex (0,4,6), true, (341293/1000000)⟩, ⟨areaIndex (0,3,4), true, (51291/125000)⟩, ⟨areaIndex (0,2,8), true, (323673/1000000)⟩, ⟨areaIndex (0,2,4), true, (16293/40000)⟩, ⟨areaIndex (0,2,3), true, (288387/1000000)⟩, ⟨areaIndex (0,6,7), true, (155293/1000000)⟩, ⟨areaIndex (2,1,7), true, (9647/31250)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 34, [198, 7, 179], ⟨areaIndex (2,4,1), true, (30919/62500)⟩⟩, ⟨.polynomial 36, [13, 195, 19], ⟨areaIndex (2,1,8), true, (75591/200000)⟩⟩, ⟨.polynomial 37, [197, 196, 19], ⟨areaIndex (2,7,8), true, (334021/1000000)⟩⟩, ⟨.polynomial 2, [19, 190, 184], ⟨areaIndex (3,4,5), true, (36313/125000)⟩⟩, ⟨.polynomial 3, [9, 215, 226, 223, 177], ⟨areaIndex (0,3,1), true, (96073/1000000)⟩⟩, ⟨.polynomial 58, [10, 201, 227, 5, 173], ⟨areaIndex (0,2,5), true, (10297/62500)⟩⟩, ⟨.polynomial 59, [10, 200, 9, 205, 171], ⟨areaIndex (0,2,6), true, (20601/200000)⟩⟩, ⟨.polynomial 39, [6, 201, 206, 5, 172], ⟨areaIndex (2,1,6), true, (122967/1000000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (2,1,6), true, (122967/1000000)⟩, ⟨areaIndex (0,2,6), true, (20601/200000)⟩, ⟨areaIndex (0,2,5), true, (10297/62500)⟩, ⟨areaIndex (0,3,1), true, (96073/1000000)⟩, ⟨areaIndex (3,4,5), true, (36313/125000)⟩, ⟨areaIndex (2,7,8), true, (334021/1000000)⟩, ⟨areaIndex (2,1,8), true, (75591/200000)⟩, ⟨areaIndex (2,4,1), true, (30919/62500)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 60, [13, 78, 227, 209, 177], ⟨areaIndex (0,3,8), true, (129017/1000000)⟩⟩, ⟨.polynomial 61, [28, 79, 210, 197, 178], ⟨areaIndex (3,1,8), true, (29967/200000)⟩⟩, ⟨.polynomial 42, [12, 208, 223, 33, 184], ⟨areaIndex (3,4,7), true, (104739/1000000)⟩⟩, ⟨.polynomial 62, [233, 189, 219, 10, 174], ⟨areaIndex (0,4,1), true, (47479/500000)⟩⟩, ⟨.polynomial 63, [211, 3, 206, 14, 33, 230, 187], ⟨areaIndex (4,6,8), true, (3949/20000)⟩⟩, ⟨.polynomial 44, [9, 21, 195, 42, 201, 226, 174], ⟨areaIndex (0,5,7), true, (21213/200000)⟩⟩, ⟨.polynomial 45, [232, 35, 198, 18, 5, 213, 184], ⟨areaIndex (0,6,8), true, (129239/1000000)⟩⟩, ⟨.polynomial 47, [17, 209, 16, 216, 233, 36, 187], ⟨areaIndex (3,4,6), true, (2859/15625)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (3,4,6), true, (2859/15625)⟩, ⟨areaIndex (0,6,8), true, (129239/1000000)⟩, ⟨areaIndex (0,5,7), true, (21213/200000)⟩, ⟨areaIndex (4,6,8), true, (3949/20000)⟩, ⟨areaIndex (0,4,1), true, (47479/500000)⟩, ⟨areaIndex (3,4,7), true, (104739/1000000)⟩, ⟨areaIndex (3,1,8), true, (29967/200000)⟩, ⟨areaIndex (0,3,8), true, (129017/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 64, [235, 210, 30, 217, 234, 87, 188], ⟨areaIndex (3,5,6), true, (90289/500000)⟩⟩, ⟨.polynomial 48, [236, 14, 204, 20, 3, 218, 181], ⟨areaIndex (0,3,7), true, (108259/500000)⟩⟩, ⟨.polynomial 50, [206, 15, 33, 219, 205, 16, 182], ⟨areaIndex (3,1,7), true, (226011/1000000)⟩⟩, ⟨.polynomial 65, [42, 34, 18, 206, 38, 200, 180], ⟨areaIndex (2,5,7), true, (5957/40000)⟩⟩, ⟨.polynomial 52, [13, 238, 223], ⟨areaIndex (0,2,3), true, (57801/200000)⟩⟩, ⟨.polynomial 53, [14, 6, 215], ⟨areaIndex (0,2,8), true, (81311/250000)⟩⟩, ⟨.polynomial 18, [4, 235, 11], ⟨areaIndex (0,3,4), true, (414257/1000000)⟩⟩, ⟨.polynomial 20, [226, 222, 7], ⟨areaIndex (2,3,4), true, (23061/62500)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (2,3,4), true, (23061/62500)⟩, ⟨areaIndex (0,3,4), true, (414257/1000000)⟩, ⟨areaIndex (0,2,8), true, (81311/250000)⟩, ⟨areaIndex (0,2,3), true, (57801/200000)⟩, ⟨areaIndex (2,5,7), true, (5957/40000)⟩, ⟨areaIndex (3,1,7), true, (226011/1000000)⟩, ⟨areaIndex (0,3,7), true, (108259/500000)⟩, ⟨areaIndex (3,5,6), true, (90289/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 54, [222, 4, 205], ⟨areaIndex (2,4,5), true, (13397/40000)⟩⟩, ⟨.polynomial 23, [224, 219, 12], ⟨areaIndex (2,4,8), true, (7669/20000)⟩⟩, ⟨.polynomial 24, [18, 220, 44], ⟨areaIndex (2,1,8), true, (37999/100000)⟩⟩, ⟨.polynomial 27, [3], ⟨areaIndex (2,3,1), true, (23061/62500)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,8, true⟩, [203, 231, 246, 21, 237, 1, 18], ⟨areaIndex (1,6,8), true, (168089/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 7,8, true⟩, [204, 232, 247, 22, 235, 26, 83], ⟨areaIndex (6,7,8), true, (5967/40000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 3,4, false⟩, [204, 228, 243, 39, 7, 6], ⟨areaIndex (3,4,7), true, (52783/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [202, 0, 244, 13, 242, 219, 213], ⟨areaIndex (5,1,7), true, (137591/1000000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (5,1,7), true, (137591/1000000)⟩, ⟨areaIndex (3,4,7), true, (52783/500000)⟩, ⟨areaIndex (6,7,8), true, (5967/40000)⟩, ⟨areaIndex (1,6,8), true, (168089/1000000)⟩, ⟨areaIndex (2,3,1), true, (23061/62500)⟩, ⟨areaIndex (2,1,8), true, (37999/100000)⟩, ⟨areaIndex (2,4,8), true, (7669/20000)⟩, ⟨areaIndex (2,4,5), true, (13397/40000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [202, 16, 231, 235, 26, 251, 248], ⟨areaIndex (0,5,6), true, (198967/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [203, 17, 232, 236, 255, 28, 21], ⟨areaIndex (0,1,6), true, (23427/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,2, false⟩, [199, 21, 228, 233, 38, 12], ⟨areaIndex (0,2,6), true, (103227/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,5, true⟩, [200, 22, 229, 234, 10, 106], ⟨areaIndex (2,5,6), true, (23389/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [201, 23, 230, 235, 35, 9], ⟨areaIndex (2,1,6), true, (61627/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,2, false⟩, [199, 218, 224, 6, 16, 41, 31], ⟨areaIndex (0,2,7), true, (112011/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [200, 219, 225, 7, 33, 26, 249], ⟨areaIndex (0,1,7), true, (23453/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [201, 220, 226, 8, 11, 38, 235], ⟨areaIndex (2,1,7), true, (154793/500000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (2,1,7), true, (154793/500000)⟩, ⟨areaIndex (0,1,7), true, (23453/250000)⟩, ⟨areaIndex (0,2,7), true, (112011/500000)⟩, ⟨areaIndex (2,1,6), true, (61627/500000)⟩, ⟨areaIndex (2,5,6), true, (23389/200000)⟩, ⟨areaIndex (0,2,6), true, (103227/1000000)⟩, ⟨areaIndex (0,1,6), true, (23427/250000)⟩, ⟨areaIndex (0,5,6), true, (198967/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 0,6, false⟩, [201, 219, 21, 9, 258, 41, 6], ⟨areaIndex (0,6,7), true, (157109/1000000)⟩⟩, ⟨.polynomial 0, [6, 259, 244], ⟨areaIndex (0,2,3), true, (289227/1000000)⟩⟩, ⟨.polynomial 29, [4, 255, 240], ⟨areaIndex (0,2,4), true, (205011/500000)⟩⟩, ⟨.polynomial 57, [8, 28, 237], ⟨areaIndex (0,2,8), true, (162733/500000)⟩⟩, ⟨.polynomial 30, [26, 257, 13], ⟨areaIndex (0,3,4), true, (103771/250000)⟩⟩, ⟨.polynomial 31, [258, 4, 222], ⟨areaIndex (0,4,6), true, (343109/1000000)⟩⟩, ⟨.polynomial 32, [249, 10, 29], ⟨areaIndex (2,3,5), true, (390523/1000000)⟩⟩, ⟨.polynomial 34, [245, 7, 226], ⟨areaIndex (2,4,1), true, (247793/500000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (2,4,1), true, (247793/500000)⟩, ⟨areaIndex (2,3,5), true, (390523/1000000)⟩, ⟨areaIndex (0,4,6), true, (343109/1000000)⟩, ⟨areaIndex (0,3,4), true, (103771/250000)⟩, ⟨areaIndex (0,2,8), true, (162733/500000)⟩, ⟨areaIndex (0,2,4), true, (205011/500000)⟩, ⟨areaIndex (0,2,3), true, (289227/1000000)⟩, ⟨areaIndex (0,6,7), true, (157109/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 36, [11, 242, 19], ⟨areaIndex (2,1,8), true, (384343/1000000)⟩⟩, ⟨.polynomial 37, [244, 243, 19], ⟨areaIndex (2,7,8), true, (13407/40000)⟩⟩, ⟨.polynomial 2, [19, 237, 231], ⟨areaIndex (3,4,5), true, (145783/500000)⟩⟩, ⟨.polynomial 3, [9, 262, 273, 270, 224], ⟨areaIndex (0,3,1), true, (48093/500000)⟩⟩, ⟨.polynomial 58, [10, 248, 274, 5, 220], ⟨areaIndex (0,2,5), true, (516/3125)⟩⟩, ⟨.polynomial 59, [10, 247, 9, 252, 218], ⟨areaIndex (0,2,6), true, (51819/500000)⟩⟩, ⟨.polynomial 39, [6, 248, 253, 5, 219], ⟨areaIndex (2,1,6), true, (123991/1000000)⟩⟩, ⟨.polynomial 60, [13, 125, 274, 256, 224], ⟨areaIndex (0,3,8), true, (3231/25000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (0,3,8), true, (3231/25000)⟩, ⟨areaIndex (2,1,6), true, (123991/1000000)⟩, ⟨areaIndex (0,2,6), true, (51819/500000)⟩, ⟨areaIndex (0,2,5), true, (516/3125)⟩, ⟨areaIndex (0,3,1), true, (48093/500000)⟩, ⟨areaIndex (3,4,5), true, (145783/500000)⟩, ⟨areaIndex (2,7,8), true, (13407/40000)⟩, ⟨areaIndex (2,1,8), true, (384343/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 61, [28, 126, 257, 244, 225], ⟨areaIndex (3,1,8), true, (75211/500000)⟩⟩, ⟨.polynomial 42, [12, 255, 270, 33, 231], ⟨areaIndex (3,4,7), true, (105677/1000000)⟩⟩, ⟨.polynomial 62, [280, 236, 266, 10, 221], ⟨areaIndex (0,4,1), true, (95101/1000000)⟩⟩, ⟨.polynomial 63, [258, 3, 253, 14, 33, 277, 234], ⟨areaIndex (4,6,8), true, (199081/1000000)⟩⟩, ⟨.polynomial 44, [9, 21, 242, 42, 248, 273, 221], ⟨areaIndex (0,5,7), true, (26687/250000)⟩⟩, ⟨.polynomial 45, [279, 35, 245, 18, 5, 260, 231], ⟨areaIndex (0,6,8), true, (6501/50000)⟩⟩, ⟨.polynomial 47, [17, 256, 16, 263, 280, 36, 234], ⟨areaIndex (3,4,6), true, (184461/1000000)⟩⟩, ⟨.polynomial 64, [282, 257, 30, 264, 281, 134, 235], ⟨areaIndex (3,5,6), true, (180703/1000000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (3,5,6), true, (180703/1000000)⟩, ⟨areaIndex (3,4,6), true, (184461/1000000)⟩, ⟨areaIndex (0,6,8), true, (6501/50000)⟩, ⟨areaIndex (0,5,7), true, (26687/250000)⟩, ⟨areaIndex (4,6,8), true, (199081/1000000)⟩, ⟨areaIndex (0,4,1), true, (95101/1000000)⟩, ⟨areaIndex (3,4,7), true, (105677/1000000)⟩, ⟨areaIndex (3,1,8), true, (75211/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 48, [283, 14, 251, 20, 3, 265, 228], ⟨areaIndex (0,3,7), true, (6793/31250)⟩⟩, ⟨.polynomial 50, [253, 15, 33, 266, 252, 16, 229], ⟨areaIndex (3,1,7), true, (227317/1000000)⟩⟩, ⟨.polynomial 65, [42, 34, 18, 253, 38, 247, 227], ⟨areaIndex (2,5,7), true, (29931/200000)⟩⟩, ⟨.polynomial 52, [13, 285, 270], ⟨areaIndex (0,2,3), true, (144819/500000)⟩⟩, ⟨.polynomial 53, [14, 6, 262], ⟨areaIndex (0,2,8), true, (163329/500000)⟩⟩, ⟨.polynomial 18, [4, 282, 11], ⟨areaIndex (0,3,4), true, (416053/1000000)⟩⟩, ⟨.polynomial 20, [273, 269, 7], ⟨areaIndex (2,3,4), true, (370461/1000000)⟩⟩, ⟨.polynomial 54, [269, 4, 252], ⟨areaIndex (2,4,5), true, (67131/200000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (2,4,5), true, (67131/200000)⟩, ⟨areaIndex (2,3,4), true, (370461/1000000)⟩, ⟨areaIndex (0,3,4), true, (416053/1000000)⟩, ⟨areaIndex (0,2,8), true, (163329/500000)⟩, ⟨areaIndex (0,2,3), true, (144819/500000)⟩, ⟨areaIndex (2,5,7), true, (29931/200000)⟩, ⟨areaIndex (3,1,7), true, (227317/1000000)⟩, ⟨areaIndex (0,3,7), true, (6793/31250)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 23, [271, 266, 12], ⟨areaIndex (2,4,8), true, (385081/1000000)⟩⟩, ⟨.polynomial 24, [18, 267, 44], ⟨areaIndex (2,1,8), true, (9627/25000)⟩⟩, ⟨.polynomial 27, [3], ⟨areaIndex (2,3,1), true, (370461/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,8, true⟩, [250, 278, 293, 21, 284, 1, 18], ⟨areaIndex (1,6,8), true, (33881/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 7,8, true⟩, [251, 279, 294, 22, 282, 26, 130], ⟨areaIndex (6,7,8), true, (2989/20000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 3,4, false⟩, [251, 275, 290, 39, 7, 6], ⟨areaIndex (3,4,7), true, (13251/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [249, 0, 291, 13, 289, 266, 260], ⟨areaIndex (5,1,7), true, (68811/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [249, 16, 278, 282, 26, 298, 295], ⟨areaIndex (0,5,6), true, (199079/1000000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (0,5,6), true, (199079/1000000)⟩, ⟨areaIndex (5,1,7), true, (68811/500000)⟩, ⟨areaIndex (3,4,7), true, (13251/125000)⟩, ⟨areaIndex (6,7,8), true, (2989/20000)⟩, ⟨areaIndex (1,6,8), true, (33881/200000)⟩, ⟨areaIndex (2,3,1), true, (370461/1000000)⟩, ⟨areaIndex (2,1,8), true, (9627/25000)⟩, ⟨areaIndex (2,4,8), true, (385081/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [250, 17, 279, 283, 302, 28, 21], ⟨areaIndex (0,1,6), true, (5859/62500)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,2, false⟩, [246, 21, 275, 280, 38, 12], ⟨areaIndex (0,2,6), true, (51903/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,5, true⟩, [247, 22, 276, 281, 10, 153], ⟨areaIndex (2,5,6), true, (14631/125000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [248, 23, 277, 282, 35, 9], ⟨areaIndex (2,1,6), true, (24819/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,2, false⟩, [246, 265, 271, 6, 16, 41, 31], ⟨areaIndex (0,2,7), true, (224809/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [247, 266, 272, 7, 33, 26, 296], ⟨areaIndex (0,1,7), true, (46927/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [248, 267, 273, 8, 11, 38, 282], ⟨areaIndex (2,1,7), true, (309969/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,6, false⟩, [248, 266, 21, 9, 305, 41, 6], ⟨areaIndex (0,6,7), true, (31591/200000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (0,6,7), true, (31591/200000)⟩, ⟨areaIndex (2,1,7), true, (309969/1000000)⟩, ⟨areaIndex (0,1,7), true, (46927/500000)⟩, ⟨areaIndex (0,2,7), true, (224809/1000000)⟩, ⟨areaIndex (2,1,6), true, (24819/200000)⟩, ⟨areaIndex (2,5,6), true, (14631/125000)⟩, ⟨areaIndex (0,2,6), true, (51903/500000)⟩, ⟨areaIndex (0,1,6), true, (5859/62500)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 0, [6, 306, 291], ⟨areaIndex (0,2,3), true, (144903/500000)⟩⟩, ⟨.polynomial 29, [4, 302, 287], ⟨areaIndex (0,2,4), true, (410809/1000000)⟩⟩, ⟨.polynomial 57, [8, 28, 284], ⟨areaIndex (0,2,8), true, (163413/500000)⟩⟩, ⟨.polynomial 30, [26, 304, 13], ⟨areaIndex (0,3,4), true, (6506/15625)⟩⟩, ⟨.polynomial 31, [305, 4, 269], ⟨areaIndex (0,4,6), true, (68791/200000)⟩⟩, ⟨.polynomial 32, [296, 10, 29], ⟨areaIndex (2,3,5), true, (390751/1000000)⟩⟩, ⟨.polynomial 34, [292, 7, 273], ⟨areaIndex (2,4,1), true, (495969/1000000)⟩⟩, ⟨.polynomial 36, [11, 289, 19], ⟨areaIndex (2,1,8), true, (773/2000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (2,1,8), true, (773/2000)⟩, ⟨areaIndex (2,4,1), true, (495969/1000000)⟩, ⟨areaIndex (2,3,5), true, (390751/1000000)⟩, ⟨areaIndex (0,4,6), true, (68791/200000)⟩, ⟨areaIndex (0,3,4), true, (6506/15625)⟩, ⟨areaIndex (0,2,8), true, (163413/500000)⟩, ⟨areaIndex (0,2,4), true, (410809/1000000)⟩, ⟨areaIndex (0,2,3), true, (144903/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 37, [291, 290, 19], ⟨areaIndex (2,7,8), true, (6709/20000)⟩⟩, ⟨.polynomial 2, [19, 284, 278], ⟨areaIndex (3,4,5), true, (36501/125000)⟩⟩, ⟨.polynomial 3, [9, 309, 320, 317, 271], ⟨areaIndex (0,3,1), true, (12033/125000)⟩⟩, ⟨.polynomial 58, [10, 295, 321, 5, 267], ⟨areaIndex (0,2,5), true, (165373/1000000)⟩⟩, ⟨.polynomial 59, [10, 294, 9, 299, 265], ⟨areaIndex (0,2,6), true, (103941/1000000)⟩⟩, ⟨.polynomial 39, [6, 295, 300, 5, 266], ⟨areaIndex (2,1,6), true, (124349/1000000)⟩⟩, ⟨.polynomial 60, [13, 172, 321, 303, 271], ⟨areaIndex (0,3,8), true, (129393/1000000)⟩⟩, ⟨.polynomial 61, [28, 173, 304, 291, 272], ⟨areaIndex (3,1,8), true, (4713/31250)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (3,1,8), true, (4713/31250)⟩, ⟨areaIndex (0,3,8), true, (129393/1000000)⟩, ⟨areaIndex (2,1,6), true, (124349/1000000)⟩, ⟨areaIndex (0,2,6), true, (103941/1000000)⟩, ⟨areaIndex (0,2,5), true, (165373/1000000)⟩, ⟨areaIndex (0,3,1), true, (12033/125000)⟩, ⟨areaIndex (3,4,5), true, (36501/125000)⟩, ⟨areaIndex (2,7,8), true, (6709/20000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 42, [12, 302, 317, 33, 278], ⟨areaIndex (3,4,7), true, (106053/1000000)⟩⟩, ⟨.polynomial 62, [327, 283, 313, 10, 268], ⟨areaIndex (0,4,1), true, (95163/1000000)⟩⟩, ⟨.polynomial 63, [305, 3, 300, 14, 33, 324, 281], ⟨areaIndex (4,6,8), true, (99871/500000)⟩⟩, ⟨.polynomial 44, [9, 21, 289, 42, 295, 320, 268], ⟨areaIndex (0,5,7), true, (10693/100000)⟩⟩, ⟨.polynomial 45, [326, 35, 292, 18, 5, 307, 278], ⟨areaIndex (0,6,8), true, (65191/500000)⟩⟩, ⟨.polynomial 47, [17, 303, 16, 310, 327, 36, 281], ⟨areaIndex (3,4,6), true, (185071/1000000)⟩⟩, ⟨.polynomial 64, [329, 304, 30, 311, 328, 181, 282], ⟨areaIndex (3,5,6), true, (180721/1000000)⟩⟩, ⟨.polynomial 48, [330, 14, 298, 20, 3, 312, 275], ⟨areaIndex (0,3,7), true, (108843/500000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (0,3,7), true, (108843/500000)⟩, ⟨areaIndex (3,5,6), true, (180721/1000000)⟩, ⟨areaIndex (3,4,6), true, (185071/1000000)⟩, ⟨areaIndex (0,6,8), true, (65191/500000)⟩, ⟨areaIndex (0,5,7), true, (10693/100000)⟩, ⟨areaIndex (4,6,8), true, (99871/500000)⟩, ⟨areaIndex (0,4,1), true, (95163/1000000)⟩, ⟨areaIndex (3,4,7), true, (106053/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 50, [300, 15, 33, 313, 299, 16, 276], ⟨areaIndex (3,1,7), true, (113849/500000)⟩⟩, ⟨.polynomial 65, [42, 34, 18, 300, 38, 294, 274], ⟨areaIndex (2,5,7), true, (150099/1000000)⟩⟩, ⟨.polynomial 52, [13, 332, 317], ⟨areaIndex (0,2,3), true, (289941/1000000)⟩⟩, ⟨.polynomial 53, [14, 6, 309], ⟨areaIndex (0,2,8), true, (327323/1000000)⟩⟩, ⟨.polynomial 18, [4, 329, 11], ⟨areaIndex (0,3,4), true, (416739/1000000)⟩⟩, ⟨.polynomial 20, [320, 316, 7], ⟨areaIndex (2,3,4), true, (371071/1000000)⟩⟩, ⟨.polynomial 54, [316, 4, 299], ⟨areaIndex (2,4,5), true, (336099/1000000)⟩⟩, ⟨.polynomial 23, [318, 313, 12], ⟨areaIndex (2,4,8), true, (192871/500000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (2,4,8), true, (192871/500000)⟩, ⟨areaIndex (2,4,5), true, (336099/1000000)⟩, ⟨areaIndex (2,3,4), true, (371071/1000000)⟩, ⟨areaIndex (0,3,4), true, (416739/1000000)⟩, ⟨areaIndex (0,2,8), true, (327323/1000000)⟩, ⟨areaIndex (0,2,3), true, (289941/1000000)⟩, ⟨areaIndex (2,5,7), true, (150099/1000000)⟩, ⟨areaIndex (3,1,7), true, (113849/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 24, [18, 314, 44], ⟨areaIndex (2,1,8), true, (193377/500000)⟩⟩, ⟨.polynomial 27, [3], ⟨areaIndex (2,3,1), true, (371071/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,8, true⟩, [297, 325, 340, 21, 331, 1, 18], ⟨areaIndex (1,6,8), true, (169899/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 7,8, true⟩, [298, 326, 341, 22, 329, 26, 177], ⟨areaIndex (6,7,8), true, (74761/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 3,4, false⟩, [298, 322, 337, 39, 7, 6], ⟨areaIndex (3,4,7), true, (106183/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [296, 0, 338, 13, 336, 313, 307], ⟨areaIndex (5,1,7), true, (137633/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [296, 16, 325, 329, 26, 345, 342], ⟨areaIndex (0,5,6), true, (99577/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [297, 17, 326, 330, 349, 28, 21], ⟨areaIndex (0,1,6), true, (23441/250000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (0,1,6), true, (23441/250000)⟩, ⟨areaIndex (0,5,6), true, (99577/500000)⟩, ⟨areaIndex (5,1,7), true, (137633/1000000)⟩, ⟨areaIndex (3,4,7), true, (106183/1000000)⟩, ⟨areaIndex (6,7,8), true, (74761/500000)⟩, ⟨areaIndex (1,6,8), true, (169899/1000000)⟩, ⟨areaIndex (2,3,1), true, (371071/1000000)⟩, ⟨areaIndex (2,1,8), true, (193377/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 0,2, false⟩, [293, 21, 322, 327, 38, 12], ⟨areaIndex (0,2,6), true, (104011/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,5, true⟩, [294, 22, 323, 328, 10, 200], ⟨areaIndex (2,5,6), true, (117111/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [295, 23, 324, 329, 35, 9], ⟨areaIndex (2,1,6), true, (24877/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,2, false⟩, [293, 312, 318, 6, 16, 41, 31], ⟨areaIndex (0,2,7), true, (56289/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [294, 313, 319, 7, 33, 26, 343], ⟨areaIndex (0,1,7), true, (23469/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [295, 314, 320, 8, 11, 38, 329], ⟨areaIndex (2,1,7), true, (310129/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,6, false⟩, [295, 313, 21, 9, 352, 41, 6], ⟨areaIndex (0,6,7), true, (79143/500000)⟩⟩, ⟨.polynomial 0, [6, 353, 338], ⟨areaIndex (0,2,3), true, (290011/1000000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (0,2,3), true, (290011/1000000)⟩, ⟨areaIndex (0,6,7), true, (79143/500000)⟩, ⟨areaIndex (2,1,7), true, (310129/1000000)⟩, ⟨areaIndex (0,1,7), true, (23469/250000)⟩, ⟨areaIndex (0,2,7), true, (56289/250000)⟩, ⟨areaIndex (2,1,6), true, (24877/200000)⟩, ⟨areaIndex (2,5,6), true, (117111/1000000)⟩, ⟨areaIndex (0,2,6), true, (104011/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 29, [4, 349, 334], ⟨areaIndex (0,2,4), true, (102789/250000)⟩⟩, ⟨.polynomial 57, [8, 28, 331], ⟨areaIndex (0,2,8), true, (327393/1000000)⟩⟩, ⟨.polynomial 30, [26, 351, 13], ⟨areaIndex (0,3,4), true, (416869/1000000)⟩⟩, ⟨.polynomial 31, [352, 4, 316], ⟨areaIndex (0,4,6), true, (172143/500000)⟩⟩, ⟨.polynomial 32, [343, 10, 29], ⟨areaIndex (2,3,5), true, (24427/62500)⟩⟩, ⟨.polynomial 34, [339, 7, 320], ⟨areaIndex (2,4,1), true, (496129/1000000)⟩⟩, ⟨.polynomial 36, [11, 336, 19], ⟨areaIndex (2,1,8), true, (96821/250000)⟩⟩, ⟨.polynomial 37, [338, 337, 19], ⟨areaIndex (2,7,8), true, (167761/500000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (2,7,8), true, (167761/500000)⟩, ⟨areaIndex (2,1,8), true, (96821/250000)⟩, ⟨areaIndex (2,4,1), true, (496129/1000000)⟩, ⟨areaIndex (2,3,5), true, (24427/62500)⟩, ⟨areaIndex (0,4,6), true, (172143/500000)⟩, ⟨areaIndex (0,3,4), true, (416869/1000000)⟩, ⟨areaIndex (0,2,8), true, (327393/1000000)⟩, ⟨areaIndex (0,2,4), true, (102789/250000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 2, [19, 331, 325], ⟨areaIndex (3,4,5), true, (292183/1000000)⟩⟩, ⟨.polynomial 3, [9, 356, 367, 364, 318], ⟨areaIndex (0,3,1), true, (24073/250000)⟩⟩, ⟨.polynomial 58, [10, 342, 368, 5, 314], ⟨areaIndex (0,2,5), true, (82731/500000)⟩⟩, ⟨.polynomial 59, [10, 341, 9, 346, 312], ⟨areaIndex (0,2,6), true, (104069/1000000)⟩⟩, ⟨.polynomial 39, [6, 342, 347, 5, 313], ⟨areaIndex (2,1,6), true, (62241/500000)⟩⟩, ⟨.polynomial 60, [13, 219, 368, 350, 318], ⟨areaIndex (0,3,8), true, (16181/125000)⟩⟩, ⟨.polynomial 61, [28, 220, 351, 338, 319], ⟨areaIndex (3,1,8), true, (75489/500000)⟩⟩, ⟨.polynomial 42, [12, 349, 364, 33, 325], ⟨areaIndex (3,4,7), true, (531/5000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (3,4,7), true, (531/5000)⟩, ⟨areaIndex (3,1,8), true, (75489/500000)⟩, ⟨areaIndex (0,3,8), true, (16181/125000)⟩, ⟨areaIndex (2,1,6), true, (62241/500000)⟩, ⟨areaIndex (0,2,6), true, (104069/1000000)⟩, ⟨areaIndex (0,2,5), true, (82731/500000)⟩, ⟨areaIndex (0,3,1), true, (24073/250000)⟩, ⟨areaIndex (3,4,5), true, (292183/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 62, [374, 330, 360, 10, 315], ⟨areaIndex (0,4,1), true, (23797/250000)⟩⟩, ⟨.polynomial 63, [352, 3, 347, 14, 33, 371, 328], ⟨areaIndex (4,6,8), true, (1/5)⟩⟩, ⟨.polynomial 44, [9, 21, 336, 42, 342, 367, 315], ⟨areaIndex (0,5,7), true, (107/1000)⟩⟩, ⟨.polynomial 45, [373, 35, 339, 18, 5, 354, 325], ⟨areaIndex (0,6,8), true, (32633/250000)⟩⟩, ⟨.polynomial 47, [17, 350, 16, 357, 374, 36, 328], ⟨areaIndex (3,4,6), true, (18531/100000)⟩⟩, ⟨.polynomial 64, [376, 351, 30, 358, 375, 228, 329], ⟨areaIndex (3,5,6), true, (90367/500000)⟩⟩, ⟨.polynomial 48, [377, 14, 345, 20, 3, 359, 322], ⟨areaIndex (0,3,7), true, (217793/1000000)⟩⟩, ⟨.polynomial 50, [347, 15, 33, 360, 346, 16, 323], ⟨areaIndex (3,1,7), true, (227823/1000000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (3,1,7), true, (227823/1000000)⟩, ⟨areaIndex (0,3,7), true, (217793/1000000)⟩, ⟨areaIndex (3,5,6), true, (90367/500000)⟩, ⟨areaIndex (3,4,6), true, (18531/100000)⟩, ⟨areaIndex (0,6,8), true, (32633/250000)⟩, ⟨areaIndex (0,5,7), true, (107/1000)⟩, ⟨areaIndex (4,6,8), true, (1/5)⟩, ⟨areaIndex (0,4,1), true, (23797/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 65, [42, 34, 18, 347, 38, 341, 321], ⟨areaIndex (2,5,7), true, (150281/1000000)⟩⟩, ⟨.polynomial 52, [13, 379, 364], ⟨areaIndex (0,2,3), true, (290069/1000000)⟩⟩, ⟨.polynomial 53, [14, 6, 356], ⟨areaIndex (0,2,8), true, (327601/1000000)⟩⟩, ⟨.polynomial 18, [4, 376, 11], ⟨areaIndex (0,3,4), true, (416993/1000000)⟩⟩, ⟨.polynomial 20, [367, 363, 7], ⟨areaIndex (2,3,4), true, (37131/100000)⟩⟩, ⟨.polynomial 54, [363, 4, 346], ⟨areaIndex (2,4,5), true, (336281/1000000)⟩⟩, ⟨.polynomial 23, [365, 360, 12], ⟨areaIndex (2,4,8), true, (193/500)⟩⟩, ⟨.polynomial 24, [18, 361, 44], ⟨areaIndex (2,1,8), true, (387381/1000000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (2,1,8), true, (387381/1000000)⟩, ⟨areaIndex (2,4,8), true, (193/500)⟩, ⟨areaIndex (2,4,5), true, (336281/1000000)⟩, ⟨areaIndex (2,3,4), true, (37131/100000)⟩, ⟨areaIndex (0,3,4), true, (416993/1000000)⟩, ⟨areaIndex (0,2,8), true, (327601/1000000)⟩, ⟨areaIndex (0,2,3), true, (290069/1000000)⟩, ⟨areaIndex (2,5,7), true, (150281/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 27, [3], ⟨areaIndex (2,3,1), true, (37131/100000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,8, true⟩, [344, 372, 387, 21, 378, 1, 18], ⟨areaIndex (1,6,8), true, (170089/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 7,8, true⟩, [345, 373, 388, 22, 376, 26, 224], ⟨areaIndex (6,7,8), true, (149543/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 3,4, false⟩, [345, 369, 384, 39, 7, 6], ⟨areaIndex (3,4,7), true, (106249/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [343, 0, 385, 13, 383, 360, 354], ⟨areaIndex (5,1,7), true, (137637/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [343, 16, 372, 376, 26, 392, 389], ⟨areaIndex (0,5,6), true, (9959/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [344, 17, 373, 377, 396, 28, 21], ⟨areaIndex (0,1,6), true, (23443/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,2, false⟩, [340, 21, 369, 374, 38, 12], ⟨areaIndex (0,2,6), true, (104099/1000000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (0,2,6), true, (104099/1000000)⟩, ⟨areaIndex (0,1,6), true, (23443/250000)⟩, ⟨areaIndex (0,5,6), true, (9959/50000)⟩, ⟨areaIndex (5,1,7), true, (137637/1000000)⟩, ⟨areaIndex (3,4,7), true, (106249/1000000)⟩, ⟨areaIndex (6,7,8), true, (149543/1000000)⟩, ⟨areaIndex (1,6,8), true, (170089/1000000)⟩, ⟨areaIndex (2,3,1), true, (37131/100000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 2,5, true⟩, [341, 22, 370, 375, 10, 247], ⟨areaIndex (2,5,6), true, (7321/62500)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [342, 23, 371, 376, 35, 9], ⟨areaIndex (2,1,6), true, (7781/62500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,2, false⟩, [340, 359, 365, 6, 16, 41, 31], ⟨areaIndex (0,2,7), true, (225293/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [341, 360, 366, 7, 33, 26, 390], ⟨areaIndex (0,1,7), true, (18777/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [342, 361, 367, 8, 11, 38, 376], ⟨areaIndex (2,1,7), true, (310193/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,6, false⟩, [342, 360, 21, 9, 399, 41, 6], ⟨areaIndex (0,6,7), true, (158409/1000000)⟩⟩, ⟨.polynomial 0, [6, 400, 385], ⟨areaIndex (0,2,3), true, (290099/1000000)⟩⟩, ⟨.polynomial 29, [4, 396, 381], ⟨areaIndex (0,2,4), true, (411293/1000000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (0,2,4), true, (411293/1000000)⟩, ⟨areaIndex (0,2,3), true, (290099/1000000)⟩, ⟨areaIndex (0,6,7), true, (158409/1000000)⟩, ⟨areaIndex (2,1,7), true, (310193/1000000)⟩, ⟨areaIndex (0,1,7), true, (18777/200000)⟩, ⟨areaIndex (0,2,7), true, (225293/1000000)⟩, ⟨areaIndex (2,1,6), true, (7781/62500)⟩, ⟨areaIndex (2,5,6), true, (7321/62500)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 57, [8, 28, 378], ⟨areaIndex (0,2,8), true, (327631/1000000)⟩⟩, ⟨.polynomial 30, [26, 398, 13], ⟨areaIndex (0,3,4), true, (208521/500000)⟩⟩, ⟨.polynomial 31, [399, 4, 363], ⟨areaIndex (0,4,6), true, (344409/1000000)⟩⟩, ⟨.polynomial 32, [390, 10, 29], ⟨areaIndex (2,3,5), true, (39087/100000)⟩⟩, ⟨.polynomial 34, [386, 7, 367], ⟨areaIndex (2,4,1), true, (496193/1000000)⟩⟩, ⟨.polynomial 36, [11, 383, 19], ⟨areaIndex (2,1,8), true, (77517/200000)⟩⟩, ⟨.polynomial 37, [385, 384, 19], ⟨areaIndex (2,7,8), true, (335543/1000000)⟩⟩, ⟨.polynomial 2, [19, 378, 372], ⟨areaIndex (3,4,5), true, (292249/1000000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (3,4,5), true, (292249/1000000)⟩, ⟨areaIndex (2,7,8), true, (335543/1000000)⟩, ⟨areaIndex (2,1,8), true, (77517/200000)⟩, ⟨areaIndex (2,4,1), true, (496193/1000000)⟩, ⟨areaIndex (2,3,5), true, (39087/100000)⟩, ⟨areaIndex (0,4,6), true, (344409/1000000)⟩, ⟨areaIndex (0,3,4), true, (208521/500000)⟩, ⟨areaIndex (0,2,8), true, (327631/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 3, [9, 403, 414, 411, 365], ⟨areaIndex (0,3,1), true, (6019/62500)⟩⟩, ⟨.polynomial 58, [10, 389, 415, 5, 361], ⟨areaIndex (0,2,5), true, (165501/1000000)⟩⟩, ⟨.polynomial 59, [10, 388, 9, 393, 359], ⟨areaIndex (0,2,6), true, (52061/500000)⟩⟩, ⟨.polynomial 39, [6, 389, 394, 5, 360], ⟨areaIndex (2,1,6), true, (62267/500000)⟩⟩, ⟨.polynomial 60, [13, 266, 415, 397, 365], ⟨areaIndex (0,3,8), true, (129471/1000000)⟩⟩, ⟨.polynomial 61, [28, 267, 398, 385, 366], ⟨areaIndex (3,1,8), true, (75521/500000)⟩⟩, ⟨.polynomial 42, [12, 396, 411, 33, 372], ⟨areaIndex (3,4,7), true, (6641/62500)⟩⟩, ⟨.polynomial 62, [421, 377, 407, 10, 362], ⟨areaIndex (0,4,1), true, (95199/1000000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (0,4,1), true, (95199/1000000)⟩, ⟨areaIndex (3,4,7), true, (6641/62500)⟩, ⟨areaIndex (3,1,8), true, (75521/500000)⟩, ⟨areaIndex (0,3,8), true, (129471/1000000)⟩, ⟨areaIndex (2,1,6), true, (62267/500000)⟩, ⟨areaIndex (0,2,6), true, (52061/500000)⟩, ⟨areaIndex (0,2,5), true, (165501/1000000)⟩, ⟨areaIndex (0,3,1), true, (6019/62500)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 63, [399, 3, 394, 14, 33, 418, 375], ⟨areaIndex (4,6,8), true, (200097/1000000)⟩⟩, ⟨.polynomial 44, [9, 21, 383, 42, 389, 414, 362], ⟨areaIndex (0,5,7), true, (4281/40000)⟩⟩, ⟨.polynomial 45, [420, 35, 386, 18, 5, 401, 372], ⟨areaIndex (0,6,8), true, (130591/1000000)⟩⟩, ⟨.polynomial 47, [17, 397, 16, 404, 421, 36, 375], ⟨areaIndex (3,4,6), true, (927/5000)⟩⟩, ⟨.polynomial 64, [423, 398, 30, 405, 422, 275, 376], ⟨areaIndex (3,5,6), true, (90369/500000)⟩⟩, ⟨.polynomial 48, [424, 14, 392, 20, 3, 406, 369], ⟨areaIndex (0,3,7), true, (27229/125000)⟩⟩, ⟨.polynomial 50, [394, 15, 33, 407, 393, 16, 370], ⟨areaIndex (3,1,7), true, (227867/1000000)⟩⟩, ⟨.polynomial 65, [42, 34, 18, 394, 38, 388, 368], ⟨areaIndex (2,5,7), true, (150353/1000000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (2,5,7), true, (150353/1000000)⟩, ⟨areaIndex (3,1,7), true, (227867/1000000)⟩, ⟨areaIndex (0,3,7), true, (27229/125000)⟩, ⟨areaIndex (3,5,6), true, (90369/500000)⟩, ⟨areaIndex (3,4,6), true, (927/5000)⟩, ⟨areaIndex (0,6,8), true, (130591/1000000)⟩, ⟨areaIndex (0,5,7), true, (4281/40000)⟩, ⟨areaIndex (4,6,8), true, (200097/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 52, [13, 426, 411], ⟨areaIndex (0,2,3), true, (145061/500000)⟩⟩, ⟨.polynomial 53, [14, 6, 403], ⟨areaIndex (0,2,8), true, (327713/1000000)⟩⟩, ⟨.polynomial 18, [4, 423, 11], ⟨areaIndex (0,3,4), true, (6517/15625)⟩⟩, ⟨.polynomial 20, [414, 410, 7], ⟨areaIndex (2,3,4), true, (1857/5000)⟩⟩, ⟨.polynomial 54, [410, 4, 393], ⟨areaIndex (2,4,5), true, (336353/1000000)⟩⟩, ⟨.polynomial 23, [412, 407, 12], ⟨areaIndex (2,4,8), true, (386097/1000000)⟩⟩, ⟨.polynomial 24, [18, 408, 44], ⟨areaIndex (2,1,8), true, (387623/1000000)⟩⟩, ⟨.polynomial 27, [3], ⟨areaIndex (2,3,1), true, (1857/5000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (2,3,1), true, (1857/5000)⟩, ⟨areaIndex (2,1,8), true, (387623/1000000)⟩, ⟨areaIndex (2,4,8), true, (386097/1000000)⟩, ⟨areaIndex (2,4,5), true, (336353/1000000)⟩, ⟨areaIndex (2,3,4), true, (1857/5000)⟩, ⟨areaIndex (0,3,4), true, (6517/15625)⟩, ⟨areaIndex (0,2,8), true, (327713/1000000)⟩, ⟨areaIndex (0,2,3), true, (145061/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 1,8, true⟩, [391, 419, 434, 21, 425, 1, 18], ⟨areaIndex (1,6,8), true, (42541/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 7,8, true⟩, [392, 420, 435, 22, 423, 26, 271], ⟨areaIndex (6,7,8), true, (149549/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 3,4, false⟩, [392, 416, 431, 39, 7, 6], ⟨areaIndex (3,4,7), true, (53137/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [390, 0, 432, 13, 430, 407, 401], ⟨areaIndex (5,1,7), true, (137639/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [390, 16, 419, 423, 442, 27, 20], ⟨areaIndex (0,1,6), true, (3751/40000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,2, false⟩, [386, 20, 415, 420, 37, 11], ⟨areaIndex (0,2,6), true, (52067/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,5, true⟩, [387, 21, 416, 421, 9, 293], ⟨areaIndex (2,5,6), true, (117147/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [388, 22, 417, 422, 34, 8], ⟨areaIndex (2,1,6), true, (124539/1000000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (2,1,6), true, (124539/1000000)⟩, ⟨areaIndex (2,5,6), true, (117147/1000000)⟩, ⟨areaIndex (0,2,6), true, (52067/500000)⟩, ⟨areaIndex (0,1,6), true, (3751/40000)⟩, ⟨areaIndex (5,1,7), true, (137639/1000000)⟩, ⟨areaIndex (3,4,7), true, (53137/500000)⟩, ⟨areaIndex (6,7,8), true, (149549/1000000)⟩, ⟨areaIndex (1,6,8), true, (42541/250000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 0,2, false⟩, [386, 405, 411, 5, 15, 40, 30], ⟨areaIndex (0,2,7), true, (4507/20000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [387, 406, 412, 6, 32, 25, 436], ⟨areaIndex (0,1,7), true, (93889/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [388, 407, 413, 7, 10, 37, 422], ⟨areaIndex (2,1,7), true, (155109/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,6, false⟩, [388, 406, 20, 8, 445, 40, 6], ⟨areaIndex (0,6,7), true, (79227/500000)⟩⟩, ⟨.polynomial 0, [6, 446, 431], ⟨areaIndex (0,2,3), true, (145067/500000)⟩⟩, ⟨.polynomial 29, [4, 442, 427], ⟨areaIndex (0,2,4), true, (8227/20000)⟩⟩, ⟨.polynomial 57, [8, 27, 424], ⟨areaIndex (0,2,8), true, (13109/40000)⟩⟩, ⟨.polynomial 30, [25, 444, 12], ⟨areaIndex (0,3,4), true, (208553/500000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (0,3,4), true, (208553/500000)⟩, ⟨areaIndex (0,2,8), true, (13109/40000)⟩, ⟨areaIndex (0,2,4), true, (8227/20000)⟩, ⟨areaIndex (0,2,3), true, (145067/500000)⟩, ⟨areaIndex (0,6,7), true, (79227/500000)⟩, ⟨areaIndex (2,1,7), true, (155109/500000)⟩, ⟨areaIndex (0,1,7), true, (93889/1000000)⟩, ⟨areaIndex (0,2,7), true, (4507/20000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 31, [445, 4, 409], ⟨areaIndex (0,4,6), true, (172227/500000)⟩⟩, ⟨.polynomial 32, [436, 10, 28], ⟨areaIndex (2,3,5), true, (78177/200000)⟩⟩, ⟨.polynomial 34, [432, 7, 413], ⟨areaIndex (2,4,1), true, (248109/500000)⟩⟩, ⟨.polynomial 36, [11, 429, 18], ⟨areaIndex (2,1,8), true, (387703/1000000)⟩⟩, ⟨.polynomial 37, [431, 430, 18], ⟨areaIndex (2,7,8), true, (335549/1000000)⟩⟩, ⟨.polynomial 2, [18, 424, 418], ⟨areaIndex (3,4,5), true, (146137/500000)⟩⟩, ⟨.polynomial 3, [9, 449, 460, 457, 411], ⟨areaIndex (0,3,1), true, (96309/1000000)⟩⟩, ⟨.polynomial 58, [10, 435, 461, 5, 407], ⟨areaIndex (0,2,5), true, (41379/250000)⟩⟩]
def state49 : List Endpoint := [⟨areaIndex (0,2,5), true, (41379/250000)⟩, ⟨areaIndex (0,3,1), true, (96309/1000000)⟩, ⟨areaIndex (3,4,5), true, (146137/500000)⟩, ⟨areaIndex (2,7,8), true, (335549/1000000)⟩, ⟨areaIndex (2,1,8), true, (387703/1000000)⟩, ⟨areaIndex (2,4,1), true, (248109/500000)⟩, ⟨areaIndex (2,3,5), true, (78177/200000)⟩, ⟨areaIndex (0,4,6), true, (172227/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 59, [10, 434, 9, 439, 405], ⟨areaIndex (0,2,6), true, (6509/62500)⟩⟩, ⟨.polynomial 39, [6, 435, 440, 5, 406], ⟨areaIndex (2,1,6), true, (62277/500000)⟩⟩, ⟨.polynomial 60, [13, 312, 461, 443, 411], ⟨areaIndex (0,3,8), true, (129481/1000000)⟩⟩, ⟨.polynomial 61, [27, 313, 444, 431, 412], ⟨areaIndex (3,1,8), true, (30213/200000)⟩⟩, ⟨.polynomial 42, [12, 442, 457, 32, 418], ⟨areaIndex (3,4,7), true, (26569/250000)⟩⟩, ⟨.polynomial 62, [467, 423, 453, 10, 408], ⟨areaIndex (0,4,1), true, (95203/1000000)⟩⟩, ⟨.polynomial 63, [445, 3, 440, 14, 32, 464, 421], ⟨areaIndex (4,6,8), true, (100067/500000)⟩⟩, ⟨.polynomial 44, [9, 21, 429, 41, 435, 460, 408], ⟨areaIndex (0,5,7), true, (21407/200000)⟩⟩]
def state50 : List Endpoint := [⟨areaIndex (0,5,7), true, (21407/200000)⟩, ⟨areaIndex (4,6,8), true, (100067/500000)⟩, ⟨areaIndex (0,4,1), true, (95203/1000000)⟩, ⟨areaIndex (3,4,7), true, (26569/250000)⟩, ⟨areaIndex (3,1,8), true, (30213/200000)⟩, ⟨areaIndex (0,3,8), true, (129481/1000000)⟩, ⟨areaIndex (2,1,6), true, (62277/500000)⟩, ⟨areaIndex (0,2,6), true, (6509/62500)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 45, [466, 34, 432, 18, 5, 447, 418], ⟨areaIndex (0,6,8), true, (65307/500000)⟩⟩, ⟨.polynomial 47, [17, 443, 16, 450, 467, 35, 421], ⟨areaIndex (3,4,6), true, (185433/1000000)⟩⟩, ⟨.polynomial 48, [469, 13, 437, 19, 2, 451, 414], ⟨areaIndex (0,3,7), true, (217847/1000000)⟩⟩, ⟨.polynomial 50, [439, 14, 31, 452, 438, 15, 415], ⟨areaIndex (3,1,7), true, (56971/250000)⟩⟩, ⟨.polynomial 51, [17, 470, 6, 455, 474, 2, 426], ⟨areaIndex (3,1,6), true, (52353/500000)⟩⟩, ⟨.polynomial 65, [41, 33, 18, 440, 37, 434, 414], ⟨areaIndex (2,5,7), true, (7519/50000)⟩⟩, ⟨.polynomial 52, [13, 472, 457], ⟨areaIndex (0,2,3), true, (9067/31250)⟩⟩, ⟨.polynomial 53, [14, 6, 449], ⟨areaIndex (0,2,8), true, (163879/500000)⟩⟩]
def state51 : List Endpoint := [⟨areaIndex (0,2,8), true, (163879/500000)⟩, ⟨areaIndex (0,2,3), true, (9067/31250)⟩, ⟨areaIndex (2,5,7), true, (7519/50000)⟩, ⟨areaIndex (3,1,6), true, (52353/500000)⟩, ⟨areaIndex (3,1,7), true, (56971/250000)⟩, ⟨areaIndex (0,3,7), true, (217847/1000000)⟩, ⟨areaIndex (3,4,6), true, (185433/1000000)⟩, ⟨areaIndex (0,6,8), true, (65307/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 18, [5, 469, 11], ⟨areaIndex (0,3,4), true, (417123/1000000)⟩⟩, ⟨.polynomial 20, [460, 456, 7], ⟨areaIndex (2,3,4), true, (371433/1000000)⟩⟩, ⟨.polynomial 23, [457, 452, 11], ⟨areaIndex (2,4,8), true, (193067/500000)⟩⟩, ⟨.polynomial 24, [17, 453, 42], ⟨areaIndex (2,1,8), true, (193859/500000)⟩⟩, ⟨.polynomial 27, [2], ⟨areaIndex (2,3,1), true, (371433/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,8, true⟩, [436, 464, 479, 20, 470, 1, 17], ⟨areaIndex (1,6,8), true, (10637/62500)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 7,8, true⟩, [437, 465, 480, 21, 468, 25, 316], ⟨areaIndex (6,7,8), true, (9347/62500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 3,4, false⟩, [437, 461, 476, 38, 6, 5], ⟨areaIndex (3,4,7), true, (106283/1000000)⟩⟩]
def state52 : List Endpoint := [⟨areaIndex (3,4,7), true, (106283/1000000)⟩, ⟨areaIndex (6,7,8), true, (9347/62500)⟩, ⟨areaIndex (1,6,8), true, (10637/62500)⟩, ⟨areaIndex (2,3,1), true, (371433/1000000)⟩, ⟨areaIndex (2,1,8), true, (193859/500000)⟩, ⟨areaIndex (2,4,8), true, (193067/500000)⟩, ⟨areaIndex (2,3,4), true, (371433/1000000)⟩, ⟨areaIndex (0,3,4), true, (417123/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [434, 14, 463, 467, 486, 25, 18], ⟨areaIndex (0,1,6), true, (5861/62500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,7, true⟩, [433, 12, 23, 468, 11, 452, 45], ⟨areaIndex (5,6,7), true, (108393/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,2, false⟩, [431, 19, 460, 465, 36, 10], ⟨areaIndex (0,2,6), true, (26037/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [432, 20, 461, 466, 32, 7], ⟨areaIndex (2,1,6), true, (31139/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,2, false⟩, [430, 449, 455, 4, 13, 38, 28], ⟨areaIndex (0,2,7), true, (225373/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [431, 450, 456, 5, 30, 23, 480], ⟨areaIndex (0,1,7), true, (9389/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [432, 451, 457, 6, 9, 35, 466], ⟨areaIndex (2,1,7), true, (77557/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,6, false⟩, [432, 450, 19, 7, 489, 38, 6], ⟨areaIndex (0,6,7), true, (15847/100000)⟩⟩]
def state53 : List Endpoint := [⟨areaIndex (0,6,7), true, (15847/100000)⟩, ⟨areaIndex (2,1,7), true, (77557/250000)⟩, ⟨areaIndex (0,1,7), true, (9389/100000)⟩, ⟨areaIndex (0,2,7), true, (225373/1000000)⟩, ⟨areaIndex (2,1,6), true, (31139/250000)⟩, ⟨areaIndex (0,2,6), true, (26037/250000)⟩, ⟨areaIndex (5,6,7), true, (108393/1000000)⟩, ⟨areaIndex (0,1,6), true, (5861/62500)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 0, [5, 490, 475], ⟨areaIndex (0,2,3), true, (72537/250000)⟩⟩, ⟨.polynomial 29, [4, 486, 471], ⟨areaIndex (0,2,4), true, (411373/1000000)⟩⟩, ⟨.polynomial 57, [7, 25, 468], ⟨areaIndex (0,2,8), true, (163881/500000)⟩⟩, ⟨.polynomial 30, [24, 488, 11], ⟨areaIndex (0,3,4), true, (41713/100000)⟩⟩, ⟨.polynomial 31, [489, 4, 453], ⟨areaIndex (0,4,6), true, (34447/100000)⟩⟩, ⟨.polynomial 34, [475, 6, 456], ⟨areaIndex (2,4,1), true, (124057/250000)⟩⟩, ⟨.polynomial 36, [10, 472, 16], ⟨areaIndex (2,1,8), true, (96937/250000)⟩⟩, ⟨.polynomial 37, [474, 473, 16], ⟨areaIndex (2,7,8), true, (5243/15625)⟩⟩]
def state54 : List Endpoint := [⟨areaIndex (2,7,8), true, (5243/15625)⟩, ⟨areaIndex (2,1,8), true, (96937/250000)⟩, ⟨areaIndex (2,4,1), true, (124057/250000)⟩, ⟨areaIndex (0,4,6), true, (34447/100000)⟩, ⟨areaIndex (0,3,4), true, (41713/100000)⟩, ⟨areaIndex (0,2,8), true, (163881/500000)⟩, ⟨areaIndex (0,2,4), true, (411373/1000000)⟩, ⟨areaIndex (0,2,3), true, (72537/250000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 2, [16, 467, 461], ⟨areaIndex (3,4,5), true, (292283/1000000)⟩⟩, ⟨.polynomial 66, [462, 458, 15], ⟨areaIndex (4,5,6), true, (294393/1000000)⟩⟩, ⟨.polynomial 3, [9, 493, 504, 501, 455], ⟨areaIndex (0,3,1), true, (96311/1000000)⟩⟩, ⟨.polynomial 59, [9, 477, 8, 482, 448], ⟨areaIndex (0,2,6), true, (13019/125000)⟩⟩, ⟨.polynomial 39, [6, 478, 483, 5, 449], ⟨areaIndex (2,1,6), true, (62281/500000)⟩⟩, ⟨.polynomial 60, [12, 355, 504, 486, 454], ⟨areaIndex (0,3,8), true, (32371/250000)⟩⟩, ⟨.polynomial 42, [10, 484, 499, 28, 460], ⟨areaIndex (3,4,7), true, (26571/250000)⟩⟩, ⟨.polynomial 62, [509, 465, 495, 9, 450], ⟨areaIndex (0,4,1), true, (23801/250000)⟩⟩]
def state55 : List Endpoint := [⟨areaIndex (0,4,1), true, (23801/250000)⟩, ⟨areaIndex (3,4,7), true, (26571/250000)⟩, ⟨areaIndex (0,3,8), true, (32371/250000)⟩, ⟨areaIndex (2,1,6), true, (62281/500000)⟩, ⟨areaIndex (0,2,6), true, (13019/125000)⟩, ⟨areaIndex (0,3,1), true, (96311/1000000)⟩, ⟨areaIndex (4,5,6), true, (294393/1000000)⟩, ⟨areaIndex (3,4,5), true, (292283/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 63, [487, 2, 482, 12, 29, 506, 463], ⟨areaIndex (4,6,8), true, (50037/250000)⟩⟩, ⟨.polynomial 44, [8, 19, 471, 38, 477, 502, 450], ⟨areaIndex (0,5,7), true, (53519/500000)⟩⟩, ⟨.polynomial 45, [508, 31, 474, 16, 4, 489, 460], ⟨areaIndex (0,6,8), true, (130623/1000000)⟩⟩, ⟨.polynomial 47, [15, 485, 14, 492, 509, 32, 463], ⟨areaIndex (3,4,6), true, (37089/200000)⟩⟩, ⟨.polynomial 48, [511, 12, 479, 17, 2, 493, 456], ⟨areaIndex (0,3,7), true, (217853/1000000)⟩⟩, ⟨.polynomial 49, [511, 13, 21, 494, 0, 487, 465], ⟨areaIndex (3,6,7), true, (115021/1000000)⟩⟩, ⟨.polynomial 51, [16, 512, 6, 497, 516, 2, 468], ⟨areaIndex (3,1,6), true, (104709/1000000)⟩⟩, ⟨.polynomial 65, [37, 75, 17, 482, 34, 476, 456], ⟨areaIndex (2,5,7), true, (15039/100000)⟩⟩]
def state56 : List Endpoint := [⟨areaIndex (2,5,7), true, (15039/100000)⟩, ⟨areaIndex (3,1,6), true, (104709/1000000)⟩, ⟨areaIndex (3,6,7), true, (115021/1000000)⟩, ⟨areaIndex (0,3,7), true, (217853/1000000)⟩, ⟨areaIndex (3,4,6), true, (37089/200000)⟩, ⟨areaIndex (0,6,8), true, (130623/1000000)⟩, ⟨areaIndex (0,5,7), true, (53519/500000)⟩, ⟨areaIndex (4,6,8), true, (50037/250000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 52, [12, 514, 499], ⟨areaIndex (0,2,3), true, (36269/125000)⟩⟩, ⟨.polynomial 53, [13, 6, 491], ⟨areaIndex (0,2,8), true, (13111/40000)⟩⟩, ⟨.polynomial 18, [5, 511, 11], ⟨areaIndex (0,3,4), true, (417137/1000000)⟩⟩, ⟨.polynomial 20, [502, 498, 7], ⟨areaIndex (2,3,4), true, (74289/200000)⟩⟩, ⟨.polynomial 22, [503, 495, 6], ⟨areaIndex (2,3,7), true, (301021/1000000)⟩⟩, ⟨.polynomial 54, [499, 5, 482], ⟨areaIndex (2,4,5), true, (33639/100000)⟩⟩, ⟨.polynomial 23, [501, 496, 13], ⟨areaIndex (2,4,8), true, (96537/250000)⟩⟩, ⟨.polynomial 67, [16, 490, 484], ⟨areaIndex (3,4,5), true, (73071/250000)⟩⟩]
def state57 : List Endpoint := [⟨areaIndex (3,4,5), true, (73071/250000)⟩, ⟨areaIndex (2,4,8), true, (96537/250000)⟩, ⟨areaIndex (2,4,5), true, (33639/100000)⟩, ⟨areaIndex (2,3,7), true, (301021/1000000)⟩, ⟨areaIndex (2,3,4), true, (74289/200000)⟩, ⟨areaIndex (0,3,4), true, (417137/1000000)⟩, ⟨areaIndex (0,2,8), true, (13111/40000)⟩, ⟨areaIndex (0,2,3), true, (36269/125000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 68, [0], ⟨areaIndex (3,5,1), false, (176929/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 3,4, false⟩, [479, 503, 518, 36, 6, 5], ⟨areaIndex (3,4,7), true, (106287/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [477, 0, 519, 13, 517, 494, 488], ⟨areaIndex (5,1,7), true, (3441/25000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [477, 15, 506, 510, 529, 24, 19], ⟨areaIndex (0,1,6), true, (93777/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,7, true⟩, [476, 13, 23, 511, 12, 495, 1], ⟨areaIndex (5,6,7), true, (21679/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,5, true⟩, [474, 20, 503, 508, 7, 380], ⟨areaIndex (2,5,6), true, (3661/31250)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [472, 491, 497, 4, 27, 22, 521], ⟨areaIndex (0,1,7), true, (93891/1000000)⟩⟩]
def state58 : List Endpoint := [⟨areaIndex (0,1,7), true, (93891/1000000)⟩, ⟨areaIndex (2,5,6), true, (3661/31250)⟩, ⟨areaIndex (5,6,7), true, (21679/200000)⟩, ⟨areaIndex (0,1,6), true, (93777/1000000)⟩, ⟨areaIndex (5,1,7), true, (3441/25000)⟩, ⟨areaIndex (3,4,7), true, (106287/1000000)⟩, ⟨areaIndex (3,5,1), false, (176929/250000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-36269/125000),[])]
def factor1 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-13111/40000),[])]
def factor2 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-74289/200000),[])]
def factor7 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-96537/250000),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [((176929/250000),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor10 : Polynomial := [(-1,[4, 5]), (1,[2, 5]), (-1,[2]), ((176929/250000),[])]
def factor11 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-50037/250000),[])]
def factor15 : Polynomial := [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), ((705607/1000000),[]), (1,[3, 6])]
def factor16 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93777/1000000),[])]
def factor17 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-104709/1000000),[])]
def factor18 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-3661/31250),[])]
def factor19 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-301021/1000000),[])]
def factor20 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-93891/1000000),[])]
def factor21 : Polynomial := [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3]), ((194791/500000),[])]
def factor22 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-15039/100000),[])]
def factor23 : Polynomial := [(1,[6, 9]), (-1,[6]), (-1,[4, 9]), (-1,[7, 8]), (1,[4, 7]), (1,[8]), ((-21679/200000),[])]
def factor24 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor25 : Polynomial := [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6]), ((-93/1000),[])]
def factor26 : Polynomial := [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor27 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor28 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor29 : Polynomial := [(-1,[8, 11]), (1,[1, 11]), (1,[9, 10]), (-1,[1, 9]), ((-5243/15625),[])]
def factor30 : Polynomial := [(1,[5]),(-1,[3])]
def factor31 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[4]),(-1,[3])]
def factor37 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
namespace CoordinateRelation38
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation38
def factor38 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation39
def rel : Relation := Relation.quad (3,8,4,5) [7] false
end CoordinateRelation39
def factor39 : Polynomial := [((551/1000),[]), (-1,[2]), (-1,[3, 4]), (-1,[11]), (1,[2, 11]), (1,[3, 10])]
namespace CoordinateRelation40
def terms : SignedPoly := earSupportTerms (0,2,3,7,5) true (193794241/100000000)
end CoordinateRelation40
def factor40 : Polynomial := [((-69/100),[4, 9]), ((-124794241/100000000),[0, 4]), ((69/100),[8]), ((124794241/100000000),[0, 8]), ((-193794241/100000000),[1]), ((193794241/100000000),[1, 9])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state58, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨areaIndex (0,2,3), true, (36269/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((36269/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,2,8), true, (13111/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((13111/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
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
  · have he := hb (⟨areaIndex (0,5,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,4), true, (74289/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((74289/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,4,8), true, (96537/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((96537/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,5), true, (73071/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((73071/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,5,1), false, (176929/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((176929/250000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,6,8), true, (50037/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((50037/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,5,6), true, (294393/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)
    change (((294393/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,6), true, (93777/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((93777/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,1,6), true, (104709/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((104709/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,6), true, (3661/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((3661/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,7), true, (301021/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((301021/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,7), true, (93891/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((93891/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,7), false, (194791/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,7)) ≤ (((194791/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,7), true, (15039/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((15039/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,6,7), true, (21679/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)
    change (((21679/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,3,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,5,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,4,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,7,8), true, (5243/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,8) false hs (by decide) (by decide +kernel)
    change (((5243/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,8)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation38.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation38.rel.index facts true).getD [] = (CoordinateRelation38.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation38.rel.terms) hs (by decide +kernel) hr
    unfold factor38
    norm_num [CoordinateRelation38.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,8,4,5) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation39.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation39.rel.index facts true).getD [] = (CoordinateRelation39.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation39.rel.terms) hs (by decide +kernel) hr
    unfold factor39
    norm_num [CoordinateRelation39.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := ear_support_clause hs 0 2 3 7 5 true (2693/5000) (2743/5000) (3049/10000) (193794241/100000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (0,2,3) true (2693/5000) (36269/125000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (0,2,3), true, (36269/125000)⟩) (by decide +kernel)))
      (square_floor hs (2,3,7) true (2743/5000) (301021/1000000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (2,3,7), true, (301021/1000000)⟩) (by decide +kernel)))
      (square_floor hs (3,7,5) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (3,7,5), true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation40.terms) hs (by decide +kernel) hr
    have hU := hb (⟨areaIndex (0,2,5), false, (69/100)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,2,5)) ≤ (((69/100):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds false (Bracket.eval W (0,5,7)) :=
      Bracket.read_sound (b := (0,5,7)) (sg := false) hs (by decide +kernel)
    have hy : 0 ≤ sgArea false (Bracket.eval W (0,5,7)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor40
    norm_num [CoordinateRelation40.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]

def terminalBox : Box := [((249043/500000),(126617/250000)), ((106077/500000),(110897/500000)), ((785047/1000000),(794687/1000000)), ((639729/1000000),(753749/1000000)), ((639729/1000000),(753749/1000000)), ((358343/500000),(104403/125000)), ((420987/1000000),(253359/500000)), ((33933/250000),(114213/500000)), ((25059/40000),(220/251)), ((481047/1000000),(74633/100000)), ((843019/1000000),1), ((33933/250000),(400153/1000000)), ((106077/500000),(49561/100000)), ((425063/500000),1)]

def box0 : Box := [((192667/500000),(31657/55000)), ((189347/1000000),(46549/125000)), ((78451/125000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((63507/100000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((569467/1000000),1), ((31/251),(31657/55000)), ((189347/1000000),(31657/55000)), ((11561/20000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(192667/500000)⟩, ⟨0,1,false,(46549/125000)⟩, ⟨0,2,true,(78451/125000)⟩, ⟨1,10,true,(569467/1000000)⟩, ⟨2,1,true,(189347/1000000)⟩, ⟨2,5,true,(63507/100000)⟩, ⟨3,13,true,(11561/20000)⟩, ⟨4,12,true,(189347/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((192667/500000),(31657/55000)), ((189347/1000000),(46549/125000)), ((78451/125000),(21863/25000)), ((611683/1000000),(220/251)), ((23343/55000),(189643/250000)), ((63507/100000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((395607/500000),1), ((67671/500000),(400153/1000000)), ((189347/1000000),(31657/55000)), ((11561/20000),1)]
def cutGroup1 : List Cut := [⟨5,11,true,(67671/500000)⟩, ⟨6,3,true,(540561/1000000)⟩, ⟨7,3,true,(611683/1000000)⟩, ⟨7,10,true,(377541/500000)⟩, ⟨7,11,false,(400153/1000000)⟩, ⟨8,2,false,(21863/25000)⟩, ⟨8,10,true,(395607/500000)⟩, ⟨9,4,false,(189643/250000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((192667/500000),(31657/55000)), ((189347/1000000),(46549/125000)), ((78451/125000),(21863/25000)), ((611683/1000000),(220/251)), ((44419/100000),(753749/1000000)), ((63507/100000),(104403/125000)), ((31/251),(729951/1000000)), ((33933/250000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((395607/500000),1), ((67671/500000),(400153/1000000)), ((189347/1000000),(249453/500000)), ((425063/500000),1)]
def cutGroup2 : List Cut := [⟨10,4,false,(753749/1000000)⟩, ⟨11,13,true,(44663/62500)⟩, ⟨12,4,true,(44419/100000)⟩, ⟨12,5,false,(104403/125000)⟩, ⟨12,12,false,(249453/500000)⟩, ⟨12,13,true,(425063/500000)⟩, ⟨13,7,true,(33933/250000)⟩, ⟨14,6,false,(729951/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((192667/500000),(31657/55000)), ((189347/1000000),(46549/125000)), ((78451/125000),(21863/25000)), ((611683/1000000),(220/251)), ((44419/100000),(753749/1000000)), ((63507/100000),(104403/125000)), ((341089/1000000),(151759/250000)), ((33933/250000),(258207/500000)), ((64543/250000),(220/251)), ((87867/200000),(220/251)), ((395607/500000),1), ((67671/500000),(400153/1000000)), ((189347/1000000),(249453/500000)), ((425063/500000),1)]
def cutGroup3 : List Cut := [⟨15,7,false,(798341/1000000)⟩, ⟨16,6,true,(52111/250000)⟩, ⟨17,6,false,(151759/250000)⟩, ⟨17,7,false,(258207/500000)⟩, ⟨18,6,true,(341089/1000000)⟩, ⟨19,9,true,(87867/200000)⟩, ⟨20,8,true,(208697/1000000)⟩, ⟨21,8,true,(64543/250000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((79373/200000),(31657/55000)), ((189347/1000000),(46549/125000)), ((32889/50000),(21863/25000)), ((611683/1000000),(220/251)), ((44419/100000),(753749/1000000)), ((63507/100000),(104403/125000)), ((341089/1000000),(253359/500000)), ((33933/250000),(30593/125000)), ((499463/1000000),(220/251)), ((87867/200000),(74633/100000)), ((395607/500000),1), ((67671/500000),(400153/1000000)), ((189347/1000000),(249453/500000)), ((425063/500000),1)]
def cutGroup4 : List Cut := [⟨22,8,true,(225849/500000)⟩, ⟨23,8,true,(499463/1000000)⟩, ⟨24,9,false,(778397/1000000)⟩, ⟨25,0,true,(79373/200000)⟩, ⟨25,2,true,(32889/50000)⟩, ⟨25,6,false,(253359/500000)⟩, ⟨25,7,false,(30593/125000)⟩, ⟨26,9,false,(74633/100000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((79373/200000),(31657/55000)), ((189347/1000000),(290787/1000000)), ((32889/50000),(21863/25000)), ((639729/1000000),(104403/125000)), ((44419/100000),(753749/1000000)), ((639729/1000000),(104403/125000)), ((420987/1000000),(253359/500000)), ((33933/250000),(114213/500000)), ((591371/1000000),(220/251)), ((481047/1000000),(74633/100000)), ((395607/500000),1), ((67671/500000),(400153/1000000)), ((189347/1000000),(249453/500000)), ((425063/500000),1)]
def cutGroup5 : List Cut := [⟨27,8,true,(591371/1000000)⟩, ⟨28,1,false,(290787/1000000)⟩, ⟨28,3,true,(639729/1000000)⟩, ⟨28,6,true,(420987/1000000)⟩, ⟨28,7,false,(114213/500000)⟩, ⟨29,9,true,(481047/1000000)⟩, ⟨30,3,false,(104403/125000)⟩, ⟨30,5,true,(639729/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((79373/200000),(515403/1000000)), ((106077/500000),(290787/1000000)), ((32889/50000),(867047/1000000)), ((639729/1000000),(104403/125000)), ((223743/500000),(753749/1000000)), ((358343/500000),(104403/125000)), ((420987/1000000),(253359/500000)), ((33933/250000),(114213/500000)), ((591371/1000000),(220/251)), ((481047/1000000),(74633/100000)), ((395607/500000),1), ((33933/250000),(400153/1000000)), ((106077/500000),(49561/100000)), ((425063/500000),1)]
def cutGroup6 : List Cut := [⟨31,11,true,(33933/250000)⟩, ⟨32,2,false,(867047/1000000)⟩, ⟨33,4,true,(223743/500000)⟩, ⟨33,12,false,(49561/100000)⟩, ⟨34,12,true,(106077/500000)⟩, ⟨35,0,false,(515403/1000000)⟩, ⟨35,1,true,(106077/500000)⟩, ⟨35,5,true,(358343/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((249043/500000),(126617/250000)), ((106077/500000),(290787/1000000)), ((32889/50000),(794687/1000000)), ((639729/1000000),(753749/1000000)), ((639729/1000000),(753749/1000000)), ((358343/500000),(104403/125000)), ((420987/1000000),(253359/500000)), ((33933/250000),(114213/500000)), ((25059/40000),(220/251)), ((481047/1000000),(74633/100000)), ((843019/1000000),1), ((33933/250000),(400153/1000000)), ((106077/500000),(49561/100000)), ((425063/500000),1)]
def cutGroup7 : List Cut := [⟨36,3,false,(753749/1000000)⟩, ⟨36,4,true,(639729/1000000)⟩, ⟨37,0,false,(126617/250000)⟩, ⟨38,10,true,(103973/125000)⟩, ⟨39,2,false,(794687/1000000)⟩, ⟨39,10,true,(843019/1000000)⟩, ⟨40,8,true,(25059/40000)⟩, ⟨0,0,true,(249043/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def cutGroup8 : List Cut := [⟨0,1,false,(110897/500000)⟩, ⟨0,2,true,(785047/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state58, e.Holds (areaVars W)) :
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
  have hbox := refineBox_sound hbox hf cutCheck7
  have hbox := refineBox_sound hbox hf cutCheck8
  exact hbox

theorem coordinate_false (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state58, e.Holds (areaVars W)) : False := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hs hb
  exact factor2.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor2 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds false (Bracket.eval W (0,3,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7))) : False := by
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
  exact coordinate_false p hs hstate58

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_EF.Rpmmmm
