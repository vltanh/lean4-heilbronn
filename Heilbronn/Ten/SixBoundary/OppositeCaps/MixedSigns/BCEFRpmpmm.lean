module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCEF
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal

/-! The scalar contradiction of the BC/EF route rpmpmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_EF.Rpmpmm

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

def facts : List SFact := [Bracket.fact (2,4,6) false, Bracket.fact (7,9,4) false, Bracket.fact (6,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,9,3) true, Bracket.fact (7,9,2) true, Bracket.fact (7,9,0) true, Bracket.fact (6,9,2) true, Bracket.fact (6,9,0) true, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,1) true, Bracket.fact (6,8,5) true, Bracket.fact (6,8,0) true, Bracket.fact (4,6,1) false, Bracket.fact (4,6,0) false, Bracket.fact (7,2,1) false, Bracket.fact (7,0,3) true, Bracket.fact (5,6,3) true, Bracket.fact (7,0,5) false, Bracket.fact (2,7,4) false, Bracket.fact (6,0,5) false, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) false, Bracket.fact (0,4,7) true, Bracket.fact (2,6,8) false, Bracket.fact (3,5,7) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds false (Bracket.eval W (0,3,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (2,6,8) false :: Bracket.fact (3,5,7) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) false hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) false hBPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, base_holds p hc⟩⟩⟩⟩⟩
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
    have hout : ¬ InTriangle (W 3) (W 0) (W 7) (W 5) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 2 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 2).le) (p.vertex_edge_nonneg 2 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 7 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,3)) (sg := true) ht4 (by decide)) (Bracket.read_sound (b := (5,0,3)) (sg := true) ht4 (by decide))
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
  have hf11 : SFact.Holds W (Bracket.fact (7,8,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        ((hQ 0)) (p.vertex_edge_nonneg 0 3) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,0)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (4,7,0)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (7,8,0) false
    exact h
  let tb12 := (Bracket.fact (7,8,0) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (7,8,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hQ 1)) (p.vertex_edge_nonneg 1 3) (p.vertex_edge_nonneg 1 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,2)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (4,7,2)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (7,8,2) false
    exact h
  let tb13 := (Bracket.fact (7,8,2) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (6,9,0) true) := by
    have hout : ¬ InTriangle (W 0) (W 9) (W 6) (W 5) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 6) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,5,0)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (5,9,0)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (6,9,0) true
    change 0 < sarea (W 6) (W 9) (W 0)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb14 := (Bracket.fact (6,9,0) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (6,9,2) true) := by
    have hout : ¬ InTriangle (W 2) (W 9) (W 6) (W 5) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 1 (j := 1) (k := 5) (by decide) (by decide)) ((hP 1).le) (p.vertex_edge_nonneg 1 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 6 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,5,2)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (5,9,2)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (6,9,2) true
    change 0 < sarea (W 6) (W 9) (W 2)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb15 := (Bracket.fact (6,9,2) true) :: tb14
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
  have hf16 : SFact.Holds W (Bracket.fact (7,9,2) true) := by
    have hout : ¬ InTriangle (W 2) (W 9) (W 7) (W 5) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 1 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 1).le) (p.vertex_edge_nonneg 1 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 7 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,2)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (5,9,2)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (7,9,2) true
    change 0 < sarea (W 7) (W 9) (W 2)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb17 := (Bracket.fact (7,9,2) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (7,9,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 9) (W 7) (W 5) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 2 (j := 1) (k := 4) (by decide) (by decide)) ((hQ 2).le) (p.vertex_edge_nonneg 2 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 7 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,3)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (5,9,3)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (7,9,3) true
    change 0 < sarea (W 7) (W 9) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb18 := (Bracket.fact (7,9,3) true) :: tb17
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

def seeds : List Endpoint := [⟨areaIndex (4,8,9), false, (1990252117/2772044000)⟩, ⟨areaIndex (4,1,8), false, (189/251)⟩, ⟨areaIndex (4,5,1), false, (31657/55000)⟩, ⟨areaIndex (3,4,1), false, (220/251)⟩, ⟨areaIndex (3,4,5), false, (31657/55000)⟩, ⟨areaIndex (2,1,8), false, (2908323117/3465055000)⟩, ⟨areaIndex (2,5,8), false, (2908323117/3465055000)⟩, ⟨areaIndex (2,4,8), false, (41580/63001)⟩, ⟨areaIndex (2,4,1), false, (220/251)⟩, ⟨areaIndex (2,4,5), false, (69/100)⟩, ⟨areaIndex (2,3,1), false, (41580/63001)⟩, ⟨areaIndex (2,3,5), false, (189/251)⟩, ⟨areaIndex (2,3,4), false, (41580/63001)⟩, ⟨areaIndex (0,4,1), false, (189/251)⟩, ⟨areaIndex (0,4,5), false, (69/100)⟩, ⟨areaIndex (0,3,1), false, (41580/63001)⟩, ⟨areaIndex (0,3,4), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,2,8), false, (31657/55000)⟩, ⟨areaIndex (0,2,4), false, (69/100)⟩, ⟨areaIndex (0,2,3), false, (5983173/13805000)⟩, ⟨areaIndex (5,8,9), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (5,1,7), true, (93/1000)⟩, ⟨areaIndex (4,7,9), true, (93/1000)⟩, ⟨areaIndex (4,7,8), true, (93/1000)⟩, ⟨areaIndex (4,6,7), true, (93/1000)⟩, ⟨areaIndex (4,1,9), true, (93/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,9), true, (93/1000)⟩, ⟨areaIndex (4,5,8), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,1), true, (31/251)⟩, ⟨areaIndex (3,8,9), true, (93/1000)⟩, ⟨areaIndex (3,7,8), true, (93/1000)⟩, ⟨areaIndex (3,6,8), true, (93/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,8), true, (93/1000)⟩, ⟨areaIndex (3,5,7), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,7), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,5), true, (279/1000)⟩, ⟨areaIndex (2,8,9), true, (279/1000)⟩, ⟨areaIndex (2,7,8), true, (279/1000)⟩, ⟨areaIndex (2,6,9), true, (93/1000)⟩, ⟨areaIndex (2,6,8), true, (93/1000)⟩, ⟨areaIndex (2,6,7), true, (93/1000)⟩, ⟨areaIndex (2,5,9), true, (93/1000)⟩, ⟨areaIndex (2,5,1), true, (190743992899/759275000000)⟩, ⟨areaIndex (2,4,9), true, (279/1000)⟩, ⟨areaIndex (2,4,8), true, (279/1000)⟩, ⟨areaIndex (2,4,7), true, (93/1000)⟩, ⟨areaIndex (2,4,6), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (23343/55000)⟩, ⟨areaIndex (2,3,9), true, (279/1000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,7), true, (279/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (2,3,1), true, (279/1000)⟩, ⟨areaIndex (2,3,5), true, (279/1000)⟩, ⟨areaIndex (2,3,4), true, (279/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,5,9), true, (93/1000)⟩, ⟨areaIndex (0,4,9), true, (279/1000)⟩, ⟨areaIndex (0,4,8), true, (93/1000)⟩, ⟨areaIndex (0,4,7), true, (93/1000)⟩, ⟨areaIndex (0,4,1), true, (279/1000)⟩, ⟨areaIndex (0,4,5), true, (279/1000)⟩, ⟨areaIndex (0,3,8), true, (93/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,5), true, (23343/55000)⟩, ⟨areaIndex (0,3,4), true, (190743992899/759275000000)⟩, ⟨areaIndex (0,2,9), true, (93/1000)⟩, ⟨areaIndex (0,2,8), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,5), true, (556731883/3465055000)⟩, ⟨areaIndex (0,2,3), true, (279/1000)⟩]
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
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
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
    cap_seed hs (2,1,8) false (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((2908323117/3465055000))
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
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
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
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (190743992899/759275000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-190743992899/759275000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (0,2,3) 6
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,4,9⟩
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
def rel : Relation := Relation.plucker ⟨2,3,4,1,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,2,4,5⟩
def clause : Clause := [(rel.index facts false).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,2,4,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,2,5,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,2,5,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,2,5,1,7⟩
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
def rel : Relation := Relation.plucker ⟨5,0,3,4,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C14

namespace C15
def rel : Relation := Relation.six 0 3 2 4 6 8
def clause : Clause := [(rel.index facts true).getD []]
end C15

namespace C16
def rel : Relation := Relation.six 0 3 2 6 7 8
def clause : Clause := [(rel.index facts false).getD []]
end C16

namespace C17
def rel : Relation := Relation.six 0 3 2 6 8 9
def clause : Clause := [(rel.index facts true).getD []]
end C17

namespace C18
def rel : Relation := Relation.six 0 9 2 3 4 1
def clause : Clause := [(rel.index facts false).getD []]
end C18

namespace C19
def rel : Relation := Relation.six 2 4 3 1 6 8
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def rel : Relation := Relation.six 2 8 0 3 4 5
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def rel : Relation := Relation.six 3 5 0 4 7 8
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def rel : Relation := Relation.six 3 5 0 4 7 9
def clause : Clause := [(rel.index facts false).getD []]
end C24

namespace C25
def rel : Relation := Relation.six 3 5 2 4 1 7
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.six 3 5 2 4 7 9
def clause : Clause := [(rel.index facts false).getD []]
end C26

namespace C27
def rel : Relation := Relation.six 3 6 0 2 4 1
def clause : Clause := [(rel.index facts false).getD []]
end C27

namespace C28
def rel : Relation := Relation.six 4 1 2 3 5 7
def clause : Clause := [(rel.index facts false).getD []]
end C28

namespace C29
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C31

namespace C32
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C36

namespace C37
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [(rel.index facts false).getD []]
end C38

namespace C39
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.supportPent (8,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def terms : SignedPoly := [((249/1000),[]), (-1,[(8,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def terms : SignedPoly := [((249/1000),[]), (-1,[(1,0,2)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def terms : SignedPoly := earSupportTerms (8,4,5,0,2) true (23716/15625)
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def terms : SignedPoly := earSupportTerms (1,0,2,8,4) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def terms : SignedPoly := earSupportTerms (9,0,2,8,4) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C52

namespace C53
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C54

namespace C55
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C55

namespace C56
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨2,4,1,6,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨2,4,6,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨3,0,5,6,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨4,2,5,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C60

namespace C61
def rel : Relation := Relation.six 0 7 2 4 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C61

namespace C62
def rel : Relation := Relation.six 2 8 3 4 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C62

namespace C63
def rel : Relation := Relation.six 3 6 0 2 4 9
def clause : Clause := [(rel.index facts false).getD []]
end C63

namespace C64
def rel : Relation := Relation.six 4 7 0 2 3 1
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def rel : Relation := Relation.affine (0,2,3,1)
def clause : Clause := [(rel.index facts false).getD []]
end C65

namespace C66
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C66

namespace C67
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C67

namespace C68
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C68

namespace C69
def rel : Relation := Relation.quad (2,8,4,5) [6, 7] true
def clause : Clause := [(rel.index facts true).getD []]
end C69

namespace C70
def rel : Relation := Relation.quad (3,8,4,5) [7] true
def clause : Clause := [(rel.index facts true).getD []]
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨8,2,3,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C72

namespace C73
def rel : Relation := Relation.six 0 6 2 3 5 8
def clause : Clause := [(rel.index facts true).getD []]
end C73

namespace C74
def rel : Relation := Relation.six 0 7 2 4 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C74

namespace C75
def rel : Relation := Relation.six 0 9 2 4 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C75

namespace C76
def rel : Relation := Relation.six 2 8 0 3 5 6
def clause : Clause := [(rel.index facts false).getD []]
end C76

namespace C77
def rel : Relation := Relation.six 2 8 0 3 6 9
def clause : Clause := [(rel.index facts true).getD []]
end C77

namespace C78
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [(rel.index facts false).getD []]
end C78

namespace C79
def rel : Relation := Relation.supportPent (0,7,4,6,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨2,0,3,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C81

namespace C82
def rel : Relation := Relation.six 2 8 0 3 5 7
def clause : Clause := [(rel.index facts false).getD []]
end C82

namespace C83
def rel : Relation := Relation.six 2 8 0 3 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C83

namespace C84
def rel : Relation := Relation.six 2 8 3 5 1 7
def clause : Clause := [(rel.index facts false).getD []]
end C84

namespace C85
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [(rel.index facts false).getD []]
end C85

namespace C86
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C86

namespace C87
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C87

namespace C88
def rel : Relation := Relation.six 0 6 2 3 1 7
def clause : Clause := [(rel.index facts true).getD []]
end C88

namespace C89
def terms : SignedPoly := earSupportTerms (8,4,5,1,2) true (83521/62500)
def clause : Clause := [(terms.index facts).getD []]
end C89

namespace C90
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C90

namespace C91
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨4,0,3,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [(rel.index facts false).getD []]
end C93

namespace C94
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C94

namespace C95
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C95

namespace C96
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C96

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel true (by decide) (by decide +kernel),
    equation_clause hs C2.rel false (by decide) (by decide +kernel),
    equation_clause hs C3.rel false (by decide) (by decide +kernel),
    equation_clause hs C4.rel true (by decide) (by decide +kernel),
    equation_clause hs C5.rel false (by decide) (by decide +kernel),
    equation_clause hs C6.rel false (by decide) (by decide +kernel),
    equation_clause hs C7.rel true (by decide) (by decide +kernel),
    equation_clause hs C8.rel true (by decide) (by decide +kernel),
    equation_clause hs C9.rel true (by decide) (by decide +kernel),
    equation_clause hs C10.rel true (by decide) (by decide +kernel),
    equation_clause hs C11.rel true (by decide) (by decide +kernel),
    equation_clause hs C12.rel false (by decide) (by decide +kernel),
    equation_clause hs C13.rel true (by decide) (by decide +kernel),
    equation_clause hs C14.rel true (by decide) (by decide +kernel),
    equation_clause hs C15.rel true (by decide) (by decide +kernel),
    equation_clause hs C16.rel false (by decide) (by decide +kernel),
    equation_clause hs C17.rel true (by decide) (by decide +kernel),
    equation_clause hs C18.rel false (by decide) (by decide +kernel),
    equation_clause hs C19.rel true (by decide) (by decide +kernel),
    equation_clause hs C20.rel true (by decide) (by decide +kernel),
    equation_clause hs C21.rel true (by decide) (by decide +kernel),
    equation_clause hs C22.rel true (by decide) (by decide +kernel),
    equation_clause hs C23.rel true (by decide) (by decide +kernel),
    equation_clause hs C24.rel false (by decide) (by decide +kernel),
    equation_clause hs C25.rel true (by decide) (by decide +kernel),
    equation_clause hs C26.rel false (by decide) (by decide +kernel),
    equation_clause hs C27.rel false (by decide) (by decide +kernel),
    equation_clause hs C28.rel false (by decide) (by decide +kernel),
    equation_clause hs C29.rel true (by decide) (by decide +kernel),
    equation_clause hs C30.rel true (by decide) (by decide +kernel),
    equation_clause hs C31.rel false (by decide) (by decide +kernel),
    equation_clause hs C32.rel true (by decide) (by decide +kernel),
    equation_clause hs C33.rel true (by decide) (by decide +kernel),
    equation_clause hs C34.rel true (by decide) (by decide +kernel),
    equation_clause hs C35.rel true (by decide) (by decide +kernel),
    equation_clause hs C36.rel false (by decide) (by decide +kernel),
    equation_clause hs C37.rel true (by decide) (by decide +kernel),
    equation_clause hs C38.rel false (by decide) (by decide +kernel),
    equation_clause hs C39.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (8,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C41.terms (by
      have hO := p.occupied_ear 0 0 (by decide) (triangleTests_sound (a := 0) (b := 2) (c := 3) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 0) (j := 3) (by decide) hO
      change sarea (W 8) (W 4) (W 5) < 249/1000 at hcap
      norm_num [C41.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C42.terms (by
      have hO := p.occupied_ear 0 0 (by decide) (triangleTests_sound (a := 0) (b := 2) (c := 3) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 0) (j := 7) (by decide) hO
      change sarea (W 1) (W 0) (W 2) < 249/1000 at hcap
      norm_num [C42.terms,SignedPoly.evaluate,Bracket.eval]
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
    ear_support_clause hs 1 0 2 8 4 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (1,0,2) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,0,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,2,8) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (2,8,4) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,8,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 9 0 2 8 4 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (9,0,2) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,0,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,2,8) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (2,8,4) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,8,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    equation_clause hs C46.rel true (by decide) (by decide +kernel),
    equation_clause hs C47.rel true (by decide) (by decide +kernel),
    equation_clause hs C48.rel true (by decide) (by decide +kernel),
    equation_clause hs C49.rel true (by decide) (by decide +kernel),
    equation_clause hs C50.rel true (by decide) (by decide +kernel),
    equation_clause hs C51.rel true (by decide) (by decide +kernel),
    equation_clause hs C52.rel false (by decide) (by decide +kernel),
    equation_clause hs C53.rel true (by decide) (by decide +kernel),
    equation_clause hs C54.rel false (by decide) (by decide +kernel),
    equation_clause hs C55.rel false (by decide) (by decide +kernel),
    equation_clause hs C56.rel true (by decide) (by decide +kernel),
    equation_clause hs C57.rel true (by decide) (by decide +kernel),
    equation_clause hs C58.rel true (by decide) (by decide +kernel),
    equation_clause hs C59.rel false (by decide) (by decide +kernel),
    equation_clause hs C60.rel false (by decide) (by decide +kernel),
    equation_clause hs C61.rel false (by decide) (by decide +kernel),
    equation_clause hs C62.rel false (by decide) (by decide +kernel),
    equation_clause hs C63.rel false (by decide) (by decide +kernel),
    equation_clause hs C64.rel true (by decide) (by decide +kernel),
    equation_clause hs C65.rel false (by decide) (by decide +kernel),
    equation_clause hs C66.rel false (by decide) (by decide +kernel),
    equation_clause hs C67.rel true (by decide) (by decide +kernel),
    equation_clause hs C68.rel true (by decide) (by decide +kernel),
    quad_cost_clause p.domain hs (2,8,4,5) [6, 7] true (by decide +kernel),
    quad_cost_clause p.domain hs (3,8,4,5) [7] true (by decide +kernel),
    equation_clause hs C71.rel true (by decide) (by decide +kernel),
    equation_clause hs C72.rel false (by decide) (by decide +kernel),
    equation_clause hs C73.rel true (by decide) (by decide +kernel),
    equation_clause hs C74.rel false (by decide) (by decide +kernel),
    equation_clause hs C75.rel false (by decide) (by decide +kernel),
    equation_clause hs C76.rel false (by decide) (by decide +kernel),
    equation_clause hs C77.rel true (by decide) (by decide +kernel),
    equation_clause hs C78.rel false (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (0,7,4,6,2) false (by decide +kernel) (by decide +kernel),
    equation_clause hs C80.rel true (by decide) (by decide +kernel),
    equation_clause hs C81.rel true (by decide) (by decide +kernel),
    equation_clause hs C82.rel false (by decide) (by decide +kernel),
    equation_clause hs C83.rel true (by decide) (by decide +kernel),
    equation_clause hs C84.rel false (by decide) (by decide +kernel),
    equation_clause hs C85.rel false (by decide) (by decide +kernel),
    equation_clause hs C86.rel true (by decide) (by decide +kernel),
    signed_clause hs C87.terms (by
      have h := p.upper_area.1
      norm_num [C87.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    equation_clause hs C88.rel true (by decide) (by decide +kernel),
    ear_support_clause hs 8 4 5 1 2 true (38/125) (351/1000) (501/1000) (83521/62500) (by decide +kernel) (by norm_num)
      (square_floor hs (8,4,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,1) true (351/1000) (31/251) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (5,1,2) true (501/1000) (190743992899/759275000000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (5,1,2) true (190743992899/759275000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 5 1 2 false
              [(1,[1, 5]), (-1,[4, 5]), (-1,[1])] ((-190743992899/759275000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]))) (by decide +kernel),
    equation_clause hs C90.rel true (by decide) (by decide +kernel),
    equation_clause hs C91.rel true (by decide) (by decide +kernel),
    equation_clause hs C92.rel false (by decide) (by decide +kernel),
    equation_clause hs C93.rel false (by decide) (by decide +kernel),
    equation_clause hs C94.rel false (by decide) (by decide +kernel),
    equation_clause hs C95.rel true (by decide) (by decide +kernel),
    signed_clause hs C96.terms (by
      have h := p.upper_area.2
      norm_num [C96.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [19, 70, 58], ⟨areaIndex (0,2,6), false, (247407/1000000)⟩⟩, ⟨.polynomial 1, [13, 59, 54], ⟨areaIndex (3,4,6), false, (47399/100000)⟩⟩, ⟨.polynomial 2, [80, 66, 75, 74, 20], ⟨areaIndex (0,3,9), true, (9167/62500)⟩⟩, ⟨.polynomial 3, [79, 68, 77, 70, 21], ⟨areaIndex (0,1,8), true, (125347/1000000)⟩⟩, ⟨.polynomial 4, [82, 58, 80, 65, 14], ⟨areaIndex (0,2,4), true, (21873/100000)⟩⟩, ⟨.polynomial 5, [64, 58, 63, 59, 17], ⟨areaIndex (2,1,6), true, (99119/1000000)⟩⟩, ⟨.polynomial 6, [84, 48, 77, 67, 17], ⟨areaIndex (0,3,4), true, (260633/1000000)⟩⟩, ⟨.polynomial 7, [0, 65, 77, 68, 26], ⟨areaIndex (3,4,6), true, (57897/500000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (3,4,6), true, (57897/500000)⟩, ⟨areaIndex (0,3,4), true, (260633/1000000)⟩, ⟨areaIndex (2,1,6), true, (99119/1000000)⟩, ⟨areaIndex (0,2,4), true, (21873/100000)⟩, ⟨areaIndex (0,1,8), true, (125347/1000000)⟩, ⟨areaIndex (0,3,9), true, (9167/62500)⟩, ⟨areaIndex (3,4,6), false, (47399/100000)⟩, ⟨areaIndex (0,2,6), false, (247407/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [79, 66, 78, 68, 27], ⟨areaIndex (3,5,6), true, (75469/500000)⟩⟩, ⟨.polynomial 9, [87, 46, 80, 66, 20], ⟨areaIndex (0,3,7), true, (38343/200000)⟩⟩, ⟨.polynomial 10, [69, 47, 67, 48, 21], ⟨areaIndex (3,1,7), true, (38343/200000)⟩⟩, ⟨.polynomial 11, [52, 45, 50, 46, 9], ⟨areaIndex (3,1,8), true, (1269/12500)⟩⟩, ⟨.polynomial 12, [7, 41, 80, 63, 21], ⟨areaIndex (0,4,8), true, (71147/500000)⟩⟩, ⟨.polynomial 13, [84, 43, 81, 50, 17], ⟨areaIndex (0,5,7), true, (22731/200000)⟩⟩, ⟨.polynomial 14, [56, 35, 52, 42, 16], ⟨areaIndex (3,5,9), true, (22731/200000)⟩⟩, ⟨.polynomial 15, [68, 84, 61, 8, 66, 85, 34], ⟨areaIndex (4,6,8), true, (135749/1000000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (4,6,8), true, (135749/1000000)⟩, ⟨areaIndex (3,5,9), true, (22731/200000)⟩, ⟨areaIndex (0,5,7), true, (22731/200000)⟩, ⟨areaIndex (0,4,8), true, (71147/500000)⟩, ⟨areaIndex (3,1,8), true, (1269/12500)⟩, ⟨areaIndex (3,1,7), true, (38343/200000)⟩, ⟨areaIndex (0,3,7), true, (38343/200000)⟩, ⟨areaIndex (3,5,6), true, (75469/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [63, 85, 60, 86, 62, 6, 35], ⟨areaIndex (6,7,8), true, (120961/1000000)⟩⟩, ⟨.polynomial 17, [63, 14, 60, 87, 62, 86, 36], ⟨areaIndex (6,8,9), true, (1739/15625)⟩⟩, ⟨.polynomial 18, [79, 80, 59, 91, 77, 82, 26], ⟨areaIndex (0,3,9), true, (32689/200000)⟩⟩, ⟨.polynomial 19, [54, 70, 53, 73, 7, 72, 31], ⟨areaIndex (1,6,8), true, (7089/62500)⟩⟩, ⟨.polynomial 20, [62, 95, 88, 78, 91, 73, 36], ⟨areaIndex (2,5,6), true, (54427/500000)⟩⟩, ⟨.polynomial 21, [63, 95, 89, 77, 92, 72, 27], ⟨areaIndex (0,3,4), true, (52947/200000)⟩⟩, ⟨.polynomial 22, [89, 59, 49, 93, 88, 60, 26], ⟨areaIndex (0,1,7), true, (18223/100000)⟩⟩, ⟨.polynomial 23, [89, 59, 47, 94, 10, 60, 27], ⟨areaIndex (0,7,8), true, (106593/1000000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (0,7,8), true, (106593/1000000)⟩, ⟨areaIndex (0,1,7), true, (18223/100000)⟩, ⟨areaIndex (0,3,4), true, (52947/200000)⟩, ⟨areaIndex (2,5,6), true, (54427/500000)⟩, ⟨areaIndex (1,6,8), true, (7089/62500)⟩, ⟨areaIndex (0,3,9), true, (32689/200000)⟩, ⟨areaIndex (6,8,9), true, (1739/15625)⟩, ⟨areaIndex (6,7,8), true, (120961/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [90, 9, 47, 95, 88, 61, 28], ⟨areaIndex (0,7,9), true, (132019/1000000)⟩⟩, ⟨.polynomial 25, [79, 62, 52, 85, 77, 63, 29], ⟨areaIndex (2,1,7), true, (18223/100000)⟩⟩, ⟨.polynomial 26, [78, 11, 49, 86, 76, 63, 30], ⟨areaIndex (2,7,9), true, (108523/1000000)⟩⟩, ⟨.polynomial 27, [81, 97, 94, 85, 103, 19, 45], ⟨areaIndex (3,1,6), true, (22083/200000)⟩⟩, ⟨.polynomial 28, [88, 55, 65, 82, 85, 59, 31], ⟨areaIndex (2,5,7), true, (113949/1000000)⟩⟩, ⟨.polynomial 29, [95, 15, 59], ⟨areaIndex (0,4,5), true, (59931/200000)⟩⟩, ⟨.polynomial 30, [96, 7, 57], ⟨areaIndex (0,4,1), true, (36823/100000)⟩⟩, ⟨.polynomial 31, [97, 6, 54], ⟨areaIndex (0,4,9), true, (318019/1000000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (0,4,9), true, (318019/1000000)⟩, ⟨areaIndex (0,4,1), true, (36823/100000)⟩, ⟨areaIndex (0,4,5), true, (59931/200000)⟩, ⟨areaIndex (2,5,7), true, (113949/1000000)⟩, ⟨areaIndex (3,1,6), true, (22083/200000)⟩, ⟨areaIndex (2,7,9), true, (108523/1000000)⟩, ⟨areaIndex (2,1,7), true, (18223/100000)⟩, ⟨areaIndex (0,7,9), true, (132019/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [90, 85, 24], ⟨areaIndex (2,3,4), true, (150897/500000)⟩⟩, ⟨.polynomial 33, [91, 12, 24], ⟨areaIndex (2,3,5), true, (44099/125000)⟩⟩, ⟨.polynomial 34, [92, 28, 6], ⟨areaIndex (2,3,1), true, (151267/500000)⟩⟩, ⟨.polynomial 35, [88, 81, 19], ⟨areaIndex (2,4,8), true, (321749/1000000)⟩⟩, ⟨.polynomial 36, [88, 9, 59], ⟨areaIndex (2,4,9), true, (294523/1000000)⟩⟩, ⟨.polynomial 37, [31, 83, 17], ⟨areaIndex (2,1,8), true, (305543/1000000)⟩⟩, ⟨.polynomial 38, [85, 84, 21], ⟨areaIndex (2,7,8), true, (306961/1000000)⟩⟩, ⟨.polynomial 39, [85, 84, 21], ⟨areaIndex (2,8,9), true, (18581/62500)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (2,8,9), true, (18581/62500)⟩, ⟨areaIndex (2,7,8), true, (306961/1000000)⟩, ⟨areaIndex (2,1,8), true, (305543/1000000)⟩, ⟨areaIndex (2,4,9), true, (294523/1000000)⟩, ⟨areaIndex (2,4,8), true, (321749/1000000)⟩, ⟨areaIndex (2,3,1), true, (151267/500000)⟩, ⟨areaIndex (2,3,5), true, (44099/125000)⟩, ⟨areaIndex (2,3,4), true, (150897/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [0, 57], ⟨areaIndex (0,8,9), true, (5201/40000)⟩⟩, ⟨.polynomial 41, [], ⟨areaIndex (4,5,8), false, (249/1000)⟩⟩, ⟨.polynomial 42, [], ⟨areaIndex (0,2,1), false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,4, false⟩, [62, 101, 113, 118, 21, 10], ⟨areaIndex (3,4,6), true, (24313/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,5, false⟩, [63, 102, 114, 119, 115, 10], ⟨areaIndex (3,5,6), true, (166773/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [64, 103, 115, 120, 14, 99, 86], ⟨areaIndex (4,1,6), true, (392343/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,8, true⟩, [65, 104, 116, 121, 33, 10, 85], ⟨areaIndex (4,6,8), true, (76331/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,7, true⟩, [66, 105, 117, 122, 33, 18, 84], ⟨areaIndex (5,6,7), true, (101927/1000000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (5,6,7), true, (101927/1000000)⟩, ⟨areaIndex (4,6,8), true, (76331/500000)⟩, ⟨areaIndex (4,1,6), true, (392343/1000000)⟩, ⟨areaIndex (3,5,6), true, (166773/1000000)⟩, ⟨areaIndex (3,4,6), true, (24313/200000)⟩, ⟨areaIndex (0,2,1), false, (249/1000)⟩, ⟨areaIndex (4,5,8), false, (249/1000)⟩, ⟨areaIndex (0,8,9), true, (5201/40000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [67, 106, 118, 123, 25, 22, 37], ⟨areaIndex (1,6,7), true, (36853/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,8, true⟩, [68, 107, 119, 124, 45, 11, 37], ⟨areaIndex (1,6,8), true, (150411/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 7,8, true⟩, [69, 108, 120, 125, 26, 11, 83], ⟨areaIndex (6,7,8), true, (35457/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 8,9, false⟩, [70, 109, 121, 126, 10, 11, 83], ⟨areaIndex (6,8,9), true, (72391/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [66, 82, 38, 118, 127, 105, 31], ⟨areaIndex (2,6,7), true, (2973/31250)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,6, true⟩, [67, 83, 39, 119, 123, 9, 8], ⟨areaIndex (3,6,7), true, (1682/15625)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [66, 10, 107, 112, 127, 35, 22], ⟨areaIndex (0,6,9), true, (67317/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,3, true⟩, [63, 82, 29, 107, 67, 65], ⟨areaIndex (2,3,7), false, (294981/500000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (2,3,7), false, (294981/500000)⟩, ⟨areaIndex (0,6,9), true, (67317/500000)⟩, ⟨areaIndex (3,6,7), true, (1682/15625)⟩, ⟨areaIndex (2,6,7), true, (2973/31250)⟩, ⟨areaIndex (6,8,9), true, (72391/500000)⟩, ⟨areaIndex (6,7,8), true, (35457/250000)⟩, ⟨areaIndex (1,6,8), true, (150411/1000000)⟩, ⟨areaIndex (1,6,7), true, (36853/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [63, 9, 102, 109, 110, 18], ⟨areaIndex (2,1,6), true, (102859/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 3,4, true⟩, [64, 10, 103, 110, 69, 96], ⟨areaIndex (3,4,6), false, (92177/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 3,5, true⟩, [65, 11, 104, 111, 69, 100, 94], ⟨areaIndex (3,5,6), false, (12209/25000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 4,5, true⟩, [66, 12, 105, 112, 68, 17], ⟨areaIndex (4,5,6), false, (53063/100000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 4,1, true⟩, [67, 13, 106, 113, 68, 61], ⟨areaIndex (4,1,6), false, (735583/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,2, false⟩, [65, 91, 98, 101, 139, 56, 138], ⟨areaIndex (0,2,7), true, (18917/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [66, 92, 99, 102, 133, 32], ⟨areaIndex (0,5,7), true, (1828/15625)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [67, 93, 100, 103, 28, 117, 112], ⟨areaIndex (2,1,7), true, (143747/500000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (2,1,7), true, (143747/500000)⟩, ⟨areaIndex (0,5,7), true, (1828/15625)⟩, ⟨areaIndex (0,2,7), true, (18917/100000)⟩, ⟨areaIndex (4,1,6), false, (735583/1000000)⟩, ⟨areaIndex (4,5,6), false, (53063/100000)⟩, ⟨areaIndex (3,5,6), false, (12209/25000)⟩, ⟨areaIndex (3,4,6), false, (92177/200000)⟩, ⟨areaIndex (2,1,6), true, (102859/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [68, 94, 101, 104, 119, 27, 112], ⟨areaIndex (2,7,9), true, (77807/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,9, true⟩, [5, 17, 90, 95, 33, 128, 10], ⟨areaIndex (0,7,9), true, (897/6250)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [5, 17, 91, 93, 105, 54, 100], ⟨areaIndex (3,7,8), true, (94077/1000000)⟩⟩, ⟨.polynomial 43, [31, 84], ⟨areaIndex (0,4,8), true, (24967/125000)⟩⟩, ⟨.polynomial 44, [37, 69], ⟨areaIndex (0,1,8), true, (2729/12500)⟩⟩, ⟨.polynomial 45, [37, 69], ⟨areaIndex (0,8,9), true, (194571/1000000)⟩⟩, ⟨.polynomial 46, [136, 7, 100], ⟨areaIndex (0,4,5), true, (18937/62500)⟩⟩, ⟨.polynomial 47, [137, 5, 94], ⟨areaIndex (0,4,9), true, (4119/12500)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (0,4,9), true, (4119/12500)⟩, ⟨areaIndex (0,4,5), true, (18937/62500)⟩, ⟨areaIndex (0,8,9), true, (194571/1000000)⟩, ⟨areaIndex (0,1,8), true, (2729/12500)⟩, ⟨areaIndex (0,4,8), true, (24967/125000)⟩, ⟨areaIndex (3,7,8), true, (94077/1000000)⟩, ⟨areaIndex (0,7,9), true, (897/6250)⟩, ⟨areaIndex (2,7,9), true, (77807/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 1, [130, 125, 28], ⟨areaIndex (2,3,4), true, (61513/200000)⟩⟩, ⟨.polynomial 48, [131, 52, 28], ⟨areaIndex (2,3,5), true, (368627/1000000)⟩⟩, ⟨.polynomial 49, [132, 17, 46], ⟨areaIndex (2,3,1), true, (153137/500000)⟩⟩, ⟨.polynomial 50, [133, 22, 21], ⟨areaIndex (2,3,7), true, (36973/125000)⟩⟩, ⟨.polynomial 51, [128, 12, 103], ⟨areaIndex (2,4,1), true, (236747/500000)⟩⟩, ⟨.polynomial 52, [130, 123, 30], ⟨areaIndex (2,4,8), true, (169331/500000)⟩⟩, ⟨.polynomial 53, [130, 13, 101], ⟨areaIndex (2,4,9), true, (170807/500000)⟩⟩, ⟨.polynomial 54, [22, 125, 29], ⟨areaIndex (2,1,8), true, (34627/100000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (2,1,8), true, (34627/100000)⟩, ⟨areaIndex (2,4,9), true, (170807/500000)⟩, ⟨areaIndex (2,4,8), true, (169331/500000)⟩, ⟨areaIndex (2,4,1), true, (236747/500000)⟩, ⟨areaIndex (2,3,7), true, (36973/125000)⟩, ⟨areaIndex (2,3,1), true, (153137/500000)⟩, ⟨areaIndex (2,3,5), true, (368627/1000000)⟩, ⟨areaIndex (2,3,4), true, (61513/200000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 55, [27, 126, 29], ⟨areaIndex (2,7,8), true, (82491/250000)⟩⟩, ⟨.polynomial 56, [127, 126, 29], ⟨areaIndex (2,8,9), true, (165391/500000)⟩⟩, ⟨.polynomial 4, [160, 5, 158, 9, 92], ⟨areaIndex (0,2,4), true, (243501/1000000)⟩⟩, ⟨.polynomial 57, [6, 129, 136, 3, 90], ⟨areaIndex (2,1,6), true, (57757/500000)⟩⟩, ⟨.polynomial 58, [137, 2, 5, 130, 91], ⟨areaIndex (2,6,9), true, (23687/250000)⟩⟩, ⟨.polynomial 6, [163, 127, 156, 12, 96], ⟨areaIndex (0,3,4), true, (276733/1000000)⟩⟩, ⟨.polynomial 8, [157, 144, 156, 12, 105], ⟨areaIndex (3,5,6), true, (170171/1000000)⟩⟩, ⟨.polynomial 59, [158, 121, 157, 123, 28], ⟨areaIndex (0,3,8), true, (98533/1000000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (0,3,8), true, (98533/1000000)⟩, ⟨areaIndex (3,5,6), true, (170171/1000000)⟩, ⟨areaIndex (0,3,4), true, (276733/1000000)⟩, ⟨areaIndex (2,6,9), true, (23687/250000)⟩, ⟨areaIndex (2,1,6), true, (57757/500000)⟩, ⟨areaIndex (0,2,4), true, (243501/1000000)⟩, ⟨areaIndex (2,8,9), true, (165391/500000)⟩, ⟨areaIndex (2,7,8), true, (82491/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 11, [129, 122, 127, 60, 30], ⟨areaIndex (3,1,8), true, (107921/1000000)⟩⟩, ⟨.polynomial 60, [12, 118, 11, 120, 98], ⟨areaIndex (4,1,8), true, (124437/1000000)⟩⟩, ⟨.polynomial 13, [161, 120, 19, 127, 94], ⟨areaIndex (0,5,7), true, (117531/1000000)⟩⟩, ⟨.polynomial 15, [144, 3, 137, 5, 13, 161, 110], ⟨areaIndex (4,6,8), true, (76597/500000)⟩⟩, ⟨.polynomial 61, [2, 30, 12, 158, 14, 69, 100], ⟨areaIndex (0,7,8), true, (16751/125000)⟩⟩, ⟨.polynomial 20, [135, 168, 22, 151, 164, 146, 109], ⟨areaIndex (2,5,6), true, (13939/125000)⟩⟩, ⟨.polynomial 62, [135, 140, 48, 150, 66, 16, 99], ⟨areaIndex (3,4,6), true, (2701/20000)⟩⟩, ⟨.polynomial 22, [64, 132, 122, 166, 161, 133, 99], ⟨areaIndex (0,1,7), true, (24581/125000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (0,1,7), true, (24581/125000)⟩, ⟨areaIndex (3,4,6), true, (2701/20000)⟩, ⟨areaIndex (2,5,6), true, (13939/125000)⟩, ⟨areaIndex (0,7,8), true, (16751/125000)⟩, ⟨areaIndex (4,6,8), true, (76597/500000)⟩, ⟨areaIndex (0,5,7), true, (117531/1000000)⟩, ⟨areaIndex (4,1,8), true, (124437/1000000)⟩, ⟨areaIndex (3,1,8), true, (107921/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 27, [19, 166, 65, 154, 172, 1, 114], ⟨areaIndex (3,1,6), true, (32913/250000)⟩⟩, ⟨.polynomial 63, [18, 167, 25, 155, 170, 2, 115], ⟨areaIndex (3,6,9), true, (108659/1000000)⟩⟩, ⟨.polynomial 28, [24, 125, 135, 21, 22, 129, 101], ⟨areaIndex (2,5,7), true, (131031/1000000)⟩⟩, ⟨.polynomial 64, [177, 126, 24, 165, 175, 139, 114], ⟨areaIndex (2,4,7), true, (11947/125000)⟩⟩, ⟨.polynomial 65, [178, 57, 110], ⟨areaIndex (0,3,1), false, (62999/100000)⟩⟩, ⟨.polynomial 29, [167, 10, 131], ⟨areaIndex (0,4,5), true, (303531/1000000)⟩⟩, ⟨.polynomial 30, [168, 6, 129], ⟨areaIndex (0,4,1), true, (47831/125000)⟩⟩, ⟨.polynomial 32, [161, 156, 8], ⟨areaIndex (2,3,4), true, (6421/20000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (2,3,4), true, (6421/20000)⟩, ⟨areaIndex (0,4,1), true, (47831/125000)⟩, ⟨areaIndex (0,4,5), true, (303531/1000000)⟩, ⟨areaIndex (0,3,1), false, (62999/100000)⟩, ⟨areaIndex (2,4,7), true, (11947/125000)⟩, ⟨areaIndex (2,5,7), true, (131031/1000000)⟩, ⟨areaIndex (3,6,9), true, (108659/1000000)⟩, ⟨areaIndex (3,1,6), true, (32913/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 33, [162, 10, 17], ⟨areaIndex (2,3,5), true, (374683/1000000)⟩⟩, ⟨.polynomial 34, [163, 21, 8], ⟨areaIndex (2,3,1), true, (170083/500000)⟩⟩, ⟨.polynomial 66, [164, 21, 8], ⟨areaIndex (2,3,9), true, (296407/1000000)⟩⟩, ⟨.polynomial 67, [7, 8, 137], ⟨areaIndex (2,4,5), true, (319607/1000000)⟩⟩, ⟨.polynomial 68, [8, 44, 135], ⟨areaIndex (2,4,1), true, (47607/100000)⟩⟩, ⟨.polynomial 35, [162, 155, 17], ⟨areaIndex (2,4,8), true, (169597/500000)⟩⟩, ⟨.polynomial 36, [10, 45, 133], ⟨areaIndex (2,4,9), true, (34419/100000)⟩⟩, ⟨.polynomial 37, [27, 157, 61], ⟨areaIndex (2,1,8), true, (14357/40000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (2,1,8), true, (14357/40000)⟩, ⟨areaIndex (2,4,9), true, (34419/100000)⟩, ⟨areaIndex (2,4,8), true, (169597/500000)⟩, ⟨areaIndex (2,4,1), true, (47607/100000)⟩, ⟨areaIndex (2,4,5), true, (319607/1000000)⟩, ⟨areaIndex (2,3,9), true, (296407/1000000)⟩, ⟨areaIndex (2,3,1), true, (170083/500000)⟩, ⟨areaIndex (2,3,5), true, (374683/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 39, [158, 27, 60], ⟨areaIndex (2,8,9), true, (33253/100000)⟩⟩, ⟨.polynomial 69, [71], ⟨areaIndex (2,5,8), true, (99/200)⟩⟩, ⟨.polynomial 70, [72], ⟨areaIndex (3,5,8), true, (1/5)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,5, false⟩, [134, 173, 185, 190, 186, 10], ⟨areaIndex (3,5,6), true, (17147/100000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [135, 174, 186, 191, 13, 7, 157], ⟨areaIndex (4,1,6), true, (411657/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [136, 175, 187, 192, 183, 17, 157], ⟨areaIndex (4,6,7), true, (5847/62500)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,8, true⟩, [137, 176, 188, 193, 50, 8, 157], ⟨areaIndex (4,6,8), true, (168731/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,7, true⟩, [138, 177, 189, 194, 28, 20, 156], ⟨areaIndex (5,6,7), true, (13303/125000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (5,6,7), true, (13303/125000)⟩, ⟨areaIndex (4,6,8), true, (168731/1000000)⟩, ⟨areaIndex (4,6,7), true, (5847/62500)⟩, ⟨areaIndex (4,1,6), true, (411657/1000000)⟩, ⟨areaIndex (3,5,6), true, (17147/100000)⟩, ⟨areaIndex (3,5,8), true, (1/5)⟩, ⟨areaIndex (2,5,8), true, (99/200)⟩, ⟨areaIndex (2,8,9), true, (33253/100000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 1,8, true⟩, [139, 178, 190, 195, 51, 8, 31], ⟨areaIndex (1,6,8), true, (18547/100000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 7,8, true⟩, [140, 179, 191, 196, 28, 40, 54], ⟨areaIndex (6,7,8), true, (153261/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 8,9, false⟩, [141, 180, 192, 197, 52, 9, 154], ⟨areaIndex (6,8,9), true, (166193/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,6, true⟩, [137, 153, 32, 189, 193, 28, 7], ⟨areaIndex (3,6,7), true, (55369/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [137, 151, 28, 190, 199, 177, 40], ⟨areaIndex (2,6,7), true, (4789/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [137, 30, 178, 183, 202, 196, 23], ⟨areaIndex (0,5,6), true, (108983/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,9, true⟩, [133, 7, 172, 179, 199, 54, 56], ⟨areaIndex (0,6,9), true, (879/6250)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,5, true⟩, [134, 8, 173, 180, 19, 13], ⟨areaIndex (2,5,6), true, (114787/1000000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (2,5,6), true, (114787/1000000)⟩, ⟨areaIndex (0,6,9), true, (879/6250)⟩, ⟨areaIndex (0,5,6), true, (108983/500000)⟩, ⟨areaIndex (2,6,7), true, (4789/50000)⟩, ⟨areaIndex (3,6,7), true, (55369/500000)⟩, ⟨areaIndex (6,8,9), true, (166193/1000000)⟩, ⟨areaIndex (6,7,8), true, (153261/1000000)⟩, ⟨areaIndex (1,6,8), true, (18547/100000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [135, 9, 174, 181, 19, 16], ⟨areaIndex (2,1,6), true, (5883/50000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,9, true⟩, [136, 10, 175, 182, 18, 16], ⟨areaIndex (2,6,9), true, (95357/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,2, false⟩, [134, 160, 167, 170, 208, 47, 207], ⟨areaIndex (0,2,7), true, (193173/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [135, 161, 168, 171, 202, 29], ⟨areaIndex (0,5,7), true, (58809/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [136, 162, 169, 172, 26, 23, 181], ⟨areaIndex (2,1,7), true, (1887/6250)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [137, 163, 170, 173, 26, 22, 181], ⟨areaIndex (2,7,9), true, (166451/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,9, true⟩, [74, 14, 16, 164, 62, 197, 7], ⟨areaIndex (0,7,9), true, (74393/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 3,8, false⟩, [75, 15, 17, 165, 174, 20, 169], ⟨areaIndex (3,7,8), true, (13983/125000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (3,7,8), true, (13983/125000)⟩, ⟨areaIndex (0,7,9), true, (74393/500000)⟩, ⟨areaIndex (2,7,9), true, (166451/1000000)⟩, ⟨areaIndex (2,1,7), true, (1887/6250)⟩, ⟨areaIndex (0,5,7), true, (58809/500000)⟩, ⟨areaIndex (0,2,7), true, (193173/1000000)⟩, ⟨areaIndex (2,6,9), true, (95357/1000000)⟩, ⟨areaIndex (2,1,6), true, (5883/50000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 43, [26, 153], ⟨areaIndex (0,4,8), true, (105283/500000)⟩⟩, ⟨.polynomial 44, [34, 138], ⟨areaIndex (0,1,8), true, (56717/250000)⟩⟩, ⟨.polynomial 46, [204, 6, 168], ⟨areaIndex (0,4,5), true, (151809/500000)⟩⟩, ⟨.polynomial 47, [205, 4, 162], ⟨areaIndex (0,4,9), true, (167393/500000)⟩⟩, ⟨.polynomial 48, [198, 12, 24], ⟨areaIndex (2,3,5), true, (379257/1000000)⟩⟩, ⟨.polynomial 49, [199, 12, 44], ⟨areaIndex (2,3,1), true, (42789/125000)⟩⟩, ⟨.polynomial 50, [200, 17, 18], ⟨areaIndex (2,3,7), true, (149759/500000)⟩⟩, ⟨.polynomial 51, [43, 10, 170], ⟨areaIndex (2,4,1), true, (7664/15625)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (2,4,1), true, (7664/15625)⟩, ⟨areaIndex (2,3,7), true, (149759/500000)⟩, ⟨areaIndex (2,3,1), true, (42789/125000)⟩, ⟨areaIndex (2,3,5), true, (379257/1000000)⟩, ⟨areaIndex (0,4,9), true, (167393/500000)⟩, ⟨areaIndex (0,4,5), true, (151809/500000)⟩, ⟨areaIndex (0,1,8), true, (56717/250000)⟩, ⟨areaIndex (0,4,8), true, (105283/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 52, [197, 190, 25], ⟨areaIndex (2,4,8), true, (354731/1000000)⟩⟩, ⟨.polynomial 53, [45, 11, 168], ⟨areaIndex (2,4,9), true, (355027/1000000)⟩⟩, ⟨.polynomial 54, [17, 192, 25], ⟨areaIndex (2,1,8), true, (39613/100000)⟩⟩, ⟨.polynomial 55, [22, 193, 25], ⟨areaIndex (2,7,8), true, (342041/1000000)⟩⟩, ⟨.polynomial 56, [194, 18, 25], ⟨areaIndex (2,8,9), true, (7091/20000)⟩⟩, ⟨.polynomial 4, [227, 5, 225, 45, 159], ⟨areaIndex (0,2,4), true, (63147/250000)⟩⟩, ⟨.polynomial 57, [6, 196, 203, 3, 157], ⟨areaIndex (2,1,6), true, (24987/200000)⟩⟩, ⟨.polynomial 58, [204, 2, 5, 197, 158], ⟨areaIndex (2,6,9), true, (99987/1000000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (2,6,9), true, (99987/1000000)⟩, ⟨areaIndex (2,1,6), true, (24987/200000)⟩, ⟨areaIndex (0,2,4), true, (63147/250000)⟩, ⟨areaIndex (2,8,9), true, (7091/20000)⟩, ⟨areaIndex (2,7,8), true, (342041/1000000)⟩, ⟨areaIndex (2,1,8), true, (39613/100000)⟩, ⟨areaIndex (2,4,9), true, (355027/1000000)⟩, ⟨areaIndex (2,4,8), true, (354731/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 71, [10, 37, 208, 190, 163], ⟨areaIndex (3,1,8), true, (143339/1000000)⟩⟩, ⟨.polynomial 60, [9, 182, 8, 184, 162], ⟨areaIndex (4,1,8), true, (25921/200000)⟩⟩, ⟨.polynomial 13, [225, 184, 15, 191, 158], ⟨areaIndex (0,5,7), true, (1838/15625)⟩⟩, ⟨.polynomial 72, [211, 175, 6, 40, 161], ⟨areaIndex (3,8,9), true, (23697/250000)⟩⟩, ⟨.polynomial 73, [41, 231, 42, 226, 212, 30, 167], ⟨areaIndex (0,6,8), true, (56379/500000)⟩⟩, ⟨.polynomial 74, [186, 26, 43, 223, 12, 2, 166], ⟨areaIndex (0,7,8), true, (38307/250000)⟩⟩, ⟨.polynomial 18, [54, 220, 199, 231, 16, 18, 166], ⟨areaIndex (0,3,9), true, (209847/1000000)⟩⟩, ⟨.polynomial 75, [5, 232, 12, 19, 14, 221, 167], ⟨areaIndex (0,8,9), true, (25337/125000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (0,8,9), true, (25337/125000)⟩, ⟨areaIndex (0,3,9), true, (209847/1000000)⟩, ⟨areaIndex (0,7,8), true, (38307/250000)⟩, ⟨areaIndex (0,6,8), true, (56379/500000)⟩, ⟨areaIndex (3,8,9), true, (23697/250000)⟩, ⟨areaIndex (0,5,7), true, (1838/15625)⟩, ⟨areaIndex (4,1,8), true, (25921/200000)⟩, ⟨areaIndex (3,1,8), true, (143339/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 76, [231, 206, 34, 216, 230, 46, 177], ⟨areaIndex (3,5,6), true, (183773/1000000)⟩⟩, ⟨.polynomial 77, [231, 12, 34, 217, 2, 207, 178], ⟨areaIndex (3,6,9), true, (28479/250000)⟩⟩, ⟨.polynomial 62, [203, 208, 45, 218, 65, 17, 167], ⟨areaIndex (3,4,6), true, (3707/25000)⟩⟩, ⟨.polynomial 22, [60, 200, 190, 234, 229, 201, 167], ⟨areaIndex (0,1,7), true, (198977/1000000)⟩⟩, ⟨.polynomial 27, [20, 234, 61, 222, 240, 1, 182], ⟨areaIndex (3,1,6), true, (13767/100000)⟩⟩, ⟨.polynomial 28, [24, 192, 202, 21, 22, 196, 168], ⟨areaIndex (2,5,7), true, (134489/1000000)⟩⟩, ⟨.polynomial 64, [244, 193, 24, 232, 242, 206, 65], ⟨areaIndex (2,4,7), true, (105447/1000000)⟩⟩, ⟨.polynomial 78, [242, 10, 213], ⟨areaIndex (0,2,8), true, (149379/500000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (0,2,8), true, (149379/500000)⟩, ⟨areaIndex (2,4,7), true, (105447/1000000)⟩, ⟨areaIndex (2,5,7), true, (134489/1000000)⟩, ⟨areaIndex (3,1,6), true, (13767/100000)⟩, ⟨areaIndex (0,1,7), true, (198977/1000000)⟩, ⟨areaIndex (3,4,6), true, (3707/25000)⟩, ⟨areaIndex (3,6,9), true, (28479/250000)⟩, ⟨areaIndex (3,5,6), true, (183773/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 29, [234, 13, 198], ⟨areaIndex (0,4,5), true, (18977/62500)⟩⟩, ⟨.polynomial 30, [235, 5, 196], ⟨areaIndex (0,4,1), true, (384977/1000000)⟩⟩, ⟨.polynomial 32, [228, 223, 7], ⟨areaIndex (2,3,4), true, (8357/25000)⟩⟩, ⟨.polynomial 34, [229, 20, 6], ⟨areaIndex (2,3,1), true, (71121/200000)⟩⟩, ⟨.polynomial 66, [230, 20, 10], ⟨areaIndex (2,3,9), true, (306903/1000000)⟩⟩, ⟨.polynomial 67, [6, 7, 203], ⟨areaIndex (2,4,5), true, (41617/125000)⟩⟩, ⟨.polynomial 68, [7, 41, 201], ⟨areaIndex (2,4,1), true, (500367/1000000)⟩⟩, ⟨.polynomial 36, [8, 41, 198], ⟨areaIndex (2,4,9), true, (182449/500000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (2,4,9), true, (182449/500000)⟩, ⟨areaIndex (2,4,1), true, (500367/1000000)⟩, ⟨areaIndex (2,4,5), true, (41617/125000)⟩, ⟨areaIndex (2,3,9), true, (306903/1000000)⟩, ⟨areaIndex (2,3,1), true, (71121/200000)⟩, ⟨areaIndex (2,3,4), true, (8357/25000)⟩, ⟨areaIndex (0,4,1), true, (384977/1000000)⟩, ⟨areaIndex (0,4,5), true, (18977/62500)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 37, [25, 222, 55], ⟨areaIndex (2,1,8), true, (80681/200000)⟩⟩, ⟨.polynomial 39, [223, 25, 54], ⟨areaIndex (2,8,9), true, (17959/50000)⟩⟩, ⟨.polynomial 79, [47, 177], ⟨areaIndex (0,6,7), true, (29291/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [198, 237, 249, 254, 9, 4, 220], ⟨areaIndex (4,1,6), true, (2091/5000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [199, 238, 250, 255, 246, 13, 220], ⟨areaIndex (4,6,7), true, (9567/100000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,8, true⟩, [200, 239, 251, 256, 44, 36, 220], ⟨areaIndex (4,6,8), true, (174389/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,7, true⟩, [201, 240, 252, 257, 27, 16, 219], ⟨areaIndex (5,6,7), true, (26797/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,8, true⟩, [202, 241, 253, 258, 45, 6, 30], ⟨areaIndex (1,6,8), true, (217067/1000000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (1,6,8), true, (217067/1000000)⟩, ⟨areaIndex (5,6,7), true, (26797/250000)⟩, ⟨areaIndex (4,6,8), true, (174389/1000000)⟩, ⟨areaIndex (4,6,7), true, (9567/100000)⟩, ⟨areaIndex (4,1,6), true, (2091/5000)⟩, ⟨areaIndex (0,6,7), true, (29291/200000)⟩, ⟨areaIndex (2,8,9), true, (17959/50000)⟩, ⟨areaIndex (2,1,8), true, (80681/200000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 7,8, true⟩, [203, 242, 254, 259, 26, 36, 48], ⟨areaIndex (6,7,8), true, (170131/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 8,9, false⟩, [204, 243, 255, 260, 25, 7, 29], ⟨areaIndex (6,8,9), true, (6987/40000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,6, true⟩, [200, 216, 31, 252, 256, 23, 25], ⟨areaIndex (3,6,7), true, (57329/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [200, 214, 23, 253, 262, 240, 36], ⟨areaIndex (2,6,7), true, (6059/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [200, 25, 241, 246, 265, 259, 19], ⟨areaIndex (0,5,6), true, (10899/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [201, 26, 242, 247, 262, 30, 49], ⟨areaIndex (0,6,9), true, (28707/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,5, true⟩, [197, 8, 236, 243, 16, 76], ⟨areaIndex (2,5,6), true, (23333/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [198, 9, 237, 244, 16, 14], ⟨areaIndex (2,1,6), true, (127351/1000000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (2,1,6), true, (127351/1000000)⟩, ⟨areaIndex (2,5,6), true, (23333/200000)⟩, ⟨areaIndex (0,6,9), true, (28707/200000)⟩, ⟨areaIndex (0,5,6), true, (10899/50000)⟩, ⟨areaIndex (2,6,7), true, (6059/62500)⟩, ⟨areaIndex (3,6,7), true, (57329/500000)⟩, ⟨areaIndex (6,8,9), true, (6987/40000)⟩, ⟨areaIndex (6,7,8), true, (170131/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 2,9, true⟩, [199, 10, 238, 245, 16, 14], ⟨areaIndex (2,6,9), true, (10203/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,2, false⟩, [197, 223, 230, 233, 271, 43, 270], ⟨areaIndex (0,2,7), true, (194641/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [198, 224, 231, 234, 265, 25], ⟨areaIndex (0,5,7), true, (23527/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [199, 225, 232, 235, 36, 55, 258], ⟨areaIndex (0,7,9), true, (75473/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [200, 226, 233, 236, 24, 21, 245], ⟨areaIndex (2,1,7), true, (308341/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [201, 227, 234, 237, 24, 21, 245], ⟨areaIndex (2,7,9), true, (171493/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 3,8, false⟩, [138, 15, 17, 228, 237, 83, 232], ⟨areaIndex (3,7,8), true, (112291/1000000)⟩⟩, ⟨.polynomial 43, [54, 216], ⟨areaIndex (0,4,8), true, (220211/1000000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (0,4,8), true, (220211/1000000)⟩, ⟨areaIndex (3,7,8), true, (112291/1000000)⟩, ⟨areaIndex (2,7,9), true, (171493/1000000)⟩, ⟨areaIndex (2,1,7), true, (308341/1000000)⟩, ⟨areaIndex (0,7,9), true, (75473/500000)⟩, ⟨areaIndex (0,5,7), true, (23527/200000)⟩, ⟨areaIndex (0,2,7), true, (194641/1000000)⟩, ⟨areaIndex (2,6,9), true, (10203/100000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 44, [30, 201], ⟨areaIndex (0,1,8), true, (228249/1000000)⟩⟩, ⟨.polynomial 47, [267, 5, 224], ⟨areaIndex (0,4,9), true, (168473/500000)⟩⟩, ⟨.polynomial 48, [260, 11, 41], ⟨areaIndex (2,3,5), true, (196719/500000)⟩⟩, ⟨.polynomial 49, [261, 11, 38], ⟨areaIndex (2,3,1), true, (358021/1000000)⟩⟩, ⟨.polynomial 50, [262, 16, 17], ⟨areaIndex (2,3,7), true, (152301/500000)⟩⟩, ⟨.polynomial 51, [38, 8, 232], ⟨areaIndex (2,4,1), true, (126697/250000)⟩⟩, ⟨.polynomial 52, [259, 252, 24], ⟨areaIndex (2,4,8), true, (360389/1000000)⟩⟩, ⟨.polynomial 53, [40, 9, 230], ⟨areaIndex (2,4,9), true, (18497/50000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (2,4,9), true, (18497/50000)⟩, ⟨areaIndex (2,4,8), true, (360389/1000000)⟩, ⟨areaIndex (2,4,1), true, (126697/250000)⟩, ⟨areaIndex (2,3,7), true, (152301/500000)⟩, ⟨areaIndex (2,3,1), true, (358021/1000000)⟩, ⟨areaIndex (2,3,5), true, (196719/500000)⟩, ⟨areaIndex (0,4,9), true, (168473/500000)⟩, ⟨areaIndex (0,1,8), true, (228249/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 54, [16, 254, 24], ⟨areaIndex (2,1,8), true, (218709/500000)⟩⟩, ⟨.polynomial 55, [21, 255, 24], ⟨areaIndex (2,7,8), true, (14403/40000)⟩⟩, ⟨.polynomial 56, [256, 17, 24], ⟨areaIndex (2,8,9), true, (73941/200000)⟩⟩, ⟨.polynomial 4, [289, 5, 287, 40, 221], ⟨areaIndex (0,2,4), true, (13067/50000)⟩⟩, ⟨.polynomial 80, [290, 261, 288, 9, 222], ⟨areaIndex (0,2,5), true, (80819/500000)⟩⟩, ⟨.polynomial 57, [7, 259, 266, 4, 220], ⟨areaIndex (2,1,6), true, (133049/1000000)⟩⟩, ⟨.polynomial 58, [267, 3, 6, 260, 221], ⟨areaIndex (2,6,9), true, (3257/31250)⟩⟩, ⟨.polynomial 71, [11, 100, 271, 253, 226], ⟨areaIndex (3,1,8), true, (18439/125000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (3,1,8), true, (18439/125000)⟩, ⟨areaIndex (2,6,9), true, (3257/31250)⟩, ⟨areaIndex (2,1,6), true, (133049/1000000)⟩, ⟨areaIndex (0,2,5), true, (80819/500000)⟩, ⟨areaIndex (0,2,4), true, (13067/50000)⟩, ⟨areaIndex (2,8,9), true, (73941/200000)⟩, ⟨areaIndex (2,7,8), true, (14403/40000)⟩, ⟨areaIndex (2,1,8), true, (218709/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 60, [10, 245, 9, 247, 225], ⟨areaIndex (4,1,8), true, (132813/1000000)⟩⟩, ⟨.polynomial 81, [43, 238, 266, 245, 219], ⟨areaIndex (2,5,9), true, (18877/200000)⟩⟩, ⟨.polynomial 72, [274, 238, 7, 103, 224], ⟨areaIndex (3,8,9), true, (98399/1000000)⟩⟩, ⟨.polynomial 73, [104, 294, 105, 289, 275, 30, 230], ⟨areaIndex (0,6,8), true, (2819/25000)⟩⟩, ⟨.polynomial 61, [3, 26, 11, 286, 13, 56, 228], ⟨areaIndex (0,7,8), true, (157719/1000000)⟩⟩, ⟨.polynomial 18, [50, 283, 262, 294, 17, 19, 229], ⟨areaIndex (0,3,9), true, (218133/1000000)⟩⟩, ⟨.polynomial 75, [5, 295, 13, 20, 15, 284, 230], ⟨areaIndex (0,8,9), true, (44097/200000)⟩⟩, ⟨.polynomial 76, [294, 269, 34, 279, 293, 109, 240], ⟨areaIndex (3,5,6), true, (7351/40000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (3,5,6), true, (7351/40000)⟩, ⟨areaIndex (0,8,9), true, (44097/200000)⟩, ⟨areaIndex (0,3,9), true, (218133/1000000)⟩, ⟨areaIndex (0,7,8), true, (157719/1000000)⟩, ⟨areaIndex (0,6,8), true, (2819/25000)⟩, ⟨areaIndex (3,8,9), true, (98399/1000000)⟩, ⟨areaIndex (2,5,9), true, (18877/200000)⟩, ⟨areaIndex (4,1,8), true, (132813/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 82, [295, 14, 261, 56, 29, 280, 230], ⟨areaIndex (0,3,7), true, (114107/500000)⟩⟩, ⟨.polynomial 83, [295, 15, 46, 281, 0, 271, 242], ⟨areaIndex (3,6,7), true, (29679/250000)⟩⟩, ⟨.polynomial 77, [296, 15, 36, 282, 4, 272, 243], ⟨areaIndex (3,6,9), true, (29543/250000)⟩⟩, ⟨.polynomial 62, [268, 273, 47, 283, 62, 20, 232], ⟨areaIndex (3,4,6), true, (38119/250000)⟩⟩, ⟨.polynomial 84, [266, 18, 250, 284, 265, 19, 234], ⟨areaIndex (3,1,7), true, (15053/62500)⟩⟩, ⟨.polynomial 22, [59, 266, 256, 300, 295, 267, 233], ⟨areaIndex (0,1,7), true, (99677/500000)⟩⟩, ⟨.polynomial 27, [24, 300, 60, 288, 306, 2, 248], ⟨areaIndex (3,1,6), true, (28149/200000)⟩⟩, ⟨.polynomial 85, [302, 258, 268, 61, 6, 262, 234], ⟨areaIndex (0,5,7), true, (118037/1000000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (0,5,7), true, (118037/1000000)⟩, ⟨areaIndex (3,1,6), true, (28149/200000)⟩, ⟨areaIndex (0,1,7), true, (99677/500000)⟩, ⟨areaIndex (3,1,7), true, (15053/62500)⟩, ⟨areaIndex (3,4,6), true, (38119/250000)⟩, ⟨areaIndex (3,6,9), true, (29543/250000)⟩, ⟨areaIndex (3,6,7), true, (29679/250000)⟩, ⟨areaIndex (0,3,7), true, (114107/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 28, [29, 259, 269, 26, 27, 263, 235], ⟨areaIndex (2,5,7), true, (138439/1000000)⟩⟩, ⟨.polynomial 64, [311, 260, 29, 299, 309, 273, 132], ⟨areaIndex (2,4,7), true, (53883/500000)⟩⟩, ⟨.polynomial 78, [309, 14, 280], ⟨areaIndex (0,2,8), true, (7469/25000)⟩⟩, ⟨.polynomial 29, [301, 3, 265], ⟨areaIndex (0,4,5), true, (304037/1000000)⟩⟩, ⟨.polynomial 30, [302, 6, 263], ⟨areaIndex (0,4,1), true, (192677/500000)⟩⟩, ⟨.polynomial 32, [295, 290, 9], ⟨areaIndex (2,3,4), true, (84619/250000)⟩⟩, ⟨.polynomial 34, [296, 24, 7], ⟨areaIndex (2,3,1), true, (183397/500000)⟩⟩, ⟨.polynomial 66, [297, 24, 12], ⟨areaIndex (2,3,9), true, (78849/250000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (2,3,9), true, (78849/250000)⟩, ⟨areaIndex (2,3,1), true, (183397/500000)⟩, ⟨areaIndex (2,3,4), true, (84619/250000)⟩, ⟨areaIndex (0,4,1), true, (192677/500000)⟩, ⟨areaIndex (0,4,5), true, (304037/1000000)⟩, ⟨areaIndex (0,2,8), true, (7469/25000)⟩, ⟨areaIndex (2,4,7), true, (53883/500000)⟩, ⟨areaIndex (2,5,7), true, (138439/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 67, [6, 7, 270], ⟨areaIndex (2,4,5), true, (67841/200000)⟩⟩, ⟨.polynomial 68, [7, 44, 268], ⟨areaIndex (2,4,1), true, (509107/1000000)⟩⟩, ⟨.polynomial 36, [8, 44, 265], ⟨areaIndex (2,4,9), true, (372259/1000000)⟩⟩, ⟨.polynomial 37, [29, 289, 59], ⟨areaIndex (2,1,8), true, (110779/250000)⟩⟩, ⟨.polynomial 39, [290, 29, 58], ⟨areaIndex (2,8,9), true, (371899/1000000)⟩⟩, ⟨.polynomial 86, [285, 16, 272], ⟨areaIndex (3,4,1), true, (13339/31250)⟩⟩, ⟨.polynomial 87, [0], ⟨areaIndex (4,5,1), false, (17911/31250)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [266, 305, 317, 322, 10, 5, 1], ⟨areaIndex (4,1,6), true, (105203/250000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (4,1,6), true, (105203/250000)⟩, ⟨areaIndex (4,5,1), false, (17911/31250)⟩, ⟨areaIndex (3,4,1), true, (13339/31250)⟩, ⟨areaIndex (2,8,9), true, (371899/1000000)⟩, ⟨areaIndex (2,1,8), true, (110779/250000)⟩, ⟨areaIndex (2,4,9), true, (372259/1000000)⟩, ⟨areaIndex (2,4,1), true, (509107/1000000)⟩, ⟨areaIndex (2,4,5), true, (67841/200000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [267, 306, 318, 323, 314, 14, 288], ⟨areaIndex (4,6,7), true, (12021/125000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,8, true⟩, [268, 307, 319, 324, 49, 42, 288], ⟨areaIndex (4,6,8), true, (22209/125000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,7, true⟩, [269, 308, 320, 325, 18, 17, 287], ⟨areaIndex (5,6,7), true, (54061/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,8, true⟩, [270, 309, 321, 326, 50, 7, 35], ⟨areaIndex (1,6,8), true, (114133/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 7,8, true⟩, [271, 310, 322, 327, 31, 42, 53], ⟨areaIndex (6,7,8), true, (21901/125000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 8,9, false⟩, [272, 311, 323, 328, 30, 8, 34], ⟨areaIndex (6,8,9), true, (183283/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [267, 281, 24, 320, 329, 307, 40], ⟨areaIndex (2,6,7), true, (48973/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [267, 27, 308, 313, 42, 326, 19], ⟨areaIndex (0,5,6), true, (54683/250000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (0,5,6), true, (54683/250000)⟩, ⟨areaIndex (2,6,7), true, (48973/500000)⟩, ⟨areaIndex (6,8,9), true, (183283/1000000)⟩, ⟨areaIndex (6,7,8), true, (21901/125000)⟩, ⟨areaIndex (1,6,8), true, (114133/500000)⟩, ⟨areaIndex (5,6,7), true, (54061/500000)⟩, ⟨areaIndex (4,6,8), true, (22209/125000)⟩, ⟨areaIndex (4,6,7), true, (12021/125000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 0,1, true⟩, [263, 6, 302, 309, 332, 19, 55], ⟨areaIndex (0,1,6), true, (76627/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,9, true⟩, [264, 7, 303, 310, 330, 55, 34], ⟨areaIndex (0,6,9), true, (72669/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,5, true⟩, [265, 8, 304, 311, 17, 144], ⟨areaIndex (2,5,6), true, (29387/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [266, 9, 305, 312, 17, 15], ⟨areaIndex (2,1,6), true, (134179/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,9, true⟩, [267, 10, 306, 313, 17, 15], ⟨areaIndex (2,6,9), true, (5243/50000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,2, false⟩, [265, 291, 298, 301, 339, 49, 48], ⟨areaIndex (0,2,7), true, (19671/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [266, 292, 299, 302, 40, 60, 325], ⟨areaIndex (0,7,9), true, (76317/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [267, 293, 300, 303, 24, 21, 312], ⟨areaIndex (2,1,7), true, (311561/1000000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (2,1,7), true, (311561/1000000)⟩, ⟨areaIndex (0,7,9), true, (76317/500000)⟩, ⟨areaIndex (0,2,7), true, (19671/100000)⟩, ⟨areaIndex (2,6,9), true, (5243/50000)⟩, ⟨areaIndex (2,1,6), true, (134179/1000000)⟩, ⟨areaIndex (2,5,6), true, (29387/250000)⟩, ⟨areaIndex (0,6,9), true, (72669/500000)⟩, ⟨areaIndex (0,1,6), true, (76627/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [268, 294, 301, 304, 24, 21, 46], ⟨areaIndex (2,7,9), true, (10937/62500)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 3,8, false⟩, [205, 14, 16, 295, 304, 150, 299], ⟨areaIndex (3,7,8), true, (112391/1000000)⟩⟩, ⟨.polynomial 43, [59, 283], ⟨areaIndex (0,4,8), true, (55931/250000)⟩⟩, ⟨.polynomial 44, [30, 268], ⟨areaIndex (0,1,8), true, (228473/1000000)⟩⟩, ⟨.polynomial 47, [334, 5, 291], ⟨areaIndex (0,4,9), true, (169317/500000)⟩⟩, ⟨.polynomial 48, [327, 10, 45], ⟨areaIndex (2,3,5), true, (394323/1000000)⟩⟩, ⟨.polynomial 49, [328, 10, 39], ⟨areaIndex (2,3,1), true, (91981/250000)⟩⟩, ⟨.polynomial 50, [329, 16, 45], ⟨areaIndex (2,3,7), true, (154831/500000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (2,3,7), true, (154831/500000)⟩, ⟨areaIndex (2,3,1), true, (91981/250000)⟩, ⟨areaIndex (2,3,5), true, (394323/1000000)⟩, ⟨areaIndex (0,4,9), true, (169317/500000)⟩, ⟨areaIndex (0,1,8), true, (228473/1000000)⟩, ⟨areaIndex (0,4,8), true, (55931/250000)⟩, ⟨areaIndex (3,7,8), true, (112391/1000000)⟩, ⟨areaIndex (2,7,9), true, (10937/62500)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 51, [38, 8, 299], ⟨areaIndex (2,4,1), true, (512327/1000000)⟩⟩, ⟨.polynomial 52, [326, 319, 23], ⟨areaIndex (2,4,8), true, (45459/125000)⟩⟩, ⟨.polynomial 53, [40, 9, 297], ⟨areaIndex (2,4,9), true, (187879/500000)⟩⟩, ⟨.polynomial 54, [15, 321, 23], ⟨areaIndex (2,1,8), true, (91089/200000)⟩⟩, ⟨.polynomial 55, [21, 322, 23], ⟨areaIndex (2,7,8), true, (183077/500000)⟩⟩, ⟨.polynomial 56, [323, 16, 23], ⟨areaIndex (2,8,9), true, (381143/1000000)⟩⟩, ⟨.polynomial 4, [356, 5, 354, 40, 288], ⟨areaIndex (0,2,4), true, (264273/1000000)⟩⟩, ⟨.polynomial 80, [357, 328, 355, 9, 289], ⟨areaIndex (0,2,5), true, (161763/1000000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (0,2,5), true, (161763/1000000)⟩, ⟨areaIndex (0,2,4), true, (264273/1000000)⟩, ⟨areaIndex (2,8,9), true, (381143/1000000)⟩, ⟨areaIndex (2,7,8), true, (183077/500000)⟩, ⟨areaIndex (2,1,8), true, (91089/200000)⟩, ⟨areaIndex (2,4,9), true, (187879/500000)⟩, ⟨areaIndex (2,4,8), true, (45459/125000)⟩, ⟨areaIndex (2,4,1), true, (512327/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 57, [7, 326, 333, 4, 287], ⟨areaIndex (2,1,6), true, (13637/100000)⟩⟩, ⟨.polynomial 58, [334, 3, 6, 327, 288], ⟨areaIndex (2,6,9), true, (21331/200000)⟩⟩, ⟨.polynomial 71, [11, 167, 338, 320, 293], ⟨areaIndex (3,1,8), true, (75071/500000)⟩⟩, ⟨.polynomial 60, [10, 312, 9, 314, 292], ⟨areaIndex (4,1,8), true, (134147/1000000)⟩⟩, ⟨.polynomial 81, [43, 305, 333, 312, 37], ⟨areaIndex (2,5,9), true, (47901/500000)⟩⟩, ⟨.polynomial 72, [341, 305, 7, 170, 291], ⟨areaIndex (3,8,9), true, (809/8000)⟩⟩, ⟨.polynomial 73, [171, 361, 172, 356, 342, 30, 297], ⟨areaIndex (0,6,8), true, (112853/1000000)⟩⟩, ⟨.polynomial 88, [58, 362, 23, 357, 15, 30, 297], ⟨areaIndex (0,6,7), true, (74873/500000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (0,6,7), true, (74873/500000)⟩, ⟨areaIndex (0,6,8), true, (112853/1000000)⟩, ⟨areaIndex (3,8,9), true, (809/8000)⟩, ⟨areaIndex (2,5,9), true, (47901/500000)⟩, ⟨areaIndex (4,1,8), true, (134147/1000000)⟩, ⟨areaIndex (3,1,8), true, (75071/500000)⟩, ⟨areaIndex (2,6,9), true, (21331/200000)⟩, ⟨areaIndex (2,1,6), true, (13637/100000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 61, [4, 26, 12, 354, 14, 58, 296], ⟨areaIndex (0,7,8), true, (80573/500000)⟩⟩, ⟨.polynomial 18, [51, 351, 43, 362, 18, 20, 297], ⟨areaIndex (0,3,9), true, (27919/125000)⟩⟩, ⟨.polynomial 75, [6, 363, 14, 21, 16, 352, 298], ⟨areaIndex (0,8,9), true, (114391/500000)⟩⟩, ⟨.polynomial 76, [362, 337, 35, 347, 361, 177, 308], ⟨areaIndex (3,5,6), true, (183897/1000000)⟩⟩, ⟨.polynomial 82, [363, 15, 329, 57, 60, 348, 298], ⟨areaIndex (0,3,7), true, (57833/250000)⟩⟩, ⟨.polynomial 83, [363, 16, 5, 349, 0, 339, 310], ⟨areaIndex (3,6,7), true, (60367/500000)⟩⟩, ⟨.polynomial 77, [364, 16, 36, 350, 4, 340, 311], ⟨areaIndex (3,6,9), true, (60577/500000)⟩⟩, ⟨.polynomial 62, [49, 341, 47, 351, 64, 21, 300], ⟨areaIndex (3,4,6), true, (77453/500000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (3,4,6), true, (77453/500000)⟩, ⟨areaIndex (3,6,9), true, (60577/500000)⟩, ⟨areaIndex (3,6,7), true, (60367/500000)⟩, ⟨areaIndex (0,3,7), true, (57833/250000)⟩, ⟨areaIndex (3,5,6), true, (183897/1000000)⟩, ⟨areaIndex (0,8,9), true, (114391/500000)⟩, ⟨areaIndex (0,3,9), true, (27919/125000)⟩, ⟨areaIndex (0,7,8), true, (80573/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 84, [334, 19, 318, 352, 333, 20, 302], ⟨areaIndex (3,1,7), true, (245919/1000000)⟩⟩, ⟨.polynomial 22, [60, 334, 324, 368, 363, 335, 301], ⟨areaIndex (0,1,7), true, (39883/200000)⟩⟩, ⟨.polynomial 27, [25, 368, 61, 356, 374, 2, 316], ⟨areaIndex (3,1,6), true, (14187/100000)⟩⟩, ⟨.polynomial 85, [370, 326, 336, 62, 6, 330, 302], ⟨areaIndex (0,5,7), true, (118517/1000000)⟩⟩, ⟨.polynomial 28, [30, 327, 337, 27, 28, 331, 303], ⟨areaIndex (2,5,7), true, (139833/1000000)⟩⟩, ⟨.polynomial 64, [379, 328, 30, 367, 377, 341, 200], ⟨areaIndex (2,4,7), true, (27307/250000)⟩⟩, ⟨.polynomial 78, [377, 15, 348], ⟨areaIndex (0,2,8), true, (298853/1000000)⟩⟩, ⟨.polynomial 29, [369, 3, 333], ⟨areaIndex (0,4,5), true, (304517/1000000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (0,4,5), true, (304517/1000000)⟩, ⟨areaIndex (0,2,8), true, (298853/1000000)⟩, ⟨areaIndex (2,4,7), true, (27307/250000)⟩, ⟨areaIndex (2,5,7), true, (139833/1000000)⟩, ⟨areaIndex (0,5,7), true, (118517/1000000)⟩, ⟨areaIndex (3,1,6), true, (14187/100000)⟩, ⟨areaIndex (0,1,7), true, (39883/200000)⟩, ⟨areaIndex (3,1,7), true, (245919/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 30, [370, 6, 331], ⟨areaIndex (0,4,1), true, (77083/200000)⟩⟩, ⟨.polynomial 32, [363, 358, 9], ⟨areaIndex (2,3,4), true, (170453/500000)⟩⟩, ⟨.polynomial 34, [364, 25, 7], ⟨areaIndex (2,3,1), true, (9281/25000)⟩⟩, ⟨.polynomial 66, [365, 25, 12], ⟨areaIndex (2,3,9), true, (320809/1000000)⟩⟩, ⟨.polynomial 67, [6, 7, 338], ⟨areaIndex (2,4,5), true, (342061/1000000)⟩⟩, ⟨.polynomial 68, [7, 45, 336], ⟨areaIndex (2,4,1), true, (513789/1000000)⟩⟩, ⟨.polynomial 36, [8, 45, 333], ⟨areaIndex (2,4,9), true, (18861/50000)⟩⟩, ⟨.polynomial 37, [30, 357, 59], ⟨areaIndex (2,1,8), true, (114409/250000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (2,1,8), true, (114409/250000)⟩, ⟨areaIndex (2,4,9), true, (18861/50000)⟩, ⟨areaIndex (2,4,1), true, (513789/1000000)⟩, ⟨areaIndex (2,4,5), true, (342061/1000000)⟩, ⟨areaIndex (2,3,9), true, (320809/1000000)⟩, ⟨areaIndex (2,3,1), true, (9281/25000)⟩, ⟨areaIndex (2,3,4), true, (170453/500000)⟩, ⟨areaIndex (0,4,1), true, (77083/200000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 39, [358, 30, 58], ⟨areaIndex (2,8,9), true, (191469/500000)⟩⟩, ⟨.polynomial 86, [353, 16, 340], ⟨areaIndex (3,4,1), true, (431919/1000000)⟩⟩, ⟨.polynomial 87, [0], ⟨areaIndex (4,5,1), false, (568081/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [334, 373, 385, 390, 10, 5, 1], ⟨areaIndex (4,1,6), true, (21147/50000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [335, 374, 386, 391, 382, 14, 356], ⟨areaIndex (4,6,7), true, (48241/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,8, true⟩, [336, 375, 387, 392, 50, 43, 356], ⟨areaIndex (4,6,8), true, (179131/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,7, true⟩, [337, 376, 388, 393, 18, 17, 355], ⟨areaIndex (5,6,7), true, (27131/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,8, true⟩, [338, 377, 389, 394, 51, 7, 36], ⟨areaIndex (1,6,8), true, (58233/250000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (1,6,8), true, (58233/250000)⟩, ⟨areaIndex (5,6,7), true, (27131/250000)⟩, ⟨areaIndex (4,6,8), true, (179131/1000000)⟩, ⟨areaIndex (4,6,7), true, (48241/500000)⟩, ⟨areaIndex (4,1,6), true, (21147/50000)⟩, ⟨areaIndex (4,5,1), false, (568081/1000000)⟩, ⟨areaIndex (3,4,1), true, (431919/1000000)⟩, ⟨areaIndex (2,8,9), true, (191469/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 7,8, true⟩, [339, 378, 390, 395, 31, 43, 54], ⟨areaIndex (6,7,8), true, (35461/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 8,9, false⟩, [340, 379, 391, 396, 30, 8, 35], ⟨areaIndex (6,8,9), true, (47247/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [335, 349, 24, 388, 397, 375, 41], ⟨areaIndex (2,6,7), true, (24589/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [335, 27, 376, 381, 43, 394, 19], ⟨areaIndex (0,5,6), true, (218889/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,1, true⟩, [331, 6, 370, 377, 400, 19, 56], ⟨areaIndex (0,1,6), true, (76647/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,9, true⟩, [332, 7, 371, 378, 398, 56, 34], ⟨areaIndex (0,6,9), true, (29349/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,5, true⟩, [333, 8, 372, 379, 17, 212], ⟨areaIndex (2,5,6), true, (117951/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [334, 9, 373, 380, 17, 15], ⟨areaIndex (2,1,6), true, (34221/250000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (2,1,6), true, (34221/250000)⟩, ⟨areaIndex (2,5,6), true, (117951/1000000)⟩, ⟨areaIndex (0,6,9), true, (29349/200000)⟩, ⟨areaIndex (0,1,6), true, (76647/500000)⟩, ⟨areaIndex (0,5,6), true, (218889/1000000)⟩, ⟨areaIndex (2,6,7), true, (24589/250000)⟩, ⟨areaIndex (6,8,9), true, (47247/250000)⟩, ⟨areaIndex (6,7,8), true, (35461/200000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 2,9, true⟩, [335, 10, 374, 381, 17, 15], ⟨areaIndex (2,6,9), true, (53557/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,2, false⟩, [333, 359, 366, 369, 407, 50, 49], ⟨areaIndex (0,2,7), true, (49317/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [334, 360, 367, 370, 40, 61, 393], ⟨areaIndex (0,7,9), true, (123/800)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [335, 361, 368, 371, 24, 21, 380], ⟨areaIndex (2,1,7), true, (78259/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [336, 362, 369, 372, 24, 21, 47], ⟨areaIndex (2,7,9), true, (177627/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 3,8, false⟩, [273, 14, 16, 363, 372, 218, 367], ⟨areaIndex (3,7,8), true, (22491/200000)⟩⟩, ⟨.polynomial 43, [60, 351], ⟨areaIndex (0,4,8), true, (112881/500000)⟩⟩, ⟨.polynomial 44, [30, 336], ⟨areaIndex (0,1,8), true, (228509/1000000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (0,1,8), true, (228509/1000000)⟩, ⟨areaIndex (0,4,8), true, (112881/500000)⟩, ⟨areaIndex (3,7,8), true, (22491/200000)⟩, ⟨areaIndex (2,7,9), true, (177627/1000000)⟩, ⟨areaIndex (2,1,7), true, (78259/250000)⟩, ⟨areaIndex (0,7,9), true, (123/800)⟩, ⟨areaIndex (0,2,7), true, (49317/250000)⟩, ⟨areaIndex (2,6,9), true, (53557/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 89, [62, 341], ⟨areaIndex (4,1,8), true, (27051/200000)⟩⟩, ⟨.polynomial 47, [403, 6, 360], ⟨areaIndex (0,4,9), true, (1359/4000)⟩⟩, ⟨.polynomial 48, [396, 11, 46], ⟨areaIndex (2,3,5), true, (12339/31250)⟩⟩, ⟨.polynomial 49, [397, 11, 40], ⟨areaIndex (2,3,1), true, (185877/500000)⟩⟩, ⟨.polynomial 50, [398, 17, 46], ⟨areaIndex (2,3,7), true, (31209/100000)⟩⟩, ⟨.polynomial 51, [39, 9, 368], ⟨areaIndex (2,4,1), true, (8051/15625)⟩⟩, ⟨.polynomial 52, [395, 388, 24], ⟨areaIndex (2,4,8), true, (365131/1000000)⟩⟩, ⟨.polynomial 53, [41, 10, 366], ⟨areaIndex (2,4,9), true, (75971/200000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (2,4,9), true, (75971/200000)⟩, ⟨areaIndex (2,4,8), true, (365131/1000000)⟩, ⟨areaIndex (2,4,1), true, (8051/15625)⟩, ⟨areaIndex (2,3,7), true, (31209/100000)⟩, ⟨areaIndex (2,3,1), true, (185877/500000)⟩, ⟨areaIndex (2,3,5), true, (12339/31250)⟩, ⟨areaIndex (0,4,9), true, (1359/4000)⟩, ⟨areaIndex (4,1,8), true, (27051/200000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 54, [16, 390, 24], ⟨areaIndex (2,1,8), true, (14463/31250)⟩⟩, ⟨.polynomial 55, [22, 391, 24], ⟨areaIndex (2,7,8), true, (368661/1000000)⟩⟩, ⟨.polynomial 56, [392, 17, 24], ⟨areaIndex (2,8,9), true, (194551/500000)⟩⟩, ⟨.polynomial 4, [425, 5, 423, 41, 357], ⟨areaIndex (0,2,4), true, (265857/1000000)⟩⟩, ⟨.polynomial 80, [426, 397, 424, 9, 358], ⟨areaIndex (0,2,5), true, (161837/1000000)⟩⟩, ⟨.polynomial 57, [7, 395, 402, 4, 356], ⟨areaIndex (2,1,6), true, (68911/500000)⟩⟩, ⟨.polynomial 58, [403, 3, 6, 396, 357], ⟨areaIndex (2,6,9), true, (54177/500000)⟩⟩, ⟨.polynomial 71, [11, 236, 407, 389, 362], ⟨areaIndex (3,1,8), true, (3779/25000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (3,1,8), true, (3779/25000)⟩, ⟨areaIndex (2,6,9), true, (54177/500000)⟩, ⟨areaIndex (2,1,6), true, (68911/500000)⟩, ⟨areaIndex (0,2,5), true, (161837/1000000)⟩, ⟨areaIndex (0,2,4), true, (265857/1000000)⟩, ⟨areaIndex (2,8,9), true, (194551/500000)⟩, ⟨areaIndex (2,7,8), true, (368661/1000000)⟩, ⟨areaIndex (2,1,8), true, (14463/31250)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 81, [43, 373, 401, 380, 37], ⟨areaIndex (2,5,9), true, (777/8000)⟩⟩, ⟨.polynomial 72, [409, 373, 6, 238, 359], ⟨areaIndex (3,8,9), true, (103021/1000000)⟩⟩, ⟨.polynomial 73, [239, 429, 240, 424, 410, 30, 365], ⟨areaIndex (0,6,8), true, (14109/125000)⟩⟩, ⟨.polynomial 88, [58, 430, 23, 425, 14, 30, 365], ⟨areaIndex (0,6,7), true, (151251/1000000)⟩⟩, ⟨.polynomial 61, [19, 26, 11, 422, 13, 58, 364], ⟨areaIndex (0,7,8), true, (8131/50000)⟩⟩, ⟨.polynomial 18, [51, 419, 43, 430, 17, 19, 365], ⟨areaIndex (0,3,9), true, (2261/10000)⟩⟩, ⟨.polynomial 75, [21, 431, 13, 20, 15, 420, 366], ⟨areaIndex (0,8,9), true, (232491/1000000)⟩⟩, ⟨.polynomial 76, [430, 405, 35, 415, 429, 245, 376], ⟨areaIndex (3,5,6), true, (91961/500000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (3,5,6), true, (91961/500000)⟩, ⟨areaIndex (0,8,9), true, (232491/1000000)⟩, ⟨areaIndex (0,3,9), true, (2261/10000)⟩, ⟨areaIndex (0,7,8), true, (8131/50000)⟩, ⟨areaIndex (0,6,7), true, (151251/1000000)⟩, ⟨areaIndex (0,6,8), true, (14109/125000)⟩, ⟨areaIndex (3,8,9), true, (103021/1000000)⟩, ⟨areaIndex (2,5,9), true, (777/8000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 82, [431, 14, 397, 57, 60, 416, 366], ⟨areaIndex (0,3,7), true, (29083/125000)⟩⟩, ⟨.polynomial 83, [431, 15, 5, 417, 0, 407, 378], ⟨areaIndex (3,6,7), true, (121597/1000000)⟩⟩, ⟨.polynomial 77, [432, 15, 36, 418, 4, 408, 379], ⟨areaIndex (3,6,9), true, (15389/125000)⟩⟩, ⟨.polynomial 62, [49, 409, 47, 419, 64, 20, 368], ⟨areaIndex (3,4,6), true, (156437/1000000)⟩⟩, ⟨.polynomial 84, [402, 18, 386, 420, 401, 19, 370], ⟨areaIndex (3,1,7), true, (62001/250000)⟩⟩, ⟨.polynomial 22, [60, 402, 392, 436, 431, 403, 369], ⟨areaIndex (0,1,7), true, (3116/15625)⟩⟩, ⟨.polynomial 27, [24, 436, 61, 424, 442, 2, 384], ⟨areaIndex (3,1,6), true, (1781/12500)⟩⟩, ⟨.polynomial 85, [438, 394, 404, 62, 6, 398, 370], ⟨areaIndex (0,5,7), true, (118711/1000000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (0,5,7), true, (118711/1000000)⟩, ⟨areaIndex (3,1,6), true, (1781/12500)⟩, ⟨areaIndex (0,1,7), true, (3116/15625)⟩, ⟨areaIndex (3,1,7), true, (62001/250000)⟩, ⟨areaIndex (3,4,6), true, (156437/1000000)⟩, ⟨areaIndex (3,6,9), true, (15389/125000)⟩, ⟨areaIndex (3,6,7), true, (121597/1000000)⟩, ⟨areaIndex (0,3,7), true, (29083/125000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 28, [29, 395, 405, 26, 27, 399, 371], ⟨areaIndex (2,5,7), true, (140543/1000000)⟩⟩, ⟨.polynomial 64, [447, 396, 29, 435, 445, 409, 268], ⟨areaIndex (2,4,7), true, (109793/1000000)⟩⟩, ⟨.polynomial 78, [445, 15, 416], ⟨areaIndex (0,2,8), true, (37359/125000)⟩⟩, ⟨.polynomial 29, [437, 3, 401], ⟨areaIndex (0,4,5), true, (304711/1000000)⟩⟩, ⟨.polynomial 30, [438, 6, 399], ⟨areaIndex (0,4,1), true, (24089/62500)⟩⟩, ⟨.polynomial 32, [431, 426, 9], ⟨areaIndex (2,3,4), true, (342437/1000000)⟩⟩, ⟨.polynomial 34, [432, 24, 7], ⟨areaIndex (2,3,1), true, (186651/500000)⟩⟩, ⟨.polynomial 66, [433, 24, 12], ⟨areaIndex (2,3,9), true, (162233/500000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (2,3,9), true, (162233/500000)⟩, ⟨areaIndex (2,3,1), true, (186651/500000)⟩, ⟨areaIndex (2,3,4), true, (342437/1000000)⟩, ⟨areaIndex (0,4,1), true, (24089/62500)⟩, ⟨areaIndex (0,4,5), true, (304711/1000000)⟩, ⟨areaIndex (0,2,8), true, (37359/125000)⟩, ⟨areaIndex (2,4,7), true, (109793/1000000)⟩, ⟨areaIndex (2,5,7), true, (140543/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 67, [6, 7, 406], ⟨areaIndex (2,4,5), true, (42917/125000)⟩⟩, ⟨.polynomial 68, [7, 45, 404], ⟨areaIndex (2,4,1), true, (515829/1000000)⟩⟩, ⟨.polynomial 36, [8, 45, 401], ⟨areaIndex (2,4,9), true, (19021/50000)⟩⟩, ⟨.polynomial 37, [29, 425, 59], ⟨areaIndex (2,1,8), true, (231877/500000)⟩⟩, ⟨.polynomial 39, [426, 29, 58], ⟨areaIndex (2,8,9), true, (195171/500000)⟩⟩, ⟨.polynomial 86, [421, 16, 408], ⟨areaIndex (3,4,1), true, (108501/250000)⟩⟩, ⟨.polynomial 87, [0], ⟨areaIndex (4,5,1), false, (141499/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [402, 441, 453, 458, 10, 5, 1], ⟨areaIndex (4,1,6), true, (42383/100000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (4,1,6), true, (42383/100000)⟩, ⟨areaIndex (4,5,1), false, (141499/250000)⟩, ⟨areaIndex (3,4,1), true, (108501/250000)⟩, ⟨areaIndex (2,8,9), true, (195171/500000)⟩, ⟨areaIndex (2,1,8), true, (231877/500000)⟩, ⟨areaIndex (2,4,9), true, (19021/50000)⟩, ⟨areaIndex (2,4,1), true, (515829/1000000)⟩, ⟨areaIndex (2,4,5), true, (42917/125000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [403, 442, 454, 459, 450, 14, 424], ⟨areaIndex (4,6,7), true, (96603/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,8, true⟩, [404, 443, 455, 460, 50, 42, 424], ⟨areaIndex (4,6,8), true, (179881/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,7, true⟩, [405, 444, 456, 461, 18, 17, 423], ⟨areaIndex (5,6,7), true, (54359/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,8, true⟩, [406, 445, 457, 462, 51, 7, 35], ⟨areaIndex (1,6,8), true, (234833/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 7,8, true⟩, [407, 446, 458, 463, 31, 42, 54], ⟨areaIndex (6,7,8), true, (35639/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 8,9, false⟩, [408, 447, 459, 464, 30, 8, 35], ⟨areaIndex (6,8,9), true, (38491/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [403, 417, 24, 456, 465, 443, 40], ⟨areaIndex (2,6,7), true, (19707/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [403, 27, 444, 449, 42, 462, 19], ⟨areaIndex (0,5,6), true, (21897/100000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (0,5,6), true, (21897/100000)⟩, ⟨areaIndex (2,6,7), true, (19707/200000)⟩, ⟨areaIndex (6,8,9), true, (38491/200000)⟩, ⟨areaIndex (6,7,8), true, (35639/200000)⟩, ⟨areaIndex (1,6,8), true, (234833/1000000)⟩, ⟨areaIndex (5,6,7), true, (54359/500000)⟩, ⟨areaIndex (4,6,8), true, (179881/1000000)⟩, ⟨areaIndex (4,6,7), true, (96603/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 0,1, true⟩, [399, 6, 438, 445, 468, 19, 56], ⟨areaIndex (0,1,6), true, (1533/10000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,9, true⟩, [400, 7, 439, 446, 466, 55, 34], ⟨areaIndex (0,6,9), true, (5897/40000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,5, true⟩, [401, 8, 440, 447, 17, 280], ⟨areaIndex (2,5,6), true, (118131/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [402, 9, 441, 448, 17, 15], ⟨areaIndex (2,1,6), true, (69017/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,9, true⟩, [403, 10, 442, 449, 17, 15], ⟨areaIndex (2,6,9), true, (108609/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,2, false⟩, [401, 427, 434, 437, 475, 49, 48], ⟨areaIndex (0,2,7), true, (98787/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [402, 428, 435, 438, 40, 60, 461], ⟨areaIndex (0,7,9), true, (77187/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [403, 429, 436, 439, 24, 21, 448], ⟨areaIndex (2,1,7), true, (156849/500000)⟩⟩]
def state49 : List Endpoint := [⟨areaIndex (2,1,7), true, (156849/500000)⟩, ⟨areaIndex (0,7,9), true, (77187/500000)⟩, ⟨areaIndex (0,2,7), true, (98787/500000)⟩, ⟨areaIndex (2,6,9), true, (108609/1000000)⟩, ⟨areaIndex (2,1,6), true, (69017/500000)⟩, ⟨areaIndex (2,5,6), true, (118131/1000000)⟩, ⟨areaIndex (0,6,9), true, (5897/40000)⟩, ⟨areaIndex (0,1,6), true, (1533/10000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [404, 430, 437, 440, 24, 21, 47], ⟨areaIndex (2,7,9), true, (179631/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 3,8, false⟩, [341, 14, 16, 431, 440, 286, 435], ⟨areaIndex (3,7,8), true, (112479/1000000)⟩⟩, ⟨.polynomial 43, [59, 419], ⟨areaIndex (0,4,8), true, (226667/1000000)⟩⟩, ⟨.polynomial 44, [30, 404], ⟨areaIndex (0,1,8), true, (114257/500000)⟩⟩, ⟨.polynomial 89, [61, 409], ⟨areaIndex (4,1,8), true, (67899/500000)⟩⟩, ⟨.polynomial 47, [471, 6, 428], ⟨areaIndex (0,4,9), true, (170187/500000)⟩⟩, ⟨.polynomial 48, [464, 11, 46], ⟨areaIndex (2,3,5), true, (395053/1000000)⟩⟩, ⟨.polynomial 49, [465, 11, 40], ⟨areaIndex (2,3,1), true, (186757/500000)⟩⟩]
def state50 : List Endpoint := [⟨areaIndex (2,3,1), true, (186757/500000)⟩, ⟨areaIndex (2,3,5), true, (395053/1000000)⟩, ⟨areaIndex (0,4,9), true, (170187/500000)⟩, ⟨areaIndex (4,1,8), true, (67899/500000)⟩, ⟨areaIndex (0,1,8), true, (114257/500000)⟩, ⟨areaIndex (0,4,8), true, (226667/1000000)⟩, ⟨areaIndex (3,7,8), true, (112479/1000000)⟩, ⟨areaIndex (2,7,9), true, (179631/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 50, [466, 17, 46], ⟨areaIndex (2,3,7), true, (78283/250000)⟩⟩, ⟨.polynomial 51, [39, 9, 436], ⟨areaIndex (2,4,1), true, (516491/1000000)⟩⟩, ⟨.polynomial 52, [463, 456, 24], ⟨areaIndex (2,4,8), true, (365881/1000000)⟩⟩, ⟨.polynomial 53, [41, 10, 434], ⟨areaIndex (2,4,9), true, (47803/125000)⟩⟩, ⟨.polynomial 54, [16, 458, 24], ⟨areaIndex (2,1,8), true, (465867/1000000)⟩⟩, ⟨.polynomial 55, [22, 459, 24], ⟨areaIndex (2,7,8), true, (36973/100000)⟩⟩, ⟨.polynomial 56, [460, 17, 24], ⟨areaIndex (2,8,9), true, (24629/62500)⟩⟩, ⟨.polynomial 4, [493, 5, 491, 41, 425], ⟨areaIndex (0,2,4), true, (266591/1000000)⟩⟩]
def state51 : List Endpoint := [⟨areaIndex (0,2,4), true, (266591/1000000)⟩, ⟨areaIndex (2,8,9), true, (24629/62500)⟩, ⟨areaIndex (2,7,8), true, (36973/100000)⟩, ⟨areaIndex (2,1,8), true, (465867/1000000)⟩, ⟨areaIndex (2,4,9), true, (47803/125000)⟩, ⟨areaIndex (2,4,8), true, (365881/1000000)⟩, ⟨areaIndex (2,4,1), true, (516491/1000000)⟩, ⟨areaIndex (2,3,7), true, (78283/250000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 80, [494, 465, 492, 9, 426], ⟨areaIndex (0,2,5), true, (80933/500000)⟩⟩, ⟨.polynomial 57, [7, 463, 470, 4, 424], ⟨areaIndex (2,1,6), true, (5537/40000)⟩⟩, ⟨.polynomial 58, [471, 3, 6, 464, 425], ⟨areaIndex (2,6,9), true, (21883/200000)⟩⟩, ⟨.polynomial 71, [11, 304, 475, 457, 430], ⟨areaIndex (3,1,8), true, (151627/1000000)⟩⟩, ⟨.polynomial 81, [43, 441, 469, 448, 37], ⟨areaIndex (2,5,9), true, (24423/250000)⟩⟩, ⟨.polynomial 72, [477, 441, 6, 306, 427], ⟨areaIndex (3,8,9), true, (26051/250000)⟩⟩, ⟨.polynomial 73, [307, 497, 308, 492, 478, 30, 433], ⟨areaIndex (0,6,8), true, (56441/500000)⟩⟩, ⟨.polynomial 88, [58, 498, 23, 493, 14, 30, 433], ⟨areaIndex (0,6,7), true, (151883/1000000)⟩⟩]
def state52 : List Endpoint := [⟨areaIndex (0,6,7), true, (151883/1000000)⟩, ⟨areaIndex (0,6,8), true, (56441/500000)⟩, ⟨areaIndex (3,8,9), true, (26051/250000)⟩, ⟨areaIndex (2,5,9), true, (24423/250000)⟩, ⟨areaIndex (3,1,8), true, (151627/1000000)⟩, ⟨areaIndex (2,6,9), true, (21883/200000)⟩, ⟨areaIndex (2,1,6), true, (5537/40000)⟩, ⟨areaIndex (0,2,5), true, (80933/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 61, [19, 26, 11, 490, 13, 58, 432], ⟨areaIndex (0,7,8), true, (20411/125000)⟩⟩, ⟨.polynomial 18, [51, 487, 43, 498, 17, 19, 433], ⟨areaIndex (0,3,9), true, (28429/125000)⟩⟩, ⟨.polynomial 75, [21, 499, 13, 20, 15, 488, 434], ⟨areaIndex (0,8,9), true, (234143/1000000)⟩⟩, ⟨.polynomial 21, [469, 56, 55, 483, 498, 16, 433], ⟨areaIndex (0,3,4), true, (159061/500000)⟩⟩, ⟨.polynomial 76, [499, 474, 36, 484, 498, 314, 445], ⟨areaIndex (3,5,6), true, (36787/200000)⟩⟩, ⟨.polynomial 82, [500, 15, 466, 58, 61, 485, 435], ⟨areaIndex (0,3,7), true, (58307/250000)⟩⟩, ⟨.polynomial 83, [500, 16, 6, 486, 0, 476, 447], ⟨areaIndex (3,6,7), true, (121963/1000000)⟩⟩, ⟨.polynomial 77, [501, 16, 37, 487, 5, 477, 448], ⟨areaIndex (3,6,9), true, (62119/500000)⟩⟩]
def state53 : List Endpoint := [⟨areaIndex (3,6,9), true, (62119/500000)⟩, ⟨areaIndex (3,6,7), true, (121963/1000000)⟩, ⟨areaIndex (0,3,7), true, (58307/250000)⟩, ⟨areaIndex (3,5,6), true, (36787/200000)⟩, ⟨areaIndex (0,3,4), true, (159061/500000)⟩, ⟨areaIndex (0,8,9), true, (234143/1000000)⟩, ⟨areaIndex (0,3,9), true, (28429/125000)⟩, ⟨areaIndex (0,7,8), true, (20411/125000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 62, [50, 478, 48, 488, 65, 21, 437], ⟨areaIndex (3,4,6), true, (3929/25000)⟩⟩, ⟨.polynomial 84, [471, 19, 455, 489, 470, 20, 439], ⟨areaIndex (3,1,7), true, (124441/500000)⟩⟩, ⟨.polynomial 22, [61, 471, 461, 505, 500, 472, 438], ⟨areaIndex (0,1,7), true, (99713/500000)⟩⟩, ⟨.polynomial 27, [25, 505, 62, 493, 511, 2, 453], ⟨areaIndex (3,1,6), true, (17843/125000)⟩⟩, ⟨.polynomial 85, [507, 463, 473, 63, 6, 467, 439], ⟨areaIndex (0,5,7), true, (118791/1000000)⟩⟩, ⟨.polynomial 28, [30, 464, 474, 27, 28, 468, 440], ⟨areaIndex (2,5,7), true, (70421/500000)⟩⟩, ⟨.polynomial 64, [516, 465, 30, 504, 514, 478, 337], ⟨areaIndex (2,4,7), true, (110053/1000000)⟩⟩, ⟨.polynomial 78, [514, 16, 485], ⟨areaIndex (0,2,8), true, (149441/500000)⟩⟩]
def state54 : List Endpoint := [⟨areaIndex (0,2,8), true, (149441/500000)⟩, ⟨areaIndex (2,4,7), true, (110053/1000000)⟩, ⟨areaIndex (2,5,7), true, (70421/500000)⟩, ⟨areaIndex (0,5,7), true, (118791/1000000)⟩, ⟨areaIndex (3,1,6), true, (17843/125000)⟩, ⟨areaIndex (0,1,7), true, (99713/500000)⟩, ⟨areaIndex (3,1,7), true, (124441/500000)⟩, ⟨areaIndex (3,4,6), true, (3929/25000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 29, [506, 3, 470], ⟨areaIndex (0,4,5), true, (304791/1000000)⟩⟩, ⟨.polynomial 30, [507, 6, 468], ⟨areaIndex (0,4,1), true, (192713/500000)⟩⟩, ⟨.polynomial 32, [500, 495, 9], ⟨areaIndex (2,3,4), true, (8579/25000)⟩⟩, ⟨.polynomial 34, [501, 25, 7], ⟨areaIndex (2,3,1), true, (374169/1000000)⟩⟩, ⟨.polynomial 66, [502, 25, 12], ⟨areaIndex (2,3,9), true, (326653/1000000)⟩⟩, ⟨.polynomial 67, [6, 7, 475], ⟨areaIndex (2,4,5), true, (68779/200000)⟩⟩, ⟨.polynomial 68, [7, 46, 473], ⟨areaIndex (2,4,1), true, (516751/1000000)⟩⟩, ⟨.polynomial 36, [8, 46, 470], ⟨areaIndex (2,4,9), true, (95671/250000)⟩⟩]
def state55 : List Endpoint := [⟨areaIndex (2,4,9), true, (95671/250000)⟩, ⟨areaIndex (2,4,1), true, (516751/1000000)⟩, ⟨areaIndex (2,4,5), true, (68779/200000)⟩, ⟨areaIndex (2,3,9), true, (326653/1000000)⟩, ⟨areaIndex (2,3,1), true, (374169/1000000)⟩, ⟨areaIndex (2,3,4), true, (8579/25000)⟩, ⟨areaIndex (0,4,1), true, (192713/500000)⟩, ⟨areaIndex (0,4,5), true, (304791/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 37, [30, 494, 60], ⟨areaIndex (2,1,8), true, (233129/500000)⟩⟩, ⟨.polynomial 39, [495, 30, 59], ⟨areaIndex (2,8,9), true, (39487/100000)⟩⟩, ⟨.polynomial 86, [490, 16, 477], ⟨areaIndex (3,4,1), true, (217441/500000)⟩⟩, ⟨.polynomial 87, [0], ⟨areaIndex (4,5,1), false, (282559/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [471, 510, 522, 527, 10, 5, 1], ⟨areaIndex (4,1,6), true, (424217/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [472, 511, 523, 528, 519, 14, 493], ⟨areaIndex (4,6,7), true, (96659/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,8, true⟩, [473, 512, 524, 529, 51, 43, 493], ⟨areaIndex (4,6,8), true, (45059/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,7, true⟩, [474, 513, 525, 530, 18, 17, 492], ⟨areaIndex (5,6,7), true, (68/625)⟩⟩]
def state56 : List Endpoint := [⟨areaIndex (5,6,7), true, (68/625)⟩, ⟨areaIndex (4,6,8), true, (45059/250000)⟩, ⟨areaIndex (4,6,7), true, (96659/1000000)⟩, ⟨areaIndex (4,1,6), true, (424217/1000000)⟩, ⟨areaIndex (4,5,1), false, (282559/500000)⟩, ⟨areaIndex (3,4,1), true, (217441/500000)⟩, ⟨areaIndex (2,8,9), true, (39487/100000)⟩, ⟨areaIndex (2,1,8), true, (233129/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 1,8, true⟩, [475, 514, 526, 531, 52, 7, 36], ⟨areaIndex (1,6,8), true, (117819/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 7,8, true⟩, [476, 515, 527, 532, 32, 43, 55], ⟨areaIndex (6,7,8), true, (89291/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 8,9, false⟩, [477, 516, 528, 533, 31, 8, 36], ⟨areaIndex (6,8,9), true, (194457/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [472, 486, 24, 525, 534, 512, 41], ⟨areaIndex (2,6,7), true, (9861/100000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [473, 487, 25, 526, 32, 9], ⟨areaIndex (3,4,7), true, (93001/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [473, 28, 514, 519, 44, 532, 20], ⟨areaIndex (0,5,6), true, (109501/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,1, true⟩, [469, 7, 508, 515, 538, 20, 58], ⟨areaIndex (0,1,6), true, (153301/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,9, true⟩, [470, 8, 509, 516, 536, 57, 36], ⟨areaIndex (0,6,9), true, (73873/500000)⟩⟩]
def state57 : List Endpoint := [⟨areaIndex (0,6,9), true, (73873/500000)⟩, ⟨areaIndex (0,1,6), true, (153301/1000000)⟩, ⟨areaIndex (0,5,6), true, (109501/500000)⟩, ⟨areaIndex (3,4,7), true, (93001/1000000)⟩, ⟨areaIndex (2,6,7), true, (9861/100000)⟩, ⟨areaIndex (6,8,9), true, (194457/1000000)⟩, ⟨areaIndex (6,7,8), true, (89291/500000)⟩, ⟨areaIndex (1,6,8), true, (117819/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 2,5, true⟩, [471, 9, 510, 517, 18, 350], ⟨areaIndex (2,5,6), true, (118209/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [472, 10, 511, 518, 18, 16], ⟨areaIndex (2,1,6), true, (138517/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,9, true⟩, [473, 11, 512, 519, 18, 16], ⟨areaIndex (2,6,9), true, (54783/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,2, false⟩, [471, 497, 504, 6, 545, 51, 50], ⟨areaIndex (0,2,7), true, (197713/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [472, 498, 505, 7, 42, 62, 531], ⟨areaIndex (0,7,9), true, (15469/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [473, 499, 506, 8, 25, 22, 518], ⟨areaIndex (2,1,7), true, (313987/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [474, 500, 507, 9, 25, 22, 49], ⟨areaIndex (2,7,9), true, (90367/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 3,8, false⟩, [411, 15, 17, 501, 510, 356, 505], ⟨areaIndex (3,7,8), true, (112491/1000000)⟩⟩]
def state58 : List Endpoint := [⟨areaIndex (3,7,8), true, (112491/1000000)⟩, ⟨areaIndex (2,7,9), true, (90367/500000)⟩, ⟨areaIndex (2,1,7), true, (313987/1000000)⟩, ⟨areaIndex (0,7,9), true, (15469/100000)⟩, ⟨areaIndex (0,2,7), true, (197713/1000000)⟩, ⟨areaIndex (2,6,9), true, (54783/500000)⟩, ⟨areaIndex (2,1,6), true, (138517/1000000)⟩, ⟨areaIndex (2,5,6), true, (118209/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 43, [61, 489], ⟨areaIndex (0,4,8), true, (227133/1000000)⟩⟩, ⟨.polynomial 44, [31, 474], ⟨areaIndex (0,1,8), true, (45703/200000)⟩⟩, ⟨.polynomial 89, [63, 479], ⟨areaIndex (4,1,8), true, (136077/1000000)⟩⟩, ⟨.polynomial 47, [541, 6, 498], ⟨areaIndex (0,4,9), true, (34069/100000)⟩⟩, ⟨.polynomial 48, [534, 11, 47], ⟨areaIndex (2,3,5), true, (49393/125000)⟩⟩, ⟨.polynomial 49, [535, 11, 41], ⟨areaIndex (2,3,1), true, (374261/1000000)⟩⟩, ⟨.polynomial 50, [536, 18, 47], ⟨areaIndex (2,3,7), true, (313573/1000000)⟩⟩, ⟨.polynomial 51, [40, 9, 506], ⟨areaIndex (2,4,1), true, (6463/12500)⟩⟩]
def state59 : List Endpoint := [⟨areaIndex (2,4,1), true, (6463/12500)⟩, ⟨areaIndex (2,3,7), true, (313573/1000000)⟩, ⟨areaIndex (2,3,1), true, (374261/1000000)⟩, ⟨areaIndex (2,3,5), true, (49393/125000)⟩, ⟨areaIndex (0,4,9), true, (34069/100000)⟩, ⟨areaIndex (4,1,8), true, (136077/1000000)⟩, ⟨areaIndex (0,1,8), true, (45703/200000)⟩, ⟨areaIndex (0,4,8), true, (227133/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 52, [533, 526, 25], ⟨areaIndex (2,4,8), true, (91559/250000)⟩⟩, ⟨.polynomial 53, [42, 10, 504], ⟨areaIndex (2,4,9), true, (383787/1000000)⟩⟩, ⟨.polynomial 54, [16, 528, 25], ⟨areaIndex (2,1,8), true, (93431/200000)⟩⟩, ⟨.polynomial 55, [23, 529, 25], ⟨areaIndex (2,7,8), true, (23137/62500)⟩⟩, ⟨.polynomial 56, [530, 17, 25], ⟨areaIndex (2,8,9), true, (397023/1000000)⟩⟩, ⟨.polynomial 90, [24, 522, 515], ⟨areaIndex (3,4,5), true, (279001/1000000)⟩⟩, ⟨.polynomial 91, [25, 52, 513], ⟨areaIndex (3,4,1), true, (434883/1000000)⟩⟩, ⟨.polynomial 4, [565, 7, 563, 44, 497], ⟨areaIndex (0,2,4), true, (10677/40000)⟩⟩]
def state60 : List Endpoint := [⟨areaIndex (0,2,4), true, (10677/40000)⟩, ⟨areaIndex (3,4,1), true, (434883/1000000)⟩, ⟨areaIndex (3,4,5), true, (279001/1000000)⟩, ⟨areaIndex (2,8,9), true, (397023/1000000)⟩, ⟨areaIndex (2,7,8), true, (23137/62500)⟩, ⟨areaIndex (2,1,8), true, (93431/200000)⟩, ⟨areaIndex (2,4,9), true, (383787/1000000)⟩, ⟨areaIndex (2,4,8), true, (91559/250000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 80, [566, 537, 564, 11, 498], ⟨areaIndex (0,2,5), true, (80939/500000)⟩⟩, ⟨.polynomial 57, [9, 535, 542, 6, 496], ⟨areaIndex (2,1,6), true, (34671/250000)⟩⟩, ⟨.polynomial 58, [543, 5, 8, 536, 497], ⟨areaIndex (2,6,9), true, (13753/125000)⟩⟩, ⟨.polynomial 71, [13, 376, 547, 529, 502], ⟨areaIndex (3,1,8), true, (6073/40000)⟩⟩, ⟨.polynomial 92, [64, 519, 558, 5, 505], ⟨areaIndex (3,4,7), true, (46501/500000)⟩⟩, ⟨.polynomial 81, [47, 514, 542, 521, 41], ⟨areaIndex (2,5,9), true, (6121/62500)⟩⟩, ⟨.polynomial 72, [550, 514, 9, 379, 500], ⟨areaIndex (3,8,9), true, (104909/1000000)⟩⟩, ⟨.polynomial 73, [380, 570, 381, 565, 551, 33, 506], ⟨areaIndex (0,6,8), true, (56443/500000)⟩⟩]
def state61 : List Endpoint := [⟨areaIndex (0,6,8), true, (56443/500000)⟩, ⟨areaIndex (3,8,9), true, (104909/1000000)⟩, ⟨areaIndex (2,5,9), true, (6121/62500)⟩, ⟨areaIndex (3,4,7), true, (46501/500000)⟩, ⟨areaIndex (3,1,8), true, (6073/40000)⟩, ⟨areaIndex (2,6,9), true, (13753/125000)⟩, ⟨areaIndex (2,1,6), true, (34671/250000)⟩, ⟨areaIndex (0,2,5), true, (80939/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 88, [62, 571, 26, 566, 17, 33, 506], ⟨areaIndex (0,6,7), true, (3043/20000)⟩⟩, ⟨.polynomial 61, [22, 29, 14, 563, 16, 62, 505], ⟨areaIndex (0,7,8), true, (163591/1000000)⟩⟩, ⟨.polynomial 18, [55, 560, 11, 571, 20, 22, 506], ⟨areaIndex (0,3,9), true, (228027/1000000)⟩⟩, ⟨.polynomial 75, [24, 572, 16, 23, 18, 561, 507], ⟨areaIndex (0,8,9), true, (234879/1000000)⟩⟩, ⟨.polynomial 21, [14, 60, 59, 556, 571, 19, 506], ⟨areaIndex (0,3,4), true, (159157/500000)⟩⟩, ⟨.polynomial 76, [572, 547, 39, 557, 571, 387, 518], ⟨areaIndex (3,5,6), true, (9197/50000)⟩⟩, ⟨.polynomial 82, [573, 18, 539, 62, 65, 558, 508], ⟨areaIndex (0,3,7), true, (233471/1000000)⟩⟩, ⟨.polynomial 83, [573, 19, 6, 559, 0, 549, 520], ⟨areaIndex (3,6,7), true, (3053/25000)⟩⟩]
def state62 : List Endpoint := [⟨areaIndex (3,6,7), true, (3053/25000)⟩, ⟨areaIndex (0,3,7), true, (233471/1000000)⟩, ⟨areaIndex (3,5,6), true, (9197/50000)⟩, ⟨areaIndex (0,3,4), true, (159157/500000)⟩, ⟨areaIndex (0,8,9), true, (234879/1000000)⟩, ⟨areaIndex (0,3,9), true, (228027/1000000)⟩, ⟨areaIndex (0,7,8), true, (163591/1000000)⟩, ⟨areaIndex (0,6,7), true, (3043/20000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 77, [574, 19, 40, 560, 5, 550, 521], ⟨areaIndex (3,6,9), true, (24973/200000)⟩⟩, ⟨.polynomial 62, [18, 551, 52, 561, 69, 24, 510], ⟨areaIndex (3,4,6), true, (39369/250000)⟩⟩, ⟨.polynomial 84, [544, 22, 528, 562, 543, 23, 512], ⟨areaIndex (3,1,7), true, (249259/1000000)⟩⟩, ⟨.polynomial 27, [27, 577, 65, 565, 583, 1, 525], ⟨areaIndex (3,1,6), true, (142861/1000000)⟩⟩, ⟨.polynomial 85, [579, 535, 545, 66, 5, 539, 511], ⟨areaIndex (0,5,7), true, (59413/500000)⟩⟩, ⟨.polynomial 28, [32, 536, 546, 29, 30, 540, 512], ⟨areaIndex (2,5,7), true, (35243/250000)⟩⟩, ⟨.polynomial 64, [588, 537, 32, 576, 586, 17, 409], ⟨areaIndex (2,4,7), true, (27541/250000)⟩⟩, ⟨.polynomial 78, [586, 15, 557], ⟨areaIndex (0,2,8), true, (149443/500000)⟩⟩]
def state63 : List Endpoint := [⟨areaIndex (0,2,8), true, (149443/500000)⟩, ⟨areaIndex (2,4,7), true, (27541/250000)⟩, ⟨areaIndex (2,5,7), true, (35243/250000)⟩, ⟨areaIndex (0,5,7), true, (59413/500000)⟩, ⟨areaIndex (3,1,6), true, (142861/1000000)⟩, ⟨areaIndex (3,1,7), true, (249259/1000000)⟩, ⟨areaIndex (3,4,6), true, (39369/250000)⟩, ⟨areaIndex (3,6,9), true, (24973/200000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 29, [578, 3, 542], ⟨areaIndex (0,4,5), true, (152413/500000)⟩⟩, ⟨.polynomial 32, [571, 566, 7], ⟨areaIndex (2,3,4), true, (85869/250000)⟩⟩, ⟨.polynomial 34, [572, 24, 6], ⟨areaIndex (2,3,1), true, (74909/200000)⟩⟩, ⟨.polynomial 66, [573, 24, 10], ⟨areaIndex (2,3,9), true, (327889/1000000)⟩⟩, ⟨.polynomial 67, [5, 6, 546], ⟨areaIndex (2,4,5), true, (43017/125000)⟩⟩, ⟨.polynomial 68, [6, 47, 544], ⟨areaIndex (2,4,1), true, (517151/1000000)⟩⟩, ⟨.polynomial 36, [7, 47, 541], ⟨areaIndex (2,4,9), true, (191949/500000)⟩⟩, ⟨.polynomial 37, [29, 565, 62], ⟨areaIndex (2,1,8), true, (233661/500000)⟩⟩]
def state64 : List Endpoint := [⟨areaIndex (2,1,8), true, (233661/500000)⟩, ⟨areaIndex (2,4,9), true, (191949/500000)⟩, ⟨areaIndex (2,4,1), true, (517151/1000000)⟩, ⟨areaIndex (2,4,5), true, (43017/125000)⟩, ⟨areaIndex (2,3,9), true, (327889/1000000)⟩, ⟨areaIndex (2,3,1), true, (74909/200000)⟩, ⟨areaIndex (2,3,4), true, (85869/250000)⟩, ⟨areaIndex (0,4,5), true, (152413/500000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 39, [566, 29, 61], ⟨areaIndex (2,8,9), true, (397481/1000000)⟩⟩, ⟨.polynomial 86, [28, 14, 548], ⟨areaIndex (3,4,1), true, (435261/1000000)⟩⟩, ⟨.polynomial 87, [0], ⟨areaIndex (4,5,1), false, (564739/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [542, 581, 593, 598, 81, 5, 1], ⟨areaIndex (4,1,6), true, (84877/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [543, 582, 594, 599, 590, 13, 31], ⟨areaIndex (4,6,7), true, (96683/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,8, true⟩, [544, 583, 595, 600, 52, 44, 564], ⟨areaIndex (4,6,8), true, (45103/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,7, true⟩, [545, 584, 596, 601, 17, 16, 563], ⟨areaIndex (5,6,7), true, (21767/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,8, true⟩, [546, 585, 597, 602, 53, 7, 35], ⟨areaIndex (1,6,8), true, (11799/50000)⟩⟩]
def state65 : List Endpoint := [⟨areaIndex (1,6,8), true, (11799/50000)⟩, ⟨areaIndex (5,6,7), true, (21767/200000)⟩, ⟨areaIndex (4,6,8), true, (45103/250000)⟩, ⟨areaIndex (4,6,7), true, (96683/1000000)⟩, ⟨areaIndex (4,1,6), true, (84877/200000)⟩, ⟨areaIndex (4,5,1), false, (564739/1000000)⟩, ⟨areaIndex (3,4,1), true, (435261/1000000)⟩, ⟨areaIndex (2,8,9), true, (397481/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 7,8, true⟩, [547, 586, 598, 603, 30, 44, 56], ⟨areaIndex (6,7,8), true, (178753/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 8,9, false⟩, [548, 587, 599, 604, 29, 8, 34], ⟨areaIndex (6,8,9), true, (195577/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [543, 557, 95, 596, 605, 583, 40], ⟨areaIndex (2,6,7), true, (49321/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [544, 558, 96, 597, 30, 9], ⟨areaIndex (3,4,7), true, (5817/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [544, 26, 585, 590, 43, 603, 19], ⟨areaIndex (0,5,6), true, (43803/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,9, true⟩, [540, 7, 579, 586, 606, 57, 33], ⟨areaIndex (0,6,9), true, (73947/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,5, true⟩, [541, 8, 580, 587, 17, 420], ⟨areaIndex (2,5,6), true, (118243/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [542, 9, 581, 588, 17, 15], ⟨areaIndex (2,1,6), true, (138723/1000000)⟩⟩]
def state66 : List Endpoint := [⟨areaIndex (2,1,6), true, (138723/1000000)⟩, ⟨areaIndex (2,5,6), true, (118243/1000000)⟩, ⟨areaIndex (0,6,9), true, (73947/500000)⟩, ⟨areaIndex (0,5,6), true, (43803/200000)⟩, ⟨areaIndex (3,4,7), true, (5817/62500)⟩, ⟨areaIndex (2,6,7), true, (49321/500000)⟩, ⟨areaIndex (6,8,9), true, (195577/1000000)⟩, ⟨areaIndex (6,7,8), true, (178753/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 2,9, true⟩, [543, 10, 582, 589, 17, 15], ⟨areaIndex (2,6,9), true, (22021/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,2, false⟩, [541, 567, 574, 5, 615, 49, 48], ⟨areaIndex (0,2,7), true, (7911/40000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [542, 568, 575, 6, 39, 62, 601], ⟨areaIndex (0,7,9), true, (154837/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [543, 569, 576, 7, 24, 21, 588], ⟨areaIndex (2,1,7), true, (314113/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [544, 570, 577, 8, 24, 21, 46], ⟨areaIndex (2,7,9), true, (36259/200000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 3,8, false⟩, [481, 14, 16, 571, 580, 426, 575], ⟨areaIndex (3,7,8), true, (22499/200000)⟩⟩, ⟨.polynomial 43, [61, 559], ⟨areaIndex (0,4,8), true, (227353/1000000)⟩⟩, ⟨.polynomial 89, [62, 548], ⟨areaIndex (4,1,8), true, (136209/1000000)⟩⟩]
def state67 : List Endpoint := [⟨areaIndex (4,1,8), true, (136209/1000000)⟩, ⟨areaIndex (0,4,8), true, (227353/1000000)⟩, ⟨areaIndex (3,7,8), true, (22499/200000)⟩, ⟨areaIndex (2,7,9), true, (36259/200000)⟩, ⟨areaIndex (2,1,7), true, (314113/1000000)⟩, ⟨areaIndex (0,7,9), true, (154837/1000000)⟩, ⟨areaIndex (0,2,7), true, (7911/40000)⟩, ⟨areaIndex (2,6,9), true, (22021/200000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 47, [610, 5, 567], ⟨areaIndex (0,4,9), true, (340837/1000000)⟩⟩, ⟨.polynomial 48, [603, 10, 43], ⟨areaIndex (2,3,5), true, (395183/1000000)⟩⟩, ⟨.polynomial 49, [604, 10, 38], ⟨areaIndex (2,3,1), true, (46823/125000)⟩⟩, ⟨.polynomial 50, [605, 16, 43], ⟨areaIndex (2,3,7), true, (156881/500000)⟩⟩, ⟨.polynomial 51, [37, 8, 575], ⟨areaIndex (2,4,1), true, (517277/1000000)⟩⟩, ⟨.polynomial 52, [602, 595, 23], ⟨areaIndex (2,4,8), true, (91603/250000)⟩⟩, ⟨.polynomial 53, [39, 9, 573], ⟨areaIndex (2,4,9), true, (384459/1000000)⟩⟩, ⟨.polynomial 54, [15, 597, 23], ⟨areaIndex (2,1,8), true, (467703/1000000)⟩⟩]
def state68 : List Endpoint := [⟨areaIndex (2,1,8), true, (467703/1000000)⟩, ⟨areaIndex (2,4,9), true, (384459/1000000)⟩, ⟨areaIndex (2,4,8), true, (91603/250000)⟩, ⟨areaIndex (2,4,1), true, (517277/1000000)⟩, ⟨areaIndex (2,3,7), true, (156881/500000)⟩, ⟨areaIndex (2,3,1), true, (46823/125000)⟩, ⟨areaIndex (2,3,5), true, (395183/1000000)⟩, ⟨areaIndex (0,4,9), true, (340837/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 55, [21, 598, 23], ⟨areaIndex (2,7,8), true, (74079/200000)⟩⟩, ⟨.polynomial 56, [599, 16, 23], ⟨areaIndex (2,8,9), true, (199341/500000)⟩⟩, ⟨.polynomial 90, [22, 591, 584], ⟨areaIndex (3,4,5), true, (8721/31250)⟩⟩, ⟨.polynomial 91, [23, 48, 582], ⟨areaIndex (3,4,1), true, (435331/1000000)⟩⟩, ⟨.polynomial 57, [7, 602, 609, 4, 563], ⟨areaIndex (2,1,6), true, (69397/500000)⟩⟩, ⟨.polynomial 58, [610, 3, 6, 603, 564], ⟨areaIndex (2,6,9), true, (110353/1000000)⟩⟩, ⟨.polynomial 71, [11, 443, 614, 596, 569], ⟨areaIndex (3,1,8), true, (151911/1000000)⟩⟩, ⟨.polynomial 92, [58, 586, 625, 3, 572], ⟨areaIndex (3,4,7), true, (93081/1000000)⟩⟩]
def state69 : List Endpoint := [⟨areaIndex (3,4,7), true, (93081/1000000)⟩, ⟨areaIndex (3,1,8), true, (151911/1000000)⟩, ⟨areaIndex (2,6,9), true, (110353/1000000)⟩, ⟨areaIndex (2,1,6), true, (69397/500000)⟩, ⟨areaIndex (3,4,1), true, (435331/1000000)⟩, ⟨areaIndex (3,4,5), true, (8721/31250)⟩, ⟨areaIndex (2,8,9), true, (199341/500000)⟩, ⟨areaIndex (2,7,8), true, (74079/200000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 81, [43, 581, 609, 588, 37], ⟨areaIndex (2,5,9), true, (98041/1000000)⟩⟩, ⟨.polynomial 14, [6, 582, 599, 589, 38], ⟨areaIndex (3,5,9), true, (115849/1000000)⟩⟩, ⟨.polynomial 72, [618, 582, 8, 447, 568], ⟨areaIndex (3,8,9), true, (13163/125000)⟩⟩, ⟨.polynomial 73, [448, 638, 449, 633, 619, 30, 574], ⟨areaIndex (0,6,8), true, (14111/125000)⟩⟩, ⟨.polynomial 88, [57, 639, 24, 634, 16, 101, 574], ⟨areaIndex (0,6,7), true, (30453/200000)⟩⟩, ⟨.polynomial 61, [21, 27, 13, 631, 15, 130, 573], ⟨areaIndex (0,7,8), true, (10233/62500)⟩⟩, ⟨.polynomial 18, [52, 628, 10, 639, 19, 21, 574], ⟨areaIndex (0,3,9), true, (228297/1000000)⟩⟩, ⟨.polynomial 75, [23, 640, 15, 22, 17, 629, 575], ⟨areaIndex (0,8,9), true, (235203/1000000)⟩⟩]
def state70 : List Endpoint := [⟨areaIndex (0,8,9), true, (235203/1000000)⟩, ⟨areaIndex (0,3,9), true, (228297/1000000)⟩, ⟨areaIndex (0,7,8), true, (10233/62500)⟩, ⟨areaIndex (0,6,7), true, (30453/200000)⟩, ⟨areaIndex (0,6,8), true, (14111/125000)⟩, ⟨areaIndex (3,8,9), true, (13163/125000)⟩, ⟨areaIndex (3,5,9), true, (115849/1000000)⟩, ⟨areaIndex (2,5,9), true, (98041/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 21, [13, 56, 55, 624, 639, 18, 574], ⟨areaIndex (0,3,4), true, (159217/500000)⟩⟩, ⟨.polynomial 76, [640, 615, 36, 625, 639, 455, 586], ⟨areaIndex (3,5,6), true, (183943/1000000)⟩⟩, ⟨.polynomial 82, [641, 17, 607, 58, 61, 626, 576], ⟨areaIndex (0,3,7), true, (116789/500000)⟩⟩, ⟨.polynomial 83, [641, 18, 6, 627, 0, 617, 588], ⟨areaIndex (3,6,7), true, (122189/1000000)⟩⟩, ⟨.polynomial 77, [642, 18, 38, 628, 5, 618, 589], ⟨areaIndex (3,6,9), true, (313/2500)⟩⟩, ⟨.polynomial 62, [17, 619, 49, 629, 65, 23, 578], ⟨areaIndex (3,4,6), true, (1261/8000)⟩⟩, ⟨.polynomial 84, [612, 21, 596, 630, 611, 22, 580], ⟨areaIndex (3,1,7), true, (124711/500000)⟩⟩, ⟨.polynomial 27, [26, 645, 133, 633, 651, 1, 593], ⟨areaIndex (3,1,6), true, (142913/1000000)⟩⟩]
def state71 : List Endpoint := [⟨areaIndex (3,1,6), true, (142913/1000000)⟩, ⟨areaIndex (3,1,7), true, (124711/500000)⟩, ⟨areaIndex (3,4,6), true, (1261/8000)⟩, ⟨areaIndex (3,6,9), true, (313/2500)⟩, ⟨areaIndex (3,6,7), true, (122189/1000000)⟩, ⟨areaIndex (0,3,7), true, (116789/500000)⟩, ⟨areaIndex (3,5,6), true, (183943/1000000)⟩, ⟨areaIndex (0,3,4), true, (159217/500000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 85, [647, 603, 613, 134, 5, 607, 579], ⟨areaIndex (0,5,7), true, (118841/1000000)⟩⟩, ⟨.polynomial 28, [31, 604, 614, 28, 29, 608, 580], ⟨areaIndex (2,5,7), true, (35257/250000)⟩⟩, ⟨.polynomial 64, [656, 605, 31, 644, 654, 18, 477], ⟨areaIndex (2,4,7), true, (110223/1000000)⟩⟩, ⟨.polynomial 78, [654, 15, 625], ⟨areaIndex (0,2,8), true, (37361/125000)⟩⟩, ⟨.polynomial 29, [646, 3, 610], ⟨areaIndex (0,4,5), true, (304841/1000000)⟩⟩, ⟨.polynomial 34, [639, 24, 5], ⟨areaIndex (2,3,1), true, (374707/1000000)⟩⟩, ⟨.polynomial 66, [640, 24, 9], ⟨areaIndex (2,3,9), true, (328553/1000000)⟩⟩, ⟨.polynomial 67, [4, 5, 613], ⟨areaIndex (2,4,5), true, (344251/1000000)⟩⟩]
def state72 : List Endpoint := [⟨areaIndex (2,4,5), true, (344251/1000000)⟩, ⟨areaIndex (2,3,9), true, (328553/1000000)⟩, ⟨areaIndex (2,3,1), true, (374707/1000000)⟩, ⟨areaIndex (0,4,5), true, (304841/1000000)⟩, ⟨areaIndex (0,2,8), true, (37361/125000)⟩, ⟨areaIndex (2,4,7), true, (110223/1000000)⟩, ⟨areaIndex (2,5,7), true, (35257/250000)⟩, ⟨areaIndex (0,5,7), true, (118841/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 68, [5, 44, 611], ⟨areaIndex (2,4,1), true, (64667/125000)⟩⟩, ⟨.polynomial 36, [6, 44, 608], ⟨areaIndex (2,4,9), true, (192259/500000)⟩⟩, ⟨.polynomial 37, [29, 632, 58], ⟨areaIndex (2,1,8), true, (233887/500000)⟩⟩, ⟨.polynomial 39, [633, 29, 57], ⟨areaIndex (2,8,9), true, (39893/100000)⟩⟩, ⟨.polynomial 86, [28, 13, 615], ⟨areaIndex (3,4,1), true, (435503/1000000)⟩⟩, ⟨.polynomial 87, [0], ⟨areaIndex (4,5,1), false, (564497/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [609, 648, 660, 665, 148, 5, 1], ⟨areaIndex (4,1,6), true, (106119/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,8, true⟩, [610, 649, 661, 666, 48, 41, 630], ⟨areaIndex (4,6,8), true, (180497/1000000)⟩⟩]
def state73 : List Endpoint := [⟨areaIndex (4,6,8), true, (180497/1000000)⟩, ⟨areaIndex (4,1,6), true, (106119/250000)⟩, ⟨areaIndex (4,5,1), false, (564497/1000000)⟩, ⟨areaIndex (3,4,1), true, (435503/1000000)⟩, ⟨areaIndex (2,8,9), true, (39893/100000)⟩, ⟨areaIndex (2,1,8), true, (233887/500000)⟩, ⟨areaIndex (2,4,9), true, (192259/500000)⟩, ⟨areaIndex (2,4,1), true, (64667/125000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 1,8, true⟩, [611, 650, 662, 667, 118, 5, 33], ⟨areaIndex (1,6,8), true, (118063/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 7,8, true⟩, [612, 651, 663, 668, 27, 40, 51], ⟨areaIndex (6,7,8), true, (44707/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 8,9, false⟩, [613, 652, 664, 669, 26, 6, 31], ⟨areaIndex (6,8,9), true, (196183/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [608, 622, 160, 661, 670, 648, 38], ⟨areaIndex (2,6,7), true, (19731/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [609, 623, 161, 662, 27, 7], ⟨areaIndex (3,4,7), true, (93117/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,5, true⟩, [604, 5, 643, 650, 13, 483], ⟨areaIndex (2,5,6), true, (118259/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [605, 6, 644, 651, 13, 11], ⟨areaIndex (2,1,6), true, (138813/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,9, true⟩, [606, 7, 645, 652, 13, 11], ⟨areaIndex (2,6,9), true, (27599/250000)⟩⟩]
def state74 : List Endpoint := [⟨areaIndex (2,6,9), true, (27599/250000)⟩, ⟨areaIndex (2,1,6), true, (138813/1000000)⟩, ⟨areaIndex (2,5,6), true, (118259/1000000)⟩, ⟨areaIndex (3,4,7), true, (93117/1000000)⟩, ⟨areaIndex (2,6,7), true, (19731/200000)⟩, ⟨areaIndex (6,8,9), true, (196183/1000000)⟩, ⟨areaIndex (6,7,8), true, (44707/250000)⟩, ⟨areaIndex (1,6,8), true, (118063/500000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [604, 630, 637, 3, 33, 55, 663], ⟨areaIndex (0,7,9), true, (30981/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [605, 631, 638, 4, 19, 16, 650], ⟨areaIndex (2,1,7), true, (314169/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [606, 632, 639, 5, 19, 16, 41], ⟨areaIndex (2,7,9), true, (181573/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [606, 630, 28, 6, 41, 631, 624], ⟨areaIndex (5,7,9), true, (1491/15625)⟩⟩, ⟨.polynomial 43, [54, 621], ⟨areaIndex (0,4,8), true, (227463/1000000)⟩⟩, ⟨.polynomial 47, [671, 4, 628], ⟨areaIndex (0,4,9), true, (68181/200000)⟩⟩, ⟨.polynomial 48, [664, 8, 36], ⟨areaIndex (2,3,5), true, (197601/500000)⟩⟩, ⟨.polynomial 49, [665, 8, 31], ⟨areaIndex (2,3,1), true, (187363/500000)⟩⟩]
def state75 : List Endpoint := [⟨areaIndex (2,3,1), true, (187363/500000)⟩, ⟨areaIndex (2,3,5), true, (197601/500000)⟩, ⟨areaIndex (0,4,9), true, (68181/200000)⟩, ⟨areaIndex (0,4,8), true, (227463/1000000)⟩, ⟨areaIndex (5,7,9), true, (1491/15625)⟩, ⟨areaIndex (2,7,9), true, (181573/1000000)⟩, ⟨areaIndex (2,1,7), true, (314169/1000000)⟩, ⟨areaIndex (0,7,9), true, (30981/200000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 50, [666, 12, 36], ⟨areaIndex (2,3,7), true, (78461/250000)⟩⟩, ⟨.polynomial 51, [30, 7, 636], ⟨areaIndex (2,4,1), true, (32337/62500)⟩⟩, ⟨.polynomial 52, [663, 656, 18], ⟨areaIndex (2,4,8), true, (366497/1000000)⟩⟩, ⟨.polynomial 53, [32, 8, 634], ⟨areaIndex (2,4,9), true, (96199/250000)⟩⟩, ⟨.polynomial 54, [13, 658, 19], ⟨areaIndex (2,1,8), true, (467939/1000000)⟩⟩, ⟨.polynomial 55, [17, 659, 19], ⟨areaIndex (2,7,8), true, (370483/1000000)⟩⟩, ⟨.polynomial 56, [660, 14, 19], ⟨areaIndex (2,8,9), true, (399579/1000000)⟩⟩, ⟨.polynomial 90, [18, 652, 645], ⟨areaIndex (3,4,5), true, (279117/1000000)⟩⟩]
def state76 : List Endpoint := [⟨areaIndex (3,4,5), true, (279117/1000000)⟩, ⟨areaIndex (2,8,9), true, (399579/1000000)⟩, ⟨areaIndex (2,7,8), true, (370483/1000000)⟩, ⟨areaIndex (2,1,8), true, (467939/1000000)⟩, ⟨areaIndex (2,4,9), true, (96199/250000)⟩, ⟨areaIndex (2,4,8), true, (366497/1000000)⟩, ⟨areaIndex (2,4,1), true, (32337/62500)⟩, ⟨areaIndex (2,3,7), true, (78461/250000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 91, [19, 41, 643], ⟨areaIndex (3,4,1), true, (435539/1000000)⟩⟩, ⟨.polynomial 57, [7, 663, 670, 4, 624], ⟨areaIndex (2,1,6), true, (34711/250000)⟩⟩, ⟨.polynomial 58, [671, 3, 6, 664, 625], ⟨areaIndex (2,6,9), true, (110527/1000000)⟩⟩, ⟨.polynomial 92, [50, 646, 685, 2, 632], ⟨areaIndex (3,4,7), true, (93121/1000000)⟩⟩, ⟨.polynomial 81, [36, 641, 669, 648, 30], ⟨areaIndex (2,5,9), true, (49051/500000)⟩⟩, ⟨.polynomial 14, [5, 642, 659, 649, 31], ⟨areaIndex (3,5,9), true, (57953/500000)⟩⟩, ⟨.polynomial 93, [698, 5, 180, 14, 630], ⟨areaIndex (0,3,1), true, (210993/1000000)⟩⟩, ⟨.polynomial 88, [48, 698, 21, 693, 14, 160, 633], ⟨areaIndex (0,6,7), true, (30463/200000)⟩⟩]
def state77 : List Endpoint := [⟨areaIndex (0,6,7), true, (30463/200000)⟩, ⟨areaIndex (0,3,1), true, (210993/1000000)⟩, ⟨areaIndex (3,5,9), true, (57953/500000)⟩, ⟨areaIndex (2,5,9), true, (49051/500000)⟩, ⟨areaIndex (3,4,7), true, (93121/1000000)⟩, ⟨areaIndex (2,6,9), true, (110527/1000000)⟩, ⟨areaIndex (2,1,6), true, (34711/250000)⟩, ⟨areaIndex (3,4,1), true, (435539/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 21, [8, 44, 43, 680, 695, 13, 630], ⟨areaIndex (0,3,4), true, (63699/200000)⟩⟩, ⟨.polynomial 82, [696, 11, 662, 45, 48, 681, 631], ⟨areaIndex (0,3,7), true, (1869/8000)⟩⟩, ⟨.polynomial 83, [696, 12, 2, 682, 0, 672, 643], ⟨areaIndex (3,6,7), true, (122219/1000000)⟩⟩, ⟨.polynomial 62, [10, 673, 36, 683, 51, 16, 632], ⟨areaIndex (3,4,6), true, (31539/200000)⟩⟩, ⟨.polynomial 84, [666, 14, 650, 684, 665, 15, 634], ⟨areaIndex (3,1,7), true, (249493/1000000)⟩⟩, ⟨.polynomial 27, [19, 699, 187, 687, 705, 1, 647], ⟨areaIndex (3,1,6), true, (71469/500000)⟩⟩, ⟨.polynomial 85, [701, 657, 667, 188, 4, 661, 633], ⟨areaIndex (0,5,7), true, (1857/15625)⟩⟩, ⟨.polynomial 28, [24, 658, 668, 21, 22, 662, 634], ⟨areaIndex (2,5,7), true, (141053/1000000)⟩⟩]
def state78 : List Endpoint := [⟨areaIndex (2,5,7), true, (141053/1000000)⟩, ⟨areaIndex (0,5,7), true, (1857/15625)⟩, ⟨areaIndex (3,1,6), true, (71469/500000)⟩, ⟨areaIndex (3,1,7), true, (249493/1000000)⟩, ⟨areaIndex (3,4,6), true, (31539/200000)⟩, ⟨areaIndex (3,6,7), true, (122219/1000000)⟩, ⟨areaIndex (0,3,7), true, (1869/8000)⟩, ⟨areaIndex (0,3,4), true, (63699/200000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 64, [710, 659, 24, 698, 708, 12, 531], ⟨areaIndex (2,4,7), true, (441/4000)⟩⟩, ⟨.polynomial 29, [699, 2, 663], ⟨areaIndex (0,4,5), true, (19053/62500)⟩⟩, ⟨.polynomial 32, [692, 687, 6], ⟨areaIndex (2,3,4), true, (68739/200000)⟩⟩, ⟨.polynomial 34, [693, 17, 5], ⟨areaIndex (2,3,1), true, (187391/500000)⟩⟩, ⟨.polynomial 94, [694, 40, 9], ⟨areaIndex (2,3,7), true, (156937/500000)⟩⟩, ⟨.polynomial 67, [4, 5, 667], ⟨areaIndex (2,4,5), true, (344303/1000000)⟩⟩, ⟨.polynomial 36, [5, 35, 661], ⟨areaIndex (2,4,9), true, (384823/1000000)⟩⟩, ⟨.polynomial 39, [685, 20, 44], ⟨areaIndex (2,8,9), true, (39971/100000)⟩⟩]
def state79 : List Endpoint := [⟨areaIndex (2,8,9), true, (39971/100000)⟩, ⟨areaIndex (2,4,9), true, (384823/1000000)⟩, ⟨areaIndex (2,4,5), true, (344303/1000000)⟩, ⟨areaIndex (2,3,7), true, (156937/500000)⟩, ⟨areaIndex (2,3,1), true, (187391/500000)⟩, ⟨areaIndex (2,3,4), true, (68739/200000)⟩, ⟨areaIndex (0,4,5), true, (19053/62500)⟩, ⟨areaIndex (2,4,7), true, (441/4000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 95, [20, 677, 670], ⟨areaIndex (3,4,5), true, (279121/1000000)⟩⟩, ⟨.polynomial 86, [21, 12, 668], ⟨areaIndex (3,4,1), true, (217807/500000)⟩⟩, ⟨.polynomial 96, [1], ⟨areaIndex (3,5,1), false, (720879/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,5, false⟩, [662, 701, 713, 718, 9, 5, 2], ⟨areaIndex (4,5,6), true, (74657/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,8, true⟩, [663, 702, 714, 719, 39, 33, 683], ⟨areaIndex (4,6,8), true, (180539/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,7, true⟩, [664, 703, 715, 720, 14, 13, 682], ⟨areaIndex (5,6,7), true, (108857/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [659, 673, 211, 712, 721, 699, 28], ⟨areaIndex (2,6,7), true, (49331/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [660, 674, 212, 713, 22, 5], ⟨areaIndex (3,4,7), true, (46569/500000)⟩⟩]
def state80 : List Endpoint := [⟨areaIndex (3,4,7), true, (46569/500000)⟩, ⟨areaIndex (2,6,7), true, (49331/500000)⟩, ⟨areaIndex (5,6,7), true, (108857/1000000)⟩, ⟨areaIndex (4,6,8), true, (180539/1000000)⟩, ⟨areaIndex (4,5,6), true, (74657/250000)⟩, ⟨areaIndex (3,5,1), false, (720879/1000000)⟩, ⟨areaIndex (3,4,1), true, (217807/500000)⟩, ⟨areaIndex (3,4,5), true, (279121/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.barycentric ⟨(2,3,7), 6, 5,9, false⟩, [592, 21, 1, 706, 27, 26, 44], ⟨areaIndex (5,6,9), true, (24851/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,5, true⟩, [656, 4, 695, 702, 11, 535], ⟨areaIndex (2,5,6), true, (118267/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,9, true⟩, [657, 5, 696, 703, 11, 10], ⟨areaIndex (2,6,9), true, (110549/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [654, 678, 22, 3, 29, 679, 672], ⟨areaIndex (5,7,9), true, (9543/100000)⟩⟩]
def state81 : List Endpoint := [⟨areaIndex (5,7,9), true, (9543/100000)⟩, ⟨areaIndex (2,6,9), true, (110549/1000000)⟩, ⟨areaIndex (2,5,6), true, (118267/1000000)⟩, ⟨areaIndex (5,6,9), true, (24851/250000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-279/1000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-210993/1000000),[])]
def factor3 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-68181/200000),[])]
def factor4 : Polynomial := [(1,[5]), (-1,[0]), ((-192713/500000),[])]
def factor5 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-68739/200000),[])]
def factor8 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-187391/500000),[])]
def factor9 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-366497/1000000),[])]
def factor10 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor11 : Polynomial := [((720879/1000000),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor12 : Polynomial := [(-1,[4, 5]), (1,[2, 5]), (-1,[2]), ((720879/1000000),[])]
def factor13 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-180539/1000000),[])]
def factor17 : Polynomial := [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), ((175343/250000),[]), (1,[3, 6])]
def factor18 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-24851/250000),[])]
def factor19 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-153301/1000000),[])]
def factor20 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-71469/500000),[])]
def factor21 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-118267/1000000),[])]
def factor22 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-156937/500000),[])]
def factor23 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-9543/100000),[])]
def factor24 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-99713/500000),[])]
def factor25 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-141053/1000000),[])]
def factor26 : Polynomial := [(1,[6, 9]), (-1,[6]), (-1,[4, 9]), (-1,[7, 8]), (1,[4, 7]), (1,[8]), ((-108857/1000000),[])]
def factor27 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor28 : Polynomial := [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor30 : Polynomial := [(-1,[6, 11]), (1,[1, 11]), (1,[7, 10]), (-1,[1, 7]), ((-93/1000),[])]
def factor31 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-110549/1000000),[])]
def factor33 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[5]),(-1,[3])]
def factor35 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor39 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor40 : Polynomial := [(1,[4]),(-1,[3])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state81, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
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
  · have he := hb (⟨areaIndex (0,3,1), true, (210993/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((210993/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,9), true, (68181/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((68181/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,1), true, (192713/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((192713/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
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
  · have he := hb (⟨areaIndex (2,3,4), true, (68739/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((68739/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,1), true, (187391/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((187391/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,4,8), true, (366497/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((366497/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,5), true, (279121/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((279121/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,5,1), false, (720879/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((720879/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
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
  · have he := hb (⟨areaIndex (4,6,8), true, (180539/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((180539/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,5,6), true, (74657/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)
    change (((74657/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,6,9), true, (24851/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((24851/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,6), true, (153301/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((153301/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,1,6), true, (71469/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((71469/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,6), true, (118267/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((118267/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,7), true, (156937/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((156937/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,7,9), true, (9543/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((9543/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,7), true, (99713/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((99713/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,7), true, (141053/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((141053/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,6,7), true, (108857/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)
    change (((108857/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,3,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,6,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,8)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,5,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,6,9), true, (110549/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((110549/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,4,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]

def terminalBox : Box := [((404231/1000000),(207021/500000)), ((21463/100000),(219603/1000000)), ((747699/1000000),(54231/62500)), ((77503/100000),(837533/1000000)), ((74649/125000),(30249/40000)), ((413861/500000),(837533/1000000)), ((83051/200000),(111389/250000)), ((134607/1000000),(167147/1000000)), ((698333/1000000),(220/251)), ((29827/50000),(778683/1000000)), ((401353/500000),1), ((134607/1000000),(53433/125000)), ((21463/100000),(342837/1000000)), ((469123/500000),1)]

def box0 : Box := [((370523/1000000),(491069/1000000)), ((45951/250000),(48971/125000)), ((76029/125000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((305623/500000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((23343/44000),1), ((31/251),(31657/55000)), ((31/251),(31657/55000)), ((179521/250000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(370523/1000000)⟩, ⟨0,1,false,(48971/125000)⟩, ⟨0,2,true,(76029/125000)⟩, ⟨1,1,true,(45951/250000)⟩, ⟨1,5,true,(151977/250000)⟩, ⟨2,5,true,(305623/500000)⟩, ⟨3,13,true,(179521/250000)⟩, ⟨4,0,false,(491069/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((370523/1000000),(491069/1000000)), ((45951/250000),(48971/125000)), ((152849/250000),(220/251)), ((583289/1000000),(220/251)), ((23343/55000),(220/251)), ((755949/1000000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((363483/500000),1), ((134259/1000000),(53433/125000)), ((45951/250000),(31657/55000)), ((179521/250000),1)]
def cutGroup1 : List Cut := [⟨4,5,true,(755949/1000000)⟩, ⟨5,12,true,(45951/250000)⟩, ⟨6,11,true,(134259/1000000)⟩, ⟨7,3,true,(248087/500000)⟩, ⟨8,2,true,(152849/250000)⟩, ⟨9,3,true,(583289/1000000)⟩, ⟨9,10,true,(363483/500000)⟩, ⟨9,11,false,(53433/125000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((370523/1000000),(491069/1000000)), ((45951/250000),(48971/125000)), ((152849/250000),(874703/1000000)), ((583289/1000000),(220/251)), ((564871/1000000),(30249/40000)), ((755949/1000000),(837533/1000000)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31081/40000),1), ((134259/1000000),(53433/125000)), ((45951/250000),(187579/500000)), ((749569/1000000),1)]
def cutGroup2 : List Cut := [⟨10,2,false,(874703/1000000)⟩, ⟨10,10,true,(31081/40000)⟩, ⟨11,4,false,(99887/125000)⟩, ⟨12,4,false,(30249/40000)⟩, ⟨13,13,true,(749569/1000000)⟩, ⟨14,4,true,(564871/1000000)⟩, ⟨14,5,false,(837533/1000000)⟩, ⟨14,12,false,(187579/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((370523/1000000),(491069/1000000)), ((45951/250000),(48971/125000)), ((152849/250000),(874703/1000000)), ((583289/1000000),(220/251)), ((564871/1000000),(30249/40000)), ((755949/1000000),(837533/1000000)), ((16413/50000),(563457/1000000)), ((134607/1000000),(35981/100000)), ((31/251),(220/251)), ((31/251),(220/251)), ((31081/40000),1), ((134259/1000000),(53433/125000)), ((45951/250000),(187579/500000)), ((469123/500000),1)]
def cutGroup3 : List Cut := [⟨14,13,true,(469123/500000)⟩, ⟨15,7,true,(134607/1000000)⟩, ⟨16,6,false,(189191/250000)⟩, ⟨17,7,false,(856561/1000000)⟩, ⟨18,7,false,(826403/1000000)⟩, ⟨19,6,true,(16413/50000)⟩, ⟨20,6,false,(563457/1000000)⟩, ⟨20,7,false,(35981/100000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((404231/1000000),(491069/1000000)), ((45951/250000),(48971/125000)), ((152849/250000),(874703/1000000)), ((583289/1000000),(220/251)), ((564871/1000000),(30249/40000)), ((755949/1000000),(837533/1000000)), ((70673/200000),(563457/1000000)), ((134607/1000000),(35981/100000)), ((27731/50000),(220/251)), ((454297/1000000),(778683/1000000)), ((31081/40000),1), ((134259/1000000),(53433/125000)), ((45951/250000),(187579/500000)), ((469123/500000),1)]
def cutGroup4 : List Cut := [⟨21,6,true,(70673/200000)⟩, ⟨22,9,true,(454297/1000000)⟩, ⟨23,9,false,(423131/500000)⟩, ⟨24,8,true,(427027/1000000)⟩, ⟨25,8,true,(248987/500000)⟩, ⟨26,8,true,(27731/50000)⟩, ⟨27,9,false,(778683/1000000)⟩, ⟨28,0,true,(404231/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((404231/1000000),(491069/1000000)), ((45951/250000),(219603/1000000)), ((747699/1000000),(874703/1000000)), ((583289/1000000),(220/251)), ((564871/1000000),(30249/40000)), ((755949/1000000),(837533/1000000)), ((70673/200000),(111389/250000)), ((134607/1000000),(46591/250000)), ((698333/1000000),(220/251)), ((29827/50000),(778683/1000000)), ((401353/500000),1), ((134259/1000000),(53433/125000)), ((45951/250000),(187579/500000)), ((469123/500000),1)]
def cutGroup5 : List Cut := [⟨28,2,true,(747699/1000000)⟩, ⟨28,6,false,(111389/250000)⟩, ⟨28,7,false,(46591/250000)⟩, ⟨29,9,true,(29827/50000)⟩, ⟨30,10,true,(401353/500000)⟩, ⟨31,8,true,(698333/1000000)⟩, ⟨32,1,false,(369641/1000000)⟩, ⟨33,1,false,(219603/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((404231/1000000),(491069/1000000)), ((45951/250000),(219603/1000000)), ((747699/1000000),(54231/62500)), ((77503/100000),(837533/1000000)), ((74649/125000),(30249/40000)), ((77503/100000),(837533/1000000)), ((83051/200000),(111389/250000)), ((134607/1000000),(167147/1000000)), ((698333/1000000),(220/251)), ((29827/50000),(778683/1000000)), ((401353/500000),1), ((134607/1000000),(53433/125000)), ((45951/250000),(187579/500000)), ((469123/500000),1)]
def cutGroup6 : List Cut := [⟨33,3,true,(77503/100000)⟩, ⟨33,6,true,(83051/200000)⟩, ⟨33,7,false,(167147/1000000)⟩, ⟨34,3,false,(837533/1000000)⟩, ⟨34,5,true,(77503/100000)⟩, ⟨35,11,true,(134607/1000000)⟩, ⟨36,2,false,(54231/62500)⟩, ⟨37,4,true,(74649/125000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def cutGroup7 : List Cut := [⟨37,12,false,(342837/1000000)⟩, ⟨38,12,true,(21463/100000)⟩, ⟨39,0,false,(207021/500000)⟩, ⟨39,1,true,(21463/100000)⟩, ⟨39,5,true,(413861/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state81, e.Holds (areaVars W)) :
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
  exact hbox

theorem coordinate_false (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state81, e.Holds (areaVars W)) : False := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hs hb
  exact factor40.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor40 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds false (Bracket.eval W (0,3,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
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
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  exact coordinate_false p hs hstate81

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_EF.Rpmpmm
