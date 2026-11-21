module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCEF
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal

/-! The scalar contradiction of the BC/EF route rmpppm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_EF.Rmpppm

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

def facts : List SFact := [Bracket.fact (6,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,9,3) true, Bracket.fact (7,9,2) true, Bracket.fact (7,9,0) true, Bracket.fact (6,9,2) true, Bracket.fact (6,9,0) true, Bracket.fact (6,5,3) false, Bracket.fact (7,8,1) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (4,6,2) false, Bracket.fact (4,6,0) false, Bracket.fact (4,6,1) false, Bracket.fact (7,2,4) true, Bracket.fact (7,2,1) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (7,0,3) true, Bracket.fact (5,6,8) true, Bracket.fact (7,0,5) false, Bracket.fact (6,0,5) false, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) true, Bracket.fact (3,5,7) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBPR : OrientHolds true (Bracket.eval W (2,6,8)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,6,8) true :: Bracket.fact (3,5,7) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) true hBPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, base_holds p hc⟩⟩⟩⟩⟩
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
  have hf2 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    have hout : ¬ InTriangle (W 8) (W 6) (W 5) (W 0) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hP 3)) (p.vertex_edge_nonneg 3 5) (p.vertex_edge_nonneg 3 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 5 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,8)) (sg := true) ht2 (by decide)) (Bracket.read_sound (b := (0,6,8)) (sg := true) ht2 (by decide))
    apply Bracket.fact_intro (5,6,8) true
    change 0 < sarea (W 5) (W 6) (W 8)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb3 := (Bracket.fact (5,6,8) true) :: tb2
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
  have hf4 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    have hout : ¬ InTriangle (W 8) (W 6) (W 1) (W 0) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hP 3)) (p.vertex_edge_nonneg 3 7) (p.vertex_edge_nonneg 3 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 1 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (1,0,8)) (sg := true) ht4 (by decide)) (Bracket.read_sound (b := (0,6,8)) (sg := true) ht4 (by decide))
    apply Bracket.fact_intro (1,6,8) true
    change 0 < sarea (W 1) (W 6) (W 8)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb5 := (Bracket.fact (1,6,8) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (7,0,4) true) := by
    have hout : ¬ InTriangle (W 4) (W 0) (W 7) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 4 (j := 1) (k := 4) (by decide) (by decide)) ((hQ 4).le) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 7 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,1,4)) (sg := true) ht5 (by decide)) (Bracket.read_sound (b := (1,0,4)) (sg := true) ht5 (by decide))
    apply Bracket.fact_intro (7,0,4) true
    change 0 < sarea (W 7) (W 0) (W 4)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb6 := (Bracket.fact (7,0,4) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (7,2,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 7) (W 2) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hQ 7)) (p.vertex_edge_nonneg 7 1) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 2 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,1)) (sg := true) ht6 (by decide)) (Bracket.read_sound (b := (3,7,1)) (sg := true) ht6 (by decide))
    apply Bracket.fact_intro (7,2,1) false
    exact h
  let tb7 := (Bracket.fact (7,2,1) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (7,2,4) true) := by
    have hout : ¬ InTriangle (W 4) (W 2) (W 7) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 4 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 4).le) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 2 7 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,1,4)) (sg := true) ht7 (by decide)) (Bracket.read_sound (b := (1,2,4)) (sg := true) ht7 (by decide))
    apply Bracket.fact_intro (7,2,4) true
    change 0 < sarea (W 7) (W 2) (W 4)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb8 := (Bracket.fact (7,2,4) true) :: tb7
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
  have hf9 : SFact.Holds W (Bracket.fact (4,6,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 4) (W 6) (W 8) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 4) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 3)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 4 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,8,0)) (sg := true) ht9 (by decide)) (Bracket.read_sound (b := (8,4,0)) (sg := true) ht9 (by decide))
    apply Bracket.fact_intro (4,6,0) false
    exact h
  let tb10 := (Bracket.fact (4,6,0) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,6,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 4) (W 6) (W 8) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 1 (j := 1) (k := 3) (by decide) (by decide)) ((hP 1).le) (p.vertex_edge_nonneg 1 3)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 4 6 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,8,2)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (8,4,2)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (4,6,2) false
    exact h
  let tb11 := (Bracket.fact (4,6,2) false) :: tb10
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
  have hf14 : SFact.Holds W (Bracket.fact (6,5,3) false) := by
    have hout : ¬ InTriangle (W 3) (W 6) (W 5) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        ((hP 2)) (p.vertex_edge_nonneg 2 5) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 5 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,1,3)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (1,6,3)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (6,5,3) false
    exact h
  let tb15 := (Bracket.fact (6,5,3) false) :: tb14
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
  exact ht23

def seeds : List Endpoint := [⟨areaIndex (4,1,8), false, (189/251)⟩, ⟨areaIndex (4,5,1), false, (31657/55000)⟩, ⟨areaIndex (3,1,9), false, (69/100)⟩, ⟨areaIndex (3,4,1), false, (220/251)⟩, ⟨areaIndex (3,4,5), false, (31657/55000)⟩, ⟨areaIndex (2,3,8), false, (5983173/13805000)⟩, ⟨areaIndex (2,3,1), false, (41580/63001)⟩, ⟨areaIndex (2,3,5), false, (189/251)⟩, ⟨areaIndex (2,3,4), false, (41580/63001)⟩, ⟨areaIndex (0,3,8), false, (31657/55000)⟩, ⟨areaIndex (0,3,1), false, (41580/63001)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (4,7,8), true, (93/1000)⟩, ⟨areaIndex (4,6,8), true, (93/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,1), true, (279/1000)⟩, ⟨areaIndex (3,6,8), true, (93/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,7), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,5), true, (279/1000)⟩, ⟨areaIndex (2,6,8), true, (93/1000)⟩, ⟨areaIndex (2,5,1), true, (190743992899/759275000000)⟩, ⟨areaIndex (2,4,8), true, (93/1000)⟩, ⟨areaIndex (2,4,6), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (23343/55000)⟩, ⟨areaIndex (2,4,5), true, (279/1000)⟩, ⟨areaIndex (2,3,8), true, (279/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (2,3,1), true, (279/1000)⟩, ⟨areaIndex (2,3,5), true, (279/1000)⟩, ⟨areaIndex (2,3,4), true, (279/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,1,8), true, (93/1000)⟩, ⟨areaIndex (0,4,8), true, (93/1000)⟩, ⟨areaIndex (0,4,7), true, (93/1000)⟩, ⟨areaIndex (0,3,8), true, (279/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,1), true, (279/1000)⟩, ⟨areaIndex (0,3,5), true, (23343/55000)⟩, ⟨areaIndex (0,3,4), true, (279/1000)⟩, ⟨areaIndex (0,2,8), true, (93/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,5), true, (556731883/3465055000)⟩, ⟨areaIndex (0,2,4), true, (556731883/3465055000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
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
    cap_seed hs (2,3,8) true (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 3 8 true
              [(1,[2, 11]), (-1,[1, 11])] ((5983173/13805000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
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
    cap_seed hs (0,3,8) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (190743992899/759275000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-190743992899/759275000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,3,1,6,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,2,4,5,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,2,5,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,3,5,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,3,1,7,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,3,4,1,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C10

namespace C11
def rel : Relation := Relation.six 0 8 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C11

namespace C12
def rel : Relation := Relation.six 2 6 0 3 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C12

namespace C13
def rel : Relation := Relation.six 2 8 0 3 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C13

namespace C14
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [(rel.index facts false).getD []]
end C14

namespace C15
def rel : Relation := Relation.six 4 7 0 3 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C15

namespace C16
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [(rel.index facts true).getD []]
end C16

namespace C17
def rel : Relation := Relation.six 6 8 2 3 4 1
def clause : Clause := [(rel.index facts true).getD []]
end C17

namespace C18
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C18

namespace C19
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def rel : Relation := Relation.supportPent (0,1,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C26

namespace C27
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C27

namespace C28
def terms : SignedPoly := [((249/1000),[]), (-1,[(3,8,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C28

namespace C29
def terms : SignedPoly := [((249/1000),[]), (-1,[(8,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C29

namespace C30
def terms : SignedPoly := [((249/1000),[]), (-1,[(4,5,9)])]
def clause : Clause := [(terms.index facts).getD []]
end C30

namespace C31
def terms : SignedPoly := earSupportTerms (1,2,3,8,4) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C31

namespace C32
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def rel : Relation := Relation.plucker ⟨4,0,3,7,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C39

namespace C40
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C40

namespace C41
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [(rel.index facts false).getD []]
end C41

namespace C42
def rel : Relation := Relation.six 0 3 2 1 6 8
def clause : Clause := [(rel.index facts false).getD []]
end C42

namespace C43
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C43

namespace C44
def rel : Relation := Relation.six 2 8 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C44

namespace C45
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C45

namespace C46
def rel : Relation := Relation.six 4 7 2 3 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C46

namespace C47
def rel : Relation := Relation.six 5 7 0 3 4 1
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.six 1 6 2 3 5 8
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.affine (3,4,1,8)
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.quad (3,8,4,5) [7] true
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.quad (4,5,9,1) [7] false
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.supportPent (5,0,2,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.supportPent (5,6,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def terms : SignedPoly := earSupportTerms (5,2,3,8,4) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C56

namespace C57
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def rel : Relation := Relation.six 0 3 2 5 6 8
def clause : Clause := [(rel.index facts false).getD []]
end C58

namespace C59
def rel : Relation := Relation.six 2 6 0 3 4 8
def clause : Clause := [(rel.index facts false).getD []]
end C59

namespace C60
def rel : Relation := Relation.six 6 8 2 3 5 1
def clause : Clause := [(rel.index facts true).getD []]
end C60

namespace C61
def rel : Relation := Relation.six 6 8 0 2 3 5
def clause : Clause := [(rel.index facts false).getD []]
end C61

namespace C62
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C62

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel false (by decide) (by decide +kernel),
    equation_clause hs C2.rel false (by decide) (by decide +kernel),
    equation_clause hs C3.rel true (by decide) (by decide +kernel),
    equation_clause hs C4.rel true (by decide) (by decide +kernel),
    equation_clause hs C5.rel true (by decide) (by decide +kernel),
    equation_clause hs C6.rel false (by decide) (by decide +kernel),
    equation_clause hs C7.rel false (by decide) (by decide +kernel),
    equation_clause hs C8.rel true (by decide) (by decide +kernel),
    equation_clause hs C9.rel true (by decide) (by decide +kernel),
    equation_clause hs C10.rel false (by decide) (by decide +kernel),
    equation_clause hs C11.rel false (by decide) (by decide +kernel),
    equation_clause hs C12.rel false (by decide) (by decide +kernel),
    equation_clause hs C13.rel true (by decide) (by decide +kernel),
    equation_clause hs C14.rel false (by decide) (by decide +kernel),
    equation_clause hs C15.rel false (by decide) (by decide +kernel),
    equation_clause hs C16.rel true (by decide) (by decide +kernel),
    equation_clause hs C17.rel true (by decide) (by decide +kernel),
    equation_clause hs C18.rel true (by decide) (by decide +kernel),
    equation_clause hs C19.rel true (by decide) (by decide +kernel),
    equation_clause hs C20.rel true (by decide) (by decide +kernel),
    equation_clause hs C21.rel true (by decide) (by decide +kernel),
    equation_clause hs C22.rel true (by decide) (by decide +kernel),
    equation_clause hs C23.rel true (by decide) (by decide +kernel),
    equation_clause hs C24.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,4,8,3) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C26.terms (by
      have h := p.upper_area.1
      norm_num [C26.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C27.terms (by
      have h := p.upper_area.2
      norm_num [C27.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C28.terms (by
      have hO := p.occupied_ear 1 0 (by decide) (triangleTests_sound (a := 2) (b := 3) (c := 8) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 1) (j := 2) (by decide) hO
      change sarea (W 3) (W 8) (W 4) < 249/1000 at hcap
      norm_num [C28.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C29.terms (by
      have hO := p.occupied_ear 1 0 (by decide) (triangleTests_sound (a := 2) (b := 3) (c := 8) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 1) (j := 3) (by decide) hO
      change sarea (W 8) (W 4) (W 5) < 249/1000 at hcap
      norm_num [C29.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C30.terms (by
      have hO := p.occupied_ear 1 0 (by decide) (triangleTests_sound (a := 2) (b := 3) (c := 8) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 1) (j := 4) (by decide) hO
      change sarea (W 4) (W 5) (W 9) < 249/1000 at hcap
      norm_num [C30.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 1 2 3 8 4 true (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (1,2,3) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,2,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (2,3,8) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,8,4) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,8,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    equation_clause hs C32.rel true (by decide) (by decide +kernel),
    equation_clause hs C33.rel true (by decide) (by decide +kernel),
    equation_clause hs C34.rel true (by decide) (by decide +kernel),
    equation_clause hs C35.rel true (by decide) (by decide +kernel),
    equation_clause hs C36.rel true (by decide) (by decide +kernel),
    equation_clause hs C37.rel true (by decide) (by decide +kernel),
    equation_clause hs C38.rel true (by decide) (by decide +kernel),
    equation_clause hs C39.rel false (by decide) (by decide +kernel),
    equation_clause hs C40.rel false (by decide) (by decide +kernel),
    equation_clause hs C41.rel false (by decide) (by decide +kernel),
    equation_clause hs C42.rel false (by decide) (by decide +kernel),
    equation_clause hs C43.rel false (by decide) (by decide +kernel),
    equation_clause hs C44.rel false (by decide) (by decide +kernel),
    equation_clause hs C45.rel false (by decide) (by decide +kernel),
    equation_clause hs C46.rel false (by decide) (by decide +kernel),
    equation_clause hs C47.rel true (by decide) (by decide +kernel),
    equation_clause hs C48.rel true (by decide) (by decide +kernel),
    equation_clause hs C49.rel true (by decide) (by decide +kernel),
    equation_clause hs C50.rel true (by decide) (by decide +kernel),
    equation_clause hs C51.rel true (by decide) (by decide +kernel),
    quad_cost_clause p.domain hs (3,8,4,5) [7] true (by decide +kernel),
    quad_cost_clause p.domain hs (4,5,9,1) [7] false (by decide +kernel),
    support_pent_clause p.domain hs (5,0,2,8,4) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,6,3,8,4) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 5 2 3 8 4 true (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (5,2,3) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,2,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (2,3,8) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,8,4) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,8,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    equation_clause hs C57.rel true (by decide) (by decide +kernel),
    equation_clause hs C58.rel false (by decide) (by decide +kernel),
    equation_clause hs C59.rel false (by decide) (by decide +kernel),
    equation_clause hs C60.rel true (by decide) (by decide +kernel),
    equation_clause hs C61.rel false (by decide) (by decide +kernel),
    equation_clause hs C62.rel true (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [4, 19, 15], ⟨areaIndex (3,4,7), false, (194791/500000)⟩⟩, ⟨.polynomial 1, [33, 27, 31, 29, 9], ⟨areaIndex (2,1,8), true, (21873/100000)⟩⟩, ⟨.polynomial 2, [34, 26, 33, 0, 7], ⟨areaIndex (2,1,6), true, (53401/500000)⟩⟩, ⟨.polynomial 3, [46, 21, 43, 25, 13], ⟨areaIndex (3,4,6), true, (99119/1000000)⟩⟩, ⟨.polynomial 4, [46, 22, 44, 24, 14], ⟨areaIndex (3,5,6), true, (11961/100000)⟩⟩, ⟨.polynomial 5, [38, 26, 35, 28, 13], ⟨areaIndex (3,5,8), true, (157257/1000000)⟩⟩, ⟨.polynomial 6, [35, 20, 34, 21, 7], ⟨areaIndex (2,4,7), true, (22731/200000)⟩⟩, ⟨.polynomial 7, [30, 21, 29, 22, 8], ⟨areaIndex (3,4,7), true, (22731/200000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (3,4,7), true, (22731/200000)⟩, ⟨areaIndex (2,4,7), true, (22731/200000)⟩, ⟨areaIndex (3,5,8), true, (157257/1000000)⟩, ⟨areaIndex (3,5,6), true, (11961/100000)⟩, ⟨areaIndex (3,4,6), true, (99119/1000000)⟩, ⟨areaIndex (2,1,6), true, (53401/500000)⟩, ⟨areaIndex (2,1,8), true, (21873/100000)⟩, ⟨areaIndex (3,4,7), false, (194791/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [30, 20, 29, 22, 7], ⟨areaIndex (4,1,8), true, (30879/250000)⟩⟩, ⟨.polynomial 9, [29, 24, 28, 25, 13], ⟨areaIndex (5,1,7), true, (22731/200000)⟩⟩, ⟨.polynomial 10, [51, 21, 45, 30, 12], ⟨areaIndex (0,5,1), true, (11851/125000)⟩⟩, ⟨.polynomial 11, [34, 47, 27, 50, 31, 48, 14], ⟨areaIndex (0,5,8), true, (32689/200000)⟩⟩, ⟨.polynomial 12, [54, 36, 6, 57, 0, 43, 21], ⟨areaIndex (2,5,6), true, (120393/1000000)⟩⟩, ⟨.polynomial 13, [54, 37, 31, 57, 53, 11, 18], ⟨areaIndex (0,1,6), true, (63379/500000)⟩⟩, ⟨.polynomial 14, [62, 32, 41, 55, 59, 36, 20], ⟨areaIndex (0,4,6), true, (121759/1000000)⟩⟩, ⟨.polynomial 15, [57, 27, 9, 53, 54, 30, 14], ⟨areaIndex (0,5,8), true, (102729/500000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (0,5,8), true, (102729/500000)⟩, ⟨areaIndex (0,4,6), true, (121759/1000000)⟩, ⟨areaIndex (0,1,6), true, (63379/500000)⟩, ⟨areaIndex (2,5,6), true, (120393/1000000)⟩, ⟨areaIndex (0,5,8), true, (32689/200000)⟩, ⟨areaIndex (0,5,1), true, (11851/125000)⟩, ⟨areaIndex (5,1,7), true, (22731/200000)⟩, ⟨areaIndex (4,1,8), true, (30879/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [50, 6, 44, 35, 48, 31, 19], ⟨areaIndex (2,5,7), true, (110813/1000000)⟩⟩, ⟨.polynomial 17, [39, 41, 45, 34, 49, 30, 25], ⟨areaIndex (1,6,8), true, (39731/250000)⟩⟩, ⟨.polynomial 18, [58, 3, 14], ⟨areaIndex (0,3,4), true, (156939/500000)⟩⟩, ⟨.polynomial 19, [59, 5, 37], ⟨areaIndex (0,3,1), true, (156379/500000)⟩⟩, ⟨.polynomial 20, [51, 7, 15], ⟨areaIndex (2,3,5), true, (333003/1000000)⟩⟩, ⟨.polynomial 21, [52, 18, 39], ⟨areaIndex (2,3,1), true, (146401/500000)⟩⟩, ⟨.polynomial 22, [15, 5, 37], ⟨areaIndex (2,4,5), true, (79367/250000)⟩⟩, ⟨.polynomial 23, [15, 42, 38], ⟨areaIndex (3,4,5), true, (59931/200000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (3,4,5), true, (59931/200000)⟩, ⟨areaIndex (2,4,5), true, (79367/250000)⟩, ⟨areaIndex (2,3,1), true, (146401/500000)⟩, ⟨areaIndex (2,3,5), true, (333003/1000000)⟩, ⟨areaIndex (0,3,1), true, (156379/500000)⟩, ⟨areaIndex (0,3,4), true, (156939/500000)⟩, ⟨areaIndex (1,6,8), true, (39731/250000)⟩, ⟨areaIndex (2,5,7), true, (110813/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [39, 38, 14], ⟨areaIndex (4,5,1), true, (59931/200000)⟩⟩, ⟨.polynomial 25, [5, 34], ⟨areaIndex (0,1,8), true, (136787/1000000)⟩⟩, ⟨.polynomial 26, [1], ⟨areaIndex (3,4,1), false, (140069/200000)⟩⟩, ⟨.polynomial 27, [3], ⟨areaIndex (3,5,1), false, (140069/200000)⟩⟩, ⟨.polynomial 28, [], ⟨areaIndex (3,4,8), false, (249/1000)⟩⟩, ⟨.polynomial 29, [], ⟨areaIndex (4,5,8), false, (249/1000)⟩⟩, ⟨.polynomial 30, [], ⟨areaIndex (4,5,9), false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [41, 49, 17, 71, 12, 53], ⟨areaIndex (3,4,6), true, (52017/500000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (3,4,6), true, (52017/500000)⟩, ⟨areaIndex (4,5,9), false, (249/1000)⟩, ⟨areaIndex (4,5,8), false, (249/1000)⟩, ⟨areaIndex (3,4,8), false, (249/1000)⟩, ⟨areaIndex (3,5,1), false, (140069/200000)⟩, ⟨areaIndex (3,4,1), false, (140069/200000)⟩, ⟨areaIndex (0,1,8), true, (136787/1000000)⟩, ⟨areaIndex (4,5,1), true, (59931/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [40, 0, 59, 63, 57, 52, 7], ⟨areaIndex (5,1,6), true, (282449/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [39, 51, 30, 64, 10, 9, 8], ⟨areaIndex (4,5,6), true, (60433/200000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [39, 51, 58, 65, 82, 15, 71], ⟨areaIndex (0,4,6), true, (38729/250000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,5, true⟩, [40, 52, 59, 66, 82, 77, 19], ⟨areaIndex (0,5,6), true, (363/1600)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,1, true⟩, [41, 53, 60, 67, 82, 16, 10], ⟨areaIndex (0,1,6), true, (149551/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 2,1, true⟩, [42, 54, 61, 68, 15, 35], ⟨areaIndex (2,1,6), true, (27441/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [42, 53, 57, 30, 58, 13], ⟨areaIndex (5,1,7), true, (1828/15625)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [40, 0, 53, 54, 15, 61], ⟨areaIndex (3,4,7), true, (1828/15625)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (3,4,7), true, (1828/15625)⟩, ⟨areaIndex (5,1,7), true, (1828/15625)⟩, ⟨areaIndex (2,1,6), true, (27441/250000)⟩, ⟨areaIndex (0,1,6), true, (149551/1000000)⟩, ⟨areaIndex (0,5,6), true, (363/1600)⟩, ⟨areaIndex (0,4,6), true, (38729/250000)⟩, ⟨areaIndex (4,5,6), true, (60433/200000)⟩, ⟨areaIndex (5,1,6), true, (282449/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 31, [68, 40], ⟨areaIndex (2,1,8), true, (251633/1000000)⟩⟩, ⟨.polynomial 32, [81, 6, 9], ⟨areaIndex (0,3,4), true, (7039/20000)⟩⟩, ⟨.polynomial 33, [82, 6, 37], ⟨areaIndex (0,3,5), true, (87897/200000)⟩⟩, ⟨.polynomial 34, [83, 6, 61], ⟨areaIndex (0,3,1), true, (335551/1000000)⟩⟩, ⟨.polynomial 35, [75, 71, 12], ⟨areaIndex (2,3,4), true, (145017/500000)⟩⟩, ⟨.polynomial 36, [76, 7, 63], ⟨areaIndex (2,3,1), true, (73941/250000)⟩⟩, ⟨.polynomial 0, [6, 65, 61], ⟨areaIndex (3,4,5), true, (18937/62500)⟩⟩, ⟨.polynomial 37, [62, 61, 8], ⟨areaIndex (4,5,1), true, (18937/62500)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (4,5,1), true, (18937/62500)⟩, ⟨areaIndex (3,4,5), true, (18937/62500)⟩, ⟨areaIndex (2,3,1), true, (73941/250000)⟩, ⟨areaIndex (2,3,4), true, (145017/500000)⟩, ⟨areaIndex (0,3,1), true, (335551/1000000)⟩, ⟨areaIndex (0,3,5), true, (87897/200000)⟩, ⟨areaIndex (0,3,4), true, (7039/20000)⟩, ⟨areaIndex (2,1,8), true, (251633/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 3, [6, 66, 88, 70, 58], ⟨areaIndex (3,4,6), true, (109399/1000000)⟩⟩, ⟨.polynomial 4, [6, 67, 89, 69, 59], ⟨areaIndex (3,5,6), true, (121733/1000000)⟩⟩, ⟨.polynomial 5, [29, 71, 80, 3, 58], ⟨areaIndex (3,5,8), true, (5469/31250)⟩⟩, ⟨.polynomial 38, [5, 0, 81, 71, 58], ⟨areaIndex (3,1,8), true, (225997/1000000)⟩⟩, ⟨.polynomial 39, [10, 64, 90, 73, 51], ⟨areaIndex (0,4,8), true, (106217/1000000)⟩⟩, ⟨.polynomial 40, [8, 44, 81, 74, 26], ⟨areaIndex (2,4,8), true, (10751/100000)⟩⟩, ⟨.polynomial 7, [7, 68, 76, 69, 55], ⟨areaIndex (3,4,7), true, (117531/1000000)⟩⟩, ⟨.polynomial 9, [75, 70, 74, 7, 59], ⟨areaIndex (5,1,7), true, (117531/1000000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (5,1,7), true, (117531/1000000)⟩, ⟨areaIndex (3,4,7), true, (117531/1000000)⟩, ⟨areaIndex (2,4,8), true, (10751/100000)⟩, ⟨areaIndex (0,4,8), true, (106217/1000000)⟩, ⟨areaIndex (3,1,8), true, (225997/1000000)⟩, ⟨areaIndex (3,5,8), true, (5469/31250)⟩, ⟨areaIndex (3,5,6), true, (121733/1000000)⟩, ⟨areaIndex (3,4,6), true, (109399/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 41, [12, 8, 45, 78, 28], ⟨areaIndex (0,4,1), true, (1621/8000)⟩⟩, ⟨.polynomial 10, [13, 68, 92, 77, 59], ⟨areaIndex (0,5,1), true, (10243/100000)⟩⟩, ⟨.polynomial 42, [40, 107, 82, 14, 17, 98, 67], ⟨areaIndex (2,1,6), true, (15069/125000)⟩⟩, ⟨.polynomial 43, [12, 0, 11, 90, 79, 86, 32], ⟨areaIndex (2,5,6), true, (37187/250000)⟩⟩, ⟨.polynomial 44, [13, 19, 12, 90, 80, 6, 33], ⟨areaIndex (2,5,8), true, (294721/1000000)⟩⟩, ⟨.polynomial 45, [18, 75, 3, 6, 17, 76, 33], ⟨areaIndex (0,4,7), true, (30027/250000)⟩⟩, ⟨.polynomial 46, [41, 76, 87, 7, 16, 77, 34], ⟨areaIndex (2,4,7), true, (62827/500000)⟩⟩, ⟨.polynomial 47, [21, 7, 6, 82, 19, 78, 36], ⟨areaIndex (0,5,7), true, (130529/1000000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (0,5,7), true, (130529/1000000)⟩, ⟨areaIndex (2,4,7), true, (62827/500000)⟩, ⟨areaIndex (0,4,7), true, (30027/250000)⟩, ⟨areaIndex (2,5,8), true, (294721/1000000)⟩, ⟨areaIndex (2,5,6), true, (37187/250000)⟩, ⟨areaIndex (2,1,6), true, (15069/125000)⟩, ⟨areaIndex (0,5,1), true, (10243/100000)⟩, ⟨areaIndex (0,4,1), true, (1621/8000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 16, [19, 8, 92, 83, 18, 79, 37], ⟨areaIndex (2,5,7), true, (144307/1000000)⟩⟩, ⟨.polynomial 48, [14, 6, 4, 83, 95, 32, 72], ⟨areaIndex (1,6,8), true, (10567/62500)⟩⟩, ⟨.polynomial 18, [106, 31, 17], ⟨areaIndex (0,3,4), true, (71463/200000)⟩⟩, ⟨.polynomial 49, [107, 31, 17], ⟨areaIndex (0,3,5), true, (55201/125000)⟩⟩, ⟨.polynomial 50, [6, 4, 83], ⟨areaIndex (0,4,5), true, (343637/1000000)⟩⟩, ⟨.polynomial 21, [100, 10, 87], ⟨areaIndex (2,3,1), true, (38319/125000)⟩⟩, ⟨.polynomial 22, [7, 5, 85], ⟨areaIndex (2,4,5), true, (362961/1000000)⟩⟩, ⟨.polynomial 23, [16, 90, 86], ⟨areaIndex (3,4,5), true, (303531/1000000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (3,4,5), true, (303531/1000000)⟩, ⟨areaIndex (2,4,5), true, (362961/1000000)⟩, ⟨areaIndex (2,3,1), true, (38319/125000)⟩, ⟨areaIndex (0,4,5), true, (343637/1000000)⟩, ⟨areaIndex (0,3,5), true, (55201/125000)⟩, ⟨areaIndex (0,3,4), true, (71463/200000)⟩, ⟨areaIndex (1,6,8), true, (10567/62500)⟩, ⟨areaIndex (2,5,7), true, (144307/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 51, [45, 43, 20], ⟨areaIndex (4,1,8), false, (180837/250000)⟩⟩, ⟨.polynomial 24, [88, 87, 17], ⟨areaIndex (4,5,1), true, (303531/1000000)⟩⟩, ⟨.polynomial 52, [44], ⟨areaIndex (3,5,8), true, (1/5)⟩⟩, ⟨.polynomial 53, [44], ⟨areaIndex (4,1,9), true, (1/5)⟩⟩, ⟨.polynomial 54, [7, 46], ⟨areaIndex (0,5,8), true, (51999/200000)⟩⟩, ⟨.polynomial 25, [33, 86], ⟨areaIndex (0,1,8), true, (36689/250000)⟩⟩, ⟨.polynomial 55, [44, 48], ⟨areaIndex (5,6,8), true, (228617/1000000)⟩⟩, ⟨.polynomial 26, [5], ⟨areaIndex (3,4,1), false, (696469/1000000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (3,4,1), false, (696469/1000000)⟩, ⟨areaIndex (5,6,8), true, (228617/1000000)⟩, ⟨areaIndex (0,1,8), true, (36689/250000)⟩, ⟨areaIndex (0,5,8), true, (51999/200000)⟩, ⟨areaIndex (4,1,9), true, (1/5)⟩, ⟨areaIndex (3,5,8), true, (1/5)⟩, ⟨areaIndex (4,5,1), true, (303531/1000000)⟩, ⟨areaIndex (4,1,8), false, (180837/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 27, [8], ⟨areaIndex (3,5,1), false, (696469/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [91, 99, 44, 121, 14, 103], ⟨areaIndex (3,4,6), true, (22031/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [92, 100, 45, 122, 14, 102], ⟨areaIndex (3,5,6), true, (7627/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [91, 1, 110, 114, 108, 103, 9], ⟨areaIndex (5,1,6), true, (56599/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [90, 102, 25, 115, 13, 12, 10], ⟨areaIndex (4,5,6), true, (62381/200000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [90, 102, 109, 116, 133, 18, 32], ⟨areaIndex (0,4,6), true, (85891/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,5, true⟩, [91, 103, 110, 117, 133, 18, 9], ⟨areaIndex (0,5,6), true, (121133/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,1, true⟩, [92, 104, 111, 118, 133, 43, 9], ⟨areaIndex (0,1,6), true, (156581/1000000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (0,1,6), true, (156581/1000000)⟩, ⟨areaIndex (0,5,6), true, (121133/500000)⟩, ⟨areaIndex (0,4,6), true, (85891/500000)⟩, ⟨areaIndex (4,5,6), true, (62381/200000)⟩, ⟨areaIndex (5,1,6), true, (56599/200000)⟩, ⟨areaIndex (3,5,6), true, (7627/62500)⟩, ⟨areaIndex (3,4,6), true, (22031/200000)⟩, ⟨areaIndex (3,5,1), false, (696469/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [92, 103, 107, 33, 108, 14], ⟨areaIndex (5,1,7), true, (58809/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [90, 0, 103, 104, 17, 111], ⟨areaIndex (3,4,7), true, (58809/500000)⟩⟩, ⟨.polynomial 56, [19, 60], ⟨areaIndex (2,5,8), true, (314097/1000000)⟩⟩, ⟨.polynomial 31, [119, 18], ⟨areaIndex (2,1,8), true, (51687/200000)⟩⟩, ⟨.polynomial 32, [132, 6, 10], ⟨areaIndex (0,3,4), true, (374937/1000000)⟩⟩, ⟨.polynomial 33, [133, 6, 10], ⟨areaIndex (0,3,5), true, (228649/500000)⟩⟩, ⟨.polynomial 34, [134, 6, 112], ⟨areaIndex (0,3,1), true, (342581/1000000)⟩⟩, ⟨.polynomial 35, [126, 122, 13], ⟨areaIndex (2,3,4), true, (59231/200000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (2,3,4), true, (59231/200000)⟩, ⟨areaIndex (0,3,1), true, (342581/1000000)⟩, ⟨areaIndex (0,3,5), true, (228649/500000)⟩, ⟨areaIndex (0,3,4), true, (374937/1000000)⟩, ⟨areaIndex (2,1,8), true, (51687/200000)⟩, ⟨areaIndex (2,5,8), true, (314097/1000000)⟩, ⟨areaIndex (3,4,7), true, (58809/500000)⟩, ⟨areaIndex (5,1,7), true, (58809/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 57, [127, 36, 13], ⟨areaIndex (2,3,5), true, (18189/50000)⟩⟩, ⟨.polynomial 0, [7, 116, 112], ⟨areaIndex (3,4,5), true, (151809/500000)⟩⟩, ⟨.polynomial 37, [113, 112, 9], ⟨areaIndex (4,5,1), true, (151809/500000)⟩⟩, ⟨.polynomial 3, [6, 117, 139, 121, 109], ⟨areaIndex (3,4,6), true, (56319/500000)⟩⟩, ⟨.polynomial 4, [6, 118, 140, 120, 110], ⟨areaIndex (3,5,6), true, (124243/1000000)⟩⟩, ⟨.polynomial 38, [31, 26, 131, 121, 108], ⟨areaIndex (3,1,8), true, (238679/1000000)⟩⟩, ⟨.polynomial 39, [9, 114, 40, 123, 101], ⟨areaIndex (0,4,8), true, (4727/40000)⟩⟩, ⟨.polynomial 7, [5, 117, 125, 118, 104], ⟨areaIndex (3,4,7), true, (1838/15625)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (3,4,7), true, (1838/15625)⟩, ⟨areaIndex (0,4,8), true, (4727/40000)⟩, ⟨areaIndex (3,1,8), true, (238679/1000000)⟩, ⟨areaIndex (3,5,6), true, (124243/1000000)⟩, ⟨areaIndex (3,4,6), true, (56319/500000)⟩, ⟨areaIndex (4,5,1), true, (151809/500000)⟩, ⟨areaIndex (3,4,5), true, (151809/500000)⟩, ⟨areaIndex (2,3,5), true, (18189/50000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 9, [124, 119, 123, 5, 108], ⟨areaIndex (5,1,7), true, (1838/15625)⟩⟩, ⟨.polynomial 41, [10, 6, 47, 127, 24], ⟨areaIndex (0,4,1), true, (211763/1000000)⟩⟩, ⟨.polynomial 10, [11, 117, 141, 126, 108], ⟨areaIndex (0,5,1), true, (51689/500000)⟩⟩, ⟨.polynomial 58, [28, 156, 131, 13, 16, 147, 116], ⟨areaIndex (2,5,6), true, (161577/1000000)⟩⟩, ⟨.polynomial 42, [42, 157, 132, 13, 16, 148, 117], ⟨areaIndex (2,1,6), true, (124427/1000000)⟩⟩, ⟨.polynomial 59, [16, 133, 130, 154, 6, 140, 118], ⟨areaIndex (2,4,6), true, (94701/1000000)⟩⟩, ⟨.polynomial 45, [16, 124, 3, 6, 15, 125, 29], ⟨areaIndex (0,4,7), true, (31067/250000)⟩⟩, ⟨.polynomial 46, [14, 125, 136, 7, 41, 126, 30], ⟨areaIndex (2,4,7), true, (6597/50000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (2,4,7), true, (6597/50000)⟩, ⟨areaIndex (0,4,7), true, (31067/250000)⟩, ⟨areaIndex (2,4,6), true, (94701/1000000)⟩, ⟨areaIndex (2,1,6), true, (124427/1000000)⟩, ⟨areaIndex (2,5,6), true, (161577/1000000)⟩, ⟨areaIndex (0,5,1), true, (51689/500000)⟩, ⟨areaIndex (0,4,1), true, (211763/1000000)⟩, ⟨areaIndex (5,1,7), true, (1838/15625)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 47, [19, 7, 6, 131, 17, 127, 32], ⟨areaIndex (0,5,7), true, (137347/1000000)⟩⟩, ⟨.polynomial 16, [17, 8, 141, 132, 43, 128, 33], ⟨areaIndex (2,5,7), true, (73813/500000)⟩⟩, ⟨.polynomial 48, [39, 5, 23, 132, 144, 30, 121], ⟨areaIndex (1,6,8), true, (88349/500000)⟩⟩, ⟨.polynomial 18, [155, 29, 15], ⟨areaIndex (0,3,4), true, (18871/50000)⟩⟩, ⟨.polynomial 49, [156, 29, 15], ⟨areaIndex (0,3,5), true, (459509/1000000)⟩⟩, ⟨.polynomial 50, [6, 4, 132], ⟨areaIndex (0,4,5), true, (70923/200000)⟩⟩, ⟨.polynomial 21, [149, 9, 136], ⟨areaIndex (2,3,1), true, (310427/1000000)⟩⟩, ⟨.polynomial 22, [7, 5, 134], ⟨areaIndex (2,4,5), true, (186283/500000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (2,4,5), true, (186283/500000)⟩, ⟨areaIndex (2,3,1), true, (310427/1000000)⟩, ⟨areaIndex (0,4,5), true, (70923/200000)⟩, ⟨areaIndex (0,3,5), true, (459509/1000000)⟩, ⟨areaIndex (0,3,4), true, (18871/50000)⟩, ⟨areaIndex (1,6,8), true, (88349/500000)⟩, ⟨areaIndex (2,5,7), true, (73813/500000)⟩, ⟨areaIndex (0,5,7), true, (137347/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 23, [16, 139, 135], ⟨areaIndex (3,4,5), true, (18977/62500)⟩⟩, ⟨.polynomial 51, [41, 92, 19], ⟨areaIndex (4,1,8), false, (70679/100000)⟩⟩, ⟨.polynomial 24, [137, 136, 17], ⟨areaIndex (4,5,1), true, (18977/62500)⟩⟩, ⟨.polynomial 54, [5, 93], ⟨areaIndex (0,5,8), true, (268301/1000000)⟩⟩, ⟨.polynomial 25, [29, 133], ⟨areaIndex (0,1,8), true, (14983/100000)⟩⟩, ⟨.polynomial 55, [40, 95], ⟨areaIndex (5,6,8), true, (117993/500000)⟩⟩, ⟨.polynomial 26, [3], ⟨areaIndex (3,4,1), false, (43523/62500)⟩⟩, ⟨.polynomial 27, [6], ⟨areaIndex (3,5,1), false, (43523/62500)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (3,5,1), false, (43523/62500)⟩, ⟨areaIndex (3,4,1), false, (43523/62500)⟩, ⟨areaIndex (5,6,8), true, (117993/500000)⟩, ⟨areaIndex (0,1,8), true, (14983/100000)⟩, ⟨areaIndex (0,5,8), true, (268301/1000000)⟩, ⟨areaIndex (4,5,1), true, (18977/62500)⟩, ⟨areaIndex (4,1,8), false, (70679/100000)⟩, ⟨areaIndex (3,4,5), true, (18977/62500)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [138, 146, 40, 168, 12, 150], ⟨areaIndex (3,4,6), true, (28247/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [139, 147, 41, 169, 12, 149], ⟨areaIndex (3,5,6), true, (24911/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [136, 148, 21, 161, 10, 9, 7], ⟨areaIndex (4,5,6), true, (62669/200000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [136, 148, 155, 162, 179, 15, 28], ⟨areaIndex (0,4,6), true, (91461/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,5, true⟩, [137, 149, 156, 163, 179, 15, 8], ⟨areaIndex (0,5,6), true, (24789/100000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,1, true⟩, [138, 150, 157, 164, 179, 38, 8], ⟨areaIndex (0,1,6), true, (158749/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [138, 149, 153, 30, 154, 11], ⟨areaIndex (5,1,7), true, (23527/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [136, 0, 149, 150, 14, 157], ⟨areaIndex (3,4,7), true, (23527/200000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (3,4,7), true, (23527/200000)⟩, ⟨areaIndex (5,1,7), true, (23527/200000)⟩, ⟨areaIndex (0,1,6), true, (158749/1000000)⟩, ⟨areaIndex (0,5,6), true, (24789/100000)⟩, ⟨areaIndex (0,4,6), true, (91461/500000)⟩, ⟨areaIndex (4,5,6), true, (62669/200000)⟩, ⟨areaIndex (3,5,6), true, (24911/200000)⟩, ⟨areaIndex (3,4,6), true, (28247/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 56, [16, 106], ⟨areaIndex (2,5,8), true, (322409/1000000)⟩⟩, ⟨.polynomial 31, [165, 15], ⟨areaIndex (2,1,8), true, (131117/500000)⟩⟩, ⟨.polynomial 32, [178, 6, 9], ⟨areaIndex (0,3,4), true, (38891/100000)⟩⟩, ⟨.polynomial 33, [179, 6, 9], ⟨areaIndex (0,3,5), true, (93089/200000)⟩⟩, ⟨.polynomial 34, [180, 6, 158], ⟨areaIndex (0,3,1), true, (344749/1000000)⟩⟩, ⟨.polynomial 35, [172, 31, 12], ⟨areaIndex (2,3,4), true, (300689/1000000)⟩⟩, ⟨.polynomial 57, [173, 34, 12], ⟨areaIndex (2,3,5), true, (94783/250000)⟩⟩, ⟨.polynomial 0, [7, 162, 158], ⟨areaIndex (3,4,5), true, (60727/200000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (3,4,5), true, (60727/200000)⟩, ⟨areaIndex (2,3,5), true, (94783/250000)⟩, ⟨areaIndex (2,3,4), true, (300689/1000000)⟩, ⟨areaIndex (0,3,1), true, (344749/1000000)⟩, ⟨areaIndex (0,3,5), true, (93089/200000)⟩, ⟨areaIndex (0,3,4), true, (38891/100000)⟩, ⟨areaIndex (2,1,8), true, (131117/500000)⟩, ⟨areaIndex (2,5,8), true, (322409/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 37, [159, 158, 9], ⟨areaIndex (4,5,1), true, (60727/200000)⟩⟩, ⟨.polynomial 3, [6, 163, 185, 167, 155], ⟨areaIndex (3,4,6), true, (114607/1000000)⟩⟩, ⟨.polynomial 4, [6, 164, 186, 166, 156], ⟨areaIndex (3,5,6), true, (125391/1000000)⟩⟩, ⟨.polynomial 38, [28, 72, 177, 167, 154], ⟨areaIndex (3,1,8), true, (239709/1000000)⟩⟩, ⟨.polynomial 39, [9, 160, 37, 169, 147], ⟨areaIndex (0,4,8), true, (15313/125000)⟩⟩, ⟨.polynomial 41, [8, 4, 42, 171, 21], ⟨areaIndex (0,4,1), true, (8533/40000)⟩⟩, ⟨.polynomial 10, [9, 161, 185, 170, 152], ⟨areaIndex (0,5,1), true, (10367/100000)⟩⟩, ⟨.polynomial 58, [25, 200, 175, 11, 14, 191, 160], ⟨areaIndex (2,5,6), true, (165427/1000000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (2,5,6), true, (165427/1000000)⟩, ⟨areaIndex (0,5,1), true, (10367/100000)⟩, ⟨areaIndex (0,4,1), true, (8533/40000)⟩, ⟨areaIndex (0,4,8), true, (15313/125000)⟩, ⟨areaIndex (3,1,8), true, (239709/1000000)⟩, ⟨areaIndex (3,5,6), true, (125391/1000000)⟩, ⟨areaIndex (3,4,6), true, (114607/1000000)⟩, ⟨areaIndex (4,5,1), true, (60727/200000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 42, [37, 201, 176, 11, 14, 192, 161], ⟨areaIndex (2,1,6), true, (126623/1000000)⟩⟩, ⟨.polynomial 59, [14, 177, 174, 198, 4, 184, 162], ⟨areaIndex (2,4,6), true, (48829/500000)⟩⟩, ⟨.polynomial 45, [14, 168, 3, 18, 13, 169, 26], ⟨areaIndex (0,4,7), true, (62857/500000)⟩⟩, ⟨.polynomial 46, [12, 169, 180, 19, 36, 170, 27], ⟨areaIndex (2,4,7), true, (2102/15625)⟩⟩, ⟨.polynomial 47, [17, 21, 6, 175, 15, 171, 29], ⟨areaIndex (0,5,7), true, (35057/250000)⟩⟩, ⟨.polynomial 16, [15, 22, 185, 176, 38, 172, 30], ⟨areaIndex (2,5,7), true, (37233/250000)⟩⟩, ⟨.polynomial 60, [178, 182, 183, 175, 39, 32, 165], ⟨areaIndex (1,6,8), true, (90367/500000)⟩⟩, ⟨.polynomial 18, [199, 27, 13], ⟨areaIndex (0,3,4), true, (390529/1000000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (0,3,4), true, (390529/1000000)⟩, ⟨areaIndex (1,6,8), true, (90367/500000)⟩, ⟨areaIndex (2,5,7), true, (37233/250000)⟩, ⟨areaIndex (0,5,7), true, (35057/250000)⟩, ⟨areaIndex (2,4,7), true, (2102/15625)⟩, ⟨areaIndex (0,4,7), true, (62857/500000)⟩, ⟨areaIndex (2,4,6), true, (48829/500000)⟩, ⟨areaIndex (2,1,6), true, (126623/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 49, [200, 27, 13], ⟨areaIndex (0,3,5), true, (466281/1000000)⟩⟩, ⟨.polynomial 50, [6, 4, 176], ⟨areaIndex (0,4,5), true, (179471/500000)⟩⟩, ⟨.polynomial 21, [193, 9, 180], ⟨areaIndex (2,3,1), true, (312623/1000000)⟩⟩, ⟨.polynomial 22, [7, 5, 178], ⟨areaIndex (2,4,5), true, (18823/50000)⟩⟩, ⟨.polynomial 51, [37, 135, 16], ⟨areaIndex (4,1,8), false, (705659/1000000)⟩⟩, ⟨.polynomial 54, [3, 135], ⟨areaIndex (0,5,8), true, (135787/500000)⟩⟩, ⟨.polynomial 25, [25, 175], ⟨areaIndex (0,1,8), true, (150779/1000000)⟩⟩, ⟨.polynomial 55, [36, 137], ⟨areaIndex (5,6,8), true, (59269/250000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (5,6,8), true, (59269/250000)⟩, ⟨areaIndex (0,1,8), true, (150779/1000000)⟩, ⟨areaIndex (0,5,8), true, (135787/500000)⟩, ⟨areaIndex (4,1,8), false, (705659/1000000)⟩, ⟨areaIndex (2,4,5), true, (18823/50000)⟩, ⟨areaIndex (2,3,1), true, (312623/1000000)⟩, ⟨areaIndex (0,4,5), true, (179471/500000)⟩, ⟨areaIndex (0,3,5), true, (466281/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 26, [23], ⟨areaIndex (3,4,1), false, (139273/200000)⟩⟩, ⟨.polynomial 27, [25], ⟨areaIndex (3,5,1), false, (139273/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [180, 188, 36, 210, 10, 192], ⟨areaIndex (3,4,6), true, (22967/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [181, 189, 37, 211, 10, 191], ⟨areaIndex (3,5,6), true, (125509/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [178, 190, 19, 203, 8, 28, 27], ⟨areaIndex (4,5,6), true, (39237/125000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [178, 190, 197, 204, 221, 13, 24], ⟨areaIndex (0,4,6), true, (94103/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,5, true⟩, [179, 191, 198, 205, 221, 13, 8], ⟨areaIndex (0,5,6), true, (50009/200000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,1, true⟩, [180, 192, 199, 206, 221, 34, 8], ⟨areaIndex (0,1,6), true, (79709/500000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (0,1,6), true, (79709/500000)⟩, ⟨areaIndex (0,5,6), true, (50009/200000)⟩, ⟨areaIndex (0,4,6), true, (94103/500000)⟩, ⟨areaIndex (4,5,6), true, (39237/125000)⟩, ⟨areaIndex (3,5,6), true, (125509/1000000)⟩, ⟨areaIndex (3,4,6), true, (22967/200000)⟩, ⟨areaIndex (3,5,1), false, (139273/200000)⟩, ⟨areaIndex (3,4,1), false, (139273/200000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 56, [12, 146], ⟨areaIndex (2,5,8), true, (325779/1000000)⟩⟩, ⟨.polynomial 31, [205, 12], ⟨areaIndex (2,1,8), true, (131247/500000)⟩⟩, ⟨.polynomial 32, [218, 4, 7], ⟨areaIndex (0,3,4), true, (396041/1000000)⟩⟩, ⟨.polynomial 33, [219, 4, 7], ⟨areaIndex (0,3,5), true, (234277/500000)⟩⟩, ⟨.polynomial 34, [220, 4, 198], ⟨areaIndex (0,3,1), true, (172709/500000)⟩⟩, ⟨.polynomial 35, [212, 27, 10], ⟨areaIndex (2,3,4), true, (305493/1000000)⟩⟩, ⟨.polynomial 57, [213, 30, 10], ⟨areaIndex (2,3,5), true, (5999/15625)⟩⟩, ⟨.polynomial 3, [4, 201, 223, 205, 193], ⟨areaIndex (3,4,6), true, (115611/1000000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (3,4,6), true, (115611/1000000)⟩, ⟨areaIndex (2,3,5), true, (5999/15625)⟩, ⟨areaIndex (2,3,4), true, (305493/1000000)⟩, ⟨areaIndex (0,3,1), true, (172709/500000)⟩, ⟨areaIndex (0,3,5), true, (234277/500000)⟩, ⟨areaIndex (0,3,4), true, (396041/1000000)⟩, ⟨areaIndex (2,1,8), true, (131247/500000)⟩, ⟨areaIndex (2,5,8), true, (325779/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 4, [4, 202, 224, 204, 194], ⟨areaIndex (3,5,6), true, (125829/1000000)⟩⟩, ⟨.polynomial 38, [22, 110, 215, 205, 192], ⟨areaIndex (3,1,8), true, (60073/250000)⟩⟩, ⟨.polynomial 39, [7, 198, 31, 207, 185], ⟨areaIndex (0,4,8), true, (124551/1000000)⟩⟩, ⟨.polynomial 41, [6, 42, 36, 209, 17], ⟨areaIndex (0,4,1), true, (53449/250000)⟩⟩, ⟨.polynomial 10, [7, 199, 223, 208, 190], ⟨areaIndex (0,5,1), true, (1297/12500)⟩⟩, ⟨.polynomial 58, [21, 238, 213, 9, 12, 229, 198], ⟨areaIndex (2,5,6), true, (3333/20000)⟩⟩, ⟨.polynomial 42, [31, 239, 214, 9, 12, 230, 199], ⟨areaIndex (2,1,6), true, (5097/40000)⟩⟩, ⟨.polynomial 59, [12, 215, 212, 236, 4, 222, 200], ⟨areaIndex (2,4,6), true, (99141/1000000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (2,4,6), true, (99141/1000000)⟩, ⟨areaIndex (2,1,6), true, (5097/40000)⟩, ⟨areaIndex (2,5,6), true, (3333/20000)⟩, ⟨areaIndex (0,5,1), true, (1297/12500)⟩, ⟨areaIndex (0,4,1), true, (53449/250000)⟩, ⟨areaIndex (0,4,8), true, (124551/1000000)⟩, ⟨areaIndex (3,1,8), true, (60073/250000)⟩, ⟨areaIndex (3,5,6), true, (125829/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 45, [12, 206, 3, 56, 11, 207, 22], ⟨areaIndex (0,4,7), true, (63117/500000)⟩⟩, ⟨.polynomial 46, [10, 207, 218, 57, 30, 208, 23], ⟨areaIndex (2,4,7), true, (135463/1000000)⟩⟩, ⟨.polynomial 47, [15, 59, 6, 213, 13, 209, 25], ⟨areaIndex (0,5,7), true, (28317/200000)⟩⟩, ⟨.polynomial 16, [13, 60, 223, 214, 32, 210, 26], ⟨areaIndex (2,5,7), true, (75019/500000)⟩⟩, ⟨.polynomial 60, [216, 220, 221, 213, 33, 28, 203], ⟨areaIndex (1,6,8), true, (90937/500000)⟩⟩, ⟨.polynomial 18, [237, 23, 13], ⟨areaIndex (0,3,4), true, (396817/1000000)⟩⟩, ⟨.polynomial 49, [238, 23, 13], ⟨areaIndex (0,3,5), true, (234437/500000)⟩⟩, ⟨.polynomial 50, [6, 4, 214], ⟨areaIndex (0,4,5), true, (360819/1000000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (0,4,5), true, (360819/1000000)⟩, ⟨areaIndex (0,3,5), true, (234437/500000)⟩, ⟨areaIndex (0,3,4), true, (396817/1000000)⟩, ⟨areaIndex (1,6,8), true, (90937/500000)⟩, ⟨areaIndex (2,5,7), true, (75019/500000)⟩, ⟨areaIndex (0,5,7), true, (28317/200000)⟩, ⟨areaIndex (2,4,7), true, (135463/1000000)⟩, ⟨areaIndex (0,4,7), true, (63117/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 21, [231, 9, 218], ⟨areaIndex (2,3,1), true, (12537/40000)⟩⟩, ⟨.polynomial 22, [7, 5, 216], ⟨areaIndex (2,4,5), true, (378501/1000000)⟩⟩, ⟨.polynomial 51, [33, 173, 16], ⟨areaIndex (4,1,8), false, (705073/1000000)⟩⟩, ⟨.polynomial 54, [3, 173], ⟨areaIndex (0,5,8), true, (54599/200000)⟩⟩, ⟨.polynomial 25, [23, 213], ⟨areaIndex (0,1,8), true, (151071/1000000)⟩⟩, ⟨.polynomial 55, [32, 175], ⟨areaIndex (5,6,8), true, (237493/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [216, 224, 30, 246, 8, 228], ⟨areaIndex (3,4,6), true, (115721/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [217, 225, 31, 247, 8, 227], ⟨areaIndex (3,5,6), true, (62937/500000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (3,5,6), true, (62937/500000)⟩, ⟨areaIndex (3,4,6), true, (115721/1000000)⟩, ⟨areaIndex (5,6,8), true, (237493/1000000)⟩, ⟨areaIndex (0,1,8), true, (151071/1000000)⟩, ⟨areaIndex (0,5,8), true, (54599/200000)⟩, ⟨areaIndex (4,1,8), false, (705073/1000000)⟩, ⟨areaIndex (2,4,5), true, (378501/1000000)⟩, ⟨areaIndex (2,3,1), true, (12537/40000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [214, 226, 17, 239, 6, 64, 63], ⟨areaIndex (4,5,6), true, (39273/125000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [214, 226, 233, 240, 257, 11, 22], ⟨areaIndex (0,4,6), true, (47681/250000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,5, true⟩, [215, 227, 234, 241, 257, 11, 6], ⟨areaIndex (0,5,6), true, (250907/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,1, true⟩, [216, 228, 235, 242, 257, 30, 6], ⟨areaIndex (0,1,6), true, (19953/125000)⟩⟩, ⟨.polynomial 56, [10, 182], ⟨areaIndex (2,5,8), true, (65509/200000)⟩⟩, ⟨.polynomial 31, [241, 10], ⟨areaIndex (2,1,8), true, (65657/250000)⟩⟩, ⟨.polynomial 32, [254, 4, 7], ⟨areaIndex (0,3,4), true, (79889/200000)⟩⟩, ⟨.polynomial 33, [255, 4, 7], ⟨areaIndex (0,3,5), true, (469781/1000000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (0,3,5), true, (469781/1000000)⟩, ⟨areaIndex (0,3,4), true, (79889/200000)⟩, ⟨areaIndex (2,1,8), true, (65657/250000)⟩, ⟨areaIndex (2,5,8), true, (65509/200000)⟩, ⟨areaIndex (0,1,6), true, (19953/125000)⟩, ⟨areaIndex (0,5,6), true, (250907/1000000)⟩, ⟨areaIndex (0,4,6), true, (47681/250000)⟩, ⟨areaIndex (4,5,6), true, (39273/125000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 34, [256, 4, 234], ⟨areaIndex (0,3,1), true, (43203/125000)⟩⟩, ⟨.polynomial 35, [248, 25, 10], ⟨areaIndex (2,3,4), true, (153931/500000)⟩⟩, ⟨.polynomial 57, [249, 28, 10], ⟨areaIndex (2,3,5), true, (96381/250000)⟩⟩, ⟨.polynomial 3, [4, 237, 259, 241, 229], ⟨areaIndex (3,4,6), true, (116091/1000000)⟩⟩, ⟨.polynomial 4, [4, 238, 260, 240, 230], ⟨areaIndex (3,5,6), true, (63001/500000)⟩⟩, ⟨.polynomial 38, [20, 146, 251, 241, 228], ⟨areaIndex (3,1,8), true, (48101/200000)⟩⟩, ⟨.polynomial 39, [7, 234, 29, 243, 221], ⟨areaIndex (0,4,8), true, (7843/62500)⟩⟩, ⟨.polynomial 41, [6, 78, 34, 245, 53], ⟨areaIndex (0,4,1), true, (213941/1000000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (0,4,1), true, (213941/1000000)⟩, ⟨areaIndex (0,4,8), true, (7843/62500)⟩, ⟨areaIndex (3,1,8), true, (48101/200000)⟩, ⟨areaIndex (3,5,6), true, (63001/500000)⟩, ⟨areaIndex (3,4,6), true, (116091/1000000)⟩, ⟨areaIndex (2,3,5), true, (96381/250000)⟩, ⟨areaIndex (2,3,4), true, (153931/500000)⟩, ⟨areaIndex (0,3,1), true, (43203/125000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 10, [7, 235, 259, 244, 226], ⟨areaIndex (0,5,1), true, (25947/250000)⟩⟩, ⟨.polynomial 58, [19, 274, 249, 9, 12, 265, 234], ⟨areaIndex (2,5,6), true, (167201/1000000)⟩⟩, ⟨.polynomial 42, [29, 275, 250, 9, 12, 266, 235], ⟨areaIndex (2,1,6), true, (25533/200000)⟩⟩, ⟨.polynomial 59, [12, 251, 248, 272, 4, 258, 236], ⟨areaIndex (2,4,6), true, (49921/500000)⟩⟩, ⟨.polynomial 45, [12, 242, 3, 92, 11, 243, 58], ⟨areaIndex (0,4,7), true, (12643/100000)⟩⟩, ⟨.polynomial 46, [10, 243, 254, 93, 28, 244, 59], ⟨areaIndex (2,4,7), true, (67891/500000)⟩⟩, ⟨.polynomial 47, [15, 95, 6, 249, 13, 245, 61], ⟨areaIndex (0,5,7), true, (142207/1000000)⟩⟩, ⟨.polynomial 16, [13, 96, 259, 250, 30, 246, 62], ⟨areaIndex (2,5,7), true, (30109/200000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (2,5,7), true, (30109/200000)⟩, ⟨areaIndex (0,5,7), true, (142207/1000000)⟩, ⟨areaIndex (2,4,7), true, (67891/500000)⟩, ⟨areaIndex (0,4,7), true, (12643/100000)⟩, ⟨areaIndex (2,4,6), true, (49921/500000)⟩, ⟨areaIndex (2,1,6), true, (25533/200000)⟩, ⟨areaIndex (2,5,6), true, (167201/1000000)⟩, ⟨areaIndex (0,5,1), true, (25947/250000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 60, [252, 256, 257, 249, 31, 26, 239], ⟨areaIndex (1,6,8), true, (1823/10000)⟩⟩, ⟨.polynomial 18, [273, 23, 13], ⟨areaIndex (0,3,4), true, (79963/200000)⟩⟩, ⟨.polynomial 49, [274, 23, 13], ⟨areaIndex (0,3,5), true, (469909/1000000)⟩⟩, ⟨.polynomial 50, [6, 4, 250], ⟨areaIndex (0,4,5), true, (361637/1000000)⟩⟩, ⟨.polynomial 21, [267, 9, 254], ⟨areaIndex (2,3,1), true, (62733/200000)⟩⟩, ⟨.polynomial 22, [7, 5, 252], ⟨areaIndex (2,4,5), true, (379327/1000000)⟩⟩, ⟨.polynomial 51, [69, 209, 16], ⟨areaIndex (4,1,8), false, (35243/50000)⟩⟩, ⟨.polynomial 54, [3, 209], ⟨areaIndex (0,5,8), true, (273613/1000000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (0,5,8), true, (273613/1000000)⟩, ⟨areaIndex (4,1,8), false, (35243/50000)⟩, ⟨areaIndex (2,4,5), true, (379327/1000000)⟩, ⟨areaIndex (2,3,1), true, (62733/200000)⟩, ⟨areaIndex (0,4,5), true, (361637/1000000)⟩, ⟨areaIndex (0,3,5), true, (469909/1000000)⟩, ⟨areaIndex (0,3,4), true, (79963/200000)⟩, ⟨areaIndex (1,6,8), true, (1823/10000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 25, [23, 249], ⟨areaIndex (0,1,8), true, (151161/1000000)⟩⟩, ⟨.polynomial 55, [32, 211], ⟨areaIndex (5,6,8), true, (237711/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [252, 260, 30, 282, 8, 264], ⟨areaIndex (3,4,6), true, (116143/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [253, 261, 31, 283, 8, 263], ⟨areaIndex (3,5,6), true, (6301/50000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [250, 262, 17, 275, 6, 100, 99], ⟨areaIndex (4,5,6), true, (3143/10000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [250, 262, 269, 276, 293, 11, 22], ⟨areaIndex (0,4,6), true, (95951/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,5, true⟩, [251, 263, 270, 277, 293, 11, 6], ⟨areaIndex (0,5,6), true, (251261/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,1, true⟩, [252, 264, 271, 278, 293, 30, 6], ⟨areaIndex (0,1,6), true, (19961/125000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (0,1,6), true, (19961/125000)⟩, ⟨areaIndex (0,5,6), true, (251261/1000000)⟩, ⟨areaIndex (0,4,6), true, (95951/500000)⟩, ⟨areaIndex (4,5,6), true, (3143/10000)⟩, ⟨areaIndex (3,5,6), true, (6301/50000)⟩, ⟨areaIndex (3,4,6), true, (116143/1000000)⟩, ⟨areaIndex (5,6,8), true, (237711/1000000)⟩, ⟨areaIndex (0,1,8), true, (151161/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 56, [10, 218], ⟨areaIndex (2,5,8), true, (16413/50000)⟩⟩, ⟨.polynomial 31, [277, 10], ⟨areaIndex (2,1,8), true, (262677/1000000)⟩⟩, ⟨.polynomial 32, [290, 4, 7], ⟨areaIndex (0,3,4), true, (80209/200000)⟩⟩, ⟨.polynomial 33, [291, 4, 7], ⟨areaIndex (0,3,5), true, (470281/1000000)⟩⟩, ⟨.polynomial 34, [292, 4, 270], ⟨areaIndex (0,3,1), true, (43211/125000)⟩⟩, ⟨.polynomial 35, [284, 25, 10], ⟨areaIndex (2,3,4), true, (61797/200000)⟩⟩, ⟨.polynomial 57, [285, 28, 10], ⟨areaIndex (2,3,5), true, (386221/1000000)⟩⟩, ⟨.polynomial 3, [4, 273, 295, 277, 265], ⟨areaIndex (3,4,6), true, (116317/1000000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (3,4,6), true, (116317/1000000)⟩, ⟨areaIndex (2,3,5), true, (386221/1000000)⟩, ⟨areaIndex (2,3,4), true, (61797/200000)⟩, ⟨areaIndex (0,3,1), true, (43211/125000)⟩, ⟨areaIndex (0,3,5), true, (470281/1000000)⟩, ⟨areaIndex (0,3,4), true, (80209/200000)⟩, ⟨areaIndex (2,1,8), true, (262677/1000000)⟩, ⟨areaIndex (2,5,8), true, (16413/50000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 4, [4, 274, 296, 276, 266], ⟨areaIndex (3,5,6), true, (126073/1000000)⟩⟩, ⟨.polynomial 38, [20, 182, 287, 277, 264], ⟨areaIndex (3,1,8), true, (240569/1000000)⟩⟩, ⟨.polynomial 39, [7, 270, 29, 279, 257], ⟨areaIndex (0,4,8), true, (125917/1000000)⟩⟩, ⟨.polynomial 41, [6, 114, 34, 281, 89], ⟨areaIndex (0,4,1), true, (106993/500000)⟩⟩, ⟨.polynomial 10, [7, 271, 295, 280, 262], ⟨areaIndex (0,5,1), true, (25949/250000)⟩⟩, ⟨.polynomial 58, [19, 310, 285, 9, 12, 301, 270], ⟨areaIndex (2,5,6), true, (167433/1000000)⟩⟩, ⟨.polynomial 42, [29, 311, 286, 9, 12, 302, 271], ⟨areaIndex (2,1,6), true, (15969/125000)⟩⟩, ⟨.polynomial 59, [12, 287, 284, 308, 4, 294, 272], ⟨areaIndex (2,4,6), true, (10017/100000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (2,4,6), true, (10017/100000)⟩, ⟨areaIndex (2,1,6), true, (15969/125000)⟩, ⟨areaIndex (2,5,6), true, (167433/1000000)⟩, ⟨areaIndex (0,5,1), true, (25949/250000)⟩, ⟨areaIndex (0,4,1), true, (106993/500000)⟩, ⟨areaIndex (0,4,8), true, (125917/1000000)⟩, ⟨areaIndex (3,1,8), true, (240569/1000000)⟩, ⟨areaIndex (3,5,6), true, (126073/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 45, [12, 278, 3, 128, 11, 279, 94], ⟨areaIndex (0,4,7), true, (126507/1000000)⟩⟩, ⟨.polynomial 46, [10, 279, 290, 129, 28, 280, 95], ⟨areaIndex (2,4,7), true, (135907/1000000)⟩⟩, ⟨.polynomial 47, [15, 131, 6, 285, 13, 281, 97], ⟨areaIndex (0,5,7), true, (35623/250000)⟩⟩, ⟨.polynomial 16, [13, 132, 295, 286, 30, 282, 98], ⟨areaIndex (2,5,7), true, (150767/1000000)⟩⟩, ⟨.polynomial 60, [288, 292, 293, 285, 31, 26, 275], ⟨areaIndex (1,6,8), true, (182467/1000000)⟩⟩, ⟨.polynomial 18, [309, 23, 13], ⟨areaIndex (0,3,4), true, (401219/1000000)⟩⟩, ⟨.polynomial 49, [310, 23, 13], ⟨areaIndex (0,3,5), true, (235167/500000)⟩⟩, ⟨.polynomial 50, [6, 4, 286], ⟨areaIndex (0,4,5), true, (361999/1000000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (0,4,5), true, (361999/1000000)⟩, ⟨areaIndex (0,3,5), true, (235167/500000)⟩, ⟨areaIndex (0,3,4), true, (401219/1000000)⟩, ⟨areaIndex (1,6,8), true, (182467/1000000)⟩, ⟨areaIndex (2,5,7), true, (150767/1000000)⟩, ⟨areaIndex (0,5,7), true, (35623/250000)⟩, ⟨areaIndex (2,4,7), true, (135907/1000000)⟩, ⟨areaIndex (0,4,7), true, (126507/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 21, [303, 9, 290], ⟨areaIndex (2,3,1), true, (39219/125000)⟩⟩, ⟨.polynomial 22, [7, 5, 288], ⟨areaIndex (2,4,5), true, (189837/500000)⟩⟩, ⟨.polynomial 51, [105, 245, 16], ⟨areaIndex (4,1,8), false, (176199/250000)⟩⟩, ⟨.polynomial 54, [3, 245], ⟨areaIndex (0,5,8), true, (273887/1000000)⟩⟩, ⟨.polynomial 25, [23, 285], ⟨areaIndex (0,1,8), true, (151189/1000000)⟩⟩, ⟨.polynomial 55, [32, 247], ⟨areaIndex (5,6,8), true, (118899/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [288, 296, 30, 318, 8, 300], ⟨areaIndex (3,4,6), true, (116341/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [289, 297, 31, 319, 8, 299], ⟨areaIndex (3,5,6), true, (394/3125)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (3,5,6), true, (394/3125)⟩, ⟨areaIndex (3,4,6), true, (116341/1000000)⟩, ⟨areaIndex (5,6,8), true, (118899/500000)⟩, ⟨areaIndex (0,1,8), true, (151189/1000000)⟩, ⟨areaIndex (0,5,8), true, (273887/1000000)⟩, ⟨areaIndex (4,1,8), false, (176199/250000)⟩, ⟨areaIndex (2,4,5), true, (189837/500000)⟩, ⟨areaIndex (2,3,1), true, (39219/125000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [286, 298, 17, 311, 6, 136, 135], ⟨areaIndex (4,5,6), true, (314349/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [286, 298, 305, 312, 329, 11, 22], ⟨areaIndex (0,4,6), true, (3007/15625)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,5, true⟩, [287, 299, 306, 313, 329, 11, 6], ⟨areaIndex (0,5,6), true, (251411/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,1, true⟩, [288, 300, 307, 314, 329, 30, 6], ⟨areaIndex (0,1,6), true, (159707/1000000)⟩⟩, ⟨.polynomial 56, [10, 254], ⟨areaIndex (2,5,8), true, (4107/12500)⟩⟩, ⟨.polynomial 31, [313, 10], ⟨areaIndex (2,1,8), true, (65673/250000)⟩⟩, ⟨.polynomial 32, [326, 4, 7], ⟨areaIndex (0,3,4), true, (401789/1000000)⟩⟩, ⟨.polynomial 33, [327, 4, 7], ⟨areaIndex (0,3,5), true, (470491/1000000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (0,3,5), true, (470491/1000000)⟩, ⟨areaIndex (0,3,4), true, (401789/1000000)⟩, ⟨areaIndex (2,1,8), true, (65673/250000)⟩, ⟨areaIndex (2,5,8), true, (4107/12500)⟩, ⟨areaIndex (0,1,6), true, (159707/1000000)⟩, ⟨areaIndex (0,5,6), true, (251411/1000000)⟩, ⟨areaIndex (0,4,6), true, (3007/15625)⟩, ⟨areaIndex (4,5,6), true, (314349/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 34, [328, 4, 306], ⟨areaIndex (0,3,1), true, (345707/1000000)⟩⟩, ⟨.polynomial 35, [320, 25, 10], ⟨areaIndex (2,3,4), true, (309511/1000000)⟩⟩, ⟨.polynomial 57, [321, 28, 10], ⟨areaIndex (2,3,5), true, (386513/1000000)⟩⟩, ⟨.polynomial 3, [4, 309, 331, 313, 301], ⟨areaIndex (3,4,6), true, (116421/1000000)⟩⟩, ⟨.polynomial 4, [4, 310, 332, 312, 302], ⟨areaIndex (3,5,6), true, (63051/500000)⟩⟩, ⟨.polynomial 38, [20, 218, 323, 313, 300], ⟨areaIndex (3,1,8), true, (15037/62500)⟩⟩, ⟨.polynomial 39, [7, 306, 29, 315, 293], ⟨areaIndex (0,4,8), true, (126113/1000000)⟩⟩, ⟨.polynomial 41, [6, 150, 34, 317, 125], ⟨areaIndex (0,4,1), true, (213999/1000000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (0,4,1), true, (213999/1000000)⟩, ⟨areaIndex (0,4,8), true, (126113/1000000)⟩, ⟨areaIndex (3,1,8), true, (15037/62500)⟩, ⟨areaIndex (3,5,6), true, (63051/500000)⟩, ⟨areaIndex (3,4,6), true, (116421/1000000)⟩, ⟨areaIndex (2,3,5), true, (386513/1000000)⟩, ⟨areaIndex (2,3,4), true, (309511/1000000)⟩, ⟨areaIndex (0,3,1), true, (345707/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 10, [7, 307, 331, 316, 298], ⟨areaIndex (0,5,1), true, (103799/1000000)⟩⟩, ⟨.polynomial 58, [19, 346, 321, 9, 12, 337, 306], ⟨areaIndex (2,5,6), true, (167529/1000000)⟩⟩, ⟨.polynomial 42, [29, 347, 322, 9, 12, 338, 307], ⟨areaIndex (2,1,6), true, (15973/125000)⟩⟩, ⟨.polynomial 59, [12, 323, 320, 344, 4, 330, 308], ⟨areaIndex (2,4,6), true, (50161/500000)⟩⟩, ⟨.polynomial 45, [12, 314, 3, 164, 11, 315, 130], ⟨areaIndex (0,4,7), true, (63269/500000)⟩⟩, ⟨.polynomial 46, [10, 315, 326, 165, 28, 316, 131], ⟨areaIndex (2,4,7), true, (67979/500000)⟩⟩, ⟨.polynomial 47, [15, 167, 6, 321, 13, 317, 133], ⟨areaIndex (0,5,7), true, (71311/500000)⟩⟩, ⟨.polynomial 16, [13, 168, 331, 322, 30, 318, 134], ⟨areaIndex (2,5,7), true, (150867/1000000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (2,5,7), true, (150867/1000000)⟩, ⟨areaIndex (0,5,7), true, (71311/500000)⟩, ⟨areaIndex (2,4,7), true, (67979/500000)⟩, ⟨areaIndex (0,4,7), true, (63269/500000)⟩, ⟨areaIndex (2,4,6), true, (50161/500000)⟩, ⟨areaIndex (2,1,6), true, (15973/125000)⟩, ⟨areaIndex (2,5,6), true, (167529/1000000)⟩, ⟨areaIndex (0,5,1), true, (103799/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 60, [324, 328, 329, 321, 31, 26, 311], ⟨areaIndex (1,6,8), true, (182531/1000000)⟩⟩, ⟨.polynomial 18, [345, 23, 13], ⟨areaIndex (0,3,4), true, (401869/1000000)⟩⟩, ⟨.polynomial 49, [346, 23, 13], ⟨areaIndex (0,3,5), true, (470513/1000000)⟩⟩, ⟨.polynomial 50, [6, 4, 322], ⟨areaIndex (0,4,5), true, (4527/12500)⟩⟩, ⟨.polynomial 21, [339, 9, 326], ⟨areaIndex (2,3,1), true, (39223/125000)⟩⟩, ⟨.polynomial 22, [7, 5, 324], ⟨areaIndex (2,4,5), true, (15193/40000)⟩⟩, ⟨.polynomial 51, [141, 281, 16], ⟨areaIndex (4,1,8), false, (704773/1000000)⟩⟩, ⟨.polynomial 54, [3, 281], ⟨areaIndex (0,5,8), true, (274009/1000000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (0,5,8), true, (274009/1000000)⟩, ⟨areaIndex (4,1,8), false, (704773/1000000)⟩, ⟨areaIndex (2,4,5), true, (15193/40000)⟩, ⟨areaIndex (2,3,1), true, (39223/125000)⟩, ⟨areaIndex (0,4,5), true, (4527/12500)⟩, ⟨areaIndex (0,3,5), true, (470513/1000000)⟩, ⟨areaIndex (0,3,4), true, (401869/1000000)⟩, ⟨areaIndex (1,6,8), true, (182531/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 25, [23, 321], ⟨areaIndex (0,1,8), true, (75599/500000)⟩⟩, ⟨.polynomial 55, [32, 283], ⟨areaIndex (5,6,8), true, (47567/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [324, 332, 30, 354, 8, 336], ⟨areaIndex (3,4,6), true, (116433/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [325, 333, 31, 355, 8, 335], ⟨areaIndex (3,5,6), true, (25221/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [322, 334, 17, 347, 6, 172, 171], ⟨areaIndex (4,5,6), true, (314371/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [322, 334, 341, 348, 365, 11, 22], ⟨areaIndex (0,4,6), true, (192699/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,5, true⟩, [323, 335, 342, 349, 365, 11, 6], ⟨areaIndex (0,5,6), true, (62869/250000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,1, true⟩, [324, 336, 343, 350, 365, 30, 6], ⟨areaIndex (0,1,6), true, (159713/1000000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (0,1,6), true, (159713/1000000)⟩, ⟨areaIndex (0,5,6), true, (62869/250000)⟩, ⟨areaIndex (0,4,6), true, (192699/1000000)⟩, ⟨areaIndex (4,5,6), true, (314371/1000000)⟩, ⟨areaIndex (3,5,6), true, (25221/200000)⟩, ⟨areaIndex (3,4,6), true, (116433/1000000)⟩, ⟨areaIndex (5,6,8), true, (47567/200000)⟩, ⟨areaIndex (0,1,8), true, (75599/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 56, [10, 290], ⟨areaIndex (2,5,8), true, (328691/1000000)⟩⟩, ⟨.polynomial 31, [349, 10], ⟨areaIndex (2,1,8), true, (262697/1000000)⟩⟩, ⟨.polynomial 32, [362, 4, 7], ⟨areaIndex (0,3,4), true, (100533/250000)⟩⟩, ⟨.polynomial 33, [363, 4, 7], ⟨areaIndex (0,3,5), true, (470581/1000000)⟩⟩, ⟨.polynomial 34, [364, 4, 342], ⟨areaIndex (0,3,1), true, (345713/1000000)⟩⟩, ⟨.polynomial 35, [356, 25, 10], ⟨areaIndex (2,3,4), true, (61951/200000)⟩⟩, ⟨.polynomial 57, [357, 28, 10], ⟨areaIndex (2,3,5), true, (193317/500000)⟩⟩, ⟨.polynomial 3, [4, 345, 367, 349, 337], ⟨areaIndex (3,4,6), true, (11647/100000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (3,4,6), true, (11647/100000)⟩, ⟨areaIndex (2,3,5), true, (193317/500000)⟩, ⟨areaIndex (2,3,4), true, (61951/200000)⟩, ⟨areaIndex (0,3,1), true, (345713/1000000)⟩, ⟨areaIndex (0,3,5), true, (470581/1000000)⟩, ⟨areaIndex (0,3,4), true, (100533/250000)⟩, ⟨areaIndex (2,1,8), true, (262697/1000000)⟩, ⟨areaIndex (2,5,8), true, (328691/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 4, [4, 346, 368, 348, 338], ⟨areaIndex (3,5,6), true, (25223/200000)⟩⟩, ⟨.polynomial 38, [20, 254, 359, 349, 336], ⟨areaIndex (3,1,8), true, (1203/5000)⟩⟩, ⟨.polynomial 39, [7, 342, 29, 351, 329], ⟨areaIndex (0,4,8), true, (63101/500000)⟩⟩, ⟨.polynomial 41, [6, 186, 34, 353, 161], ⟨areaIndex (0,4,1), true, (214003/1000000)⟩⟩, ⟨.polynomial 10, [7, 343, 367, 352, 334], ⟨areaIndex (0,5,1), true, (519/5000)⟩⟩, ⟨.polynomial 58, [19, 382, 357, 9, 12, 373, 342], ⟨areaIndex (2,5,6), true, (167571/1000000)⟩⟩, ⟨.polynomial 42, [29, 383, 358, 9, 12, 374, 343], ⟨areaIndex (2,1,6), true, (31949/250000)⟩⟩, ⟨.polynomial 59, [12, 359, 356, 380, 4, 366, 344], ⟨areaIndex (2,4,6), true, (12549/125000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (2,4,6), true, (12549/125000)⟩, ⟨areaIndex (2,1,6), true, (31949/250000)⟩, ⟨areaIndex (2,5,6), true, (167571/1000000)⟩, ⟨areaIndex (0,5,1), true, (519/5000)⟩, ⟨areaIndex (0,4,1), true, (214003/1000000)⟩, ⟨areaIndex (0,4,8), true, (63101/500000)⟩, ⟨areaIndex (3,1,8), true, (1203/5000)⟩, ⟨areaIndex (3,5,6), true, (25223/200000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 45, [12, 350, 3, 200, 11, 351, 166], ⟨areaIndex (0,4,7), true, (126551/1000000)⟩⟩, ⟨.polynomial 46, [10, 351, 362, 201, 28, 352, 167], ⟨areaIndex (2,4,7), true, (67989/500000)⟩⟩, ⟨.polynomial 47, [15, 203, 6, 357, 13, 353, 169], ⟨areaIndex (0,5,7), true, (142681/1000000)⟩⟩, ⟨.polynomial 16, [13, 204, 367, 358, 30, 354, 170], ⟨areaIndex (2,5,7), true, (150913/1000000)⟩⟩, ⟨.polynomial 60, [360, 364, 365, 357, 31, 26, 347], ⟨areaIndex (1,6,8), true, (45639/250000)⟩⟩, ⟨.polynomial 18, [381, 23, 13], ⟨areaIndex (0,3,4), true, (402169/1000000)⟩⟩, ⟨.polynomial 49, [382, 23, 13], ⟨areaIndex (0,3,5), true, (470591/1000000)⟩⟩, ⟨.polynomial 50, [6, 4, 358], ⟨areaIndex (0,4,5), true, (45279/125000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (0,4,5), true, (45279/125000)⟩, ⟨areaIndex (0,3,5), true, (470591/1000000)⟩, ⟨areaIndex (0,3,4), true, (402169/1000000)⟩, ⟨areaIndex (1,6,8), true, (45639/250000)⟩, ⟨areaIndex (2,5,7), true, (150913/1000000)⟩, ⟨areaIndex (0,5,7), true, (142681/1000000)⟩, ⟨areaIndex (2,4,7), true, (67989/500000)⟩, ⟨areaIndex (0,4,7), true, (126551/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 21, [375, 9, 362], ⟨areaIndex (2,3,1), true, (78449/250000)⟩⟩, ⟨.polynomial 22, [7, 5, 360], ⟨areaIndex (2,4,5), true, (379891/1000000)⟩⟩, ⟨.polynomial 51, [177, 317, 16], ⟨areaIndex (4,1,8), false, (140953/200000)⟩⟩, ⟨.polynomial 54, [3, 317], ⟨areaIndex (0,5,8), true, (17129/62500)⟩⟩, ⟨.polynomial 25, [23, 357], ⟨areaIndex (0,1,8), true, (189/1250)⟩⟩, ⟨.polynomial 55, [32, 319], ⟨areaIndex (5,6,8), true, (59463/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [360, 368, 30, 390, 8, 372], ⟨areaIndex (3,4,6), true, (4659/40000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [361, 369, 31, 391, 8, 371], ⟨areaIndex (3,5,6), true, (31529/250000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (3,5,6), true, (31529/250000)⟩, ⟨areaIndex (3,4,6), true, (4659/40000)⟩, ⟨areaIndex (5,6,8), true, (59463/250000)⟩, ⟨areaIndex (0,1,8), true, (189/1250)⟩, ⟨areaIndex (0,5,8), true, (17129/62500)⟩, ⟨areaIndex (4,1,8), false, (140953/200000)⟩, ⟨areaIndex (2,4,5), true, (379891/1000000)⟩, ⟨areaIndex (2,3,1), true, (78449/250000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [357, 369, 376, 383, 400, 10, 21], ⟨areaIndex (0,4,6), true, (38563/200000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,5, true⟩, [358, 370, 377, 384, 400, 10, 5], ⟨areaIndex (0,5,6), true, (15719/62500)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,1, true⟩, [359, 371, 378, 385, 400, 29, 5], ⟨areaIndex (0,1,6), true, (31943/200000)⟩⟩, ⟨.polynomial 56, [9, 325], ⟨areaIndex (2,5,8), true, (82187/250000)⟩⟩, ⟨.polynomial 31, [384, 9], ⟨areaIndex (2,1,8), true, (262699/1000000)⟩⟩, ⟨.polynomial 32, [397, 4, 6], ⟨areaIndex (0,3,4), true, (40229/100000)⟩⟩, ⟨.polynomial 33, [398, 4, 6], ⟨areaIndex (0,3,5), true, (23531/50000)⟩⟩, ⟨.polynomial 34, [399, 4, 377], ⟨areaIndex (0,3,1), true, (69143/200000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (0,3,1), true, (69143/200000)⟩, ⟨areaIndex (0,3,5), true, (23531/50000)⟩, ⟨areaIndex (0,3,4), true, (40229/100000)⟩, ⟨areaIndex (2,1,8), true, (262699/1000000)⟩, ⟨areaIndex (2,5,8), true, (82187/250000)⟩, ⟨areaIndex (0,1,6), true, (31943/200000)⟩, ⟨areaIndex (0,5,6), true, (15719/62500)⟩, ⟨areaIndex (0,4,6), true, (38563/200000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 35, [391, 24, 9], ⟨areaIndex (2,3,4), true, (309867/1000000)⟩⟩, ⟨.polynomial 57, [392, 27, 9], ⟨areaIndex (2,3,5), true, (386687/1000000)⟩⟩, ⟨.polynomial 3, [4, 380, 402, 384, 372], ⟨areaIndex (3,4,6), true, (29123/250000)⟩⟩, ⟨.polynomial 4, [4, 381, 403, 383, 373], ⟨areaIndex (3,5,6), true, (126121/1000000)⟩⟩, ⟨.polynomial 39, [6, 376, 27, 385, 363], ⟨areaIndex (0,4,8), true, (126243/1000000)⟩⟩, ⟨.polynomial 40, [4, 356, 393, 386, 196], ⟨areaIndex (2,4,8), true, (111643/1000000)⟩⟩, ⟨.polynomial 41, [6, 221, 33, 388, 196], ⟨areaIndex (0,4,1), true, (42801/200000)⟩⟩, ⟨.polynomial 58, [17, 416, 391, 8, 11, 407, 376], ⟨areaIndex (2,5,6), true, (167589/1000000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (2,5,6), true, (167589/1000000)⟩, ⟨areaIndex (0,4,1), true, (42801/200000)⟩, ⟨areaIndex (2,4,8), true, (111643/1000000)⟩, ⟨areaIndex (0,4,8), true, (126243/1000000)⟩, ⟨areaIndex (3,5,6), true, (126121/1000000)⟩, ⟨areaIndex (3,4,6), true, (29123/250000)⟩, ⟨areaIndex (2,3,5), true, (386687/1000000)⟩, ⟨areaIndex (2,3,4), true, (309867/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 42, [27, 417, 392, 8, 11, 408, 377], ⟨areaIndex (2,1,6), true, (127801/1000000)⟩⟩, ⟨.polynomial 59, [11, 393, 390, 414, 4, 400, 378], ⟨areaIndex (2,4,6), true, (12553/125000)⟩⟩, ⟨.polynomial 46, [8, 384, 395, 234, 25, 385, 200], ⟨areaIndex (2,4,7), true, (135987/1000000)⟩⟩, ⟨.polynomial 16, [10, 236, 399, 390, 26, 386, 202], ⟨areaIndex (2,5,7), true, (150933/1000000)⟩⟩, ⟨.polynomial 61, [421, 22, 13, 396, 419, 389, 379], ⟨areaIndex (0,6,8), true, (21469/200000)⟩⟩, ⟨.polynomial 62, [404, 3, 10], ⟨areaIndex (2,3,4), true, (77479/250000)⟩⟩, ⟨.polynomial 20, [405, 6, 10], ⟨areaIndex (2,3,5), true, (38671/100000)⟩⟩, ⟨.polynomial 21, [406, 6, 393], ⟨areaIndex (2,3,1), true, (313801/1000000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (2,3,1), true, (313801/1000000)⟩, ⟨areaIndex (2,3,5), true, (38671/100000)⟩, ⟨areaIndex (2,3,4), true, (77479/250000)⟩, ⟨areaIndex (0,6,8), true, (21469/200000)⟩, ⟨areaIndex (2,5,7), true, (150933/1000000)⟩, ⟨areaIndex (2,4,7), true, (135987/1000000)⟩, ⟨areaIndex (2,4,6), true, (12553/125000)⟩, ⟨areaIndex (2,1,6), true, (127801/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 22, [5, 4, 391], ⟨areaIndex (2,4,5), true, (4749/12500)⟩⟩, ⟨.polynomial 25, [17, 386], ⟨areaIndex (0,1,8), true, (151201/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [388, 396, 23, 418, 13, 399, 369], ⟨areaIndex (4,6,8), true, (3187/31250)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [385, 397, 10, 410, 2, 235, 234], ⟨areaIndex (4,5,6), true, (19649/62500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,7, true⟩, [386, 398, 11, 411, 8, 399, 245], ⟨areaIndex (5,6,7), true, (52317/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,1, true⟩, [386, 398, 405, 412, 427, 21, 3], ⟨areaIndex (0,1,6), true, (39929/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [386, 397, 401, 246, 22, 15, 49], ⟨areaIndex (0,1,7), true, (80347/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [384, 248, 397, 398, 9, 8, 7], ⟨areaIndex (2,3,7), true, (322951/1000000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (2,3,7), true, (322951/1000000)⟩, ⟨areaIndex (0,1,7), true, (80347/500000)⟩, ⟨areaIndex (0,1,6), true, (39929/250000)⟩, ⟨areaIndex (5,6,7), true, (52317/500000)⟩, ⟨areaIndex (4,5,6), true, (19649/62500)⟩, ⟨areaIndex (4,6,8), true, (3187/31250)⟩, ⟨areaIndex (0,1,8), true, (151201/1000000)⟩, ⟨areaIndex (2,4,5), true, (4749/12500)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-69143/200000),[])]
def factor1 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-279/1000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-111643/1000000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor4 : Polynomial := [((139273/200000),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor5 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((139273/200000),[])]
def factor6 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-1/5),[])]
def factor7 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-3187/31250),[])]
def factor10 : Polynomial := [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), ((42851/62500),[]), (1,[3, 6])]
def factor11 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-39929/250000),[])]
def factor12 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-167589/1000000),[])]
def factor14 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-322951/1000000),[])]
def factor15 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-80347/500000),[])]
def factor17 : Polynomial := [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3]), ((194791/500000),[])]
def factor18 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-150933/1000000),[])]
def factor19 : Polynomial := [(1,[6, 9]), (-1,[6]), (-1,[4, 9]), (-1,[7, 8]), (1,[4, 7]), (1,[8]), ((-52317/500000),[])]
def factor20 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-21469/200000),[])]
def factor23 : Polynomial := [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7]), ((-93/1000),[])]
def factor24 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[5]),(-1,[3])]
def factor26 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[2]), (-1,[6]), ((-23343/110000),[])]
def factor34 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation35
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation35
def factor35 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation36
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation36
def factor36 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation37
def rel : Relation := Relation.quad (3,8,4,5) [7] false
end CoordinateRelation37
def factor37 : Polynomial := [((551/1000),[]), (-1,[2]), (-1,[3, 4]), (-1,[11]), (1,[2, 11]), (1,[3, 10])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state47, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨areaIndex (0,3,1), true, (69143/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((69143/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,8), true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,4,8), true, (111643/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((111643/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,5), true, (60727/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((60727/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,1), false, (139273/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((139273/200000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,9), true, (1/5)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((1/5):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,6,8), true, (3187/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((3187/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,5,6), true, (19649/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)
    change (((19649/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,6), true, (39929/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((39929/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,1,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,6), true, (167589/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((167589/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,7), true, (322951/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((322951/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,7,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,7), true, (80347/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((80347/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,7), false, (194791/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,7)) ≤ (((194791/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,7), true, (150933/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((150933/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,6,7), true, (52317/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)
    change (((52317/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,3,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,6,8), true, (21469/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((21469/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,6,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,8)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,5,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := (p.lower_separation p.lowerP).1
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation35.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation35.rel.index facts true).getD [] = (CoordinateRelation35.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation35.rel.terms) hs (by decide +kernel) hr
    unfold factor35
    norm_num [CoordinateRelation35.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation36.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation36.rel.index facts true).getD [] = (CoordinateRelation36.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation36.rel.terms) hs (by decide +kernel) hr
    unfold factor36
    norm_num [CoordinateRelation36.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,8,4,5) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation37.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation37.rel.index facts true).getD [] = (CoordinateRelation37.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation37.rel.terms) hs (by decide +kernel) hr
    unfold factor37
    norm_num [CoordinateRelation37.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((134259/1000000),(96413/200000)), ((13009/100000),(233851/1000000)), ((21697/31250),(739991/1000000)), ((691/1000),(739991/1000000)), ((691/1000),(739991/1000000)), ((315183/500000),(169829/200000)), ((96419/200000),(263891/500000)), ((149909/1000000),(223273/1000000)), ((13503/25000),(161353/200000)), ((16371/25000),(220/251)), ((896239/1000000),1), ((90723/200000),(573909/1000000)), ((13009/100000),(439021/1000000)), ((729047/1000000),1)]

def box0 : Box := [((31/251),(96413/200000)), ((31/251),(48971/125000)), ((76029/125000),(220/251)), ((497897/1000000),(220/251)), ((23343/55000),(220/251)), ((103587/200000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((621403/1000000),1), ((370523/1000000),(31657/55000)), ((31/251),(31657/55000)), ((23343/44000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(96413/200000)⟩, ⟨0,2,true,(114781/250000)⟩, ⟨0,5,true,(103587/200000)⟩, ⟨1,1,false,(48971/125000)⟩, ⟨1,2,true,(76029/125000)⟩, ⟨1,11,true,(370523/1000000)⟩, ⟨2,3,true,(497897/1000000)⟩, ⟨2,10,true,(621403/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(96413/200000)), ((31/251),(48971/125000)), ((76029/125000),(204049/250000)), ((151977/250000),(405647/500000)), ((23343/55000),(75321/100000)), ((103587/200000),(106539/125000)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((879949/1000000),1), ((370523/1000000),(31657/55000)), ((31/251),(56029/100000)), ((729047/1000000),1)]
def cutGroup1 : List Cut := [⟨3,2,false,(204049/250000)⟩, ⟨3,3,true,(151977/250000)⟩, ⟨3,10,true,(879949/1000000)⟩, ⟨4,4,false,(75321/100000)⟩, ⟨5,3,false,(405647/500000)⟩, ⟨6,13,true,(729047/1000000)⟩, ⟨7,5,false,(106539/125000)⟩, ⟨7,12,false,(56029/100000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(96413/200000)), ((31/251),(48971/125000)), ((76029/125000),(204049/250000)), ((151977/250000),(405647/500000)), ((23343/55000),(75321/100000)), ((103587/200000),(106539/125000)), ((66299/200000),(36157/62500)), ((134259/1000000),(20381/40000)), ((31/251),(220/251)), ((466227/1000000),(220/251)), ((879949/1000000),1), ((370523/1000000),(31657/55000)), ((31/251),(56029/100000)), ((729047/1000000),1)]
def cutGroup2 : List Cut := [⟨8,7,true,(134259/1000000)⟩, ⟨9,6,false,(393191/500000)⟩, ⟨10,7,false,(726561/1000000)⟩, ⟨11,6,true,(219147/1000000)⟩, ⟨12,6,false,(36157/62500)⟩, ⟨12,7,false,(20381/40000)⟩, ⟨13,6,true,(66299/200000)⟩, ⟨14,9,true,(466227/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(96413/200000)), ((31/251),(48971/125000)), ((76029/125000),(204049/250000)), ((151977/250000),(405647/500000)), ((23343/55000),(75321/100000)), ((103587/200000),(106539/125000)), ((66299/200000),(36157/62500)), ((149909/1000000),(428821/1000000)), ((243993/500000),(161353/200000)), ((16371/25000),(220/251)), ((879949/1000000),1), ((370523/1000000),(31657/55000)), ((31/251),(56029/100000)), ((729047/1000000),1)]
def cutGroup3 : List Cut := [⟨15,8,false,(161353/200000)⟩, ⟨16,8,true,(220489/1000000)⟩, ⟨17,8,true,(66959/250000)⟩, ⟨18,8,true,(103683/250000)⟩, ⟨19,8,true,(243993/500000)⟩, ⟨20,9,true,(16371/25000)⟩, ⟨21,7,true,(149909/1000000)⟩, ⟨22,7,false,(428821/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((134259/1000000),(96413/200000)), ((31/251),(126939/500000)), ((76029/125000),(739991/1000000)), ((151977/250000),(405647/500000)), ((23343/55000),(75321/100000)), ((151977/250000),(106539/125000)), ((96419/200000),(36157/62500)), ((149909/1000000),(223273/1000000)), ((13503/25000),(161353/200000)), ((16371/25000),(220/251)), ((879949/1000000),1), ((90723/200000),(31657/55000)), ((31/251),(56029/100000)), ((729047/1000000),1)]
def cutGroup4 : List Cut := [⟨23,1,false,(126939/500000)⟩, ⟨23,6,true,(96419/200000)⟩, ⟨23,7,false,(223273/1000000)⟩, ⟨23,11,true,(90723/200000)⟩, ⟨24,8,true,(13503/25000)⟩, ⟨25,5,true,(151977/250000)⟩, ⟨26,0,true,(134259/1000000)⟩, ⟨27,2,false,(739991/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((134259/1000000),(96413/200000)), ((13009/100000),(126939/500000)), ((76029/125000),(739991/1000000)), ((691/1000),(405647/500000)), ((106119/250000),(739991/1000000)), ((151977/250000),(169829/200000)), ((96419/200000),(36157/62500)), ((149909/1000000),(223273/1000000)), ((13503/25000),(161353/200000)), ((16371/25000),(220/251)), ((879949/1000000),1), ((90723/200000),(573909/1000000)), ((13009/100000),(439021/1000000)), ((729047/1000000),1)]
def cutGroup5 : List Cut := [⟨27,3,true,(691/1000)⟩, ⟨27,11,false,(573909/1000000)⟩, ⟨28,4,false,(739991/1000000)⟩, ⟨29,4,true,(106119/250000)⟩, ⟨29,12,false,(439021/1000000)⟩, ⟨30,5,false,(169829/200000)⟩, ⟨31,12,true,(13009/100000)⟩, ⟨32,1,true,(13009/100000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def cutGroup6 : List Cut := [⟨33,2,true,(21697/31250)⟩, ⟨33,6,false,(263891/500000)⟩, ⟨34,3,false,(739991/1000000)⟩, ⟨34,4,true,(691/1000)⟩, ⟨35,5,true,(315183/500000)⟩, ⟨36,1,false,(233851/1000000)⟩, ⟨36,10,true,(896239/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state47, e.Holds (areaVars W)) :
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
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state47, e.Holds (areaVars W)) : False := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hs hb
  exact factor37.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor37 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBPR : OrientHolds true (Bracket.eval W (2,6,8)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7))) : False := by
  have hs := signs_hold p hc hEHQ hACP hAPR hBPR hCFQ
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
  exact coordinate_false p hs hstate47

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_EF.Rmpppm
