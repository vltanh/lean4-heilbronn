module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCEF
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors

/-! The scalar contradiction of the BC/EF route rpmpmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_EF.Rpmpmp

open Cover SignTrace IntervalCertificate
open Heilbronn.Ten.SixBoundary.UpperPairSidePair (cost_seed cap_seed equation_clause signed_clause quad_cost_clause)
open Heilbronn.Ten.SixBoundary.UpperPairSidePair.ScalarTrace
open Heilbronn.Ten.SixBoundary.UpperSidePairTop (coords unsigned_le_of_corners)
open Heilbronn.Ten.OneCorner.LowerCentralSidePair (Relation SignedPoly Endpoint areaIndex areaVars signed_areaVars_index polarity
  BaryTest scalarBox scalarBox_sound)
open Nine.SixBoundaryTwoSideUpper (octagonXY)
open Nine.QuadrilateralHull (quadArea)
open TwoLowerSide (vertices physical vertexTest_sound triangleTests_sound)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => octagonXY a h b c e f (X 2) (X 3)
local notation "W" => vertices a h b c e f X

open UpperSigns.BC_EF (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (2,4,6) false, Bracket.fact (6,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (7,9,2) true, Bracket.fact (7,9,0) true, Bracket.fact (6,9,2) true, Bracket.fact (6,9,0) true, Bracket.fact (7,8,1) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (4,6,0) false, Bracket.fact (7,2,4) true, Bracket.fact (7,2,1) false, Bracket.fact (6,2,1) false, Bracket.fact (7,0,4) true, Bracket.fact (7,0,3) true, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (5,6,8) true, Bracket.fact (7,0,5) false, Bracket.fact (6,0,5) false, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (3,5,6) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 4)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,6,8) false :: Bracket.fact (3,5,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) false hBPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) true hCFP, base_holds p hc⟩⟩⟩⟩⟩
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
  have hf3 : SFact.Holds W (Bracket.fact (6,0,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 0) (W 6) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 2 (j := 1) (k := 6) (by decide) (by decide)) ((hP 2).le) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 6 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,1,3)) (sg := true) ht3 (by decide)) (Bracket.read_sound (b := (1,0,3)) (sg := true) ht3 (by decide))
    apply Bracket.fact_intro (6,0,3) true
    change 0 < sarea (W 6) (W 0) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb4 := (Bracket.fact (6,0,3) true) :: tb3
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
  have hf5 : SFact.Holds W (Bracket.fact (7,0,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 0) (W 7) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 2 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 2).le) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 7 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,1,3)) (sg := true) ht5 (by decide)) (Bracket.read_sound (b := (1,0,3)) (sg := true) ht5 (by decide))
    apply Bracket.fact_intro (7,0,3) true
    change 0 < sarea (W 7) (W 0) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb6 := (Bracket.fact (7,0,3) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (7,0,4) true) := by
    have hout : ¬ InTriangle (W 4) (W 0) (W 7) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 4 (j := 1) (k := 4) (by decide) (by decide)) ((hQ 4).le) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 7 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,1,4)) (sg := true) ht6 (by decide)) (Bracket.read_sound (b := (1,0,4)) (sg := true) ht6 (by decide))
    apply Bracket.fact_intro (7,0,4) true
    change 0 < sarea (W 7) (W 0) (W 4)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb7 := (Bracket.fact (7,0,4) true) :: tb6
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
  have hf9 : SFact.Holds W (Bracket.fact (7,2,4) true) := by
    have hout : ¬ InTriangle (W 4) (W 2) (W 7) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 4 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 4).le) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 2 7 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,1,4)) (sg := true) ht9 (by decide)) (Bracket.read_sound (b := (1,2,4)) (sg := true) ht9 (by decide))
    apply Bracket.fact_intro (7,2,4) true
    change 0 < sarea (W 7) (W 2) (W 4)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb10 := (Bracket.fact (7,2,4) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,6,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 4) (W 6) (W 8) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 4) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 3)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 4 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,8,0)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (8,4,0)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (4,6,0) false
    exact h
  let tb11 := (Bracket.fact (4,6,0) false) :: tb10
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
  have hf18 : SFact.Holds W (Bracket.fact (6,9,8) false) := by
    have hout : ¬ InTriangle (W 8) (W 6) (W 9) (W 1) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hP 3)) (p.vertex_edge_nonneg 3 6) (p.vertex_edge_nonneg 3 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,8)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (1,6,8)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (6,9,8) false
    exact h
  let tb19 := (Bracket.fact (6,9,8) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (6,9,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 6) (W 9) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        ((hP 4)) (p.vertex_edge_nonneg 4 6) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,4)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (1,6,4)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (6,9,4) false
    exact h
  let tb20 := (Bracket.fact (6,9,4) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (2,4,6) false) := by
    have hp : InTriangle (W 7) (W 2) (W 4) (W 5) := ⟨Bracket.read_sound (b := (2,4,7)) (sg := true) ht20 (by decide), Bracket.read_sound (b := (4,5,7)) (sg := true) ht20 (by decide), Bracket.read_sound (b := (5,2,7)) (sg := true) ht20 (by decide)⟩
    have hout : ¬ InTriangle (W 6) (W 2) (W 4) (W 5) := by
      intro hq
      have hc := p.two_triangle_cost (i := 1) (j := 4) (k := 5) (by decide) (by decide) (by decide) hq hp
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
  exact ht21

def seeds : List Endpoint := [⟨areaIndex (4,5,1), false, (31657/55000)⟩, ⟨areaIndex (3,1,8), false, (69/100)⟩, ⟨areaIndex (3,4,5), false, (31657/55000)⟩, ⟨areaIndex (2,5,8), false, (2908323117/3465055000)⟩, ⟨areaIndex (2,4,5), false, (69/100)⟩, ⟨areaIndex (2,3,7), false, (41580/63001)⟩, ⟨areaIndex (2,3,5), false, (189/251)⟩, ⟨areaIndex (2,3,4), false, (41580/63001)⟩, ⟨areaIndex (0,4,5), false, (69/100)⟩, ⟨areaIndex (0,3,4), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,2,8), false, (31657/55000)⟩, ⟨areaIndex (1,6,8), true, (93/1000)⟩, ⟨areaIndex (5,6,7), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (5,1,7), true, (93/1000)⟩, ⟨areaIndex (4,7,8), true, (93/1000)⟩, ⟨areaIndex (4,6,7), true, (93/1000)⟩, ⟨areaIndex (4,1,9), true, (93/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,8), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,6), true, (279/1000)⟩, ⟨areaIndex (4,5,1), true, (279/1000)⟩, ⟨areaIndex (3,6,8), true, (93/1000)⟩, ⟨areaIndex (3,6,7), true, (93/1000)⟩, ⟨areaIndex (3,1,8), true, (279/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,6), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,6), true, (93/1000)⟩, ⟨areaIndex (2,6,8), true, (93/1000)⟩, ⟨areaIndex (2,6,7), true, (93/1000)⟩, ⟨areaIndex (2,5,7), true, (93/1000)⟩, ⟨areaIndex (2,5,1), true, (190743992899/759275000000)⟩, ⟨areaIndex (2,4,8), true, (279/1000)⟩, ⟨areaIndex (2,4,6), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (23343/55000)⟩, ⟨areaIndex (2,4,5), true, (279/1000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (2,3,4), true, (279/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,5,7), true, (93/1000)⟩, ⟨areaIndex (0,4,7), true, (93/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,5), true, (23343/55000)⟩, ⟨areaIndex (0,2,8), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds (p.upper_in_radial_octagon 0 p.upperP) (p.upper_in_radial_octagon 1 p.upperQ)
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,1) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,4,5) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((31657/55000))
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
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,7) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 3 7 true
              [(1,[2, 9]), (-1,[1, 9])] ((41580/63001))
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
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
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
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨4,2,5,1,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨4,2,5,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C2

namespace C3
def rel : Relation := Relation.six 0 3 2 4 5 6
def clause : Clause := [(rel.index facts false).getD []]
end C3

namespace C4
def rel : Relation := Relation.six 6 7 2 4 5 1
def clause : Clause := [(rel.index facts true).getD []]
end C4

namespace C5
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C5

namespace C6
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C6

namespace C7
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C7

namespace C8
def rel : Relation := Relation.supportPent (1,2,6,7,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C8

namespace C9
def rel : Relation := Relation.supportPent (5,4,8,3,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C9

namespace C10
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C10

namespace C11
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C11

namespace C12
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C12

namespace C13
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [(rel.index facts true).getD []]
end C13

namespace C14
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C14

namespace C15
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C15

namespace C16
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C16

namespace C17
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [(rel.index facts true).getD []]
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨5,4,1,6,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def rel : Relation := Relation.six 5 7 2 4 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨4,2,5,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C24

namespace C25
def rel : Relation := Relation.six 5 6 3 4 1 8
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C27

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause]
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
    support_pent_clause p.domain hs (1,2,6,7,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,4,8,3,6) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C10.terms (by simpa [C10.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C11.terms (by
      have h := p.upper_area.1
      norm_num [C11.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C12.terms (by
      have h := p.upper_area.2
      norm_num [C12.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    equation_clause hs C13.rel true (by decide) (by decide +kernel),
    equation_clause hs C14.rel true (by decide) (by decide +kernel),
    equation_clause hs C15.rel false (by decide) (by decide +kernel),
    equation_clause hs C16.rel true (by decide) (by decide +kernel),
    equation_clause hs C17.rel true (by decide) (by decide +kernel),
    equation_clause hs C18.rel true (by decide) (by decide +kernel),
    equation_clause hs C19.rel true (by decide) (by decide +kernel),
    equation_clause hs C20.rel true (by decide) (by decide +kernel),
    equation_clause hs C21.rel true (by decide) (by decide +kernel),
    equation_clause hs C22.rel true (by decide) (by decide +kernel),
    equation_clause hs C23.rel true (by decide) (by decide +kernel),
    equation_clause hs C24.rel false (by decide) (by decide +kernel),
    equation_clause hs C25.rel true (by decide) (by decide +kernel),
    equation_clause hs C26.rel true (by decide) (by decide +kernel),
    equation_clause hs C27.rel true (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [0, 20, 18], ⟨areaIndex (5,1,7), false, (194791/500000)⟩⟩, ⟨.polynomial 1, [38, 22, 37, 23, 5], ⟨areaIndex (4,1,6), true, (3269/15625)⟩⟩, ⟨.polynomial 2, [40, 20, 39, 22, 2], ⟨areaIndex (2,4,7), true, (22731/200000)⟩⟩, ⟨.polynomial 3, [41, 49, 24, 54, 39, 50, 12], ⟨areaIndex (2,5,6), true, (54427/500000)⟩⟩, ⟨.polynomial 4, [26, 36, 38, 20, 41, 16, 8], ⟨areaIndex (1,6,7), true, (32167/250000)⟩⟩, ⟨.polynomial 5, [11, 45, 1], ⟨areaIndex (3,5,6), false, (110227/200000)⟩⟩, ⟨.polynomial 6, [3, 39, 26], ⟨areaIndex (2,4,5), true, (59931/200000)⟩⟩, ⟨.polynomial 7, [33, 31, 2], ⟨areaIndex (3,1,7), true, (78667/250000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (3,1,7), true, (78667/250000)⟩, ⟨areaIndex (2,4,5), true, (59931/200000)⟩, ⟨areaIndex (3,5,6), false, (110227/200000)⟩, ⟨areaIndex (1,6,7), true, (32167/250000)⟩, ⟨areaIndex (2,5,6), true, (54427/500000)⟩, ⟨areaIndex (2,4,7), true, (22731/200000)⟩, ⟨areaIndex (4,1,6), true, (3269/15625)⟩, ⟨areaIndex (5,1,7), false, (194791/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [42, 7], ⟨areaIndex (2,1,7), true, (38887/250000)⟩⟩, ⟨.polynomial 9, [30, 3], ⟨areaIndex (3,4,5), true, (12869/100000)⟩⟩, ⟨.polynomial 10, [51], ⟨areaIndex (2,3,1), true, (279/1000)⟩⟩, ⟨.polynomial 11, [33], ⟨areaIndex (3,4,1), false, (721/1000)⟩⟩, ⟨.polynomial 12, [2], ⟨areaIndex (3,5,1), false, (87131/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [23, 44, 55, 62, 58, 10, 28], ⟨areaIndex (4,6,7), true, (96337/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [22, 34, 58, 59, 63, 50, 10], ⟨areaIndex (2,6,7), true, (2973/31250)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [22, 45, 51, 55, 49, 43, 37], ⟨areaIndex (5,1,6), true, (279539/1000000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (5,1,6), true, (279539/1000000)⟩, ⟨areaIndex (2,6,7), true, (2973/31250)⟩, ⟨areaIndex (4,6,7), true, (96337/1000000)⟩, ⟨areaIndex (3,5,1), false, (87131/100000)⟩, ⟨areaIndex (3,4,1), false, (721/1000)⟩, ⟨areaIndex (2,3,1), true, (279/1000)⟩, ⟨areaIndex (3,4,5), true, (12869/100000)⟩, ⟨areaIndex (2,1,7), true, (38887/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [23, 46, 52, 56, 7, 8, 34], ⟨areaIndex (1,6,7), true, (133049/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [22, 41, 2, 57, 52, 46, 32], ⟨areaIndex (4,6,8), true, (119209/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 2,3, true⟩, [22, 38, 51, 15, 25, 24], ⟨areaIndex (2,3,7), false, (159741/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,1, false⟩, [23, 39, 52, 16, 8, 7, 6], ⟨areaIndex (3,1,7), false, (69601/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [8, 18, 46, 50, 9, 57], ⟨areaIndex (2,1,6), true, (135703/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [9, 19, 47, 51, 23, 21], ⟨areaIndex (4,5,6), false, (501339/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [2, 5, 46, 48, 10, 40], ⟨areaIndex (4,1,6), false, (64487/125000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 0,2, false⟩, [24, 34, 46, 49, 74, 73, 71], ⟨areaIndex (0,2,6), true, (118069/1000000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (0,2,6), true, (118069/1000000)⟩, ⟨areaIndex (4,1,6), false, (64487/125000)⟩, ⟨areaIndex (4,5,6), false, (501339/1000000)⟩, ⟨areaIndex (2,1,6), true, (135703/1000000)⟩, ⟨areaIndex (3,1,7), false, (69601/100000)⟩, ⟨areaIndex (2,3,7), false, (159741/250000)⟩, ⟨areaIndex (4,6,8), true, (119209/1000000)⟩, ⟨areaIndex (1,6,7), true, (133049/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [24, 38, 42, 44, 17, 61], ⟨areaIndex (2,4,7), true, (1828/15625)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [25, 39, 43, 45, 61, 21, 4], ⟨areaIndex (2,6,7), true, (102461/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,1, true⟩, [4, 38, 12, 46, 63, 60, 5], ⟨areaIndex (2,1,7), true, (105729/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 5,1, false⟩, [5, 39, 13, 47, 49, 11], ⟨areaIndex (5,1,7), true, (10361/100000)⟩⟩, ⟨.polynomial 13, [4, 70, 59], ⟨areaIndex (0,2,8), true, (304069/1000000)⟩⟩, ⟨.polynomial 14, [4, 62, 49], ⟨areaIndex (2,4,5), true, (18937/62500)⟩⟩, ⟨.polynomial 15, [66, 61, 12], ⟨areaIndex (2,4,8), true, (305209/1000000)⟩⟩, ⟨.polynomial 16, [58, 57, 15], ⟨areaIndex (3,5,1), true, (465539/1000000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (3,5,1), true, (465539/1000000)⟩, ⟨areaIndex (2,4,8), true, (305209/1000000)⟩, ⟨areaIndex (2,4,5), true, (18937/62500)⟩, ⟨areaIndex (0,2,8), true, (304069/1000000)⟩, ⟨areaIndex (5,1,7), true, (10361/100000)⟩, ⟨areaIndex (2,1,7), true, (105729/500000)⟩, ⟨areaIndex (2,6,7), true, (102461/1000000)⟩, ⟨areaIndex (2,4,7), true, (1828/15625)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 0, [52, 50, 4], ⟨areaIndex (4,5,1), true, (28961/100000)⟩⟩, ⟨.polynomial 17, [53, 19, 45], ⟨areaIndex (4,5,6), true, (282337/1000000)⟩⟩, ⟨.polynomial 1, [71, 0, 70, 1, 38], ⟨areaIndex (4,1,6), true, (212699/1000000)⟩⟩, ⟨.polynomial 2, [5, 53, 72, 55, 35], ⟨areaIndex (2,4,7), true, (117531/1000000)⟩⟩, ⟨.polynomial 18, [3, 48, 56, 20, 14], ⟨areaIndex (5,1,7), true, (52789/500000)⟩⟩, ⟨.polynomial 19, [26, 2, 74, 63, 25], ⟨areaIndex (2,1,6), true, (137051/1000000)⟩⟩, ⟨.polynomial 20, [8, 64, 4, 27, 74, 6, 26], ⟨areaIndex (2,5,6), true, (3256/15625)⟩⟩, ⟨.polynomial 21, [76, 51, 1, 59, 75, 2, 16], ⟨areaIndex (2,5,7), true, (120247/1000000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (2,5,7), true, (120247/1000000)⟩, ⟨areaIndex (2,5,6), true, (3256/15625)⟩, ⟨areaIndex (2,1,6), true, (137051/1000000)⟩, ⟨areaIndex (5,1,7), true, (52789/500000)⟩, ⟨areaIndex (2,4,7), true, (117531/1000000)⟩, ⟨areaIndex (4,1,6), true, (212699/1000000)⟩, ⟨areaIndex (4,5,6), true, (282337/1000000)⟩, ⟨areaIndex (4,5,1), true, (28961/100000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 4, [7, 14, 74, 26, 77, 52, 44], ⟨areaIndex (1,6,7), true, (33821/250000)⟩⟩, ⟨.polynomial 5, [47, 81, 2], ⟨areaIndex (3,5,6), false, (90321/200000)⟩⟩, ⟨.polynomial 6, [6, 2, 62], ⟨areaIndex (2,4,5), true, (165389/500000)⟩⟩, ⟨.polynomial 7, [69, 67, 2], ⟨areaIndex (3,1,7), true, (80321/250000)⟩⟩, ⟨.polynomial 22, [64, 62, 7], ⟨areaIndex (4,5,1), true, (145789/500000)⟩⟩, ⟨.polynomial 9, [11, 3], ⟨areaIndex (3,4,5), true, (78849/500000)⟩⟩, ⟨.polynomial 11, [1], ⟨areaIndex (3,4,1), false, (354211/500000)⟩⟩, ⟨.polynomial 12, [1], ⟨areaIndex (3,5,1), false, (421151/500000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (3,5,1), false, (421151/500000)⟩, ⟨areaIndex (3,4,1), false, (354211/500000)⟩, ⟨areaIndex (3,4,5), true, (78849/500000)⟩, ⟨areaIndex (4,5,1), true, (145789/500000)⟩, ⟨areaIndex (3,1,7), true, (80321/250000)⟩, ⟨areaIndex (2,4,5), true, (165389/500000)⟩, ⟨areaIndex (3,5,6), false, (90321/200000)⟩, ⟨areaIndex (1,6,7), true, (33821/250000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 12, [16], ⟨areaIndex (3,4,5), false, (534461/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [59, 80, 91, 25, 94, 13, 64], ⟨areaIndex (4,6,7), true, (96963/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [58, 70, 94, 95, 26, 86, 11], ⟨areaIndex (2,6,7), true, (11193/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [58, 81, 87, 91, 85, 19, 6], ⟨areaIndex (5,1,6), true, (57421/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [59, 82, 88, 92, 25, 8, 70], ⟨areaIndex (1,6,7), true, (141859/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [34, 77, 2, 93, 22, 82, 68], ⟨areaIndex (4,6,8), true, (61943/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 2,3, true⟩, [58, 74, 14, 18, 61, 60], ⟨areaIndex (2,3,7), false, (158823/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,1, false⟩, [59, 75, 15, 19, 44, 8, 7], ⟨areaIndex (3,1,7), false, (667839/1000000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (3,1,7), false, (667839/1000000)⟩, ⟨areaIndex (2,3,7), false, (158823/250000)⟩, ⟨areaIndex (4,6,8), true, (61943/500000)⟩, ⟨areaIndex (1,6,7), true, (141859/1000000)⟩, ⟨areaIndex (5,1,6), true, (57421/200000)⟩, ⟨areaIndex (2,6,7), true, (11193/100000)⟩, ⟨areaIndex (4,6,7), true, (96963/1000000)⟩, ⟨areaIndex (3,4,5), false, (534461/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [9, 21, 82, 86, 45, 93], ⟨areaIndex (2,1,6), true, (34871/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [10, 22, 83, 87, 8, 57], ⟨areaIndex (4,5,6), false, (19507/40000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [2, 5, 82, 84, 11, 76], ⟨areaIndex (4,1,6), false, (498169/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 0,2, false⟩, [60, 70, 82, 85, 110, 109, 30], ⟨areaIndex (0,2,6), true, (15181/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [60, 23, 78, 80, 17, 97], ⟨areaIndex (2,4,7), true, (122021/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [61, 24, 79, 81, 97, 22, 4], ⟨areaIndex (2,6,7), true, (119153/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,1, true⟩, [4, 74, 12, 82, 99, 96, 5], ⟨areaIndex (2,1,7), true, (216037/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 5,1, false⟩, [5, 75, 13, 83, 18, 11], ⟨areaIndex (5,1,7), true, (22071/200000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (5,1,7), true, (22071/200000)⟩, ⟨areaIndex (2,1,7), true, (216037/1000000)⟩, ⟨areaIndex (2,6,7), true, (119153/1000000)⟩, ⟨areaIndex (2,4,7), true, (122021/1000000)⟩, ⟨areaIndex (0,2,6), true, (15181/125000)⟩, ⟨areaIndex (4,1,6), false, (498169/1000000)⟩, ⟨areaIndex (4,5,6), false, (19507/40000)⟩, ⟨areaIndex (2,1,6), true, (34871/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 13, [4, 106, 95], ⟨areaIndex (0,2,8), true, (38431/125000)⟩⟩, ⟨.polynomial 14, [4, 25, 85], ⟨areaIndex (2,4,5), true, (83817/250000)⟩⟩, ⟨.polynomial 15, [102, 97, 12], ⟨areaIndex (2,4,8), true, (154943/500000)⟩⟩, ⟨.polynomial 16, [94, 93, 15], ⟨areaIndex (3,5,1), true, (94621/200000)⟩⟩, ⟨.polynomial 0, [88, 86, 4], ⟨areaIndex (4,5,1), true, (59271/200000)⟩⟩, ⟨.polynomial 17, [89, 19, 81], ⟨areaIndex (4,5,6), true, (282963/1000000)⟩⟩, ⟨.polynomial 1, [107, 0, 106, 1, 74], ⟨areaIndex (4,1,6), true, (213993/1000000)⟩⟩, ⟨.polynomial 2, [5, 89, 108, 91, 71], ⟨areaIndex (2,4,7), true, (61373/500000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (2,4,7), true, (61373/500000)⟩, ⟨areaIndex (4,1,6), true, (213993/1000000)⟩, ⟨areaIndex (4,5,6), true, (282963/1000000)⟩, ⟨areaIndex (4,5,1), true, (59271/200000)⟩, ⟨areaIndex (3,5,1), true, (94621/200000)⟩, ⟨areaIndex (2,4,8), true, (154943/500000)⟩, ⟨areaIndex (2,4,5), true, (83817/250000)⟩, ⟨areaIndex (0,2,8), true, (38431/125000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 18, [3, 84, 92, 20, 14], ⟨areaIndex (5,1,7), true, (55633/500000)⟩⟩, ⟨.polynomial 19, [62, 2, 110, 99, 26], ⟨areaIndex (2,1,6), true, (69997/500000)⟩⟩, ⟨.polynomial 20, [8, 100, 4, 63, 110, 6, 27], ⟨areaIndex (2,5,6), true, (217561/1000000)⟩⟩, ⟨.polynomial 21, [112, 87, 1, 95, 111, 2, 16], ⟨areaIndex (2,5,7), true, (63069/500000)⟩⟩, ⟨.polynomial 4, [7, 14, 110, 26, 113, 88, 80], ⟨areaIndex (1,6,7), true, (143683/1000000)⟩⟩, ⟨.polynomial 5, [83, 117, 2], ⟨areaIndex (3,5,6), false, (110607/250000)⟩⟩, ⟨.polynomial 6, [6, 2, 98], ⟨areaIndex (2,4,5), true, (85471/250000)⟩⟩, ⟨.polynomial 7, [105, 103, 2], ⟨areaIndex (3,1,7), true, (329683/1000000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (3,1,7), true, (329683/1000000)⟩, ⟨areaIndex (2,4,5), true, (85471/250000)⟩, ⟨areaIndex (3,5,6), false, (110607/250000)⟩, ⟨areaIndex (1,6,7), true, (143683/1000000)⟩, ⟨areaIndex (2,5,7), true, (63069/500000)⟩, ⟨areaIndex (2,5,6), true, (217561/1000000)⟩, ⟨areaIndex (2,1,6), true, (69997/500000)⟩, ⟨areaIndex (5,1,7), true, (55633/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 22, [100, 98, 7], ⟨areaIndex (4,5,1), true, (148633/500000)⟩⟩, ⟨.polynomial 9, [11, 3], ⟨areaIndex (3,4,5), true, (80293/500000)⟩⟩, ⟨.polynomial 11, [1], ⟨areaIndex (3,4,1), false, (351367/500000)⟩⟩, ⟨.polynomial 12, [1], ⟨areaIndex (3,5,1), false, (419707/500000)⟩⟩, ⟨.polynomial 12, [16], ⟨areaIndex (3,4,5), false, (105379/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [95, 116, 127, 25, 130, 13, 100], ⟨areaIndex (4,6,7), true, (48903/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [93, 116, 122, 126, 120, 18, 5], ⟨areaIndex (5,1,6), true, (288973/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [94, 117, 123, 127, 24, 7, 105], ⟨areaIndex (1,6,7), true, (17961/125000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (1,6,7), true, (17961/125000)⟩, ⟨areaIndex (5,1,6), true, (288973/1000000)⟩, ⟨areaIndex (4,6,7), true, (48903/500000)⟩, ⟨areaIndex (3,4,5), false, (105379/200000)⟩, ⟨areaIndex (3,5,1), false, (419707/500000)⟩, ⟨areaIndex (3,4,1), false, (351367/500000)⟩, ⟨areaIndex (3,4,5), true, (80293/500000)⟩, ⟨areaIndex (4,5,1), true, (148633/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [33, 112, 26, 128, 21, 117, 103], ⟨areaIndex (4,6,8), true, (124749/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 2,3, true⟩, [93, 109, 13, 17, 96, 95], ⟨areaIndex (2,3,7), false, (317249/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,1, false⟩, [94, 110, 14, 18, 79, 7, 6], ⟨areaIndex (3,1,7), false, (132737/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [8, 20, 117, 121, 80, 128], ⟨areaIndex (2,1,6), true, (141127/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [9, 21, 118, 122, 7, 92], ⟨areaIndex (4,5,6), false, (60573/125000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [2, 5, 117, 119, 10, 111], ⟨areaIndex (4,1,6), false, (492759/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 0,2, false⟩, [95, 105, 117, 120, 145, 144, 29], ⟨areaIndex (0,2,6), true, (121903/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [95, 22, 113, 115, 16, 132], ⟨areaIndex (2,4,7), true, (24763/200000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (2,4,7), true, (24763/200000)⟩, ⟨areaIndex (0,2,6), true, (121903/1000000)⟩, ⟨areaIndex (4,1,6), false, (492759/1000000)⟩, ⟨areaIndex (4,5,6), false, (60573/125000)⟩, ⟨areaIndex (2,1,6), true, (141127/1000000)⟩, ⟨areaIndex (3,1,7), false, (132737/200000)⟩, ⟨areaIndex (2,3,7), false, (317249/500000)⟩, ⟨areaIndex (4,6,8), true, (124749/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [96, 23, 114, 116, 132, 21, 4], ⟨areaIndex (2,6,7), true, (60451/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 5,1, false⟩, [4, 109, 11, 117, 16, 10], ⟨areaIndex (5,1,7), true, (112509/1000000)⟩⟩, ⟨.polynomial 13, [3, 140, 129], ⟨areaIndex (0,2,8), true, (307903/1000000)⟩⟩, ⟨.polynomial 14, [3, 23, 119], ⟨areaIndex (2,4,5), true, (342953/1000000)⟩⟩, ⟨.polynomial 15, [136, 131, 11], ⟨areaIndex (2,4,8), true, (310749/1000000)⟩⟩, ⟨.polynomial 16, [128, 127, 14], ⟨areaIndex (3,5,1), true, (474973/1000000)⟩⟩, ⟨.polynomial 0, [122, 120, 4], ⟨areaIndex (4,5,1), true, (298509/1000000)⟩⟩, ⟨.polynomial 17, [123, 17, 115], ⟨areaIndex (4,5,6), true, (141903/500000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (4,5,6), true, (141903/500000)⟩, ⟨areaIndex (4,5,1), true, (298509/1000000)⟩, ⟨areaIndex (3,5,1), true, (474973/1000000)⟩, ⟨areaIndex (2,4,8), true, (310749/1000000)⟩, ⟨areaIndex (2,4,5), true, (342953/1000000)⟩, ⟨areaIndex (0,2,8), true, (307903/1000000)⟩, ⟨areaIndex (5,1,7), true, (112509/1000000)⟩, ⟨areaIndex (2,6,7), true, (60451/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 23, [22, 129, 133, 2, 21], ⟨areaIndex (3,5,8), true, (63307/500000)⟩⟩, ⟨.polynomial 1, [142, 1, 141, 2, 109], ⟨areaIndex (4,1,6), true, (107401/500000)⟩⟩, ⟨.polynomial 2, [6, 124, 143, 126, 106], ⟨areaIndex (2,4,7), true, (30997/250000)⟩⟩, ⟨.polynomial 24, [144, 126, 6, 4, 111], ⟨areaIndex (4,1,8), true, (4791/25000)⟩⟩, ⟨.polynomial 18, [5, 120, 128, 21, 15], ⟨areaIndex (5,1,7), true, (112747/1000000)⟩⟩, ⟨.polynomial 19, [98, 3, 146, 135, 26], ⟨areaIndex (2,1,6), true, (17681/125000)⟩⟩, ⟨.polynomial 20, [10, 136, 6, 99, 146, 8, 27], ⟨areaIndex (2,5,6), true, (220921/1000000)⟩⟩, ⟨.polynomial 25, [3, 138, 136, 7, 140, 24, 28], ⟨areaIndex (5,6,8), true, (176281/1000000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (5,6,8), true, (176281/1000000)⟩, ⟨areaIndex (2,5,6), true, (220921/1000000)⟩, ⟨areaIndex (2,1,6), true, (17681/125000)⟩, ⟨areaIndex (5,1,7), true, (112747/1000000)⟩, ⟨areaIndex (4,1,8), true, (4791/25000)⟩, ⟨areaIndex (2,4,7), true, (30997/250000)⟩, ⟨areaIndex (4,1,6), true, (107401/500000)⟩, ⟨areaIndex (3,5,8), true, (63307/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 21, [149, 124, 2, 132, 148, 3, 18], ⟨areaIndex (2,5,7), true, (32019/250000)⟩⟩, ⟨.polynomial 4, [10, 16, 147, 27, 150, 125, 117], ⟨areaIndex (1,6,7), true, (72559/500000)⟩⟩, ⟨.polynomial 5, [120, 154, 3], ⟨areaIndex (3,5,6), false, (109767/250000)⟩⟩, ⟨.polynomial 6, [8, 2, 135], ⟨areaIndex (2,4,5), true, (43133/125000)⟩⟩, ⟨.polynomial 22, [136, 134, 7], ⟨areaIndex (4,5,1), true, (298747/1000000)⟩⟩, ⟨.polynomial 9, [13, 2], ⟨areaIndex (3,4,5), true, (161997/1000000)⟩⟩, ⟨.polynomial 11, [1], ⟨areaIndex (3,4,1), false, (701253/1000000)⟩⟩, ⟨.polynomial 12, [1], ⟨areaIndex (3,5,1), false, (838003/1000000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (3,5,1), false, (838003/1000000)⟩, ⟨areaIndex (3,4,1), false, (701253/1000000)⟩, ⟨areaIndex (3,4,5), true, (161997/1000000)⟩, ⟨areaIndex (4,5,1), true, (298747/1000000)⟩, ⟨areaIndex (2,4,5), true, (43133/125000)⟩, ⟨areaIndex (3,5,6), false, (109767/250000)⟩, ⟨areaIndex (1,6,7), true, (72559/500000)⟩, ⟨areaIndex (2,5,7), true, (32019/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 12, [18], ⟨areaIndex (3,4,5), false, (525027/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [131, 152, 163, 26, 166, 14, 136], ⟨areaIndex (4,6,7), true, (49003/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [129, 152, 158, 162, 156, 20, 5], ⟨areaIndex (5,1,6), true, (57889/200000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [33, 147, 26, 163, 22, 152, 138], ⟨areaIndex (4,6,8), true, (31229/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 2,3, true⟩, [128, 144, 11, 17, 131, 130], ⟨areaIndex (2,3,7), false, (634237/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,1, false⟩, [129, 145, 12, 18, 114, 6, 5], ⟨areaIndex (3,1,7), false, (165517/250000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 3,5, true⟩, [129, 14, 157, 15, 132, 21], ⟨areaIndex (3,5,6), false, (219017/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [8, 21, 153, 157, 116, 164], ⟨areaIndex (2,1,6), true, (141747/1000000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (2,1,6), true, (141747/1000000)⟩, ⟨areaIndex (3,5,6), false, (219017/500000)⟩, ⟨areaIndex (3,1,7), false, (165517/250000)⟩, ⟨areaIndex (2,3,7), false, (634237/1000000)⟩, ⟨areaIndex (4,6,8), true, (31229/250000)⟩, ⟨areaIndex (5,1,6), true, (57889/200000)⟩, ⟨areaIndex (4,6,7), true, (49003/500000)⟩, ⟨areaIndex (3,4,5), false, (525027/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [9, 22, 154, 158, 7, 128], ⟨areaIndex (4,5,6), false, (483763/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [3, 15, 153, 155, 10, 147], ⟨areaIndex (4,1,6), false, (491181/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 0,2, false⟩, [131, 141, 153, 156, 181, 180, 31], ⟨areaIndex (0,2,6), true, (24393/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [131, 22, 149, 151, 15, 168], ⟨areaIndex (2,4,7), true, (124329/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [132, 23, 150, 152, 168, 21, 4], ⟨areaIndex (2,6,7), true, (24309/200000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 5,1, false⟩, [4, 145, 11, 153, 16, 10], ⟨areaIndex (5,1,7), true, (4523/40000)⟩⟩, ⟨.polynomial 13, [3, 176, 165], ⟨areaIndex (0,2,8), true, (61593/200000)⟩⟩, ⟨.polynomial 14, [3, 22, 155], ⟨areaIndex (2,4,5), true, (69081/200000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (2,4,5), true, (69081/200000)⟩, ⟨areaIndex (0,2,8), true, (61593/200000)⟩, ⟨areaIndex (5,1,7), true, (4523/40000)⟩, ⟨areaIndex (2,6,7), true, (24309/200000)⟩, ⟨areaIndex (2,4,7), true, (124329/1000000)⟩, ⟨areaIndex (0,2,6), true, (24393/200000)⟩, ⟨areaIndex (4,1,6), false, (491181/1000000)⟩, ⟨areaIndex (4,5,6), false, (483763/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 15, [172, 167, 12], ⟨areaIndex (2,4,8), true, (77729/250000)⟩⟩, ⟨.polynomial 16, [164, 163, 14], ⟨areaIndex (3,5,1), true, (95089/200000)⟩⟩, ⟨.polynomial 0, [158, 156, 4], ⟨areaIndex (4,5,1), true, (11963/40000)⟩⟩, ⟨.polynomial 17, [159, 17, 151], ⟨areaIndex (4,5,6), true, (142003/500000)⟩⟩, ⟨.polynomial 23, [22, 165, 169, 2, 21], ⟨areaIndex (3,5,8), true, (25501/200000)⟩⟩, ⟨.polynomial 1, [178, 1, 177, 2, 145], ⟨areaIndex (4,1,6), true, (215001/1000000)⟩⟩, ⟨.polynomial 2, [6, 160, 179, 162, 142], ⟨areaIndex (2,4,7), true, (3887/31250)⟩⟩, ⟨.polynomial 24, [180, 162, 6, 4, 147], ⟨areaIndex (4,1,8), true, (5999/31250)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (4,1,8), true, (5999/31250)⟩, ⟨areaIndex (2,4,7), true, (3887/31250)⟩, ⟨areaIndex (4,1,6), true, (215001/1000000)⟩, ⟨areaIndex (3,5,8), true, (25501/200000)⟩, ⟨areaIndex (4,5,6), true, (142003/500000)⟩, ⟨areaIndex (4,5,1), true, (11963/40000)⟩, ⟨areaIndex (3,5,1), true, (95089/200000)⟩, ⟨areaIndex (2,4,8), true, (77729/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 18, [5, 156, 164, 21, 15], ⟨areaIndex (5,1,7), true, (56569/500000)⟩⟩, ⟨.polynomial 19, [134, 3, 182, 171, 26], ⟨areaIndex (2,1,6), true, (70913/500000)⟩⟩, ⟨.polynomial 20, [10, 172, 6, 135, 182, 8, 27], ⟨areaIndex (2,5,6), true, (44371/200000)⟩⟩, ⟨.polynomial 25, [3, 174, 172, 7, 176, 24, 28], ⟨areaIndex (5,6,8), true, (176839/1000000)⟩⟩, ⟨.polynomial 21, [185, 160, 2, 168, 184, 3, 18], ⟨areaIndex (2,5,7), true, (128633/1000000)⟩⟩, ⟨.polynomial 4, [10, 16, 183, 27, 186, 161, 153], ⟨areaIndex (1,6,7), true, (145569/1000000)⟩⟩, ⟨.polynomial 6, [7, 1, 170], ⟨areaIndex (2,4,5), true, (346017/1000000)⟩⟩, ⟨.polynomial 22, [171, 169, 6], ⟨areaIndex (4,5,1), true, (149569/500000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (4,5,1), true, (149569/500000)⟩, ⟨areaIndex (2,4,5), true, (346017/1000000)⟩, ⟨areaIndex (1,6,7), true, (145569/1000000)⟩, ⟨areaIndex (2,5,7), true, (128633/1000000)⟩, ⟨areaIndex (5,6,8), true, (176839/1000000)⟩, ⟨areaIndex (2,5,6), true, (44371/200000)⟩, ⟨areaIndex (2,1,6), true, (70913/500000)⟩, ⟨areaIndex (5,1,7), true, (56569/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 9, [12, 25], ⟨areaIndex (3,4,5), true, (81199/500000)⟩⟩, ⟨.polynomial 11, [1], ⟨areaIndex (3,4,1), false, (350431/500000)⟩⟩, ⟨.polynomial 12, [1], ⟨areaIndex (3,5,1), false, (418801/500000)⟩⟩, ⟨.polynomial 12, [17], ⟨areaIndex (3,4,5), false, (104911/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [166, 187, 198, 25, 201, 13, 171], ⟨areaIndex (4,6,7), true, (9807/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [164, 187, 193, 197, 191, 19, 5], ⟨areaIndex (5,1,6), true, (289567/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [33, 182, 25, 198, 21, 187, 173], ⟨areaIndex (4,6,8), true, (124953/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 2,3, true⟩, [163, 179, 10, 16, 166, 165], ⟨areaIndex (2,3,7), false, (317081/500000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (2,3,7), false, (317081/500000)⟩, ⟨areaIndex (4,6,8), true, (124953/1000000)⟩, ⟨areaIndex (5,1,6), true, (289567/1000000)⟩, ⟨areaIndex (4,6,7), true, (9807/100000)⟩, ⟨areaIndex (3,4,5), false, (104911/200000)⟩, ⟨areaIndex (3,5,1), false, (418801/500000)⟩, ⟨areaIndex (3,4,1), false, (350431/500000)⟩, ⟨areaIndex (3,4,5), true, (81199/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 3,1, false⟩, [164, 180, 11, 17, 149, 6, 5], ⟨areaIndex (3,1,7), false, (165403/250000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 3,5, true⟩, [164, 13, 192, 14, 167, 20], ⟨areaIndex (3,5,6), false, (21841/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [8, 20, 188, 192, 151, 199], ⟨areaIndex (2,1,6), true, (28381/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [9, 21, 189, 193, 7, 163], ⟨areaIndex (4,5,6), false, (483553/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [3, 14, 188, 190, 10, 182], ⟨areaIndex (4,1,6), false, (98151/200000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 0,2, false⟩, [166, 176, 188, 191, 216, 215, 30], ⟨areaIndex (0,2,6), true, (121973/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [166, 21, 184, 186, 15, 203], ⟨areaIndex (2,4,7), true, (124483/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [167, 22, 185, 187, 203, 20, 4], ⟨areaIndex (2,6,7), true, (121721/1000000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (2,6,7), true, (121721/1000000)⟩, ⟨areaIndex (2,4,7), true, (124483/1000000)⟩, ⟨areaIndex (0,2,6), true, (121973/1000000)⟩, ⟨areaIndex (4,1,6), false, (98151/200000)⟩, ⟨areaIndex (4,5,6), false, (483553/1000000)⟩, ⟨areaIndex (2,1,6), true, (28381/200000)⟩, ⟨areaIndex (3,5,6), false, (21841/50000)⟩, ⟨areaIndex (3,1,7), false, (165403/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 5,1, false⟩, [4, 180, 11, 188, 16, 10], ⟨areaIndex (5,1,7), true, (113223/1000000)⟩⟩, ⟨.polynomial 13, [3, 211, 200], ⟨areaIndex (0,2,8), true, (307973/1000000)⟩⟩, ⟨.polynomial 14, [3, 21, 190], ⟨areaIndex (2,4,5), true, (86529/250000)⟩⟩, ⟨.polynomial 15, [207, 202, 12], ⟨areaIndex (2,4,8), true, (310953/1000000)⟩⟩, ⟨.polynomial 16, [199, 198, 14], ⟨areaIndex (3,5,1), true, (475567/1000000)⟩⟩, ⟨.polynomial 0, [193, 191, 4], ⟨areaIndex (4,5,1), true, (299223/1000000)⟩⟩, ⟨.polynomial 17, [194, 17, 186], ⟨areaIndex (4,5,6), true, (28407/100000)⟩⟩, ⟨.polynomial 23, [22, 200, 204, 2, 21], ⟨areaIndex (3,5,8), true, (15969/125000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (3,5,8), true, (15969/125000)⟩, ⟨areaIndex (4,5,6), true, (28407/100000)⟩, ⟨areaIndex (4,5,1), true, (299223/1000000)⟩, ⟨areaIndex (3,5,1), true, (475567/1000000)⟩, ⟨areaIndex (2,4,8), true, (310953/1000000)⟩, ⟨areaIndex (2,4,5), true, (86529/250000)⟩, ⟨areaIndex (0,2,8), true, (307973/1000000)⟩, ⟨areaIndex (5,1,7), true, (113223/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 1, [213, 1, 212, 2, 180], ⟨areaIndex (4,1,6), true, (215061/1000000)⟩⟩, ⟨.polynomial 2, [6, 195, 214, 197, 177], ⟨areaIndex (2,4,7), true, (124499/1000000)⟩⟩, ⟨.polynomial 24, [215, 197, 6, 4, 182], ⟨areaIndex (4,1,8), true, (3841/20000)⟩⟩, ⟨.polynomial 18, [5, 191, 199, 21, 15], ⟨areaIndex (5,1,7), true, (113239/1000000)⟩⟩, ⟨.polynomial 19, [169, 3, 217, 206, 26], ⟨areaIndex (2,1,6), true, (141929/1000000)⟩⟩, ⟨.polynomial 20, [10, 207, 6, 170, 217, 8, 27], ⟨areaIndex (2,5,6), true, (44423/200000)⟩⟩, ⟨.polynomial 25, [3, 209, 207, 7, 211, 24, 28], ⟨areaIndex (5,6,8), true, (17699/100000)⟩⟩, ⟨.polynomial 21, [220, 195, 2, 203, 219, 3, 18], ⟨areaIndex (2,5,7), true, (8049/62500)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (2,5,7), true, (8049/62500)⟩, ⟨areaIndex (5,6,8), true, (17699/100000)⟩, ⟨areaIndex (2,5,6), true, (44423/200000)⟩, ⟨areaIndex (2,1,6), true, (141929/1000000)⟩, ⟨areaIndex (5,1,7), true, (113239/1000000)⟩, ⟨areaIndex (4,1,8), true, (3841/20000)⟩, ⟨areaIndex (2,4,7), true, (124499/1000000)⟩, ⟨areaIndex (4,1,6), true, (215061/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 4, [10, 16, 218, 27, 221, 196, 188], ⟨areaIndex (1,6,7), true, (29139/200000)⟩⟩, ⟨.polynomial 6, [7, 1, 205], ⟨areaIndex (2,4,5), true, (346283/1000000)⟩⟩, ⟨.polynomial 22, [206, 204, 6], ⟨areaIndex (4,5,1), true, (299239/1000000)⟩⟩, ⟨.polynomial 9, [12, 25], ⟨areaIndex (3,4,5), true, (40693/250000)⟩⟩, ⟨.polynomial 11, [1], ⟨areaIndex (3,4,1), false, (700761/1000000)⟩⟩, ⟨.polynomial 12, [1], ⟨areaIndex (3,5,1), false, (209307/250000)⟩⟩, ⟨.polynomial 12, [17], ⟨areaIndex (3,4,5), false, (524433/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [201, 222, 233, 25, 236, 13, 206], ⟨areaIndex (4,6,7), true, (98089/1000000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (4,6,7), true, (98089/1000000)⟩, ⟨areaIndex (3,4,5), false, (524433/1000000)⟩, ⟨areaIndex (3,5,1), false, (209307/250000)⟩, ⟨areaIndex (3,4,1), false, (700761/1000000)⟩, ⟨areaIndex (3,4,5), true, (40693/250000)⟩, ⟨areaIndex (4,5,1), true, (299239/1000000)⟩, ⟨areaIndex (2,4,5), true, (346283/1000000)⟩, ⟨areaIndex (1,6,7), true, (29139/200000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [199, 222, 228, 232, 226, 19, 5], ⟨areaIndex (5,1,6), true, (144799/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [33, 217, 25, 233, 21, 222, 208], ⟨areaIndex (4,6,8), true, (62481/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 2,3, true⟩, [198, 214, 10, 16, 201, 200], ⟨areaIndex (2,3,7), false, (634141/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,1, false⟩, [199, 215, 11, 17, 184, 6, 5], ⟨areaIndex (3,1,7), false, (66131/100000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 3,5, true⟩, [199, 13, 227, 14, 202, 20], ⟨areaIndex (3,5,6), false, (218241/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [8, 20, 223, 227, 186, 234], ⟨areaIndex (2,1,6), true, (141949/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [9, 21, 224, 228, 7, 198], ⟨areaIndex (4,5,6), false, (241749/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [3, 14, 223, 225, 10, 217], ⟨areaIndex (4,1,6), false, (490587/1000000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (4,1,6), false, (490587/1000000)⟩, ⟨areaIndex (4,5,6), false, (241749/500000)⟩, ⟨areaIndex (2,1,6), true, (141949/1000000)⟩, ⟨areaIndex (3,5,6), false, (218241/500000)⟩, ⟨areaIndex (3,1,7), false, (66131/100000)⟩, ⟨areaIndex (2,3,7), false, (634141/1000000)⟩, ⟨areaIndex (4,6,8), true, (62481/500000)⟩, ⟨areaIndex (5,1,6), true, (144799/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(3,8,1), 6, 0,2, false⟩, [201, 211, 223, 226, 251, 250, 30], ⟨areaIndex (0,2,6), true, (60987/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [201, 21, 219, 221, 15, 238], ⟨areaIndex (2,4,7), true, (62263/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [202, 22, 220, 222, 238, 20, 4], ⟨areaIndex (2,6,7), true, (12177/100000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 5,1, false⟩, [4, 215, 11, 223, 16, 10], ⟨areaIndex (5,1,7), true, (113261/1000000)⟩⟩, ⟨.polynomial 13, [3, 246, 235], ⟨areaIndex (0,2,8), true, (153987/500000)⟩⟩, ⟨.polynomial 14, [3, 21, 225], ⟨areaIndex (2,4,5), true, (34631/100000)⟩⟩, ⟨.polynomial 15, [242, 237, 12], ⟨areaIndex (2,4,8), true, (155481/500000)⟩⟩, ⟨.polynomial 16, [234, 233, 14], ⟨areaIndex (3,5,1), true, (237799/500000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (3,5,1), true, (237799/500000)⟩, ⟨areaIndex (2,4,8), true, (155481/500000)⟩, ⟨areaIndex (2,4,5), true, (34631/100000)⟩, ⟨areaIndex (0,2,8), true, (153987/500000)⟩, ⟨areaIndex (5,1,7), true, (113261/1000000)⟩, ⟨areaIndex (2,6,7), true, (12177/100000)⟩, ⟨areaIndex (2,4,7), true, (62263/500000)⟩, ⟨areaIndex (0,2,6), true, (60987/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 0, [228, 226, 4], ⟨areaIndex (4,5,1), true, (299261/1000000)⟩⟩, ⟨.polynomial 17, [229, 17, 221], ⟨areaIndex (4,5,6), true, (284089/1000000)⟩⟩, ⟨.polynomial 23, [22, 235, 239, 2, 21], ⟨areaIndex (3,5,8), true, (127923/1000000)⟩⟩, ⟨.polynomial 1, [248, 1, 247, 2, 215], ⟨areaIndex (4,1,6), true, (215077/1000000)⟩⟩, ⟨.polynomial 2, [6, 230, 249, 232, 212], ⟨areaIndex (2,4,7), true, (12453/100000)⟩⟩, ⟨.polynomial 24, [250, 232, 6, 4, 217], ⟨areaIndex (4,1,8), true, (24009/125000)⟩⟩, ⟨.polynomial 18, [5, 226, 234, 21, 15], ⟨areaIndex (5,1,7), true, (56633/500000)⟩⟩, ⟨.polynomial 19, [204, 3, 252, 241, 26], ⟨areaIndex (2,1,6), true, (35489/250000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (2,1,6), true, (35489/250000)⟩, ⟨areaIndex (5,1,7), true, (56633/500000)⟩, ⟨areaIndex (4,1,8), true, (24009/125000)⟩, ⟨areaIndex (2,4,7), true, (12453/100000)⟩, ⟨areaIndex (4,1,6), true, (215077/1000000)⟩, ⟨areaIndex (3,5,8), true, (127923/1000000)⟩, ⟨areaIndex (4,5,6), true, (284089/1000000)⟩, ⟨areaIndex (4,5,1), true, (299261/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 20, [10, 242, 6, 205, 252, 8, 27], ⟨areaIndex (2,5,6), true, (27773/125000)⟩⟩, ⟨.polynomial 25, [3, 244, 242, 7, 246, 24, 28], ⟨areaIndex (5,6,8), true, (17703/100000)⟩⟩, ⟨.polynomial 21, [255, 230, 2, 238, 254, 3, 18], ⟨areaIndex (2,5,7), true, (64419/500000)⟩⟩, ⟨.polynomial 4, [10, 16, 253, 27, 256, 231, 223], ⟨areaIndex (1,6,7), true, (145729/1000000)⟩⟩, ⟨.polynomial 6, [7, 1, 240], ⟨areaIndex (2,4,5), true, (5412/15625)⟩⟩, ⟨.polynomial 22, [241, 239, 6], ⟨areaIndex (4,5,1), true, (149633/500000)⟩⟩, ⟨.polynomial 9, [12, 25], ⟨areaIndex (3,4,5), true, (162877/1000000)⟩⟩, ⟨.polynomial 11, [1], ⟨areaIndex (3,4,1), false, (350367/500000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (3,4,1), false, (350367/500000)⟩, ⟨areaIndex (3,4,5), true, (162877/1000000)⟩, ⟨areaIndex (4,5,1), true, (149633/500000)⟩, ⟨areaIndex (2,4,5), true, (5412/15625)⟩, ⟨areaIndex (1,6,7), true, (145729/1000000)⟩, ⟨areaIndex (2,5,7), true, (64419/500000)⟩, ⟨areaIndex (5,6,8), true, (17703/100000)⟩, ⟨areaIndex (2,5,6), true, (27773/125000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 12, [1], ⟨areaIndex (3,5,1), false, (837123/1000000)⟩⟩, ⟨.polynomial 12, [17], ⟨areaIndex (3,4,5), false, (262201/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [236, 257, 268, 25, 271, 13, 241], ⟨areaIndex (4,6,7), true, (49047/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [234, 257, 263, 267, 261, 19, 5], ⟨areaIndex (5,1,6), true, (144803/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [33, 252, 25, 268, 21, 257, 243], ⟨areaIndex (4,6,8), true, (24993/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 2,3, true⟩, [233, 249, 10, 16, 236, 235], ⟨areaIndex (2,3,7), false, (317067/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,1, false⟩, [234, 250, 11, 17, 219, 6, 5], ⟨areaIndex (3,1,7), false, (661223/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 3,5, true⟩, [234, 13, 262, 14, 237, 20], ⟨areaIndex (3,5,6), false, (109091/250000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (3,5,6), false, (109091/250000)⟩, ⟨areaIndex (3,1,7), false, (661223/1000000)⟩, ⟨areaIndex (2,3,7), false, (317067/500000)⟩, ⟨areaIndex (4,6,8), true, (24993/200000)⟩, ⟨areaIndex (5,1,6), true, (144803/500000)⟩, ⟨areaIndex (4,6,7), true, (49047/500000)⟩, ⟨areaIndex (3,4,5), false, (262201/500000)⟩, ⟨areaIndex (3,5,1), false, (837123/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [8, 20, 258, 262, 221, 269], ⟨areaIndex (2,1,6), true, (141961/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [9, 21, 259, 263, 7, 233], ⟨areaIndex (4,5,6), false, (120871/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [3, 14, 258, 260, 10, 252], ⟨areaIndex (4,1,6), false, (24527/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [235, 20, 253, 255, 14, 272], ⟨areaIndex (2,4,7), true, (6227/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [236, 21, 254, 256, 272, 19, 3], ⟨areaIndex (2,6,7), true, (121783/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 5,1, false⟩, [3, 249, 10, 257, 15, 9], ⟨areaIndex (5,1,7), true, (113271/1000000)⟩⟩, ⟨.polynomial 14, [2, 19, 258], ⟨areaIndex (2,4,5), true, (173189/500000)⟩⟩, ⟨.polynomial 15, [275, 270, 10], ⟨areaIndex (2,4,8), true, (62193/200000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (2,4,8), true, (62193/200000)⟩, ⟨areaIndex (2,4,5), true, (173189/500000)⟩, ⟨areaIndex (5,1,7), true, (113271/1000000)⟩, ⟨areaIndex (2,6,7), true, (121783/1000000)⟩, ⟨areaIndex (2,4,7), true, (6227/50000)⟩, ⟨areaIndex (4,1,6), false, (24527/50000)⟩, ⟨areaIndex (4,5,6), false, (120871/250000)⟩, ⟨areaIndex (2,1,6), true, (141961/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 16, [267, 266, 12], ⟨areaIndex (3,5,1), true, (237803/500000)⟩⟩, ⟨.polynomial 0, [261, 259, 3], ⟨areaIndex (4,5,1), true, (299271/1000000)⟩⟩, ⟨.polynomial 17, [262, 15, 254], ⟨areaIndex (4,5,6), true, (142047/500000)⟩⟩, ⟨.polynomial 23, [20, 268, 272, 2, 19], ⟨areaIndex (3,5,8), true, (127971/1000000)⟩⟩, ⟨.polynomial 1, [281, 1, 280, 2, 248], ⟨areaIndex (4,1,6), true, (107541/500000)⟩⟩, ⟨.polynomial 2, [6, 263, 282, 265, 245], ⟨areaIndex (2,4,7), true, (124541/1000000)⟩⟩, ⟨.polynomial 24, [283, 265, 6, 4, 250], ⟨areaIndex (4,1,8), true, (192077/1000000)⟩⟩, ⟨.polynomial 18, [5, 259, 267, 19, 13], ⟨areaIndex (5,1,7), true, (14159/125000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (5,1,7), true, (14159/125000)⟩, ⟨areaIndex (4,1,8), true, (192077/1000000)⟩, ⟨areaIndex (2,4,7), true, (124541/1000000)⟩, ⟨areaIndex (4,1,6), true, (107541/500000)⟩, ⟨areaIndex (3,5,8), true, (127971/1000000)⟩, ⟨areaIndex (4,5,6), true, (142047/500000)⟩, ⟨areaIndex (4,5,1), true, (299271/1000000)⟩, ⟨areaIndex (3,5,1), true, (237803/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 19, [237, 3, 285, 274, 24], ⟨areaIndex (2,1,6), true, (141963/1000000)⟩⟩, ⟨.polynomial 20, [10, 275, 6, 238, 285, 8, 25], ⟨areaIndex (2,5,6), true, (44441/200000)⟩⟩, ⟨.polynomial 25, [3, 277, 275, 7, 279, 22, 26], ⟨areaIndex (5,6,8), true, (177041/1000000)⟩⟩, ⟨.polynomial 21, [288, 263, 2, 271, 287, 3, 16], ⟨areaIndex (2,5,7), true, (128853/1000000)⟩⟩, ⟨.polynomial 4, [10, 15, 286, 25, 289, 264, 256], ⟨areaIndex (1,6,7), true, (145739/1000000)⟩⟩, ⟨.polynomial 6, [7, 1, 273], ⟨areaIndex (2,4,5), true, (173197/500000)⟩⟩, ⟨.polynomial 22, [274, 272, 6], ⟨areaIndex (4,5,1), true, (37409/125000)⟩⟩, ⟨.polynomial 9, [12, 23], ⟨areaIndex (3,4,5), true, (5091/31250)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (3,4,5), true, (5091/31250)⟩, ⟨areaIndex (4,5,1), true, (37409/125000)⟩, ⟨areaIndex (2,4,5), true, (173197/500000)⟩, ⟨areaIndex (1,6,7), true, (145739/1000000)⟩, ⟨areaIndex (2,5,7), true, (128853/1000000)⟩, ⟨areaIndex (5,6,8), true, (177041/1000000)⟩, ⟨areaIndex (2,5,6), true, (44441/200000)⟩, ⟨areaIndex (2,1,6), true, (141963/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 11, [1], ⟨areaIndex (3,4,1), false, (87591/125000)⟩⟩, ⟨.polynomial 12, [1], ⟨areaIndex (3,5,1), false, (26159/31250)⟩⟩, ⟨.polynomial 12, [17], ⟨areaIndex (3,4,5), false, (262197/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [269, 290, 301, 58, 304, 13, 274], ⟨areaIndex (4,6,7), true, (6131/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [267, 290, 296, 300, 294, 19, 5], ⟨areaIndex (5,1,6), true, (36201/125000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [31, 285, 24, 301, 21, 290, 276], ⟨areaIndex (4,6,8), true, (62483/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,1, false⟩, [266, 282, 10, 16, 251, 5, 4], ⟨areaIndex (3,1,7), false, (132239/200000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 3,5, true⟩, [266, 12, 294, 13, 269, 19], ⟨areaIndex (3,5,6), false, (436329/1000000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (3,5,6), false, (436329/1000000)⟩, ⟨areaIndex (3,1,7), false, (132239/200000)⟩, ⟨areaIndex (4,6,8), true, (62483/500000)⟩, ⟨areaIndex (5,1,6), true, (36201/125000)⟩, ⟨areaIndex (4,6,7), true, (6131/62500)⟩, ⟨areaIndex (3,4,5), false, (262197/500000)⟩, ⟨areaIndex (3,5,1), false, (26159/31250)⟩, ⟨areaIndex (3,4,1), false, (87591/125000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [7, 19, 290, 294, 253, 301], ⟨areaIndex (2,1,6), true, (35491/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [8, 20, 291, 295, 6, 265], ⟨areaIndex (4,5,6), false, (12087/25000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [3, 13, 290, 292, 9, 284], ⟨areaIndex (4,1,6), false, (490527/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [267, 19, 285, 287, 13, 304], ⟨areaIndex (2,4,7), true, (1946/15625)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [268, 20, 286, 288, 304, 18, 3], ⟨areaIndex (2,6,7), true, (121787/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 5,1, false⟩, [3, 281, 9, 289, 14, 8], ⟨areaIndex (5,1,7), true, (56637/500000)⟩⟩, ⟨.polynomial 14, [2, 18, 290], ⟨areaIndex (2,4,5), true, (346397/1000000)⟩⟩, ⟨.polynomial 15, [307, 302, 9], ⟨areaIndex (2,4,8), true, (155483/500000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (2,4,8), true, (155483/500000)⟩, ⟨areaIndex (2,4,5), true, (346397/1000000)⟩, ⟨areaIndex (5,1,7), true, (56637/500000)⟩, ⟨areaIndex (2,6,7), true, (121787/1000000)⟩, ⟨areaIndex (2,4,7), true, (1946/15625)⟩, ⟨areaIndex (4,1,6), false, (490527/1000000)⟩, ⟨areaIndex (4,5,6), false, (12087/25000)⟩, ⟨areaIndex (2,1,6), true, (35491/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 16, [299, 298, 11], ⟨areaIndex (3,5,1), true, (59451/125000)⟩⟩, ⟨.polynomial 0, [293, 291, 3], ⟨areaIndex (4,5,1), true, (149637/500000)⟩⟩, ⟨.polynomial 17, [294, 14, 286], ⟨areaIndex (4,5,6), true, (4439/15625)⟩⟩, ⟨.polynomial 1, [312, 0, 311, 1, 279], ⟨areaIndex (4,1,6), true, (53771/250000)⟩⟩, ⟨.polynomial 19, [265, 0, 313, 302, 19], ⟨areaIndex (2,1,6), true, (28393/200000)⟩⟩, ⟨.polynomial 20, [6, 303, 2, 266, 313, 4, 20], ⟨areaIndex (2,5,6), true, (22221/100000)⟩⟩, ⟨.polynomial 21, [315, 290, 1, 298, 314, 8, 11], ⟨areaIndex (2,5,7), true, (128857/1000000)⟩⟩, ⟨.polynomial 4, [5, 10, 313, 19, 316, 291, 283], ⟨areaIndex (1,6,7), true, (72871/500000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (1,6,7), true, (72871/500000)⟩, ⟨areaIndex (2,5,7), true, (128857/1000000)⟩, ⟨areaIndex (2,5,6), true, (22221/100000)⟩, ⟨areaIndex (2,1,6), true, (28393/200000)⟩, ⟨areaIndex (4,1,6), true, (53771/250000)⟩, ⟨areaIndex (4,5,6), true, (4439/15625)⟩, ⟨areaIndex (4,5,1), true, (149637/500000)⟩, ⟨areaIndex (3,5,1), true, (59451/125000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 6, [12, 1, 300], ⟨areaIndex (2,4,5), true, (346401/1000000)⟩⟩, ⟨.polynomial 9, [6, 17], ⟨areaIndex (3,4,5), true, (162923/1000000)⟩⟩, ⟨.polynomial 11, [8], ⟨areaIndex (3,4,1), false, (350363/500000)⟩⟩, ⟨.polynomial 12, [1], ⟨areaIndex (3,5,1), false, (837077/1000000)⟩⟩, ⟨.polynomial 12, [11], ⟨areaIndex (3,4,5), false, (65549/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [292, 315, 321, 325, 319, 12, 11], ⟨areaIndex (5,1,6), true, (289609/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,1, false⟩, [290, 306, 7, 18, 275, 3, 2], ⟨areaIndex (3,1,7), false, (330593/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [4, 11, 313, 317, 276, 324], ⟨areaIndex (2,1,6), true, (70983/500000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (2,1,6), true, (70983/500000)⟩, ⟨areaIndex (3,1,7), false, (330593/500000)⟩, ⟨areaIndex (5,1,6), true, (289609/1000000)⟩, ⟨areaIndex (3,4,5), false, (65549/125000)⟩, ⟨areaIndex (3,5,1), false, (837077/1000000)⟩, ⟨areaIndex (3,4,1), false, (350363/500000)⟩, ⟨areaIndex (3,4,5), true, (162923/1000000)⟩, ⟨areaIndex (2,4,5), true, (346401/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [5, 12, 314, 318, 3, 288], ⟨areaIndex (4,5,6), false, (483479/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [2, 9, 313, 315, 6, 307], ⟨areaIndex (4,1,6), false, (245261/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [290, 20, 308, 310, 9, 327], ⟨areaIndex (2,4,7), true, (24909/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [291, 21, 309, 311, 327, 13, 3], ⟨areaIndex (2,6,7), true, (30447/250000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 5,1, false⟩, [3, 304, 32, 312, 18, 6], ⟨areaIndex (5,1,7), true, (4531/40000)⟩⟩, ⟨.polynomial 26, [333, 1, 317], ⟨areaIndex (2,3,7), true, (76947/250000)⟩⟩, ⟨.polynomial 14, [3, 15, 314], ⟨areaIndex (2,4,5), true, (173201/500000)⟩⟩, ⟨.polynomial 16, [322, 321, 9], ⟨areaIndex (3,5,1), true, (475609/1000000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (3,5,1), true, (475609/1000000)⟩, ⟨areaIndex (2,4,5), true, (173201/500000)⟩, ⟨areaIndex (2,3,7), true, (76947/250000)⟩, ⟨areaIndex (5,1,7), true, (4531/40000)⟩, ⟨areaIndex (2,6,7), true, (30447/250000)⟩, ⟨areaIndex (2,4,7), true, (24909/200000)⟩, ⟨areaIndex (4,1,6), false, (245261/500000)⟩, ⟨areaIndex (4,5,6), false, (483479/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 0, [316, 314, 3], ⟨areaIndex (4,5,1), true, (11971/40000)⟩⟩, ⟨.polynomial 24, [334, 316, 25, 0, 301], ⟨areaIndex (4,1,8), true, (2401/12500)⟩⟩, ⟨.polynomial 20, [3, 324, 23, 287, 334, 2, 15], ⟨areaIndex (2,5,6), true, (55553/250000)⟩⟩, ⟨.polynomial 25, [1, 326, 324, 24, 328, 13, 16], ⟨areaIndex (5,6,8), true, (44261/250000)⟩⟩, ⟨.polynomial 21, [337, 312, 12, 320, 336, 7, 10], ⟨areaIndex (2,5,7), true, (128859/1000000)⟩⟩, ⟨.polynomial 5, [341, 2, 328], ⟨areaIndex (2,3,5), true, (102053/250000)⟩⟩, ⟨.polynomial 27, [3, 333, 2], ⟨areaIndex (2,5,8), true, (15383/31250)⟩⟩, ⟨.polynomial 11, [6], ⟨areaIndex (3,4,1), false, (28029/40000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (3,4,1), false, (28029/40000)⟩, ⟨areaIndex (2,5,8), true, (15383/31250)⟩, ⟨areaIndex (2,3,5), true, (102053/250000)⟩, ⟨areaIndex (2,5,7), true, (128859/1000000)⟩, ⟨areaIndex (5,6,8), true, (44261/250000)⟩, ⟨areaIndex (2,5,6), true, (55553/250000)⟩, ⟨areaIndex (4,1,8), true, (2401/12500)⟩, ⟨areaIndex (4,5,1), true, (11971/40000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-279/1000),[])]
def factor1 : Polynomial := [(1,[2]), (-1,[1]), ((-102053/250000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-155483/500000),[])]
def factor3 : Polynomial := [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1]), ((-15383/31250),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-76947/250000),[])]
def factor7 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-55553/250000),[])]
def factor8 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-128859/1000000),[])]
def factor9 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-53771/250000),[])]
def factor10 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[5]),(-1,[3])]
def factor14 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation15
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation15
def factor15 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation16
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
end CoordinateRelation16
def factor16 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), (-1,[2, 3]), (1,[1, 3])]
def factor17 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((28029/40000),[])]
def factor18 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-93/1000),[])]
def factor19 : Polynomial := [(-1,[6, 9]), (1,[2, 9]), (1,[7, 8]), (-1,[2, 7]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[6, 9]), (-1,[6]), (-1,[4, 9]), (-1,[7, 8]), (1,[4, 7]), (1,[8]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-153987/500000),[])]
def factor22 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[2]),(-1,[4])]
def factor27 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state37, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨areaIndex (2,3,4), true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,5), true, (102053/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((102053/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,4,8), true, (155483/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((155483/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,8), true, (15383/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)
    change (((15383/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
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
  · have he := hb (⟨areaIndex (2,3,7), true, (76947/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((76947/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,6), true, (55553/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((55553/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,7), true, (128859/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((128859/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,6), true, (53771/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((53771/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,6,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,5,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation15.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation15.rel.index facts true).getD [] = (CoordinateRelation15.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation15.rel.terms) hs (by decide +kernel) hr
    unfold factor15
    norm_num [CoordinateRelation15.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation16.terms (by simpa [CoordinateRelation16.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation16.terms) hs (by decide +kernel) hr
    unfold factor16
    norm_num [CoordinateRelation16.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨areaIndex (3,4,1), false, (28029/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((28029/40000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,6,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,6,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,2,8), true, (153987/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((153987/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,2,1), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]

def terminalBox : Box := [((32437/250000),(573493/1000000)), ((6227/50000),(453651/1000000)), ((33297/62500),(4361/5000)), ((530927/1000000),(212687/250000)), ((529671/1000000),(4361/5000)), ((530927/1000000),(876323/1000000)), ((79429/200000),(768357/1000000)), ((31097/250000),(90209/200000)), ((575493/1000000),(220/251)), ((622671/1000000),(220/251)), ((709863/1000000),1), ((123677/1000000),(496171/1000000)), ((6227/50000),(31657/55000)), ((175651/250000),1)]

def box0 : Box := [((31/251),(31657/55000)), ((31/251),(468283/1000000)), ((531717/1000000),(220/251)), ((478289/1000000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((326463/500000),1), ((31/251),(521711/1000000)), ((31/251),(31657/55000)), ((23343/44000),1)]
def cutGroup0 : List Cut := [⟨0,1,false,(558181/1000000)⟩, ⟨0,2,true,(441819/1000000)⟩, ⟨1,1,false,(468283/1000000)⟩, ⟨1,2,true,(531717/1000000)⟩, ⟨2,3,true,(478289/1000000)⟩, ⟨2,10,true,(120359/200000)⟩, ⟨2,11,false,(521711/1000000)⟩, ⟨3,10,true,(326463/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(31657/55000)), ((31/251),(468283/1000000)), ((531717/1000000),(220/251)), ((478289/1000000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((191441/500000),(220/251)), ((31/251),(243639/500000)), ((93841/250000),(220/251)), ((537639/1000000),(220/251)), ((351903/500000),1), ((31/251),(521711/1000000)), ((31/251),(31657/55000)), ((611627/1000000),1)]
def cutGroup1 : List Cut := [⟨4,10,true,(351903/500000)⟩, ⟨5,13,true,(611627/1000000)⟩, ⟨6,9,true,(81751/200000)⟩, ⟨7,6,true,(191441/500000)⟩, ⟨8,8,true,(93841/250000)⟩, ⟨9,7,false,(661411/1000000)⟩, ⟨10,9,true,(537639/1000000)⟩, ⟨11,7,false,(243639/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(31657/55000)), ((31/251),(468283/1000000)), ((531717/1000000),(220/251)), ((529671/1000000),(851373/1000000)), ((478289/1000000),(220/251)), ((529671/1000000),(220/251)), ((191441/500000),(156699/200000)), ((31/251),(243639/500000)), ((93841/250000),(220/251)), ((537639/1000000),(220/251)), ((351903/500000),1), ((31/251),(521711/1000000)), ((31/251),(31657/55000)), ((702049/1000000),1)]
def cutGroup2 : List Cut := [⟨12,6,false,(156699/200000)⟩, ⟨13,5,true,(478289/1000000)⟩, ⟨14,4,true,(478289/1000000)⟩, ⟨15,3,true,(529671/1000000)⟩, ⟨16,5,true,(529671/1000000)⟩, ⟨17,3,false,(851373/1000000)⟩, ⟨18,13,true,(622671/1000000)⟩, ⟨5,13,true,(702049/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((32437/250000),(31657/55000)), ((31/251),(4547/10000)), ((531717/1000000),(220/251)), ((529671/1000000),(851373/1000000)), ((529671/1000000),(220/251)), ((529671/1000000),(220/251)), ((77907/200000),(77039/100000)), ((31/251),(230799/500000)), ((106813/200000),(220/251)), ((622671/1000000),(220/251)), ((351903/500000),1), ((31/251),(521711/1000000)), ((31/251),(31657/55000)), ((702049/1000000),1)]
def cutGroup3 : List Cut := [⟨19,6,false,(77039/100000)⟩, ⟨20,8,true,(106813/200000)⟩, ⟨7,6,true,(77907/200000)⟩, ⟨10,9,true,(622671/1000000)⟩, ⟨11,7,false,(230799/500000)⟩, ⟨14,4,true,(529671/1000000)⟩, ⟨15,1,false,(4547/10000)⟩, ⟨21,0,true,(32437/250000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((32437/250000),(31657/55000)), ((6227/50000),(4547/10000)), ((33297/62500),(4361/5000)), ((529671/1000000),(212687/250000)), ((529671/1000000),(220/251)), ((529671/1000000),(220/251)), ((77907/200000),(77039/100000)), ((31/251),(230799/500000)), ((106813/200000),(220/251)), ((622671/1000000),(220/251)), ((709863/1000000),1), ((123677/1000000),(496171/1000000)), ((6227/50000),(31657/55000)), ((702049/1000000),1)]
def cutGroup4 : List Cut := [⟨22,1,true,(6227/50000)⟩, ⟨23,12,true,(6227/50000)⟩, ⟨24,11,true,(123677/1000000)⟩, ⟨1,2,true,(33297/62500)⟩, ⟨2,11,false,(496171/1000000)⟩, ⟨4,2,false,(4361/5000)⟩, ⟨4,10,true,(709863/1000000)⟩, ⟨17,3,false,(212687/250000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((32437/250000),(31657/55000)), ((6227/50000),(4547/10000)), ((33297/62500),(4361/5000)), ((529671/1000000),(212687/250000)), ((529671/1000000),(4361/5000)), ((529671/1000000),(876323/1000000)), ((79429/200000),(768357/1000000)), ((31097/250000),(90209/200000)), ((575493/1000000),(220/251)), ((622671/1000000),(220/251)), ((709863/1000000),1), ((123677/1000000),(496171/1000000)), ((6227/50000),(31657/55000)), ((175651/250000),1)]
def cutGroup5 : List Cut := [⟨5,5,false,(876323/1000000)⟩, ⟨5,13,true,(175651/250000)⟩, ⟨25,7,true,(31097/250000)⟩, ⟨19,6,false,(768357/1000000)⟩, ⟨20,8,true,(575493/1000000)⟩, ⟨7,6,true,(79429/200000)⟩, ⟨11,7,false,(90209/200000)⟩, ⟨26,4,false,(4361/5000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def cutGroup6 : List Cut := [⟨27,0,false,(573493/1000000)⟩, ⟨15,1,false,(453651/1000000)⟩, ⟨15,3,true,(530927/1000000)⟩, ⟨16,5,true,(530927/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state37, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := p.coarseBox_holds (p.upper_in_radial_octagon 0 p.upperP) (p.upper_in_radial_octagon 1 p.upperQ)
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  have hbox := refineBox_sound hbox hf cutCheck5
  have hbox := refineBox_sound hbox hf cutCheck6
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 4)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hEHP hEHQ hAPR hBPR hCFP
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

namespace Stage1

def facts : List SFact := [Bracket.fact (2,4,6) false, Bracket.fact (6,9,2) true, Bracket.fact (4,6,0) false, Bracket.fact (7,2,4) true, Bracket.fact (6,9,8) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (5,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (7,0,5) false, Bracket.fact (1,7,8) false, Bracket.fact (4,6,9) false, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,5,6) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (3,5,6) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,6,8) false :: Bracket.fact (3,5,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) false hBPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) true hCFP, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-16863738993/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,5,6) false) := by
    apply Bracket.fact_intro (0,5,6) false
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 6 true
            [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6])] ((-3269049357/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,5,6) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-2926975197/68750000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,6,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-7213797686799/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-138224663/20000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,1,6) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-316970569771/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,1,7) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((12616932604177/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,7,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((4925503303847/62750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,7,9) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-73671148511/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (4,6,9) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (1,7,8) false) := by
    apply Bracket.fact_intro (1,7,8) false
    have hl := p.domain.abs_clearance (a := 1) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 7 8 true
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((4359648133/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (1,7,8) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (7,0,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 7) (W 0) (W 2) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        ((hQ 5)) (p.vertex_edge_nonneg 5 0) (p.vertex_edge_nonneg 5 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 0 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,5)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (2,7,5)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (7,0,5) false
    exact h
  let tb11 := (Bracket.fact (7,0,5) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (7,0,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 7) (W 0) (W 2) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        ((hQ 6)) (p.vertex_edge_nonneg 6 0) (p.vertex_edge_nonneg 6 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 0 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,9)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (2,7,9)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (7,0,9) false
    exact h
  let tb12 := (Bracket.fact (7,0,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    have hout : ¬ InTriangle (W 8) (W 6) (W 5) (W 0) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hP 3)) (p.vertex_edge_nonneg 3 5) (p.vertex_edge_nonneg 3 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 5 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,8)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (0,6,8)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (5,6,8) true
    change 0 < sarea (W 5) (W 6) (W 8)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb13 := (Bracket.fact (5,6,8) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (6,0,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 0) (W 6) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 2 (j := 1) (k := 6) (by decide) (by decide)) ((hP 2).le) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 6 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,1,3)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (1,0,3)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (6,0,3) true
    change 0 < sarea (W 6) (W 0) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb14 := (Bracket.fact (6,0,3) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    have hout : ¬ InTriangle (W 8) (W 6) (W 1) (W 0) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hP 3)) (p.vertex_edge_nonneg 3 7) (p.vertex_edge_nonneg 3 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 1 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (1,0,8)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (0,6,8)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (1,6,8) true
    change 0 < sarea (W 1) (W 6) (W 8)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb15 := (Bracket.fact (1,6,8) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (7,0,4) true) := by
    have hout : ¬ InTriangle (W 4) (W 0) (W 7) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 4 (j := 1) (k := 4) (by decide) (by decide)) ((hQ 4).le) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 7 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,1,4)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (1,0,4)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (7,0,4) true
    change 0 < sarea (W 7) (W 0) (W 4)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb16 := (Bracket.fact (7,0,4) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (6,9,8) false) := by
    have hout : ¬ InTriangle (W 8) (W 6) (W 9) (W 0) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hP 3)) (p.vertex_edge_nonneg 3 6) (p.vertex_edge_nonneg 3 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,0,8)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (0,6,8)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (6,9,8) false
    exact h
  let tb17 := (Bracket.fact (6,9,8) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (7,2,4) true) := by
    have hout : ¬ InTriangle (W 4) (W 2) (W 7) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 4 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 4).le) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 2 7 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,1,4)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (1,2,4)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (7,2,4) true
    change 0 < sarea (W 7) (W 2) (W 4)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb18 := (Bracket.fact (7,2,4) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (4,6,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 4) (W 6) (W 8) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 4) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 3)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 4 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,8,0)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (8,4,0)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (4,6,0) false
    exact h
  let tb19 := (Bracket.fact (4,6,0) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (6,9,2) true) := by
    have hout : ¬ InTriangle (W 2) (W 9) (W 6) (W 5) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 1 (j := 1) (k := 5) (by decide) (by decide)) ((hP 1).le) (p.vertex_edge_nonneg 1 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 6 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,5,2)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (5,9,2)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (6,9,2) true
    change 0 < sarea (W 6) (W 9) (W 2)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb20 := (Bracket.fact (6,9,2) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (2,4,6) false) := by
    have hp : InTriangle (W 7) (W 2) (W 4) (W 5) := ⟨Bracket.read_sound (b := (2,4,7)) (sg := true) ht20 (by decide), Bracket.read_sound (b := (4,5,7)) (sg := true) ht20 (by decide), Bracket.read_sound (b := (5,2,7)) (sg := true) ht20 (by decide)⟩
    have hout : ¬ InTriangle (W 6) (W 2) (W 4) (W 5) := by
      intro hq
      have hc := p.two_triangle_cost (i := 1) (j := 4) (k := 5) (by decide) (by decide) (by decide) hq hp
      have hcap := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
            [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((660365013563/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
      change (347/500:ℝ) ≤ sarea (W 2) (W 4) (W 5) at hc
      norm_num [vertices,sixConfig,nConfig] at hc hcap
      linarith only [hc,hcap]
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (5,2,6)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (2,4,6) false
    exact h
  let tb21 := (Bracket.fact (2,4,6) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨areaIndex (4,1,9), false, (469073/1000000)⟩, ⟨areaIndex (4,5,6), false, (236995042373/500000000000)⟩, ⟨areaIndex (4,5,1), false, (469073/1000000)⟩, ⟨areaIndex (3,1,8), false, (10528066589/15625000000)⟩, ⟨areaIndex (3,5,6), false, (95011/200000)⟩, ⟨areaIndex (3,4,1), false, (2156744669/2500000000)⟩, ⟨areaIndex (3,4,5), false, (117467288647/250000000000)⟩, ⟨areaIndex (2,1,9), false, (6165519584197/11000000000000)⟩, ⟨areaIndex (2,1,8), false, (5181117937/6250000000)⟩, ⟨areaIndex (2,5,8), false, (825354613313/1000000000000)⟩, ⟨areaIndex (2,5,1), false, (820435115327/1000000000000)⟩, ⟨areaIndex (2,4,8), false, (31826078883/50000000000)⟩, ⟨areaIndex (2,4,1), false, (1746275779/2000000000)⟩, ⟨areaIndex (2,4,5), false, (660365013563/1000000000000)⟩, ⟨areaIndex (2,3,7), false, (411213/627500)⟩, ⟨areaIndex (2,3,5), false, (37383/50000)⟩, ⟨areaIndex (2,3,4), false, (7950878121/12500000000)⟩, ⟨areaIndex (0,4,5), false, (657759117891/1000000000000)⟩, ⟨areaIndex (0,3,4), false, (815314811/1000000000)⟩, ⟨areaIndex (0,2,4), false, (69/100)⟩, ⟨areaIndex (5,7,9), true, (93/1000)⟩, ⟨areaIndex (5,6,7), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (5,1,6), true, (228601175407/1000000000000)⟩, ⟨areaIndex (4,7,8), true, (93/1000)⟩, ⟨areaIndex (4,6,8), true, (93/1000)⟩, ⟨areaIndex (4,1,9), true, (93/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,8), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,6), true, (279/1000)⟩, ⟨areaIndex (4,5,1), true, (279/1000)⟩, ⟨areaIndex (3,6,8), true, (93/1000)⟩, ⟨areaIndex (3,6,7), true, (93/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,6), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (530052048837/1000000000000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,6), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (530927/1000000)⟩, ⟨areaIndex (2,6,8), true, (93/1000)⟩, ⟨areaIndex (2,6,7), true, (93/1000)⟩, ⟨areaIndex (2,1,9), true, (93/1000)⟩, ⟨areaIndex (2,1,8), true, (279/1000)⟩, ⟨areaIndex (2,1,7), true, (316970569771/1000000000000)⟩, ⟨areaIndex (2,5,1), true, (339634986437/1000000000000)⟩, ⟨areaIndex (2,4,8), true, (279/1000)⟩, ⟨areaIndex (2,4,6), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (530927/1000000)⟩, ⟨areaIndex (2,4,5), true, (279/1000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (2,3,4), true, (279/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,5,7), true, (93/1000)⟩, ⟨areaIndex (0,5,1), true, (93/1000)⟩, ⟨areaIndex (0,4,7), true, (93/1000)⟩, ⟨areaIndex (0,4,5), true, (279/1000)⟩, ⟨areaIndex (0,3,8), true, (279/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,5), true, (530985068067/1000000000000)⟩, ⟨areaIndex (0,2,8), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,5), true, (44276234247/250000000000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (469073/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((469073/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,6) true (236995042373/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 true
              [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), (1,[]), (1,[3, 6])] ((236995042373/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (469073/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((469073/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (10528066589/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((10528066589/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,6) true (95011/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 true
              [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2])] ((95011/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (2156744669/2500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((2156744669/2500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (117467288647/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((117467288647/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (6165519584197/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((6165519584197/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (5181117937/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((5181117937/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (825354613313/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((825354613313/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (820435115327/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((820435115327/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (31826078883/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((31826078883/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (1746275779/2000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((1746275779/2000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (660365013563/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((660365013563/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,7) true (411213/627500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 7 true
              [(1,[2, 9]), (-1,[1, 9])] ((411213/627500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (37383/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((37383/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (7950878121/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((7950878121/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (657759117891/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((657759117891/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (815314811/1000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((815314811/1000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,6) true (228601175407/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-228601175407/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (530052048837/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-530052048837/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (530927/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-530927/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,7) false (316970569771/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
              [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-316970569771/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,5,1) true (339634986437/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-339634986437/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (530927/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-530927/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (530985068067/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-530985068067/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (44276234247/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-44276234247/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,4,1,6,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨4,2,5,1,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨4,2,5,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,5,1,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨5,4,1,6,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C7

namespace C8
def rel : Relation := Relation.six 0 3 2 4 5 6
def clause : Clause := [(rel.index facts false).getD []]
end C8

namespace C9
def rel : Relation := Relation.six 5 7 2 4 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C9

namespace C10
def rel : Relation := Relation.six 6 7 2 4 5 1
def clause : Clause := [(rel.index facts true).getD []]
end C10

namespace C11
def rel : Relation := Relation.six 6 8 0 2 4 1
def clause : Clause := [(rel.index facts true).getD []]
end C11

namespace C12
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C12

namespace C13
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C13

namespace C14
def rel : Relation := Relation.affine (4,5,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C14

namespace C15
def rel : Relation := Relation.supportPent (5,4,8,3,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C15

namespace C16
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C16

namespace C17
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C17

namespace C18
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C18

namespace C19
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C22

namespace C23
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨5,0,4,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C25

namespace C26
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C27

namespace C28
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def rel : Relation := Relation.six 1 7 2 4 5 6
def clause : Clause := [(rel.index facts false).getD []]
end C29

namespace C30
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [(rel.index facts false).getD []]
end C31

namespace C32
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.plucker ⟨3,2,1,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C35

namespace C36
def rel : Relation := Relation.plucker ⟨4,2,5,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C36

namespace C37
def rel : Relation := Relation.six 5 6 3 4 1 8
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C38

namespace C39
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.plucker ⟨2,0,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.plucker ⟨1,0,2,3,5⟩
def clause : Clause := [(rel.index facts false).getD []]
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [(rel.index facts false).getD []]
end C42

namespace C43
def rel : Relation := Relation.plucker ⟨2,0,5,6,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨1,0,4,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C44

namespace C45
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [(rel.index facts false).getD []]
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨1,0,2,4,5⟩
def clause : Clause := [(rel.index facts false).getD []]
end C46

namespace C47
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C47

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel true (by decide) (by decide +kernel),
    equation_clause hs C2.rel true (by decide) (by decide +kernel),
    equation_clause hs C3.rel false (by decide) (by decide +kernel),
    equation_clause hs C4.rel false (by decide) (by decide +kernel),
    equation_clause hs C5.rel false (by decide) (by decide +kernel),
    equation_clause hs C6.rel true (by decide) (by decide +kernel),
    equation_clause hs C7.rel false (by decide) (by decide +kernel),
    equation_clause hs C8.rel false (by decide) (by decide +kernel),
    equation_clause hs C9.rel true (by decide) (by decide +kernel),
    equation_clause hs C10.rel true (by decide) (by decide +kernel),
    equation_clause hs C11.rel true (by decide) (by decide +kernel),
    equation_clause hs C12.rel true (by decide) (by decide +kernel),
    equation_clause hs C13.rel true (by decide) (by decide +kernel),
    equation_clause hs C14.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (5,4,8,3,6) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C16.terms (by simpa [C16.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C17.terms (by
      have h := p.upper_area.1
      norm_num [C17.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C18.terms (by
      have h := p.upper_area.2
      norm_num [C18.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    equation_clause hs C19.rel true (by decide) (by decide +kernel),
    equation_clause hs C20.rel true (by decide) (by decide +kernel),
    equation_clause hs C21.rel true (by decide) (by decide +kernel),
    equation_clause hs C22.rel false (by decide) (by decide +kernel),
    equation_clause hs C23.rel true (by decide) (by decide +kernel),
    equation_clause hs C24.rel true (by decide) (by decide +kernel),
    equation_clause hs C25.rel false (by decide) (by decide +kernel),
    equation_clause hs C26.rel true (by decide) (by decide +kernel),
    equation_clause hs C27.rel false (by decide) (by decide +kernel),
    equation_clause hs C28.rel true (by decide) (by decide +kernel),
    equation_clause hs C29.rel false (by decide) (by decide +kernel),
    equation_clause hs C30.rel true (by decide) (by decide +kernel),
    equation_clause hs C31.rel false (by decide) (by decide +kernel),
    equation_clause hs C32.rel true (by decide) (by decide +kernel),
    equation_clause hs C33.rel true (by decide) (by decide +kernel),
    equation_clause hs C34.rel true (by decide) (by decide +kernel),
    equation_clause hs C35.rel false (by decide) (by decide +kernel),
    equation_clause hs C36.rel false (by decide) (by decide +kernel),
    equation_clause hs C37.rel true (by decide) (by decide +kernel),
    equation_clause hs C38.rel false (by decide) (by decide +kernel),
    equation_clause hs C39.rel true (by decide) (by decide +kernel),
    equation_clause hs C40.rel true (by decide) (by decide +kernel),
    equation_clause hs C41.rel false (by decide) (by decide +kernel),
    equation_clause hs C42.rel false (by decide) (by decide +kernel),
    equation_clause hs C43.rel false (by decide) (by decide +kernel),
    equation_clause hs C44.rel false (by decide) (by decide +kernel),
    equation_clause hs C45.rel false (by decide) (by decide +kernel),
    equation_clause hs C46.rel false (by decide) (by decide +kernel),
    equation_clause hs C47.rel true (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [5, 38, 34], ⟨areaIndex (4,1,6), false, (338349/500000)⟩⟩, ⟨.polynomial 1, [3, 30, 28], ⟨areaIndex (5,1,7), false, (283073/1000000)⟩⟩, ⟨.polynomial 2, [50, 42, 49, 45, 13], ⟨areaIndex (2,1,6), true, (23667/200000)⟩⟩, ⟨.polynomial 3, [51, 33, 50, 34, 16], ⟨areaIndex (4,1,6), true, (52721/200000)⟩⟩, ⟨.polynomial 4, [53, 31, 52, 33, 6], ⟨areaIndex (2,4,7), true, (80289/500000)⟩⟩, ⟨.polynomial 5, [35, 32, 34, 1, 7], ⟨areaIndex (4,6,7), true, (53789/500000)⟩⟩, ⟨.polynomial 6, [37, 27, 35, 29, 7], ⟨areaIndex (5,1,7), true, (49797/500000)⟩⟩, ⟨.polynomial 7, [71, 33, 61, 55, 14], ⟨areaIndex (0,4,1), true, (103523/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (0,4,1), true, (103523/1000000)⟩, ⟨areaIndex (5,1,7), true, (49797/500000)⟩, ⟨areaIndex (4,6,7), true, (53789/500000)⟩, ⟨areaIndex (2,4,7), true, (80289/500000)⟩, ⟨areaIndex (4,1,6), true, (52721/200000)⟩, ⟨areaIndex (2,1,6), true, (23667/200000)⟩, ⟨areaIndex (5,1,7), false, (283073/1000000)⟩, ⟨areaIndex (4,1,6), false, (338349/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [57, 68, 38, 74, 55, 69, 26], ⟨areaIndex (2,5,6), true, (15527/125000)⟩⟩, ⟨.polynomial 9, [57, 30, 6, 38, 56, 2, 8], ⟨areaIndex (2,5,7), true, (25729/250000)⟩⟩, ⟨.polynomial 10, [41, 51, 55, 4, 58, 31, 23], ⟨areaIndex (1,6,7), true, (169391/1000000)⟩⟩, ⟨.polynomial 11, [59, 64, 3, 51, 75, 36, 30], ⟨areaIndex (1,6,8), true, (98047/1000000)⟩⟩, ⟨.polynomial 12, [7, 2, 41], ⟨areaIndex (2,4,5), true, (178247/500000)⟩⟩, ⟨.polynomial 13, [42, 40, 6], ⟨areaIndex (4,5,1), true, (142797/500000)⟩⟩, ⟨.polynomial 14, [43, 8, 35], ⟨areaIndex (4,5,6), true, (146789/500000)⟩⟩, ⟨.polynomial 15, [0, 19], ⟨areaIndex (3,4,5), true, (157247/1000000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (3,4,5), true, (157247/1000000)⟩, ⟨areaIndex (4,5,6), true, (146789/500000)⟩, ⟨areaIndex (4,5,1), true, (142797/500000)⟩, ⟨areaIndex (2,4,5), true, (178247/500000)⟩, ⟨areaIndex (1,6,8), true, (98047/1000000)⟩, ⟨areaIndex (1,6,7), true, (169391/1000000)⟩, ⟨areaIndex (2,5,7), true, (25729/250000)⟩, ⟨areaIndex (2,5,6), true, (15527/125000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [68], ⟨areaIndex (2,3,1), true, (279/1000)⟩⟩, ⟨.polynomial 17, [3], ⟨areaIndex (3,4,1), false, (357203/500000)⟩⟩, ⟨.polynomial 18, [2], ⟨areaIndex (3,5,1), false, (842753/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [36, 48, 74, 76, 82, 66, 10], ⟨areaIndex (2,6,7), true, (97413/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [36, 58, 67, 71, 85, 81, 78], ⟨areaIndex (0,5,6), true, (243743/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [37, 59, 68, 72, 66, 57, 7], ⟨areaIndex (5,1,6), true, (329237/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [36, 55, 2, 73, 68, 59, 46], ⟨areaIndex (4,6,8), true, (29849/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 2,3, true⟩, [36, 52, 13, 18, 39, 38], ⟨areaIndex (2,3,7), false, (39061/62500)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (2,3,7), false, (39061/62500)⟩, ⟨areaIndex (4,6,8), true, (29849/250000)⟩, ⟨areaIndex (5,1,6), true, (329237/1000000)⟩, ⟨areaIndex (0,5,6), true, (243743/1000000)⟩, ⟨areaIndex (2,6,7), true, (97413/1000000)⟩, ⟨areaIndex (3,5,1), false, (842753/1000000)⟩, ⟨areaIndex (3,4,1), false, (357203/500000)⟩, ⟨areaIndex (2,3,1), true, (279/1000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 3,1, false⟩, [37, 53, 14, 19, 7, 6, 5], ⟨areaIndex (3,1,7), false, (664773/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [7, 21, 59, 63, 9, 6], ⟨areaIndex (3,5,6), false, (100403/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [8, 22, 60, 64, 32, 28], ⟨areaIndex (4,5,6), false, (408599/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [2, 16, 60, 61, 9, 54], ⟨areaIndex (4,1,6), false, (501509/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 0,2, false⟩, [31, 16, 60, 62, 94, 92, 90], ⟨areaIndex (0,2,6), true, (7417/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [31, 22, 56, 58, 16, 77], ⟨areaIndex (2,4,7), true, (175943/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, false⟩, [32, 23, 57, 59, 42, 40], ⟨areaIndex (2,1,7), false, (344789/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [33, 24, 58, 60, 15, 70], ⟨areaIndex (3,4,7), true, (136439/1000000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (3,4,7), true, (136439/1000000)⟩, ⟨areaIndex (2,1,7), false, (344789/500000)⟩, ⟨areaIndex (2,4,7), true, (175943/1000000)⟩, ⟨areaIndex (0,2,6), true, (7417/62500)⟩, ⟨areaIndex (4,1,6), false, (501509/1000000)⟩, ⟨areaIndex (4,5,6), false, (408599/1000000)⟩, ⟨areaIndex (3,5,6), false, (100403/250000)⟩, ⟨areaIndex (3,1,7), false, (664773/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,1, false⟩, [34, 25, 59, 61, 14, 13], ⟨areaIndex (3,1,7), false, (20263/31250)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,6, true⟩, [35, 26, 60, 62, 18, 29], ⟨areaIndex (4,6,7), true, (27617/250000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,5, true⟩, [7, 55, 0, 63, 92, 13], ⟨areaIndex (0,5,7), true, (118979/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,5, true⟩, [8, 56, 1, 64, 22, 26], ⟨areaIndex (2,5,7), true, (27353/250000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 5,1, false⟩, [9, 57, 2, 65, 22, 14], ⟨areaIndex (5,1,7), true, (139939/1000000)⟩⟩, ⟨.polynomial 19, [8, 90, 77], ⟨areaIndex (0,2,8), true, (9521/31250)⟩⟩, ⟨.polynomial 20, [95, 3, 67], ⟨areaIndex (0,4,5), true, (304979/1000000)⟩⟩, ⟨.polynomial 21, [9, 3, 68], ⟨areaIndex (2,4,5), true, (75671/200000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (2,4,5), true, (75671/200000)⟩, ⟨areaIndex (0,4,5), true, (304979/1000000)⟩, ⟨areaIndex (0,2,8), true, (9521/31250)⟩, ⟨areaIndex (5,1,7), true, (139939/1000000)⟩, ⟨areaIndex (2,5,7), true, (27353/250000)⟩, ⟨areaIndex (0,5,7), true, (118979/1000000)⟩, ⟨areaIndex (4,6,7), true, (27617/250000)⟩, ⟨areaIndex (3,1,7), false, (20263/31250)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 22, [87, 80, 17], ⟨areaIndex (2,4,8), true, (76349/250000)⟩⟩, ⟨.polynomial 1, [70, 68, 4], ⟨areaIndex (4,5,1), true, (325939/1000000)⟩⟩, ⟨.polynomial 23, [71, 8, 63], ⟨areaIndex (4,5,6), true, (74117/250000)⟩⟩, ⟨.polynomial 24, [82, 76, 11, 77, 10], ⟨areaIndex (3,4,6), true, (95717/1000000)⟩⟩, ⟨.polynomial 3, [92, 1, 91, 2, 57], ⟨areaIndex (4,1,6), true, (284259/1000000)⟩⟩, ⟨.polynomial 4, [5, 72, 93, 74, 47], ⟨areaIndex (2,4,7), true, (180277/1000000)⟩⟩, ⟨.polynomial 5, [3, 73, 75, 1, 48], ⟨areaIndex (4,6,7), true, (1799/15625)⟩⟩, ⟨.polynomial 25, [8, 68, 26, 76, 20], ⟨areaIndex (0,5,7), true, (31223/250000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (0,5,7), true, (31223/250000)⟩, ⟨areaIndex (4,6,7), true, (1799/15625)⟩, ⟨areaIndex (2,4,7), true, (180277/1000000)⟩, ⟨areaIndex (4,1,6), true, (284259/1000000)⟩, ⟨areaIndex (3,4,6), true, (95717/1000000)⟩, ⟨areaIndex (4,5,6), true, (74117/250000)⟩, ⟨areaIndex (4,5,1), true, (325939/1000000)⟩, ⟨areaIndex (2,4,8), true, (76349/250000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 6, [6, 69, 77, 26, 21], ⟨areaIndex (5,1,7), true, (74561/500000)⟩⟩, ⟨.polynomial 26, [32, 4, 97, 83, 31], ⟨areaIndex (2,1,6), true, (180127/1000000)⟩⟩, ⟨.polynomial 27, [98, 72, 92, 8, 60], ⟨areaIndex (4,1,9), true, (97129/1000000)⟩⟩, ⟨.polynomial 28, [11, 85, 8, 34, 98, 87, 33], ⟨areaIndex (2,5,6), true, (46807/200000)⟩⟩, ⟨.polynomial 9, [100, 73, 2, 81, 99, 3, 24], ⟨areaIndex (2,5,7), true, (159511/1000000)⟩⟩, ⟨.polynomial 29, [10, 97, 1, 80, 100, 4, 66], ⟨areaIndex (1,6,7), true, (196263/1000000)⟩⟩, ⟨.polynomial 11, [102, 107, 46, 94, 118, 31, 73], ⟨areaIndex (1,6,8), true, (20321/200000)⟩⟩, ⟨.polynomial 30, [106, 102, 11], ⟨areaIndex (2,3,4), true, (281717/1000000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (2,3,4), true, (281717/1000000)⟩, ⟨areaIndex (1,6,8), true, (20321/200000)⟩, ⟨areaIndex (1,6,7), true, (196263/1000000)⟩, ⟨areaIndex (2,5,7), true, (159511/1000000)⟩, ⟨areaIndex (2,5,6), true, (46807/200000)⟩, ⟨areaIndex (4,1,9), true, (97129/1000000)⟩, ⟨areaIndex (2,1,6), true, (180127/1000000)⟩, ⟨areaIndex (5,1,7), true, (74561/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 12, [10, 3, 85], ⟨areaIndex (2,4,5), true, (108197/250000)⟩⟩, ⟨.polynomial 31, [4, 26, 55], ⟨areaIndex (2,5,1), false, (40657/50000)⟩⟩, ⟨.polynomial 32, [92, 90, 3], ⟨areaIndex (3,1,8), true, (57521/200000)⟩⟩, ⟨.polynomial 13, [88, 86, 10], ⟨areaIndex (4,5,1), true, (167561/500000)⟩⟩, ⟨.polynomial 14, [89, 13, 81], ⟨areaIndex (4,5,6), true, (18821/62500)⟩⟩, ⟨.polynomial 15, [0, 35], ⟨areaIndex (3,4,5), true, (36583/200000)⟩⟩, ⟨.polynomial 16, [6], ⟨areaIndex (2,3,1), true, (281717/1000000)⟩⟩, ⟨.polynomial 17, [3], ⟨areaIndex (3,4,1), false, (332439/500000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (3,4,1), false, (332439/500000)⟩, ⟨areaIndex (2,3,1), true, (281717/1000000)⟩, ⟨areaIndex (3,4,5), true, (36583/200000)⟩, ⟨areaIndex (4,5,6), true, (18821/62500)⟩, ⟨areaIndex (4,5,1), true, (167561/500000)⟩, ⟨areaIndex (3,1,8), true, (57521/200000)⟩, ⟨areaIndex (2,5,1), false, (40657/50000)⟩, ⟨areaIndex (2,4,5), true, (108197/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 18, [2], ⟨areaIndex (3,5,1), false, (163417/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [82, 94, 17, 122, 36, 112, 13], ⟨areaIndex (2,6,7), true, (11657/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [82, 22, 113, 117, 111, 102, 6], ⟨areaIndex (5,1,6), true, (364301/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [43, 100, 1, 118, 26, 104, 91], ⟨areaIndex (4,6,8), true, (24921/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 2,3, true⟩, [81, 97, 15, 22, 84, 83], ⟨areaIndex (2,3,7), false, (153853/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,1, false⟩, [82, 98, 16, 23, 6, 5, 4], ⟨areaIndex (3,1,7), false, (312787/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [6, 25, 104, 26, 7, 118], ⟨areaIndex (2,1,6), true, (194707/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [7, 26, 105, 27, 9, 6], ⟨areaIndex (3,5,6), false, (327877/1000000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (3,5,6), false, (327877/1000000)⟩, ⟨areaIndex (2,1,6), true, (194707/1000000)⟩, ⟨areaIndex (3,1,7), false, (312787/500000)⟩, ⟨areaIndex (2,3,7), false, (153853/250000)⟩, ⟨areaIndex (4,6,8), true, (24921/200000)⟩, ⟨areaIndex (5,1,6), true, (364301/1000000)⟩, ⟨areaIndex (2,6,7), true, (11657/100000)⟩, ⟨areaIndex (3,5,1), false, (163417/200000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [8, 27, 106, 28, 78, 74], ⟨areaIndex (4,5,6), false, (6313/15625)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [3, 19, 106, 107, 9, 100], ⟨areaIndex (4,1,6), false, (453367/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 0,2, false⟩, [77, 19, 106, 108, 140, 138, 36], ⟨areaIndex (0,2,6), true, (24443/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [77, 26, 102, 104, 18, 123], ⟨areaIndex (2,4,7), true, (191069/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, false⟩, [78, 27, 103, 105, 88, 18], ⟨areaIndex (2,1,7), false, (172033/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [79, 28, 104, 106, 124, 25, 6], ⟨areaIndex (2,6,7), true, (70563/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [80, 29, 105, 107, 16, 117], ⟨areaIndex (3,4,7), true, (17691/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, false⟩, [81, 30, 106, 108, 15, 14], ⟨areaIndex (3,1,7), false, (6067/10000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (3,1,7), false, (6067/10000)⟩, ⟨areaIndex (3,4,7), true, (17691/125000)⟩, ⟨areaIndex (2,6,7), true, (70563/500000)⟩, ⟨areaIndex (2,1,7), false, (172033/250000)⟩, ⟨areaIndex (2,4,7), true, (191069/1000000)⟩, ⟨areaIndex (0,2,6), true, (24443/200000)⟩, ⟨areaIndex (4,1,6), false, (453367/1000000)⟩, ⟨areaIndex (4,5,6), false, (6313/15625)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 4,6, true⟩, [82, 31, 107, 109, 19, 35], ⟨areaIndex (4,6,7), true, (58031/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 5,1, false⟩, [8, 102, 0, 110, 21, 14], ⟨areaIndex (5,1,7), true, (160993/1000000)⟩⟩, ⟨.polynomial 19, [7, 135, 122], ⟨areaIndex (0,2,8), true, (61643/200000)⟩⟩, ⟨.polynomial 33, [134, 5, 116], ⟨areaIndex (2,3,7), true, (163563/500000)⟩⟩, ⟨.polynomial 21, [8, 31, 113], ⟨areaIndex (2,4,5), true, (22179/50000)⟩⟩, ⟨.polynomial 22, [132, 125, 17], ⟨areaIndex (2,4,8), true, (62121/200000)⟩⟩, ⟨.polynomial 34, [121, 120, 19], ⟨areaIndex (3,5,1), true, (550301/1000000)⟩⟩, ⟨.polynomial 1, [116, 114, 5], ⟨areaIndex (4,5,1), true, (346993/1000000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (4,5,1), true, (346993/1000000)⟩, ⟨areaIndex (3,5,1), true, (550301/1000000)⟩, ⟨areaIndex (2,4,8), true, (62121/200000)⟩, ⟨areaIndex (2,4,5), true, (22179/50000)⟩, ⟨areaIndex (2,3,7), true, (163563/500000)⟩, ⟨areaIndex (0,2,8), true, (61643/200000)⟩, ⟨areaIndex (5,1,7), true, (160993/1000000)⟩, ⟨areaIndex (4,6,7), true, (58031/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 23, [117, 7, 109], ⟨areaIndex (4,5,6), true, (151031/500000)⟩⟩, ⟨.polynomial 35, [26, 122, 5, 123, 9], ⟨areaIndex (2,3,6), true, (5833/62500)⟩⟩, ⟨.polynomial 24, [129, 123, 11, 124, 10], ⟨areaIndex (3,4,6), true, (103079/1000000)⟩⟩, ⟨.polynomial 3, [139, 2, 138, 3, 104], ⟨areaIndex (4,1,6), true, (145861/500000)⟩⟩, ⟨.polynomial 4, [7, 119, 140, 121, 94], ⟨areaIndex (2,4,7), true, (193209/1000000)⟩⟩, ⟨.polynomial 36, [141, 121, 7, 5, 106], ⟨areaIndex (4,1,8), true, (11899/50000)⟩⟩, ⟨.polynomial 5, [5, 121, 123, 2, 96], ⟨areaIndex (4,6,7), true, (4709/40000)⟩⟩, ⟨.polynomial 6, [7, 116, 124, 28, 22], ⟨areaIndex (5,1,7), true, (6549/40000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (5,1,7), true, (6549/40000)⟩, ⟨areaIndex (4,6,7), true, (4709/40000)⟩, ⟨areaIndex (4,1,8), true, (11899/50000)⟩, ⟨areaIndex (2,4,7), true, (193209/1000000)⟩, ⟨areaIndex (4,1,6), true, (145861/500000)⟩, ⟨areaIndex (3,4,6), true, (103079/1000000)⟩, ⟨areaIndex (2,3,6), true, (5833/62500)⟩, ⟨areaIndex (4,5,6), true, (151031/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 7, [160, 45, 150, 144, 103], ⟨areaIndex (0,4,1), true, (6513/62500)⟩⟩, ⟨.polynomial 26, [34, 5, 145, 131, 33], ⟨areaIndex (2,1,6), true, (197869/1000000)⟩⟩, ⟨.polynomial 28, [13, 132, 9, 35, 145, 11, 34], ⟨areaIndex (2,5,6), true, (133503/500000)⟩⟩, ⟨.polynomial 37, [5, 134, 40, 10, 136, 32, 35], ⟨areaIndex (5,6,8), true, (107453/500000)⟩⟩, ⟨.polynomial 9, [148, 121, 2, 129, 147, 4, 26], ⟨areaIndex (2,5,7), true, (45771/250000)⟩⟩, ⟨.polynomial 10, [13, 23, 146, 6, 149, 122, 114], ⟨areaIndex (1,6,7), true, (104737/500000)⟩⟩, ⟨.polynomial 11, [150, 155, 5, 142, 166, 34, 121], ⟨areaIndex (1,6,8), true, (102399/1000000)⟩⟩, ⟨.polynomial 30, [13, 150, 12], ⟨areaIndex (2,3,4), true, (289407/1000000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (2,3,4), true, (289407/1000000)⟩, ⟨areaIndex (1,6,8), true, (102399/1000000)⟩, ⟨areaIndex (1,6,7), true, (104737/500000)⟩, ⟨areaIndex (2,5,7), true, (45771/250000)⟩, ⟨areaIndex (5,6,8), true, (107453/500000)⟩, ⟨areaIndex (2,5,6), true, (133503/500000)⟩, ⟨areaIndex (2,1,6), true, (197869/1000000)⟩, ⟨areaIndex (0,4,1), true, (6513/62500)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 38, [14, 26, 137], ⟨areaIndex (2,3,7), true, (163727/500000)⟩⟩, ⟨.polynomial 12, [12, 4, 134], ⟨areaIndex (2,4,5), true, (469293/1000000)⟩⟩, ⟨.polynomial 31, [5, 29, 104], ⟨areaIndex (2,5,1), false, (788121/1000000)⟩⟩, ⟨.polynomial 39, [8, 147, 7], ⟨areaIndex (2,5,8), true, (8983/15625)⟩⟩, ⟨.polynomial 32, [142, 140, 5], ⟨areaIndex (3,1,8), true, (288399/1000000)⟩⟩, ⟨.polynomial 13, [138, 136, 13], ⟨areaIndex (4,5,1), true, (13989/40000)⟩⟩, ⟨.polynomial 14, [139, 15, 131], ⟨areaIndex (4,5,6), true, (12149/40000)⟩⟩, ⟨.polynomial 15, [0, 39], ⟨areaIndex (3,4,5), true, (206379/1000000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (3,4,5), true, (206379/1000000)⟩, ⟨areaIndex (4,5,6), true, (12149/40000)⟩, ⟨areaIndex (4,5,1), true, (13989/40000)⟩, ⟨areaIndex (3,1,8), true, (288399/1000000)⟩, ⟨areaIndex (2,5,8), true, (8983/15625)⟩, ⟨areaIndex (2,5,1), false, (788121/1000000)⟩, ⟨areaIndex (2,4,5), true, (469293/1000000)⟩, ⟨areaIndex (2,3,7), true, (163727/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 16, [8], ⟨areaIndex (2,3,1), true, (289407/1000000)⟩⟩, ⟨.polynomial 17, [3], ⟨areaIndex (3,4,1), false, (26011/40000)⟩⟩, ⟨.polynomial 18, [2], ⟨areaIndex (3,5,1), false, (793621/1000000)⟩⟩, ⟨.polynomial 18, [28], ⟨areaIndex (3,4,5), false, (449699/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [132, 25, 163, 26, 161, 29, 6], ⟨areaIndex (5,1,6), true, (92979/250000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [48, 150, 39, 27, 31, 154, 141], ⟨areaIndex (4,6,8), true, (31471/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 2,3, true⟩, [131, 147, 17, 25, 134, 133], ⟨areaIndex (2,3,7), false, (611429/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,1, false⟩, [132, 148, 18, 26, 6, 5, 4], ⟨areaIndex (3,1,7), false, (120271/200000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (3,1,7), false, (120271/200000)⟩, ⟨areaIndex (2,3,7), false, (611429/1000000)⟩, ⟨areaIndex (4,6,8), true, (31471/250000)⟩, ⟨areaIndex (5,1,6), true, (92979/250000)⟩, ⟨areaIndex (3,4,5), false, (449699/1000000)⟩, ⟨areaIndex (3,5,1), false, (793621/1000000)⟩, ⟨areaIndex (3,4,1), false, (26011/40000)⟩, ⟨areaIndex (2,3,1), true, (289407/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [6, 28, 154, 29, 7, 168], ⟨areaIndex (2,1,6), true, (205763/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [7, 29, 155, 30, 9, 6], ⟨areaIndex (3,5,6), false, (18411/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [8, 30, 156, 31, 6, 124], ⟨areaIndex (4,5,6), false, (393297/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [3, 21, 156, 157, 10, 18], ⟨areaIndex (2,3,6), true, (47699/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [4, 22, 157, 158, 10, 151], ⟨areaIndex (4,1,6), false, (217381/500000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 0,2, false⟩, [128, 22, 157, 159, 191, 189, 42], ⟨areaIndex (0,2,6), true, (7669/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [128, 30, 153, 155, 20, 174], ⟨areaIndex (2,4,7), true, (198307/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, false⟩, [129, 31, 154, 156, 139, 20], ⟨areaIndex (2,1,7), false, (683171/1000000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (2,1,7), false, (683171/1000000)⟩, ⟨areaIndex (2,4,7), true, (198307/1000000)⟩, ⟨areaIndex (0,2,6), true, (7669/62500)⟩, ⟨areaIndex (4,1,6), false, (217381/500000)⟩, ⟨areaIndex (2,3,6), true, (47699/500000)⟩, ⟨areaIndex (4,5,6), false, (393297/1000000)⟩, ⟨areaIndex (3,5,6), false, (18411/62500)⟩, ⟨areaIndex (2,1,6), true, (205763/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [130, 32, 155, 157, 175, 29, 7], ⟨areaIndex (2,6,7), true, (29971/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [131, 33, 156, 158, 17, 168], ⟨areaIndex (3,4,7), true, (7309/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, false⟩, [132, 34, 157, 159, 16, 15], ⟨areaIndex (3,1,7), false, (293121/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,6, true⟩, [133, 35, 158, 160, 20, 39], ⟨areaIndex (4,6,7), true, (23611/200000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 5,1, false⟩, [9, 153, 0, 161, 22, 15], ⟨areaIndex (5,1,7), true, (170641/1000000)⟩⟩, ⟨.polynomial 19, [7, 186, 173], ⟨areaIndex (0,2,8), true, (9647/31250)⟩⟩, ⟨.polynomial 33, [10, 5, 167], ⟨areaIndex (2,3,7), true, (338253/1000000)⟩⟩, ⟨.polynomial 21, [8, 34, 164], ⟨areaIndex (2,4,5), true, (474391/1000000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (2,4,5), true, (474391/1000000)⟩, ⟨areaIndex (2,3,7), true, (338253/1000000)⟩, ⟨areaIndex (0,2,8), true, (9647/31250)⟩, ⟨areaIndex (5,1,7), true, (170641/1000000)⟩, ⟨areaIndex (4,6,7), true, (23611/200000)⟩, ⟨areaIndex (3,1,7), false, (293121/500000)⟩, ⟨areaIndex (3,4,7), true, (7309/50000)⟩, ⟨areaIndex (2,6,7), true, (29971/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 22, [183, 176, 18], ⟨areaIndex (2,4,8), true, (77971/250000)⟩⟩, ⟨.polynomial 34, [172, 171, 20], ⟨areaIndex (3,5,1), true, (139479/250000)⟩⟩, ⟨.polynomial 1, [167, 165, 5], ⟨areaIndex (4,5,1), true, (356641/1000000)⟩⟩, ⟨.polynomial 23, [168, 7, 160], ⟨areaIndex (4,5,6), true, (60811/200000)⟩⟩, ⟨.polynomial 40, [204, 32, 6, 185, 148], ⟨areaIndex (0,2,5), true, (95487/500000)⟩⟩, ⟨.polynomial 35, [28, 174, 6, 175, 10], ⟨areaIndex (2,3,6), true, (9957/100000)⟩⟩, ⟨.polynomial 24, [181, 175, 12, 176, 11], ⟨areaIndex (3,4,6), true, (53707/500000)⟩⟩, ⟨.polynomial 3, [191, 3, 190, 4, 156], ⟨areaIndex (4,1,6), true, (294683/1000000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (4,1,6), true, (294683/1000000)⟩, ⟨areaIndex (3,4,6), true, (53707/500000)⟩, ⟨areaIndex (2,3,6), true, (9957/100000)⟩, ⟨areaIndex (0,2,5), true, (95487/500000)⟩, ⟨areaIndex (4,5,6), true, (60811/200000)⟩, ⟨areaIndex (4,5,1), true, (356641/1000000)⟩, ⟨areaIndex (3,5,1), true, (139479/250000)⟩, ⟨areaIndex (2,4,8), true, (77971/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 3, [157, 19, 191, 5, 4], ⟨areaIndex (2,4,1), false, (835159/1000000)⟩⟩, ⟨.polynomial 4, [9, 172, 193, 174, 147], ⟨areaIndex (2,4,7), true, (199317/1000000)⟩⟩, ⟨.polynomial 36, [194, 174, 9, 7, 159], ⟨areaIndex (4,1,8), true, (243209/1000000)⟩⟩, ⟨.polynomial 5, [7, 174, 176, 3, 149], ⟨areaIndex (4,6,7), true, (118707/1000000)⟩⟩, ⟨.polynomial 6, [9, 169, 177, 31, 25], ⟨areaIndex (5,1,7), true, (43069/250000)⟩⟩, ⟨.polynomial 41, [213, 11, 205, 36, 42], ⟨areaIndex (0,3,1), true, (19997/200000)⟩⟩, ⟨.polynomial 42, [0, 11, 206, 189, 35], ⟨areaIndex (0,4,1), true, (26787/250000)⟩⟩, ⟨.polynomial 26, [38, 7, 199, 185, 37], ⟨areaIndex (2,1,6), true, (5177/25000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (2,1,6), true, (5177/25000)⟩, ⟨areaIndex (0,4,1), true, (26787/250000)⟩, ⟨areaIndex (0,3,1), true, (19997/200000)⟩, ⟨areaIndex (5,1,7), true, (43069/250000)⟩, ⟨areaIndex (4,6,7), true, (118707/1000000)⟩, ⟨areaIndex (4,1,8), true, (243209/1000000)⟩, ⟨areaIndex (2,4,7), true, (199317/1000000)⟩, ⟨areaIndex (2,4,1), false, (835159/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 28, [16, 186, 12, 39, 199, 14, 38], ⟨areaIndex (2,5,6), true, (282957/1000000)⟩⟩, ⟨.polynomial 37, [6, 188, 44, 13, 190, 36, 39], ⟨areaIndex (5,6,8), true, (111411/500000)⟩⟩, ⟨.polynomial 9, [202, 175, 2, 183, 201, 5, 29], ⟨areaIndex (2,5,7), true, (97359/500000)⟩⟩, ⟨.polynomial 10, [16, 26, 200, 7, 203, 176, 168], ⟨areaIndex (1,6,7), true, (43351/200000)⟩⟩, ⟨.polynomial 11, [204, 209, 5, 196, 220, 38, 175], ⟨areaIndex (1,6,8), true, (12871/125000)⟩⟩, ⟨.polynomial 30, [15, 204, 14], ⟨areaIndex (2,3,4), true, (18749/62500)⟩⟩, ⟨.polynomial 38, [16, 29, 191], ⟨areaIndex (2,3,7), true, (13697/40000)⟩⟩, ⟨.polynomial 12, [13, 4, 188], ⟨areaIndex (2,4,5), true, (97407/200000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (2,4,5), true, (97407/200000)⟩, ⟨areaIndex (2,3,7), true, (13697/40000)⟩, ⟨areaIndex (2,3,4), true, (18749/62500)⟩, ⟨areaIndex (1,6,8), true, (12871/125000)⟩, ⟨areaIndex (1,6,7), true, (43351/200000)⟩, ⟨areaIndex (2,5,7), true, (97359/500000)⟩, ⟨areaIndex (5,6,8), true, (111411/500000)⟩, ⟨areaIndex (2,5,6), true, (282957/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 31, [5, 32, 158], ⟨areaIndex (2,5,1), false, (385763/500000)⟩⟩, ⟨.polynomial 39, [8, 201, 7], ⟨areaIndex (2,5,8), true, (598779/1000000)⟩⟩, ⟨.polynomial 32, [196, 194, 5], ⟨areaIndex (3,1,8), true, (36121/125000)⟩⟩, ⟨.polynomial 13, [192, 190, 14], ⟨areaIndex (4,5,1), true, (89569/250000)⟩⟩, ⟨.polynomial 14, [193, 16, 185], ⟨areaIndex (4,5,6), true, (304707/1000000)⟩⟩, ⟨.polynomial 15, [0, 43], ⟨areaIndex (3,4,5), true, (43393/200000)⟩⟩, ⟨.polynomial 16, [8], ⟨areaIndex (2,3,1), true, (18749/62500)⟩⟩, ⟨.polynomial 17, [3], ⟨areaIndex (3,4,1), false, (160431/250000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (3,4,1), false, (160431/250000)⟩, ⟨areaIndex (2,3,1), true, (18749/62500)⟩, ⟨areaIndex (3,4,5), true, (43393/200000)⟩, ⟨areaIndex (4,5,6), true, (304707/1000000)⟩, ⟨areaIndex (4,5,1), true, (89569/250000)⟩, ⟨areaIndex (3,1,8), true, (36121/125000)⟩, ⟨areaIndex (2,5,8), true, (598779/1000000)⟩, ⟨areaIndex (2,5,1), false, (385763/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 18, [2], ⟨areaIndex (3,5,1), false, (156607/200000)⟩⟩, ⟨.polynomial 18, [31], ⟨areaIndex (3,4,5), false, (110521/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [186, 27, 217, 28, 215, 32, 6], ⟨areaIndex (5,1,6), true, (374467/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [52, 204, 42, 29, 34, 208, 195], ⟨areaIndex (4,6,8), true, (31573/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 2,3, true⟩, [185, 201, 17, 26, 188, 187], ⟨areaIndex (2,3,7), false, (609463/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,2, false⟩, [182, 19, 213, 20, 32, 39], ⟨areaIndex (0,2,6), true, (127351/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [6, 30, 208, 31, 7, 222], ⟨areaIndex (2,1,6), true, (214697/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [7, 31, 209, 32, 9, 6], ⟨areaIndex (3,5,6), false, (13927/50000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (3,5,6), false, (13927/50000)⟩, ⟨areaIndex (2,1,6), true, (214697/1000000)⟩, ⟨areaIndex (0,2,6), true, (127351/1000000)⟩, ⟨areaIndex (2,3,7), false, (609463/1000000)⟩, ⟨areaIndex (4,6,8), true, (31573/250000)⟩, ⟨areaIndex (5,1,6), true, (374467/1000000)⟩, ⟨areaIndex (3,4,5), false, (110521/250000)⟩, ⟨areaIndex (3,5,1), false, (156607/200000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [8, 32, 210, 33, 6, 178], ⟨areaIndex (4,5,6), false, (388701/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [46, 21, 210, 211, 10, 18], ⟨areaIndex (2,3,6), true, (10191/100000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [47, 22, 211, 212, 10, 205], ⟨areaIndex (4,1,6), false, (52921/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [181, 30, 206, 208, 19, 227], ⟨areaIndex (2,4,7), true, (6307/31250)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, false⟩, [182, 31, 207, 209, 35, 19], ⟨areaIndex (2,1,7), false, (328481/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [183, 32, 208, 210, 228, 28, 6], ⟨areaIndex (2,6,7), true, (154789/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [184, 33, 209, 211, 16, 221], ⟨areaIndex (3,4,7), true, (148279/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, false⟩, [185, 34, 210, 212, 15, 14], ⟨areaIndex (3,1,7), false, (575889/1000000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (3,1,7), false, (575889/1000000)⟩, ⟨areaIndex (3,4,7), true, (148279/1000000)⟩, ⟨areaIndex (2,6,7), true, (154789/1000000)⟩, ⟨areaIndex (2,1,7), false, (328481/500000)⟩, ⟨areaIndex (2,4,7), true, (6307/31250)⟩, ⟨areaIndex (4,1,6), false, (52921/125000)⟩, ⟨areaIndex (2,3,6), true, (10191/100000)⟩, ⟨areaIndex (4,5,6), false, (388701/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 4,6, true⟩, [186, 35, 211, 213, 19, 40], ⟨areaIndex (4,6,7), true, (118837/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 5,1, false⟩, [8, 206, 0, 214, 21, 14], ⟨areaIndex (5,1,7), true, (87657/500000)⟩⟩, ⟨.polynomial 19, [12, 239, 226], ⟨areaIndex (0,2,8), true, (313351/1000000)⟩⟩, ⟨.polynomial 33, [9, 5, 220], ⟨areaIndex (2,3,7), true, (349699/1000000)⟩⟩, ⟨.polynomial 21, [8, 33, 217], ⟨areaIndex (2,4,5), true, (244771/500000)⟩⟩, ⟨.polynomial 22, [236, 229, 17], ⟨areaIndex (2,4,8), true, (78073/250000)⟩⟩, ⟨.polynomial 34, [225, 224, 19], ⟨areaIndex (3,5,1), true, (560467/1000000)⟩⟩, ⟨.polynomial 1, [220, 218, 5], ⟨areaIndex (4,5,1), true, (180657/500000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (4,5,1), true, (180657/500000)⟩, ⟨areaIndex (3,5,1), true, (560467/1000000)⟩, ⟨areaIndex (2,4,8), true, (78073/250000)⟩, ⟨areaIndex (2,4,5), true, (244771/500000)⟩, ⟨areaIndex (2,3,7), true, (349699/1000000)⟩, ⟨areaIndex (0,2,8), true, (313351/1000000)⟩, ⟨areaIndex (5,1,7), true, (87657/500000)⟩, ⟨areaIndex (4,6,7), true, (118837/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 23, [221, 7, 213], ⟨areaIndex (4,5,6), true, (304837/1000000)⟩⟩, ⟨.polynomial 40, [257, 31, 6, 238, 201], ⟨areaIndex (0,2,5), true, (39111/200000)⟩⟩, ⟨.polynomial 43, [0, 234, 7, 41, 203], ⟨areaIndex (0,2,6), true, (129461/1000000)⟩⟩, ⟨.polynomial 35, [28, 228, 7, 229, 11], ⟨areaIndex (2,3,6), true, (26229/250000)⟩⟩, ⟨.polynomial 24, [235, 229, 13, 230, 12], ⟨areaIndex (3,4,6), true, (27421/250000)⟩⟩, ⟨.polynomial 3, [245, 4, 244, 5, 210], ⟨areaIndex (4,1,6), true, (29597/100000)⟩⟩, ⟨.polynomial 3, [211, 19, 245, 6, 5], ⟨areaIndex (2,4,1), false, (201727/250000)⟩⟩, ⟨.polynomial 4, [10, 226, 247, 228, 201], ⟨areaIndex (2,4,7), true, (202321/1000000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (2,4,7), true, (202321/1000000)⟩, ⟨areaIndex (2,4,1), false, (201727/250000)⟩, ⟨areaIndex (4,1,6), true, (29597/100000)⟩, ⟨areaIndex (3,4,6), true, (27421/250000)⟩, ⟨areaIndex (2,3,6), true, (26229/250000)⟩, ⟨areaIndex (0,2,6), true, (129461/1000000)⟩, ⟨areaIndex (0,2,5), true, (39111/200000)⟩, ⟨areaIndex (4,5,6), true, (304837/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 36, [248, 228, 10, 8, 213], ⟨areaIndex (4,1,8), true, (245639/1000000)⟩⟩, ⟨.polynomial 5, [8, 228, 230, 3, 203], ⟨areaIndex (4,6,7), true, (59559/500000)⟩⟩, ⟨.polynomial 6, [10, 223, 231, 31, 25], ⟨areaIndex (5,1,7), true, (176041/1000000)⟩⟩, ⟨.polynomial 41, [267, 12, 259, 36, 42], ⟨areaIndex (0,3,1), true, (103719/1000000)⟩⟩, ⟨.polynomial 42, [0, 12, 260, 243, 35], ⟨areaIndex (0,4,1), true, (27729/250000)⟩⟩, ⟨.polynomial 44, [0, 227, 259, 13, 205], ⟨areaIndex (0,5,1), true, (749/8000)⟩⟩, ⟨.polynomial 26, [39, 8, 254, 240, 38], ⟨areaIndex (2,1,6), true, (107649/500000)⟩⟩, ⟨.polynomial 28, [18, 241, 14, 40, 254, 16, 39], ⟨areaIndex (2,5,6), true, (29467/100000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (2,5,6), true, (29467/100000)⟩, ⟨areaIndex (2,1,6), true, (107649/500000)⟩, ⟨areaIndex (0,5,1), true, (749/8000)⟩, ⟨areaIndex (0,4,1), true, (27729/250000)⟩, ⟨areaIndex (0,3,1), true, (103719/1000000)⟩, ⟨areaIndex (5,1,7), true, (176041/1000000)⟩, ⟨areaIndex (4,6,7), true, (59559/500000)⟩, ⟨areaIndex (4,1,8), true, (245639/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 37, [7, 243, 45, 15, 245, 37, 40], ⟨areaIndex (5,6,8), true, (45427/200000)⟩⟩, ⟨.polynomial 9, [257, 230, 2, 238, 256, 6, 30], ⟨areaIndex (2,5,7), true, (202591/1000000)⟩⟩, ⟨.polynomial 10, [18, 28, 255, 8, 258, 231, 223], ⟨areaIndex (1,6,7), true, (110363/500000)⟩⟩, ⟨.polynomial 11, [259, 264, 6, 251, 275, 39, 230], ⟨areaIndex (1,6,8), true, (103531/1000000)⟩⟩, ⟨.polynomial 45, [17, 265, 252], ⟨areaIndex (0,2,8), true, (315461/1000000)⟩⟩, ⟨.polynomial 30, [17, 260, 16], ⟨areaIndex (2,3,4), true, (769/2500)⟩⟩, ⟨.polynomial 38, [18, 32, 247], ⟨areaIndex (2,3,7), true, (70541/200000)⟩⟩, ⟨.polynomial 12, [15, 5, 244], ⟨areaIndex (2,4,5), true, (62239/125000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (2,4,5), true, (62239/125000)⟩, ⟨areaIndex (2,3,7), true, (70541/200000)⟩, ⟨areaIndex (2,3,4), true, (769/2500)⟩, ⟨areaIndex (0,2,8), true, (315461/1000000)⟩, ⟨areaIndex (1,6,8), true, (103531/1000000)⟩, ⟨areaIndex (1,6,7), true, (110363/500000)⟩, ⟨areaIndex (2,5,7), true, (202591/1000000)⟩, ⟨areaIndex (5,6,8), true, (45427/200000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 31, [6, 35, 214], ⟨areaIndex (2,5,1), false, (184361/250000)⟩⟩, ⟨.polynomial 39, [9, 257, 8], ⟨areaIndex (2,5,8), true, (122961/200000)⟩⟩, ⟨.polynomial 32, [252, 250, 6], ⟨areaIndex (3,1,8), true, (289531/1000000)⟩⟩, ⟨.polynomial 13, [248, 246, 16], ⟨areaIndex (4,5,1), true, (362041/1000000)⟩⟩, ⟨.polynomial 14, [249, 18, 241], ⟨areaIndex (4,5,6), true, (152559/500000)⟩⟩, ⟨.polynomial 15, [0, 45], ⟨areaIndex (3,4,5), true, (222041/1000000)⟩⟩, ⟨.polynomial 16, [8], ⟨areaIndex (2,3,1), true, (769/2500)⟩⟩, ⟨.polynomial 17, [3], ⟨areaIndex (3,4,1), false, (637959/1000000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (3,4,1), false, (637959/1000000)⟩, ⟨areaIndex (2,3,1), true, (769/2500)⟩, ⟨areaIndex (3,4,5), true, (222041/1000000)⟩, ⟨areaIndex (4,5,6), true, (152559/500000)⟩, ⟨areaIndex (4,5,1), true, (362041/1000000)⟩, ⟨areaIndex (3,1,8), true, (289531/1000000)⟩, ⟨areaIndex (2,5,8), true, (122961/200000)⟩, ⟨areaIndex (2,5,1), false, (184361/250000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 18, [2], ⟨areaIndex (3,5,1), false, (777959/1000000)⟩⟩, ⟨.polynomial 18, [34], ⟨areaIndex (3,4,5), false, (439533/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [242, 29, 273, 30, 271, 35, 6], ⟨areaIndex (5,1,6), true, (187809/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [54, 260, 45, 31, 37, 264, 251], ⟨areaIndex (4,6,8), true, (63231/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 2,3, true⟩, [241, 257, 18, 28, 244, 243], ⟨areaIndex (2,3,7), false, (152033/250000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,2, false⟩, [238, 20, 269, 21, 35, 16], ⟨areaIndex (0,2,6), true, (134661/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [6, 32, 264, 33, 7, 278], ⟨areaIndex (2,1,6), true, (110051/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [7, 33, 265, 34, 9, 6], ⟨areaIndex (3,5,6), false, (135631/500000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (3,5,6), false, (135631/500000)⟩, ⟨areaIndex (2,1,6), true, (110051/500000)⟩, ⟨areaIndex (0,2,6), true, (134661/1000000)⟩, ⟨areaIndex (2,3,7), false, (152033/250000)⟩, ⟨areaIndex (4,6,8), true, (63231/500000)⟩, ⟨areaIndex (5,1,6), true, (187809/500000)⟩, ⟨areaIndex (3,4,5), false, (439533/1000000)⟩, ⟨areaIndex (3,5,1), false, (777959/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [8, 34, 266, 35, 6, 234], ⟨areaIndex (4,5,6), false, (386989/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [49, 22, 266, 267, 10, 18], ⟨areaIndex (2,3,6), true, (13329/125000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [50, 23, 267, 268, 10, 261], ⟨areaIndex (4,1,6), false, (208447/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [237, 32, 262, 264, 19, 283], ⟨areaIndex (2,4,7), true, (203981/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, false⟩, [238, 33, 263, 265, 37, 19], ⟨areaIndex (2,1,7), false, (158289/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [239, 34, 264, 266, 284, 29, 6], ⟨areaIndex (2,6,7), true, (158183/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [240, 35, 265, 267, 16, 277], ⟨areaIndex (3,4,7), true, (29857/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, false⟩, [241, 36, 266, 268, 15, 14], ⟨areaIndex (3,1,7), false, (571177/1000000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (3,1,7), false, (571177/1000000)⟩, ⟨areaIndex (3,4,7), true, (29857/200000)⟩, ⟨areaIndex (2,6,7), true, (158183/1000000)⟩, ⟨areaIndex (2,1,7), false, (158289/250000)⟩, ⟨areaIndex (2,4,7), true, (203981/1000000)⟩, ⟨areaIndex (4,1,6), false, (208447/500000)⟩, ⟨areaIndex (2,3,6), true, (13329/125000)⟩, ⟨areaIndex (4,5,6), false, (386989/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 4,6, true⟩, [242, 37, 267, 269, 19, 42], ⟨areaIndex (4,6,7), true, (119173/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 5,1, false⟩, [8, 262, 0, 270, 21, 14], ⟨areaIndex (5,1,7), true, (177271/1000000)⟩⟩, ⟨.polynomial 19, [12, 295, 282], ⟨areaIndex (0,2,8), true, (320661/1000000)⟩⟩, ⟨.polynomial 33, [9, 5, 276], ⟨areaIndex (2,3,7), true, (71563/200000)⟩⟩, ⟨.polynomial 21, [8, 34, 273], ⟨areaIndex (2,4,5), true, (124893/250000)⟩⟩, ⟨.polynomial 22, [292, 285, 17], ⟨areaIndex (2,4,8), true, (156231/500000)⟩⟩, ⟨.polynomial 34, [281, 280, 19], ⟨areaIndex (3,5,1), true, (280809/500000)⟩⟩, ⟨.polynomial 1, [276, 274, 5], ⟨areaIndex (4,5,1), true, (363271/1000000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (4,5,1), true, (363271/1000000)⟩, ⟨areaIndex (3,5,1), true, (280809/500000)⟩, ⟨areaIndex (2,4,8), true, (156231/500000)⟩, ⟨areaIndex (2,4,5), true, (124893/250000)⟩, ⟨areaIndex (2,3,7), true, (71563/200000)⟩, ⟨areaIndex (0,2,8), true, (320661/1000000)⟩, ⟨areaIndex (5,1,7), true, (177271/1000000)⟩, ⟨areaIndex (4,6,7), true, (119173/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 23, [277, 7, 269], ⟨areaIndex (4,5,6), true, (305173/1000000)⟩⟩, ⟨.polynomial 40, [313, 31, 6, 294, 257], ⟨areaIndex (0,2,5), true, (50087/250000)⟩⟩, ⟨.polynomial 43, [0, 290, 7, 42, 259], ⟨areaIndex (0,2,6), true, (68529/500000)⟩⟩, ⟨.polynomial 35, [28, 284, 7, 285, 11], ⟨areaIndex (2,3,6), true, (108343/1000000)⟩⟩, ⟨.polynomial 24, [291, 285, 13, 286, 12], ⟨areaIndex (3,4,6), true, (110753/1000000)⟩⟩, ⟨.polynomial 3, [301, 4, 300, 5, 266], ⟨areaIndex (4,1,6), true, (59303/200000)⟩⟩, ⟨.polynomial 3, [267, 19, 301, 6, 5], ⟨areaIndex (2,4,1), false, (395707/500000)⟩⟩, ⟨.polynomial 4, [10, 282, 303, 284, 257], ⟨areaIndex (2,4,7), true, (20431/100000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (2,4,7), true, (20431/100000)⟩, ⟨areaIndex (2,4,1), false, (395707/500000)⟩, ⟨areaIndex (4,1,6), true, (59303/200000)⟩, ⟨areaIndex (3,4,6), true, (110753/1000000)⟩, ⟨areaIndex (2,3,6), true, (108343/1000000)⟩, ⟨areaIndex (0,2,6), true, (68529/500000)⟩, ⟨areaIndex (0,2,5), true, (50087/250000)⟩, ⟨areaIndex (4,5,6), true, (305173/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 36, [304, 284, 10, 8, 269], ⟨areaIndex (4,1,8), true, (123329/500000)⟩⟩, ⟨.polynomial 5, [8, 284, 286, 3, 259], ⟨areaIndex (4,6,7), true, (29823/250000)⟩⟩, ⟨.polynomial 6, [10, 279, 287, 31, 25], ⟨areaIndex (5,1,7), true, (177567/1000000)⟩⟩, ⟨.polynomial 41, [323, 12, 53, 36, 42], ⟨areaIndex (0,3,1), true, (54939/500000)⟩⟩, ⟨.polynomial 42, [0, 12, 54, 299, 35], ⟨areaIndex (0,4,1), true, (115203/1000000)⟩⟩, ⟨.polynomial 44, [0, 283, 315, 13, 261], ⟨areaIndex (0,5,1), true, (94863/1000000)⟩⟩, ⟨.polynomial 26, [39, 8, 310, 296, 38], ⟨areaIndex (2,1,6), true, (44073/200000)⟩⟩, ⟨.polynomial 28, [18, 297, 14, 40, 310, 16, 39], ⟨areaIndex (2,5,6), true, (3773/12500)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (2,5,6), true, (3773/12500)⟩, ⟨areaIndex (2,1,6), true, (44073/200000)⟩, ⟨areaIndex (0,5,1), true, (94863/1000000)⟩, ⟨areaIndex (0,4,1), true, (115203/1000000)⟩, ⟨areaIndex (0,3,1), true, (54939/500000)⟩, ⟨areaIndex (5,1,7), true, (177567/1000000)⟩, ⟨areaIndex (4,6,7), true, (29823/250000)⟩, ⟨areaIndex (4,1,8), true, (123329/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 37, [7, 299, 45, 15, 301, 37, 40], ⟨areaIndex (5,6,8), true, (229213/1000000)⟩⟩, ⟨.polynomial 9, [313, 286, 2, 294, 312, 6, 30], ⟨areaIndex (2,5,7), true, (25901/125000)⟩⟩, ⟨.polynomial 10, [18, 28, 311, 8, 314, 287, 279], ⟨areaIndex (1,6,7), true, (111571/500000)⟩⟩, ⟨.polynomial 11, [315, 320, 6, 307, 331, 39, 286], ⟨areaIndex (1,6,8), true, (104131/1000000)⟩⟩, ⟨.polynomial 45, [17, 321, 308], ⟨areaIndex (0,2,8), true, (161529/500000)⟩⟩, ⟨.polynomial 30, [17, 316, 16], ⟨areaIndex (2,3,4), true, (9753/31250)⟩⟩, ⟨.polynomial 38, [18, 32, 303], ⟨areaIndex (2,3,7), true, (179763/500000)⟩⟩, ⟨.polynomial 12, [15, 5, 300], ⟨areaIndex (2,4,5), true, (252259/500000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (2,4,5), true, (252259/500000)⟩, ⟨areaIndex (2,3,7), true, (179763/500000)⟩, ⟨areaIndex (2,3,4), true, (9753/31250)⟩, ⟨areaIndex (0,2,8), true, (161529/500000)⟩, ⟨areaIndex (1,6,8), true, (104131/1000000)⟩, ⟨areaIndex (1,6,7), true, (111571/500000)⟩, ⟨areaIndex (2,5,7), true, (25901/125000)⟩, ⟨areaIndex (5,6,8), true, (229213/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 31, [6, 35, 270], ⟨areaIndex (2,5,1), false, (709021/1000000)⟩⟩, ⟨.polynomial 39, [9, 313, 8], ⟨areaIndex (2,5,8), true, (624053/1000000)⟩⟩, ⟨.polynomial 32, [308, 306, 6], ⟨areaIndex (3,1,8), true, (290131/1000000)⟩⟩, ⟨.polynomial 13, [304, 302, 16], ⟨areaIndex (4,5,1), true, (363567/1000000)⟩⟩, ⟨.polynomial 14, [305, 18, 297], ⟨areaIndex (4,5,6), true, (76323/250000)⟩⟩, ⟨.polynomial 15, [0, 45], ⟨areaIndex (3,4,5), true, (224339/1000000)⟩⟩, ⟨.polynomial 16, [8], ⟨areaIndex (2,3,1), true, (9753/31250)⟩⟩, ⟨.polynomial 17, [3], ⟨areaIndex (3,4,1), false, (636433/1000000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (3,4,1), false, (636433/1000000)⟩, ⟨areaIndex (2,3,1), true, (9753/31250)⟩, ⟨areaIndex (3,4,5), true, (224339/1000000)⟩, ⟨areaIndex (4,5,6), true, (76323/250000)⟩, ⟨areaIndex (4,5,1), true, (363567/1000000)⟩, ⟨areaIndex (3,1,8), true, (290131/1000000)⟩, ⟨areaIndex (2,5,8), true, (624053/1000000)⟩, ⟨areaIndex (2,5,1), false, (709021/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 18, [2], ⟨areaIndex (3,5,1), false, (775661/1000000)⟩⟩, ⟨.polynomial 18, [34], ⟨areaIndex (3,4,5), false, (219191/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [298, 29, 329, 30, 327, 35, 6], ⟨areaIndex (5,1,6), true, (376167/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [54, 316, 45, 31, 37, 320, 307], ⟨areaIndex (4,6,8), true, (126561/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 2,3, true⟩, [297, 313, 18, 28, 300, 299], ⟨areaIndex (2,3,7), false, (75919/125000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,2, false⟩, [294, 20, 325, 21, 35, 16], ⟨areaIndex (0,2,6), true, (1759/12500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [6, 32, 320, 33, 7, 334], ⟨areaIndex (2,1,6), true, (55747/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [7, 33, 321, 34, 9, 6], ⟨areaIndex (3,5,6), false, (268153/1000000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (3,5,6), false, (268153/1000000)⟩, ⟨areaIndex (2,1,6), true, (55747/250000)⟩, ⟨areaIndex (0,2,6), true, (1759/12500)⟩, ⟨areaIndex (2,3,7), false, (75919/125000)⟩, ⟨areaIndex (4,6,8), true, (126561/1000000)⟩, ⟨areaIndex (5,1,6), true, (376167/1000000)⟩, ⟨areaIndex (3,4,5), false, (219191/500000)⟩, ⟨areaIndex (3,5,1), false, (775661/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [8, 34, 322, 35, 6, 290], ⟨areaIndex (4,5,6), false, (38623/100000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [49, 22, 322, 323, 10, 18], ⟨areaIndex (2,3,6), true, (54677/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [50, 23, 323, 324, 10, 317], ⟨areaIndex (4,1,6), false, (414041/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [293, 32, 318, 320, 19, 339], ⟨areaIndex (2,4,7), true, (20529/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, false⟩, [294, 33, 319, 321, 37, 19], ⟨areaIndex (2,1,7), false, (618171/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [295, 34, 320, 322, 340, 29, 6], ⟨areaIndex (2,6,7), true, (160177/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [296, 35, 321, 323, 16, 333], ⟨areaIndex (3,4,7), true, (149741/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, false⟩, [297, 36, 322, 324, 15, 14], ⟨areaIndex (3,1,7), false, (142293/250000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (3,1,7), false, (142293/250000)⟩, ⟨areaIndex (3,4,7), true, (149741/1000000)⟩, ⟨areaIndex (2,6,7), true, (160177/1000000)⟩, ⟨areaIndex (2,1,7), false, (618171/1000000)⟩, ⟨areaIndex (2,4,7), true, (20529/100000)⟩, ⟨areaIndex (4,1,6), false, (414041/1000000)⟩, ⟨areaIndex (2,3,6), true, (54677/500000)⟩, ⟨areaIndex (4,5,6), false, (38623/100000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 4,6, true⟩, [298, 37, 323, 325, 19, 42], ⟨areaIndex (4,6,7), true, (29829/250000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 5,1, false⟩, [8, 318, 0, 326, 21, 14], ⟨areaIndex (5,1,7), true, (178119/1000000)⟩⟩, ⟨.polynomial 19, [12, 351, 338], ⟨areaIndex (0,2,8), true, (1021/3125)⟩⟩, ⟨.polynomial 33, [9, 5, 332], ⟨areaIndex (2,3,7), true, (362531/1000000)⟩⟩, ⟨.polynomial 21, [8, 34, 329], ⟨areaIndex (2,4,5), true, (252749/500000)⟩⟩, ⟨.polynomial 22, [348, 341, 17], ⟨areaIndex (2,4,8), true, (312561/1000000)⟩⟩, ⟨.polynomial 34, [337, 336, 19], ⟨areaIndex (3,5,1), true, (562167/1000000)⟩⟩, ⟨.polynomial 1, [332, 330, 5], ⟨areaIndex (4,5,1), true, (364119/1000000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (4,5,1), true, (364119/1000000)⟩, ⟨areaIndex (3,5,1), true, (562167/1000000)⟩, ⟨areaIndex (2,4,8), true, (312561/1000000)⟩, ⟨areaIndex (2,4,5), true, (252749/500000)⟩, ⟨areaIndex (2,3,7), true, (362531/1000000)⟩, ⟨areaIndex (0,2,8), true, (1021/3125)⟩, ⟨areaIndex (5,1,7), true, (178119/1000000)⟩, ⟨areaIndex (4,6,7), true, (29829/250000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 23, [333, 7, 325], ⟨areaIndex (4,5,6), true, (76329/250000)⟩⟩, ⟨.polynomial 40, [369, 31, 6, 350, 313], ⟨areaIndex (0,2,5), true, (50967/250000)⟩⟩, ⟨.polynomial 43, [0, 346, 7, 42, 315], ⟨areaIndex (0,2,6), true, (17807/125000)⟩⟩, ⟨.polynomial 35, [28, 340, 7, 341, 11], ⟨areaIndex (2,3,6), true, (11023/100000)⟩⟩, ⟨.polynomial 24, [347, 341, 13, 342, 12], ⟨areaIndex (3,4,6), true, (111217/1000000)⟩⟩, ⟨.polynomial 3, [357, 4, 356, 5, 322], ⟨areaIndex (4,1,6), true, (1187/4000)⟩⟩, ⟨.polynomial 3, [323, 19, 357, 6, 5], ⟨areaIndex (2,4,1), false, (392307/500000)⟩⟩, ⟨.polynomial 4, [10, 338, 359, 340, 313], ⟨areaIndex (2,4,7), true, (41097/200000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (2,4,7), true, (41097/200000)⟩, ⟨areaIndex (2,4,1), false, (392307/500000)⟩, ⟨areaIndex (4,1,6), true, (1187/4000)⟩, ⟨areaIndex (3,4,6), true, (111217/1000000)⟩, ⟨areaIndex (2,3,6), true, (11023/100000)⟩, ⟨areaIndex (0,2,6), true, (17807/125000)⟩, ⟨areaIndex (0,2,5), true, (50967/250000)⟩, ⟨areaIndex (4,5,6), true, (76329/250000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 36, [360, 340, 10, 8, 325], ⟨areaIndex (4,1,8), true, (123557/500000)⟩⟩, ⟨.polynomial 5, [8, 340, 342, 3, 315], ⟨areaIndex (4,6,7), true, (119367/1000000)⟩⟩, ⟨.polynomial 6, [10, 335, 343, 31, 25], ⟨areaIndex (5,1,7), true, (44563/250000)⟩⟩, ⟨.polynomial 41, [379, 12, 53, 36, 42], ⟨areaIndex (0,3,1), true, (57747/500000)⟩⟩, ⟨.polynomial 42, [0, 12, 54, 355, 35], ⟨areaIndex (0,4,1), true, (29787/250000)⟩⟩, ⟨.polynomial 44, [0, 339, 371, 13, 317], ⟨areaIndex (0,5,1), true, (47907/500000)⟩⟩, ⟨.polynomial 26, [39, 8, 366, 352, 38], ⟨areaIndex (2,1,6), true, (223103/1000000)⟩⟩, ⟨.polynomial 28, [18, 353, 14, 40, 366, 16, 39], ⟨areaIndex (2,5,6), true, (38217/125000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (2,5,6), true, (38217/125000)⟩, ⟨areaIndex (2,1,6), true, (223103/1000000)⟩, ⟨areaIndex (0,5,1), true, (47907/500000)⟩, ⟨areaIndex (0,4,1), true, (29787/250000)⟩, ⟨areaIndex (0,3,1), true, (57747/500000)⟩, ⟨areaIndex (5,1,7), true, (44563/250000)⟩, ⟨areaIndex (4,6,7), true, (119367/1000000)⟩, ⟨areaIndex (4,1,8), true, (123557/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 37, [7, 355, 45, 15, 357, 37, 40], ⟨areaIndex (5,6,8), true, (115131/500000)⟩⟩, ⟨.polynomial 9, [369, 342, 2, 350, 368, 6, 30], ⟨areaIndex (2,5,7), true, (52351/250000)⟩⟩, ⟨.polynomial 10, [18, 28, 367, 8, 370, 343, 335], ⟨areaIndex (1,6,7), true, (224483/1000000)⟩⟩, ⟨.polynomial 11, [371, 376, 6, 363, 387, 39, 342], ⟨areaIndex (1,6,8), true, (104677/1000000)⟩⟩, ⟨.polynomial 45, [17, 377, 364], ⟨areaIndex (0,2,8), true, (41057/125000)⟩⟩, ⟨.polynomial 30, [17, 372, 16], ⟨areaIndex (2,3,4), true, (314447/1000000)⟩⟩, ⟨.polynomial 38, [18, 32, 359], ⟨areaIndex (2,3,7), true, (363407/1000000)⟩⟩, ⟨.polynomial 12, [15, 5, 356], ⟨areaIndex (2,4,5), true, (507889/1000000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (2,4,5), true, (507889/1000000)⟩, ⟨areaIndex (2,3,7), true, (363407/1000000)⟩, ⟨areaIndex (2,3,4), true, (314447/1000000)⟩, ⟨areaIndex (0,2,8), true, (41057/125000)⟩, ⟨areaIndex (1,6,8), true, (104677/1000000)⟩, ⟨areaIndex (1,6,7), true, (224483/1000000)⟩, ⟨areaIndex (2,5,7), true, (52351/250000)⟩, ⟨areaIndex (5,6,8), true, (115131/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 31, [6, 35, 326], ⟨areaIndex (2,5,1), false, (2162/3125)⟩⟩, ⟨.polynomial 39, [9, 369, 8], ⟨areaIndex (2,5,8), true, (314499/500000)⟩⟩, ⟨.polynomial 32, [364, 362, 6], ⟨areaIndex (3,1,8), true, (290677/1000000)⟩⟩, ⟨.polynomial 13, [360, 358, 16], ⟨areaIndex (4,5,1), true, (91063/250000)⟩⟩, ⟨.polynomial 14, [361, 18, 353], ⟨areaIndex (4,5,6), true, (305367/1000000)⟩⟩, ⟨.polynomial 15, [0, 45], ⟨areaIndex (3,4,5), true, (112661/500000)⟩⟩, ⟨.polynomial 16, [8], ⟨areaIndex (2,3,1), true, (314447/1000000)⟩⟩, ⟨.polynomial 17, [3], ⟨areaIndex (3,4,1), false, (158937/250000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (3,4,1), false, (158937/250000)⟩, ⟨areaIndex (2,3,1), true, (314447/1000000)⟩, ⟨areaIndex (3,4,5), true, (112661/500000)⟩, ⟨areaIndex (4,5,6), true, (305367/1000000)⟩, ⟨areaIndex (4,5,1), true, (91063/250000)⟩, ⟨areaIndex (3,1,8), true, (290677/1000000)⟩, ⟨areaIndex (2,5,8), true, (314499/500000)⟩, ⟨areaIndex (2,5,1), false, (2162/3125)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 18, [2], ⟨areaIndex (3,5,1), false, (387339/500000)⟩⟩, ⟨.polynomial 18, [34], ⟨areaIndex (3,4,5), false, (437833/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [354, 29, 385, 30, 383, 35, 6], ⟨areaIndex (5,1,6), true, (376437/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [54, 372, 45, 31, 37, 376, 363], ⟨areaIndex (4,6,8), true, (126619/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 2,3, true⟩, [353, 369, 18, 28, 356, 355], ⟨areaIndex (2,3,7), false, (606981/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,2, false⟩, [350, 20, 381, 21, 35, 16], ⟨areaIndex (0,2,6), true, (144641/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [6, 32, 376, 33, 7, 390], ⟨areaIndex (2,1,6), true, (224441/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [7, 33, 377, 34, 9, 6], ⟨areaIndex (3,5,6), false, (53359/200000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (3,5,6), false, (53359/200000)⟩, ⟨areaIndex (2,1,6), true, (224441/1000000)⟩, ⟨areaIndex (0,2,6), true, (144641/1000000)⟩, ⟨areaIndex (2,3,7), false, (606981/1000000)⟩, ⟨areaIndex (4,6,8), true, (126619/1000000)⟩, ⟨areaIndex (5,1,6), true, (376437/1000000)⟩, ⟨areaIndex (3,4,5), false, (437833/1000000)⟩, ⟨areaIndex (3,5,1), false, (387339/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [8, 34, 378, 35, 6, 346], ⟨areaIndex (4,5,6), false, (385873/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [49, 22, 378, 379, 10, 18], ⟨areaIndex (2,3,6), true, (55379/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [50, 23, 379, 380, 10, 373], ⟨areaIndex (4,1,6), false, (103199/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [349, 32, 374, 376, 19, 395], ⟨areaIndex (2,4,7), true, (205959/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, false⟩, [350, 33, 375, 377, 37, 19], ⟨areaIndex (2,1,7), false, (610661/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [351, 34, 376, 378, 396, 29, 6], ⟨areaIndex (2,6,7), true, (161237/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [352, 35, 377, 379, 16, 389], ⟨areaIndex (3,4,7), true, (9371/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, false⟩, [353, 36, 378, 380, 15, 14], ⟨areaIndex (3,1,7), false, (284147/500000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (3,1,7), false, (284147/500000)⟩, ⟨areaIndex (3,4,7), true, (9371/62500)⟩, ⟨areaIndex (2,6,7), true, (161237/1000000)⟩, ⟨areaIndex (2,1,7), false, (610661/1000000)⟩, ⟨areaIndex (2,4,7), true, (205959/1000000)⟩, ⟨areaIndex (4,1,6), false, (103199/250000)⟩, ⟨areaIndex (2,3,6), true, (55379/500000)⟩, ⟨areaIndex (4,5,6), false, (385873/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 4,6, true⟩, [354, 37, 379, 381, 19, 42], ⟨areaIndex (4,6,7), true, (119377/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 5,1, false⟩, [8, 374, 0, 382, 21, 14], ⟨areaIndex (5,1,7), true, (89257/500000)⟩⟩, ⟨.polynomial 19, [12, 407, 394], ⟨areaIndex (0,2,8), true, (330641/1000000)⟩⟩, ⟨.polynomial 33, [9, 5, 388], ⟨areaIndex (2,3,7), true, (72999/200000)⟩⟩, ⟨.polynomial 21, [8, 34, 385], ⟨areaIndex (2,4,5), true, (508363/1000000)⟩⟩, ⟨.polynomial 22, [404, 397, 17], ⟨areaIndex (2,4,8), true, (312619/1000000)⟩⟩, ⟨.polynomial 34, [393, 392, 19], ⟨areaIndex (3,5,1), true, (562437/1000000)⟩⟩, ⟨.polynomial 1, [388, 386, 5], ⟨areaIndex (4,5,1), true, (182257/500000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (4,5,1), true, (182257/500000)⟩, ⟨areaIndex (3,5,1), true, (562437/1000000)⟩, ⟨areaIndex (2,4,8), true, (312619/1000000)⟩, ⟨areaIndex (2,4,5), true, (508363/1000000)⟩, ⟨areaIndex (2,3,7), true, (72999/200000)⟩, ⟨areaIndex (0,2,8), true, (330641/1000000)⟩, ⟨areaIndex (5,1,7), true, (89257/500000)⟩, ⟨areaIndex (4,6,7), true, (119377/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 23, [389, 7, 381], ⟨areaIndex (4,5,6), true, (305377/1000000)⟩⟩, ⟨.polynomial 40, [425, 31, 6, 406, 369], ⟨areaIndex (0,2,5), true, (206029/1000000)⟩⟩, ⟨.polynomial 43, [0, 402, 7, 42, 371], ⟨areaIndex (0,2,6), true, (72847/500000)⟩⟩, ⟨.polynomial 35, [28, 396, 7, 397, 11], ⟨areaIndex (2,3,6), true, (111189/1000000)⟩⟩, ⟨.polynomial 24, [403, 397, 13, 398, 12], ⟨areaIndex (3,4,6), true, (111421/1000000)⟩⟩, ⟨.polynomial 3, [413, 4, 412, 5, 378], ⟨areaIndex (4,1,6), true, (59371/200000)⟩⟩, ⟨.polynomial 4, [9, 393, 414, 395, 368], ⟨areaIndex (2,4,7), true, (206053/1000000)⟩⟩, ⟨.polynomial 36, [415, 395, 9, 7, 380], ⟨areaIndex (4,1,8), true, (247333/1000000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (4,1,8), true, (247333/1000000)⟩, ⟨areaIndex (2,4,7), true, (206053/1000000)⟩, ⟨areaIndex (4,1,6), true, (59371/200000)⟩, ⟨areaIndex (3,4,6), true, (111421/1000000)⟩, ⟨areaIndex (2,3,6), true, (111189/1000000)⟩, ⟨areaIndex (0,2,6), true, (72847/500000)⟩, ⟨areaIndex (0,2,5), true, (206029/1000000)⟩, ⟨areaIndex (4,5,6), true, (305377/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 5, [7, 395, 397, 2, 370], ⟨areaIndex (4,6,7), true, (597/5000)⟩⟩, ⟨.polynomial 6, [9, 390, 398, 30, 24], ⟨areaIndex (5,1,7), true, (89289/500000)⟩⟩, ⟨.polynomial 46, [434, 10, 52, 418, 41], ⟨areaIndex (0,4,1), true, (3829/31250)⟩⟩, ⟨.polynomial 44, [0, 393, 425, 11, 371], ⟨areaIndex (0,5,1), true, (48281/500000)⟩⟩, ⟨.polynomial 26, [37, 6, 420, 406, 36], ⟨areaIndex (2,1,6), true, (224493/1000000)⟩⟩, ⟨.polynomial 28, [16, 407, 12, 38, 420, 14, 37], ⟨areaIndex (2,5,6), true, (307683/1000000)⟩⟩, ⟨.polynomial 37, [6, 409, 43, 13, 411, 35, 38], ⟨areaIndex (5,6,8), true, (28859/125000)⟩⟩, ⟨.polynomial 9, [423, 396, 2, 404, 422, 5, 28], ⟨areaIndex (2,5,7), true, (210423/1000000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (2,5,7), true, (210423/1000000)⟩, ⟨areaIndex (5,6,8), true, (28859/125000)⟩, ⟨areaIndex (2,5,6), true, (307683/1000000)⟩, ⟨areaIndex (2,1,6), true, (224493/1000000)⟩, ⟨areaIndex (0,5,1), true, (48281/500000)⟩, ⟨areaIndex (0,4,1), true, (3829/31250)⟩, ⟨areaIndex (5,1,7), true, (89289/500000)⟩, ⟨areaIndex (4,6,7), true, (597/5000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 10, [16, 26, 421, 7, 424, 397, 389], ⟨areaIndex (1,6,7), true, (225181/1000000)⟩⟩, ⟨.polynomial 11, [425, 430, 6, 417, 441, 37, 396], ⟨areaIndex (1,6,8), true, (5257/50000)⟩⟩, ⟨.polynomial 45, [15, 431, 418], ⟨areaIndex (0,2,8), true, (165847/500000)⟩⟩, ⟨.polynomial 30, [15, 426, 14], ⟨areaIndex (2,3,4), true, (31561/100000)⟩⟩, ⟨.polynomial 38, [16, 30, 413], ⟨areaIndex (2,3,7), true, (182713/500000)⟩⟩, ⟨.polynomial 12, [14, 5, 410], ⟨areaIndex (2,4,5), true, (127369/250000)⟩⟩, ⟨.polynomial 31, [6, 33, 380], ⟨areaIndex (2,5,1), false, (683311/1000000)⟩⟩, ⟨.polynomial 39, [9, 423, 8], ⟨areaIndex (2,5,8), true, (126311/200000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (2,5,8), true, (126311/200000)⟩, ⟨areaIndex (2,5,1), false, (683311/1000000)⟩, ⟨areaIndex (2,4,5), true, (127369/250000)⟩, ⟨areaIndex (2,3,7), true, (182713/500000)⟩, ⟨areaIndex (2,3,4), true, (31561/100000)⟩, ⟨areaIndex (0,2,8), true, (165847/500000)⟩, ⟨areaIndex (1,6,8), true, (5257/50000)⟩, ⟨areaIndex (1,6,7), true, (225181/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 32, [418, 416, 6], ⟨areaIndex (3,1,8), true, (14557/50000)⟩⟩, ⟨.polynomial 13, [414, 412, 15], ⟨areaIndex (4,5,1), true, (182289/500000)⟩⟩, ⟨.polynomial 14, [415, 17, 407], ⟨areaIndex (4,5,6), true, (1527/5000)⟩⟩, ⟨.polynomial 15, [0, 43], ⟨areaIndex (3,4,5), true, (28219/125000)⟩⟩, ⟨.polynomial 16, [8], ⟨areaIndex (2,3,1), true, (31561/100000)⟩⟩, ⟨.polynomial 17, [3], ⟨areaIndex (3,4,1), false, (317711/500000)⟩⟩, ⟨.polynomial 18, [2], ⟨areaIndex (3,5,1), false, (96781/125000)⟩⟩, ⟨.polynomial 18, [32], ⟨areaIndex (3,4,5), false, (437563/1000000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (3,4,5), false, (437563/1000000)⟩, ⟨areaIndex (3,5,1), false, (96781/125000)⟩, ⟨areaIndex (3,4,1), false, (317711/500000)⟩, ⟨areaIndex (2,3,1), true, (31561/100000)⟩, ⟨areaIndex (3,4,5), true, (28219/125000)⟩, ⟨areaIndex (4,5,6), true, (1527/5000)⟩, ⟨areaIndex (4,5,1), true, (182289/500000)⟩, ⟨areaIndex (3,1,8), true, (14557/50000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [408, 27, 439, 28, 437, 33, 6], ⟨areaIndex (5,1,6), true, (376571/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [52, 426, 43, 29, 35, 430, 417], ⟨areaIndex (4,6,8), true, (126649/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 2,3, true⟩, [407, 423, 18, 27, 410, 409], ⟨areaIndex (2,3,7), false, (606809/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,2, false⟩, [404, 20, 435, 21, 33, 16], ⟨areaIndex (0,2,6), true, (73433/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [6, 30, 430, 31, 7, 444], ⟨areaIndex (2,1,6), true, (3518/15625)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [7, 31, 431, 32, 9, 6], ⟨areaIndex (3,5,6), false, (133089/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [8, 32, 432, 33, 6, 400], ⟨areaIndex (4,5,6), false, (385699/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [47, 22, 432, 433, 10, 18], ⟨areaIndex (2,3,6), true, (111449/1000000)⟩⟩]
def state49 : List Endpoint := [⟨areaIndex (2,3,6), true, (111449/1000000)⟩, ⟨areaIndex (4,5,6), false, (385699/1000000)⟩, ⟨areaIndex (3,5,6), false, (133089/500000)⟩, ⟨areaIndex (2,1,6), true, (3518/15625)⟩, ⟨areaIndex (0,2,6), true, (73433/500000)⟩, ⟨areaIndex (2,3,7), false, (606809/1000000)⟩, ⟨areaIndex (4,6,8), true, (126649/1000000)⟩, ⟨areaIndex (5,1,6), true, (376571/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [48, 23, 433, 434, 10, 427], ⟨areaIndex (4,1,6), false, (412233/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [403, 31, 428, 430, 19, 449], ⟨areaIndex (2,4,7), true, (206273/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [404, 32, 429, 431, 449, 28, 5], ⟨areaIndex (2,6,7), true, (40441/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [405, 33, 430, 432, 15, 442], ⟨areaIndex (3,4,7), true, (150021/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, false⟩, [406, 34, 431, 433, 14, 13], ⟨areaIndex (3,1,7), false, (141973/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,6, true⟩, [407, 35, 432, 434, 18, 39], ⟨areaIndex (4,6,7), true, (23881/200000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 5,1, false⟩, [7, 427, 0, 435, 20, 13], ⟨areaIndex (5,1,7), true, (89353/500000)⟩⟩, ⟨.polynomial 19, [11, 460, 447], ⟨areaIndex (0,2,8), true, (166433/500000)⟩⟩]
def state50 : List Endpoint := [⟨areaIndex (0,2,8), true, (166433/500000)⟩, ⟨areaIndex (5,1,7), true, (89353/500000)⟩, ⟨areaIndex (4,6,7), true, (23881/200000)⟩, ⟨areaIndex (3,1,7), false, (141973/250000)⟩, ⟨areaIndex (3,4,7), true, (150021/1000000)⟩, ⟨areaIndex (2,6,7), true, (40441/250000)⟩, ⟨areaIndex (2,4,7), true, (206273/1000000)⟩, ⟨areaIndex (4,1,6), false, (412233/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 33, [8, 5, 441], ⟨areaIndex (2,3,7), true, (366213/1000000)⟩⟩, ⟨.polynomial 21, [7, 33, 438], ⟨areaIndex (2,4,5), true, (7964/15625)⟩⟩, ⟨.polynomial 22, [457, 450, 16], ⟨areaIndex (2,4,8), true, (312649/1000000)⟩⟩, ⟨.polynomial 34, [446, 445, 18], ⟨areaIndex (3,5,1), true, (562571/1000000)⟩⟩, ⟨.polynomial 1, [441, 439, 5], ⟨areaIndex (4,5,1), true, (182353/500000)⟩⟩, ⟨.polynomial 23, [442, 7, 434], ⟨areaIndex (4,5,6), true, (61081/200000)⟩⟩, ⟨.polynomial 40, [478, 30, 6, 459, 422], ⟨areaIndex (0,2,5), true, (207227/1000000)⟩⟩, ⟨.polynomial 43, [0, 455, 7, 41, 424], ⟨areaIndex (0,2,6), true, (73719/500000)⟩⟩]
def state51 : List Endpoint := [⟨areaIndex (0,2,6), true, (73719/500000)⟩, ⟨areaIndex (0,2,5), true, (207227/1000000)⟩, ⟨areaIndex (4,5,6), true, (61081/200000)⟩, ⟨areaIndex (4,5,1), true, (182353/500000)⟩, ⟨areaIndex (3,5,1), true, (562571/1000000)⟩, ⟨areaIndex (2,4,8), true, (312649/1000000)⟩, ⟨areaIndex (2,4,5), true, (7964/15625)⟩, ⟨areaIndex (2,3,7), true, (366213/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 35, [27, 449, 7, 450, 11], ⟨areaIndex (2,3,6), true, (111657/1000000)⟩⟩, ⟨.polynomial 24, [456, 450, 13, 451, 12], ⟨areaIndex (3,4,6), true, (55757/500000)⟩⟩, ⟨.polynomial 3, [466, 4, 465, 5, 431], ⟨areaIndex (4,1,6), true, (37113/125000)⟩⟩, ⟨.polynomial 4, [9, 446, 467, 448, 421], ⟨areaIndex (2,4,7), true, (206317/1000000)⟩⟩, ⟨.polynomial 36, [468, 448, 9, 7, 433], ⟨areaIndex (4,1,8), true, (3093/12500)⟩⟩, ⟨.polynomial 5, [7, 448, 450, 2, 423], ⟨areaIndex (4,6,7), true, (23883/200000)⟩⟩, ⟨.polynomial 6, [9, 443, 451, 29, 23], ⟨areaIndex (5,1,7), true, (178737/1000000)⟩⟩, ⟨.polynomial 46, [487, 10, 51, 471, 40], ⟨areaIndex (0,4,1), true, (24933/200000)⟩⟩]
def state52 : List Endpoint := [⟨areaIndex (0,4,1), true, (24933/200000)⟩, ⟨areaIndex (5,1,7), true, (178737/1000000)⟩, ⟨areaIndex (4,6,7), true, (23883/200000)⟩, ⟨areaIndex (4,1,8), true, (3093/12500)⟩, ⟨areaIndex (2,4,7), true, (206317/1000000)⟩, ⟨areaIndex (4,1,6), true, (37113/125000)⟩, ⟨areaIndex (3,4,6), true, (55757/500000)⟩, ⟨areaIndex (2,3,6), true, (111657/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 26, [35, 5, 472, 458, 34], ⟨areaIndex (2,1,6), true, (28147/125000)⟩⟩, ⟨.polynomial 28, [15, 459, 11, 36, 472, 13, 35], ⟨areaIndex (2,5,6), true, (308629/1000000)⟩⟩, ⟨.polynomial 37, [5, 461, 41, 12, 463, 33, 36], ⟨areaIndex (5,6,8), true, (231261/1000000)⟩⟩, ⟨.polynomial 9, [475, 448, 2, 456, 474, 4, 26], ⟨areaIndex (2,5,7), true, (2109/10000)⟩⟩, ⟨.polynomial 10, [15, 25, 473, 6, 476, 449, 441], ⟨areaIndex (1,6,7), true, (112763/500000)⟩⟩, ⟨.polynomial 11, [477, 482, 5, 469, 493, 35, 448], ⟨areaIndex (1,6,8), true, (13179/125000)⟩⟩, ⟨.polynomial 45, [14, 483, 470], ⟨areaIndex (0,2,8), true, (166719/500000)⟩⟩, ⟨.polynomial 30, [14, 478, 13], ⟨areaIndex (2,3,4), true, (316171/1000000)⟩⟩]
def state53 : List Endpoint := [⟨areaIndex (2,3,4), true, (316171/1000000)⟩, ⟨areaIndex (0,2,8), true, (166719/500000)⟩, ⟨areaIndex (1,6,8), true, (13179/125000)⟩, ⟨areaIndex (1,6,7), true, (112763/500000)⟩, ⟨areaIndex (2,5,7), true, (2109/10000)⟩, ⟨areaIndex (5,6,8), true, (231261/1000000)⟩, ⟨areaIndex (2,5,6), true, (308629/1000000)⟩, ⟨areaIndex (2,1,6), true, (28147/125000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 38, [15, 29, 465], ⟨areaIndex (2,3,7), true, (366421/1000000)⟩⟩, ⟨.polynomial 12, [13, 5, 462], ⟨areaIndex (2,4,5), true, (510217/1000000)⟩⟩, ⟨.polynomial 39, [8, 474, 7], ⟨areaIndex (2,5,8), true, (63289/100000)⟩⟩, ⟨.polynomial 32, [469, 467, 5], ⟨areaIndex (3,1,8), true, (36429/125000)⟩⟩, ⟨.polynomial 13, [465, 463, 13], ⟨areaIndex (4,5,1), true, (364737/1000000)⟩⟩, ⟨.polynomial 14, [466, 15, 458], ⟨areaIndex (4,5,6), true, (61083/200000)⟩⟩, ⟨.polynomial 15, [0, 40], ⟨areaIndex (3,4,5), true, (225947/1000000)⟩⟩, ⟨.polynomial 16, [7], ⟨areaIndex (2,3,1), true, (316171/1000000)⟩⟩]
def state54 : List Endpoint := [⟨areaIndex (2,3,1), true, (316171/1000000)⟩, ⟨areaIndex (3,4,5), true, (225947/1000000)⟩, ⟨areaIndex (4,5,6), true, (61083/200000)⟩, ⟨areaIndex (4,5,1), true, (364737/1000000)⟩, ⟨areaIndex (3,1,8), true, (36429/125000)⟩, ⟨areaIndex (2,5,8), true, (63289/100000)⟩, ⟨areaIndex (2,4,5), true, (510217/1000000)⟩, ⟨areaIndex (2,3,7), true, (366421/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 17, [3], ⟨areaIndex (3,4,1), false, (635263/1000000)⟩⟩, ⟨.polynomial 18, [2], ⟨areaIndex (3,5,1), false, (774053/1000000)⟩⟩, ⟨.polynomial 18, [30], ⟨areaIndex (3,4,5), false, (437429/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [459, 25, 490, 26, 488, 31, 6], ⟨areaIndex (5,1,6), true, (94159/250000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [49, 477, 41, 27, 33, 481, 468], ⟨areaIndex (4,6,8), true, (126663/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,2, false⟩, [454, 18, 485, 19, 30, 14], ⟨areaIndex (0,2,6), true, (74017/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [5, 27, 480, 28, 6, 494], ⟨areaIndex (2,1,6), true, (45099/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [6, 28, 481, 29, 4, 449], ⟨areaIndex (4,5,6), false, (192807/500000)⟩⟩]
def state55 : List Endpoint := [⟨areaIndex (4,5,6), false, (192807/500000)⟩, ⟨areaIndex (2,1,6), true, (45099/200000)⟩, ⟨areaIndex (0,2,6), true, (74017/500000)⟩, ⟨areaIndex (4,6,8), true, (126663/1000000)⟩, ⟨areaIndex (5,1,6), true, (94159/250000)⟩, ⟨areaIndex (3,4,5), false, (437429/1000000)⟩, ⟨areaIndex (3,5,1), false, (774053/1000000)⟩, ⟨areaIndex (3,4,1), false, (635263/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [43, 19, 481, 482, 8, 15], ⟨areaIndex (2,3,6), true, (111783/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [44, 20, 482, 483, 8, 476], ⟨areaIndex (4,1,6), false, (6437/15625)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [452, 27, 477, 479, 16, 498], ⟨areaIndex (2,4,7), true, (10321/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [453, 28, 478, 480, 498, 25, 4], ⟨areaIndex (2,6,7), true, (8101/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [454, 29, 479, 481, 13, 491], ⟨areaIndex (3,4,7), true, (7503/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, false⟩, [455, 30, 480, 482, 12, 11], ⟨areaIndex (3,1,7), false, (283851/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,6, true⟩, [456, 31, 481, 483, 16, 35], ⟨areaIndex (4,6,7), true, (119417/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 5,1, false⟩, [7, 476, 0, 484, 18, 11], ⟨areaIndex (5,1,7), true, (178799/1000000)⟩⟩]
def state56 : List Endpoint := [⟨areaIndex (5,1,7), true, (178799/1000000)⟩, ⟨areaIndex (4,6,7), true, (119417/1000000)⟩, ⟨areaIndex (3,1,7), false, (283851/500000)⟩, ⟨areaIndex (3,4,7), true, (7503/50000)⟩, ⟨areaIndex (2,6,7), true, (8101/50000)⟩, ⟨areaIndex (2,4,7), true, (10321/50000)⟩, ⟨areaIndex (4,1,6), false, (6437/15625)⟩, ⟨areaIndex (2,3,6), true, (111783/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 19, [10, 509, 496], ⟨areaIndex (0,2,8), true, (167017/500000)⟩⟩, ⟨.polynomial 33, [8, 5, 490], ⟨areaIndex (2,3,7), true, (366803/1000000)⟩⟩, ⟨.polynomial 21, [7, 30, 487], ⟨areaIndex (2,4,5), true, (6379/12500)⟩⟩, ⟨.polynomial 22, [506, 499, 14], ⟨areaIndex (2,4,8), true, (312663/1000000)⟩⟩, ⟨.polynomial 34, [495, 494, 16], ⟨areaIndex (3,5,1), true, (140659/250000)⟩⟩, ⟨.polynomial 1, [490, 488, 5], ⟨areaIndex (4,5,1), true, (364799/1000000)⟩⟩, ⟨.polynomial 23, [491, 7, 483], ⟨areaIndex (4,5,6), true, (305417/1000000)⟩⟩, ⟨.polynomial 40, [527, 28, 6, 508, 471], ⟨areaIndex (0,2,5), true, (12991/62500)⟩⟩]
def state57 : List Endpoint := [⟨areaIndex (0,2,5), true, (12991/62500)⟩, ⟨areaIndex (4,5,6), true, (305417/1000000)⟩, ⟨areaIndex (4,5,1), true, (364799/1000000)⟩, ⟨areaIndex (3,5,1), true, (140659/250000)⟩, ⟨areaIndex (2,4,8), true, (312663/1000000)⟩, ⟨areaIndex (2,4,5), true, (6379/12500)⟩, ⟨areaIndex (2,3,7), true, (366803/1000000)⟩, ⟨areaIndex (0,2,8), true, (167017/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 43, [0, 504, 7, 38, 473], ⟨areaIndex (0,2,6), true, (148327/1000000)⟩⟩, ⟨.polynomial 35, [25, 498, 7, 499, 11], ⟨areaIndex (2,3,6), true, (111883/1000000)⟩⟩, ⟨.polynomial 24, [505, 499, 13, 500, 12], ⟨areaIndex (3,4,6), true, (55779/500000)⟩⟩, ⟨.polynomial 3, [515, 4, 514, 5, 480], ⟨areaIndex (4,1,6), true, (296927/1000000)⟩⟩, ⟨.polynomial 4, [9, 495, 516, 497, 470], ⟨areaIndex (2,4,7), true, (206441/1000000)⟩⟩, ⟨.polynomial 36, [517, 497, 9, 7, 482], ⟨areaIndex (4,1,8), true, (61873/250000)⟩⟩, ⟨.polynomial 5, [7, 497, 499, 2, 472], ⟨areaIndex (4,6,7), true, (59711/500000)⟩⟩, ⟨.polynomial 6, [9, 492, 500, 27, 23], ⟨areaIndex (5,1,7), true, (89407/500000)⟩⟩]
def state58 : List Endpoint := [⟨areaIndex (5,1,7), true, (89407/500000)⟩, ⟨areaIndex (4,6,7), true, (59711/500000)⟩, ⟨areaIndex (4,1,8), true, (61873/250000)⟩, ⟨areaIndex (2,4,7), true, (206441/1000000)⟩, ⟨areaIndex (4,1,6), true, (296927/1000000)⟩, ⟨areaIndex (3,4,6), true, (55779/500000)⟩, ⟨areaIndex (2,3,6), true, (111883/1000000)⟩, ⟨areaIndex (0,2,6), true, (148327/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 26, [32, 4, 520, 506, 31], ⟨areaIndex (2,1,6), true, (112753/500000)⟩⟩, ⟨.polynomial 28, [14, 507, 10, 33, 520, 12, 32], ⟨areaIndex (2,5,6), true, (154541/500000)⟩⟩, ⟨.polynomial 37, [4, 509, 38, 11, 511, 30, 33], ⟨areaIndex (5,6,8), true, (115741/500000)⟩⟩, ⟨.polynomial 9, [523, 496, 2, 504, 522, 3, 25], ⟨areaIndex (2,5,7), true, (211127/1000000)⟩⟩, ⟨.polynomial 10, [14, 24, 521, 5, 524, 497, 489], ⟨areaIndex (1,6,7), true, (112847/500000)⟩⟩, ⟨.polynomial 45, [12, 530, 517], ⟨areaIndex (0,2,8), true, (334327/1000000)⟩⟩, ⟨.polynomial 30, [12, 525, 11], ⟨areaIndex (2,3,4), true, (316441/1000000)⟩⟩, ⟨.polynomial 47, [13, 5, 514], ⟨areaIndex (2,3,5), true, (102793/200000)⟩⟩]
def state59 : List Endpoint := [⟨areaIndex (2,3,5), true, (102793/200000)⟩, ⟨areaIndex (2,3,4), true, (316441/1000000)⟩, ⟨areaIndex (0,2,8), true, (334327/1000000)⟩, ⟨areaIndex (1,6,7), true, (112847/500000)⟩, ⟨areaIndex (2,5,7), true, (211127/1000000)⟩, ⟨areaIndex (5,6,8), true, (115741/500000)⟩, ⟨areaIndex (2,5,6), true, (154541/500000)⟩, ⟨areaIndex (2,1,6), true, (112753/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 38, [14, 28, 513], ⟨areaIndex (2,3,7), true, (366903/1000000)⟩⟩, ⟨.polynomial 12, [12, 5, 510], ⟨areaIndex (2,4,5), true, (63821/125000)⟩⟩, ⟨.polynomial 39, [8, 522, 7], ⟨areaIndex (2,5,8), true, (158391/250000)⟩⟩, ⟨.polynomial 13, [512, 510, 11], ⟨areaIndex (4,5,1), true, (182407/500000)⟩⟩, ⟨.polynomial 14, [513, 13, 505], ⟨areaIndex (4,5,6), true, (152711/500000)⟩⟩, ⟨.polynomial 16, [6], ⟨areaIndex (2,3,1), true, (316441/1000000)⟩⟩, ⟨.polynomial 17, [2], ⟨areaIndex (3,4,1), false, (317593/500000)⟩⟩, ⟨.polynomial 18, [26], ⟨areaIndex (3,4,5), false, (109341/250000)⟩⟩]
def state60 : List Endpoint := [⟨areaIndex (3,4,5), false, (109341/250000)⟩, ⟨areaIndex (3,4,1), false, (317593/500000)⟩, ⟨areaIndex (2,3,1), true, (316441/1000000)⟩, ⟨areaIndex (4,5,6), true, (152711/500000)⟩, ⟨areaIndex (4,5,1), true, (182407/500000)⟩, ⟨areaIndex (2,5,8), true, (158391/250000)⟩, ⟨areaIndex (2,4,5), true, (63821/125000)⟩, ⟨areaIndex (2,3,7), true, (366903/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [504, 21, 535, 22, 533, 27, 4], ⟨areaIndex (5,1,6), true, (94167/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [2, 21, 523, 22, 3, 537], ⟨areaIndex (2,1,6), true, (11283/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [3, 22, 524, 23, 2, 492], ⟨areaIndex (4,5,6), false, (96393/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [37, 14, 524, 525, 5, 10], ⟨areaIndex (2,3,6), true, (13993/125000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [38, 15, 525, 526, 5, 519], ⟨areaIndex (4,1,6), false, (411841/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [495, 21, 520, 522, 540, 19, 3], ⟨areaIndex (2,6,7), true, (81071/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,6, true⟩, [496, 22, 521, 523, 9, 26], ⟨areaIndex (4,6,7), true, (119423/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 5,1, false⟩, [4, 516, 0, 524, 11, 6], ⟨areaIndex (5,1,7), true, (35769/200000)⟩⟩]
def state61 : List Endpoint := [⟨areaIndex (5,1,7), true, (35769/200000)⟩, ⟨areaIndex (4,6,7), true, (119423/1000000)⟩, ⟨areaIndex (2,6,7), true, (81071/500000)⟩, ⟨areaIndex (4,1,6), false, (411841/1000000)⟩, ⟨areaIndex (2,3,6), true, (13993/125000)⟩, ⟨areaIndex (4,5,6), false, (96393/250000)⟩, ⟨areaIndex (2,1,6), true, (11283/50000)⟩, ⟨areaIndex (5,1,6), true, (94167/250000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-334327/1000000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[2]), (-1,[1]), ((-102793/200000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-312663/1000000),[])]
def factor6 : Polynomial := [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1]), ((-158391/250000),[])]
def factor7 : Polynomial := [((61179/125000),[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])]
def factor8 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((317593/500000),[])]
def factor10 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-61873/250000),[])]
def factor11 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-13993/125000),[])]
def factor13 : Polynomial := [(1,[4, 9]), (-1,[3, 4]), (-1,[9]), (-1,[8]), ((907/1000),[]), (1,[3, 8])]
def factor14 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-81071/500000),[])]
def factor16 : Polynomial := [(-1,[6, 9]), (1,[2, 9]), (1,[7, 8]), (-1,[2, 7]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[6, 9]), (-1,[6]), (-1,[4, 9]), (-1,[7, 8]), (1,[4, 7]), (1,[8]), ((-93/1000),[])]
def factor18 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-154541/500000),[])]
def factor19 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-211127/1000000),[])]
def factor20 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor22 : Polynomial := [(-1,[6, 11]), (1,[1, 11]), (1,[7, 10]), (-1,[1, 7]), ((-93/1000),[])]
def factor23 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[4]),(-1,[3])]
def factor25 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
namespace CoordinateRelation26
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation26
def factor26 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation27
def rel : Relation := Relation.quad (3,4,5,6) [7] false
end CoordinateRelation27
def factor27 : Polynomial := [((551/1000),[]), (-1,[3, 4]), (1,[2, 3]), (1,[4, 7]), (-1,[2, 7]), (-1,[6])]
namespace CoordinateRelation28
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
end CoordinateRelation28
def factor28 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), (-1,[2, 3]), (1,[1, 3])]
def factor29 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-279/1000),[])]
def factor30 : Polynomial := [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), ((347289/500000),[]), (1,[3, 6])]
def factor31 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), ((317593/500000),[])]
def factor32 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-35769/200000),[])]
def factor33 : Polynomial := [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6]), ((411841/1000000),[])]
namespace CoordinateRelation34
def rel : Relation := Relation.quad (4,5,9,1) [7] false
end CoordinateRelation34
def factor34 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[12]), ((551/1000),[]), (1,[5, 12]), (-1,[5])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state61, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨areaIndex (0,2,8), true, (334327/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((334327/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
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
  · have he := hb (⟨areaIndex (0,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,5), true, (102793/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((102793/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,4,8), true, (312663/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((312663/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,8), true, (158391/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)
    change (((158391/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,4,5), true, (63821/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)
    change (((63821/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,5)) at he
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
  · have he := hb (⟨areaIndex (3,4,1), false, (317593/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((317593/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,8), true, (61873/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((61873/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,6), true, (13993/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((13993/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,5,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,7,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,6,7), true, (81071/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((81071/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,6,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,6,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,6), true, (154541/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((154541/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,7), true, (211127/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((211127/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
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
  · have he := hb (⟨areaIndex (0,6,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,6,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,8)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,4,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation26.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation26.rel.index facts true).getD [] = (CoordinateRelation26.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation26.rel.terms) hs (by decide +kernel) hr
    unfold factor26
    norm_num [CoordinateRelation26.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,4,5,6) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation27.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation27.rel.index facts true).getD [] = (CoordinateRelation27.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation27.rel.terms) hs (by decide +kernel) hr
    unfold factor27
    norm_num [CoordinateRelation27.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation28.terms (by simpa [CoordinateRelation28.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation28.terms) hs (by decide +kernel) hr
    unfold factor28
    norm_num [CoordinateRelation28.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨areaIndex (0,3,8), true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,5,6), true, (152711/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)
    change (((152711/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,6)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,5,1), true, (182407/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change (((182407/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,1)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,1,7), true, (35769/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((35769/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,6), false, (411841/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,1,6)) ≤ (((411841/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (4,5,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation34.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation34.rel.index facts true).getD [] = (CoordinateRelation34.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation34.rel.terms) hs (by decide +kernel) hr
    unfold factor34
    norm_num [CoordinateRelation34.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((13477/40000),(60051/125000)), ((45373/250000),(242941/1000000)), ((695457/1000000),(819833/1000000)), ((72997/125000),(39461/62500)), ((280511/500000),(143189/200000)), ((322761/500000),(101917/125000)), ((570849/1000000),(666083/1000000)), ((186719/1000000),(138493/500000)), ((647011/1000000),(186331/250000)), ((337677/500000),(401879/500000)), ((938551/1000000),1), ((80451/500000),(147549/500000)), ((45373/250000),(468273/1000000)), ((860863/1000000),1)]

def box0 : Box := [((99971/500000),(573493/1000000)), ((17187/125000),(17139/50000)), ((651461/1000000),(4361/5000)), ((530927/1000000),(212687/250000)), ((529671/1000000),(4361/5000)), ((530927/1000000),(876323/1000000)), ((79429/200000),(768357/1000000)), ((31097/250000),(90209/200000)), ((575493/1000000),(220/251)), ((622671/1000000),(220/251)), ((709863/1000000),1), ((126581/1000000),(244121/500000)), ((17187/125000),(31657/55000)), ((175651/250000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(99971/500000)⟩, ⟨1,1,true,(17187/125000)⟩, ⟨2,12,true,(17187/125000)⟩, ⟨3,11,true,(126581/1000000)⟩, ⟨4,1,false,(71647/200000)⟩, ⟨4,2,true,(651461/1000000)⟩, ⟨5,11,false,(244121/500000)⟩, ⟨6,1,false,(17139/50000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((99971/500000),(573493/1000000)), ((17187/125000),(17139/50000)), ((651461/1000000),(871577/1000000)), ((530927/1000000),(345483/500000)), ((529671/1000000),(800367/1000000)), ((530927/1000000),(429851/500000)), ((79429/200000),(768357/1000000)), ((30499/200000),(90209/200000)), ((575493/1000000),(220/251)), ((622671/1000000),(220/251)), ((820701/1000000),1), ((126581/1000000),(476709/1000000)), ((17187/125000),(31657/55000)), ((363853/500000),1)]
def cutGroup1 : List Cut := [⟨6,10,true,(820701/1000000)⟩, ⟨7,4,false,(800367/1000000)⟩, ⟨8,2,false,(871577/1000000)⟩, ⟨9,3,false,(345483/500000)⟩, ⟨10,11,false,(476709/1000000)⟩, ⟨11,5,false,(429851/500000)⟩, ⟨11,13,true,(363853/500000)⟩, ⟨12,7,true,(30499/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((99971/500000),(573493/1000000)), ((17187/125000),(17139/50000)), ((651461/1000000),(871577/1000000)), ((530927/1000000),(345483/500000)), ((529671/1000000),(800367/1000000)), ((530927/1000000),(429851/500000)), ((253191/500000),(376771/500000)), ((30499/200000),(90209/200000)), ((296409/500000),(803003/1000000)), ((623927/1000000),(220/251)), ((820701/1000000),1), ((126581/1000000),(476709/1000000)), ((17187/125000),(2779/5000)), ((363853/500000),1)]
def cutGroup2 : List Cut := [⟨13,8,false,(803003/1000000)⟩, ⟨14,12,false,(2779/5000)⟩, ⟨15,6,true,(398689/1000000)⟩, ⟨16,6,false,(376771/500000)⟩, ⟨17,8,true,(18159/31250)⟩, ⟨18,6,true,(253191/500000)⟩, ⟨19,8,true,(296409/500000)⟩, ⟨20,9,true,(623927/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((99971/500000),(267607/500000)), ((17187/125000),(326659/1000000)), ((651461/1000000),(871577/1000000)), ((16857/31250),(345483/500000)), ((530927/1000000),(800367/1000000)), ((530927/1000000),(429851/500000)), ((253191/500000),(146241/200000)), ((161963/1000000),(385699/1000000)), ((296409/500000),(803003/1000000)), ((623927/1000000),(220/251)), ((820701/1000000),1), ((126581/1000000),(476709/1000000)), ((17187/125000),(2779/5000)), ((363853/500000),1)]
def cutGroup3 : List Cut := [⟨21,7,false,(107871/250000)⟩, ⟨22,7,true,(161963/1000000)⟩, ⟨23,7,false,(385699/1000000)⟩, ⟨24,4,true,(530927/1000000)⟩, ⟨25,0,false,(267607/500000)⟩, ⟨26,1,false,(326659/1000000)⟩, ⟨26,3,true,(16857/31250)⟩, ⟨27,6,false,(146241/200000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((66313/250000),(267607/500000)), ((156447/1000000),(326659/1000000)), ((167603/250000),(871577/1000000)), ((16857/31250),(345483/500000)), ((530927/1000000),(800367/1000000)), ((8593/15625),(429851/500000)), ((253191/500000),(146241/200000)), ((161963/1000000),(385699/1000000)), ((296409/500000),(803003/1000000)), ((623927/1000000),(220/251)), ((820701/1000000),1), ((70961/500000),(80079/250000)), ((156447/1000000),(2779/5000)), ((363853/500000),1)]
def cutGroup4 : List Cut := [⟨28,5,true,(16857/31250)⟩, ⟨0,0,true,(66313/250000)⟩, ⟨1,1,true,(156447/1000000)⟩, ⟨1,5,true,(8593/15625)⟩, ⟨29,11,true,(70961/500000)⟩, ⟨2,12,true,(156447/1000000)⟩, ⟨4,2,true,(167603/250000)⟩, ⟨5,11,false,(80079/250000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((66313/250000),(267607/500000)), ((156447/1000000),(326659/1000000)), ((167603/250000),(166123/200000)), ((16857/31250),(677089/1000000)), ((530927/1000000),(154749/200000)), ((8593/15625),(13271/15625)), ((253191/500000),(146241/200000)), ((166047/1000000),(385699/1000000)), ((296409/500000),(803003/1000000)), ((623927/1000000),(220/251)), ((436351/500000),1), ((70961/500000),(80079/250000)), ((156447/1000000),(2779/5000)), ((761143/1000000),1)]
def cutGroup5 : List Cut := [⟨6,10,true,(843157/1000000)⟩, ⟨7,4,false,(154749/200000)⟩, ⟨8,2,false,(166123/200000)⟩, ⟨8,10,true,(436351/500000)⟩, ⟨9,3,false,(677089/1000000)⟩, ⟨11,5,false,(13271/15625)⟩, ⟨11,13,true,(761143/1000000)⟩, ⟨12,7,true,(166047/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((66313/250000),(267607/500000)), ((156447/1000000),(326659/1000000)), ((167603/250000),(166123/200000)), ((16857/31250),(677089/1000000)), ((530927/1000000),(154749/200000)), ((8593/15625),(13271/15625)), ((52771/100000),(716669/1000000)), ((166047/1000000),(328811/1000000)), ((5051/8000),(789221/1000000)), ((634643/1000000),(220/251)), ((436351/500000),1), ((70961/500000),(80079/250000)), ((156447/1000000),(268141/500000)), ((761143/1000000),1)]
def cutGroup6 : List Cut := [⟨30,7,false,(372983/1000000)⟩, ⟨13,8,false,(789221/1000000)⟩, ⟨14,12,false,(268141/500000)⟩, ⟨16,6,false,(716669/1000000)⟩, ⟨17,8,true,(5051/8000)⟩, ⟨18,6,true,(52771/100000)⟩, ⟨20,9,true,(634643/1000000)⟩, ⟨21,7,false,(328811/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((13477/40000),(259611/500000)), ((156447/1000000),(301363/1000000)), ((167603/250000),(166123/200000)), ((56077/100000),(677089/1000000)), ((16857/31250),(154749/200000)), ((56077/100000),(13271/15625)), ((52771/100000),(697871/1000000)), ((17271/100000),(328811/1000000)), ((5051/8000),(789221/1000000)), ((634643/1000000),(220/251)), ((436351/500000),1), ((70961/500000),(80079/250000)), ((156447/1000000),(268141/500000)), ((761143/1000000),1)]
def cutGroup7 : List Cut := [⟨22,7,true,(17271/100000)⟩, ⟨24,4,true,(16857/31250)⟩, ⟨25,0,false,(259611/500000)⟩, ⟨26,1,false,(301363/1000000)⟩, ⟨26,3,true,(56077/100000)⟩, ⟨27,6,false,(697871/1000000)⟩, ⟨28,5,true,(56077/100000)⟩, ⟨0,0,true,(13477/40000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((13477/40000),(259611/500000)), ((45373/250000),(301363/1000000)), ((695457/1000000),(819833/1000000)), ((56077/100000),(677089/1000000)), ((16857/31250),(73063/100000)), ((322761/500000),(13271/15625)), ((52771/100000),(697871/1000000)), ((17271/100000),(328811/1000000)), ((5051/8000),(789221/1000000)), ((634643/1000000),(220/251)), ((436351/500000),1), ((80451/500000),(147549/500000)), ((45373/250000),(268141/500000)), ((761143/1000000),1)]
def cutGroup8 : List Cut := [⟨1,1,true,(45373/250000)⟩, ⟨1,5,true,(322761/500000)⟩, ⟨29,11,true,(80451/500000)⟩, ⟨2,12,true,(45373/250000)⟩, ⟨4,2,true,(695457/1000000)⟩, ⟨5,11,false,(147549/500000)⟩, ⟨7,4,false,(73063/100000)⟩, ⟨8,2,false,(819833/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((13477/40000),(259611/500000)), ((45373/250000),(301363/1000000)), ((695457/1000000),(819833/1000000)), ((56077/100000),(39461/62500)), ((16857/31250),(73063/100000)), ((322761/500000),(207661/250000)), ((52771/100000),(697871/1000000)), ((175367/1000000),(328811/1000000)), ((5051/8000),(789221/1000000)), ((634643/1000000),(220/251)), ((45259/50000),1), ((80451/500000),(147549/500000)), ((45373/250000),(468273/1000000)), ((860863/1000000),1)]
def cutGroup9 : List Cut := [⟨8,10,true,(45259/50000)⟩, ⟨9,3,false,(126583/200000)⟩, ⟨31,3,false,(39461/62500)⟩, ⟨31,5,false,(83703/100000)⟩, ⟨11,5,false,(207661/250000)⟩, ⟨11,12,false,(468273/1000000)⟩, ⟨11,13,true,(860863/1000000)⟩, ⟨12,7,true,(175367/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((13477/40000),(259611/500000)), ((45373/250000),(301363/1000000)), ((695457/1000000),(819833/1000000)), ((56077/100000),(39461/62500)), ((16857/31250),(143189/200000)), ((322761/500000),(207661/250000)), ((553343/1000000),(68787/100000)), ((87691/500000),(328811/1000000)), ((647011/1000000),(186331/250000)), ((634643/1000000),(401879/500000)), ((45259/50000),1), ((80451/500000),(147549/500000)), ((45373/250000),(468273/1000000)), ((860863/1000000),1)]
def cutGroup10 : List Cut := [⟨13,8,false,(186331/250000)⟩, ⟨13,9,false,(408297/500000)⟩, ⟨32,9,false,(401879/500000)⟩, ⟨16,6,false,(68787/100000)⟩, ⟨17,4,false,(143189/200000)⟩, ⟨17,8,true,(647011/1000000)⟩, ⟨18,6,true,(553343/1000000)⟩, ⟨33,7,true,(87691/500000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((13477/40000),(60051/125000)), ((45373/250000),(301363/1000000)), ((695457/1000000),(819833/1000000)), ((56077/100000),(39461/62500)), ((280511/500000),(143189/200000)), ((322761/500000),(207661/250000)), ((570849/1000000),(68787/100000)), ((186719/1000000),(138493/500000)), ((647011/1000000),(186331/250000)), ((337677/500000),(401879/500000)), ((45259/50000),1), ((80451/500000),(147549/500000)), ((45373/250000),(468273/1000000)), ((860863/1000000),1)]
def cutGroup11 : List Cut := [⟨20,9,true,(337677/500000)⟩, ⟨21,7,false,(60441/200000)⟩, ⟨22,7,true,(186719/1000000)⟩, ⟨23,6,true,(570849/1000000)⟩, ⟨23,7,false,(138493/500000)⟩, ⟨24,4,true,(56077/100000)⟩, ⟨25,0,false,(60051/125000)⟩, ⟨25,4,true,(280511/500000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨26,1,false,(242941/1000000)⟩, ⟨26,3,true,(72997/125000)⟩, ⟨26,10,true,(938551/1000000)⟩, ⟨27,6,false,(666083/1000000)⟩, ⟨34,5,false,(101917/125000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state61, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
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
  have hbox := refineBox_sound hbox hf cutCheck9
  have hbox := refineBox_sound hbox hf cutCheck10
  have hbox := refineBox_sound hbox hf cutCheck11
  have hbox := refineBox_sound hbox hf cutCheck12
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAPR hBPR hCFP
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
  exact coordinate_bounds p hbox hs hstate61

end Stage1

namespace Stage2

def facts : List SFact := [Bracket.fact (9,3,6) false, Bracket.fact (9,4,7) false, Bracket.fact (3,5,7) false, Bracket.fact (7,8,9) false, Bracket.fact (6,8,9) true, Bracket.fact (1,7,8) false, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,7,9) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (2,4,6) false, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (3,5,6) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 4)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,6,8) false :: Bracket.fact (3,5,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) false hBPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) true hCFP, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-6692898491/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,6) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-44640582081/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,3,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    apply Bracket.fact_intro (0,4,6) false
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 6 true
            [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6])] ((-200967816299/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,4,6) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    apply Bracket.fact_intro (0,4,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((-2575810199/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,4,7) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (0,5,6) false) := by
    apply Bracket.fact_intro (0,5,6) false
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 6 true
            [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6])] ((-102683197723/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,5,6) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (0,5,7) false) := by
    apply Bracket.fact_intro (0,5,7) false
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((-1184875833/12500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (0,5,7) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-254101821919/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (0,6,9) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-37858046457/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (0,7,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-18948499091/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (0,7,9) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,4,6) false) := by
    apply Bracket.fact_intro (2,4,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 6 true
            [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3])] ((9102170983/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,4,6) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-97045127439/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (2,4,7) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-51406705711/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (2,1,6) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-211537052043/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (2,1,7) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-54967513813/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (2,6,9) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-160765388703/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb15 := (Bracket.fact (2,7,8) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-83368257377/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (2,7,9) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (3,7,9) true) := by
    apply Bracket.fact_intro (3,7,9) true
    have hl := p.domain.abs_clearance (a := 3) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 7 9 false
            [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9])] ((-807568153/12500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (3,7,9) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-255692148109/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb18 := (Bracket.fact (4,6,9) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-46200569357/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb19 := (Bracket.fact (5,6,8) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((40280196789/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb20 := (Bracket.fact (5,7,8) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((-5773171969/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb21 := (Bracket.fact (1,6,8) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (1,7,8) false) := by
    apply Bracket.fact_intro (1,7,8) false
    have hl := p.domain.abs_clearance (a := 1) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 1 7 8 true
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((-98308854309/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb22 := (Bracket.fact (1,7,8) false) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  have hf22 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-12854317099/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb23 := (Bracket.fact (6,8,9) true) :: tb22
  have ht23 : AllHold (SFact.Holds W) tb23 :=
    List.forall_mem_cons.mpr ⟨hf22,ht22⟩
  have hf23 : SFact.Holds W (Bracket.fact (7,8,9) false) := by
    apply Bracket.fact_intro (7,8,9) false
    have hl := p.domain.abs_clearance (a := 7) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 7 8 9 true
            [(1,[10, 13]), (-1,[9, 10]), (-1,[8, 13]), (-1,[11, 12]), (1,[8, 11]), (1,[9, 12])] ((23315134983/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb24 := (Bracket.fact (7,8,9) false) :: tb23
  have ht24 : AllHold (SFact.Holds W) tb24 :=
    List.forall_mem_cons.mpr ⟨hf23,ht23⟩
  have hf24 : SFact.Holds W (Bracket.fact (3,5,7) false) := by
    have hp : InTriangle (W 6) (W 3) (W 5) (W 2) := ⟨Bracket.read_sound (b := (3,5,6)) (sg := true) ht24 (by decide), Bracket.read_sound (b := (5,2,6)) (sg := true) ht24 (by decide), Bracket.read_sound (b := (2,3,6)) (sg := true) ht24 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 3) (W 5) (W 2) := by
      intro hq
      have hc := p.two_triangle_cost (i := 2) (j := 5) (k := 1) (by decide) (by decide) (by decide) hp hq
      have hcap := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 2 true
            [(-1,[1]), (1,[2])] ((638341/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
      change (347/500:ℝ) ≤ sarea (W 3) (W 5) (W 2) at hc
      norm_num [vertices,sixConfig,nConfig] at hc hcap
      linarith only [hc,hcap]
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 3 5 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,2,7)) (sg := true) ht24 (by decide)) (Bracket.read_sound (b := (2,3,7)) (sg := true) ht24 (by decide))
    apply Bracket.fact_intro (3,5,7) false
    exact h
  let tb25 := (Bracket.fact (3,5,7) false) :: tb24
  have ht25 : AllHold (SFact.Holds W) tb25 :=
    List.forall_mem_cons.mpr ⟨hf24,ht24⟩
  have hf25 : SFact.Holds W (Bracket.fact (9,4,7) false) := by
    have hout : ¬ InTriangle (W 7) (W 9) (W 4) (W 5) := by
      intro hq
      have hc := p.one_triangle_cost (i := 6) (j := 4) (k := 5) (by decide) (by decide) (by decide) 1 hq
      have hcap := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 9 4 5 true
            [(1,[]), (-1,[13]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), (1,[4, 13])] ((261867835407/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
      change (279/1000:ℝ) ≤ sarea (W 9) (W 4) (W 5) at hc
      norm_num [vertices,sixConfig,nConfig] at hc hcap
      linarith only [hc,hcap]
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 9 4 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,7)) (sg := true) ht25 (by decide)) (Bracket.read_sound (b := (5,9,7)) (sg := true) ht25 (by decide))
    apply Bracket.fact_intro (9,4,7) false
    exact h
  let tb26 := (Bracket.fact (9,4,7) false) :: tb25
  have ht26 : AllHold (SFact.Holds W) tb26 :=
    List.forall_mem_cons.mpr ⟨hf25,ht25⟩
  have hf26 : SFact.Holds W (Bracket.fact (9,3,6) false) := by
    have hp : InTriangle (W 7) (W 9) (W 3) (W 4) := ⟨Bracket.read_sound (b := (9,3,7)) (sg := true) ht26 (by decide), Bracket.read_sound (b := (3,4,7)) (sg := true) ht26 (by decide), Bracket.read_sound (b := (4,9,7)) (sg := true) ht26 (by decide)⟩
    have hout : ¬ InTriangle (W 6) (W 9) (W 3) (W 4) := by
      intro hq
      have hc := p.two_triangle_cost (i := 6) (j := 2) (k := 4) (by decide) (by decide) (by decide) hq hp
      have hcap := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 9 3 4 true
            [(1,[2, 3]), (-1,[2, 13]), (-1,[3, 12]), (1,[13])] ((7863102073/12500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
      change (347/500:ℝ) ≤ sarea (W 9) (W 3) (W 4) at hc
      norm_num [vertices,sixConfig,nConfig] at hc hcap
      linarith only [hc,hcap]
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 9 3 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (3,4,6)) (sg := true) ht26 (by decide)) (Bracket.read_sound (b := (4,9,6)) (sg := true) ht26 (by decide))
    apply Bracket.fact_intro (9,3,6) false
    exact h
  let tb27 := (Bracket.fact (9,3,6) false) :: tb26
  have ht27 : AllHold (SFact.Holds W) tb27 :=
    List.forall_mem_cons.mpr ⟨hf26,ht26⟩
  exact ht27

def seeds : List Endpoint := [⟨areaIndex (4,5,1), false, (39854155097/100000000000)⟩, ⟨areaIndex (3,5,8), false, (34421449963/100000000000)⟩, ⟨areaIndex (3,4,5), false, (4867775407/12500000000)⟩, ⟨areaIndex (0,4,5), false, (262236976939/500000000000)⟩, ⟨areaIndex (0,2,9), false, (10974759233/31250000000)⟩, ⟨areaIndex (5,7,8), true, (93/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (3,5,8), true, (279/1000)⟩, ⟨areaIndex (3,5,7), true, (93/1000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,7), true, (82593985951/500000000000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,4,9), true, (38720095217/125000000000)⟩, ⟨areaIndex (0,4,7), true, (93/1000)⟩, ⟨areaIndex (0,3,8), true, (279/1000)⟩, ⟨areaIndex (0,3,7), true, (44640582081/100000000000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,4), true, (95440695023/250000000000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,1) true (39854155097/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((39854155097/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (34421449963/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((34421449963/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (4867775407/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((4867775407/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (262236976939/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((262236976939/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (10974759233/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((10974759233/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (82593985951/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-82593985951/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,9) true (38720095217/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 9 false
              [(-1,[13]), (1,[0]), (1,[3, 12]), (-1,[0, 12])] ((-38720095217/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,7) true (44640582081/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 7 false
              [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-44640582081/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (95440695023/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-95440695023/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (3,5,8) 7
def clause : Clause := [(rel.index facts false).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,4,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,4,7,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,4,5,7,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,0,3,5,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,0,5,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C6

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause]
theorem clauses_hold (_p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel false (by decide) (by decide +kernel),
    equation_clause hs C2.rel true (by decide) (by decide +kernel),
    equation_clause hs C3.rel true (by decide) (by decide +kernel),
    equation_clause hs C4.rel false (by decide) (by decide +kernel),
    equation_clause hs C5.rel false (by decide) (by decide +kernel),
    equation_clause hs C6.rel false (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [11, 9, 7], ⟨areaIndex (3,4,5), true, (351187/1000000)⟩⟩, ⟨.polynomial 1, [2, 10, 6], ⟨areaIndex (3,7,8), false, (31643/200000)⟩⟩, ⟨.polynomial 2, [20, 14, 19, 15, 6], ⟨areaIndex (0,4,1), true, (183123/1000000)⟩⟩, ⟨.polynomial 3, [19, 13, 18, 14, 1], ⟨areaIndex (0,3,4), true, (553697/1000000)⟩⟩, ⟨.polynomial 4, [6, 2, 14, 13, 12], ⟨areaIndex (3,4,7), false, (189833/1000000)⟩⟩, ⟨.polynomial 5, [1, 12, 19, 4, 0], ⟨areaIndex (0,4,5), true, (221653/500000)⟩⟩, ⟨.polynomial 5, [9, 1, 2, 13, 5], ⟨areaIndex (0,4,7), false, (219/1600)⟩⟩, ⟨.polynomial 6, [1, 13, 4, 14, 7], ⟨areaIndex (0,4,7), true, (146177/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (0,4,7), true, (146177/1000000)⟩, ⟨areaIndex (0,4,7), false, (219/1600)⟩, ⟨areaIndex (0,4,5), true, (221653/500000)⟩, ⟨areaIndex (3,4,7), false, (189833/1000000)⟩, ⟨areaIndex (0,3,4), true, (553697/1000000)⟩, ⟨areaIndex (0,4,1), true, (183123/1000000)⟩, ⟨areaIndex (3,7,8), false, (31643/200000)⟩, ⟨areaIndex (3,4,5), true, (351187/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 4)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAPR hBPR hCFP
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  exact false_of_endpoints (index := areaIndex (0,4,7))
    (l := 0) (u := 1) (low := (146177/1000000)) (high := (219/1600))
    hstate0 (by decide +kernel) (by decide +kernel) (by norm_num)

end Stage2

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 4)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : False := by
  have hbox := Stage0.phaseOne_box p hc hEHP hEHQ hAPR hBPR hCFP
  have hbox := Stage1.phaseOne_box p hc hbox hEHP hEHQ hAPR hBPR hCFP
  exact Stage2.excluded p hc hbox hEHP hEHQ hAPR hBPR hCFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_EF.Rpmpmp
