module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCEF
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors

/-! The scalar contradiction of the BC/EF route rpmmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_EF.Rpmmpm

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

def facts : List SFact := [Bracket.fact (2,4,6) false, Bracket.fact (0,4,6) false, Bracket.fact (6,9,4) false, Bracket.fact (7,9,3) true, Bracket.fact (7,9,2) true, Bracket.fact (7,9,0) true, Bracket.fact (6,9,2) true, Bracket.fact (6,9,0) true, Bracket.fact (7,8,1) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,5) true, Bracket.fact (7,2,4) true, Bracket.fact (7,2,1) false, Bracket.fact (6,2,1) false, Bracket.fact (7,0,4) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,3) true, Bracket.fact (7,0,5) false, Bracket.fact (6,0,5) false, Bracket.fact (2,6,8) false, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,6,8) false, Bracket.fact (3,5,6) true, Bracket.fact (3,5,7) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 4)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,6,8) false :: Bracket.fact (3,5,6) true :: Bracket.fact (3,5,7) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) true hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, base_holds p hc⟩⟩⟩⟩⟩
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
  have hf1 : SFact.Holds W (Bracket.fact (6,0,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 6) (W 0) (W 2) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        ((hP 5)) (p.vertex_edge_nonneg 5 0) (p.vertex_edge_nonneg 5 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 0 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,5)) (sg := true) ht1 (by decide)) (Bracket.read_sound (b := (2,6,5)) (sg := true) ht1 (by decide))
    apply Bracket.fact_intro (6,0,5) false
    exact h
  let tb2 := (Bracket.fact (6,0,5) false) :: tb1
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
  have hf4 : SFact.Holds W (Bracket.fact (6,0,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 0) (W 6) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 2 (j := 1) (k := 6) (by decide) (by decide)) ((hP 2).le) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 6 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,1,3)) (sg := true) ht4 (by decide)) (Bracket.read_sound (b := (1,0,3)) (sg := true) ht4 (by decide))
    apply Bracket.fact_intro (6,0,3) true
    change 0 < sarea (W 6) (W 0) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb5 := (Bracket.fact (6,0,3) true) :: tb4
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
  have hf8 : SFact.Holds W (Bracket.fact (7,2,4) true) := by
    have hout : ¬ InTriangle (W 4) (W 2) (W 7) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 4 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 4).le) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 2 7 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,1,4)) (sg := true) ht8 (by decide)) (Bracket.read_sound (b := (1,2,4)) (sg := true) ht8 (by decide))
    apply Bracket.fact_intro (7,2,4) true
    change 0 < sarea (W 7) (W 2) (W 4)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb9 := (Bracket.fact (7,2,4) true) :: tb8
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
  have hf10 : SFact.Holds W (Bracket.fact (7,8,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        ((hQ 0)) (p.vertex_edge_nonneg 0 3) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,0)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (4,7,0)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (7,8,0) false
    exact h
  let tb11 := (Bracket.fact (7,8,0) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (7,8,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hQ 1)) (p.vertex_edge_nonneg 1 3) (p.vertex_edge_nonneg 1 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,2)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (4,7,2)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (7,8,2) false
    exact h
  let tb12 := (Bracket.fact (7,8,2) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (7,8,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hQ 7)) (p.vertex_edge_nonneg 7 3) (p.vertex_edge_nonneg 7 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,1)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (4,7,1)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (7,8,1) false
    exact h
  let tb13 := (Bracket.fact (7,8,1) false) :: tb12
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
  have hf18 : SFact.Holds W (Bracket.fact (6,9,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 6) (W 9) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        ((hP 4)) (p.vertex_edge_nonneg 4 6) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,4)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (1,6,4)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (6,9,4) false
    exact h
  let tb19 := (Bracket.fact (6,9,4) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    have hp : InTriangle (W 7) (W 0) (W 4) (W 5) := ⟨Bracket.read_sound (b := (0,4,7)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (4,5,7)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (5,0,7)) (sg := true) ht19 (by decide)⟩
    have hout : ¬ InTriangle (W 6) (W 0) (W 4) (W 5) := by
      intro hq
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hq hp
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (5,0,6)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (0,4,6) false
    exact h
  let tb20 := (Bracket.fact (0,4,6) false) :: tb19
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

def seeds : List Endpoint := [⟨areaIndex (4,5,8), false, (27134527/55220000)⟩, ⟨areaIndex (4,5,1), false, (31657/55000)⟩, ⟨areaIndex (3,4,5), false, (31657/55000)⟩, ⟨areaIndex (2,5,8), false, (2908323117/3465055000)⟩, ⟨areaIndex (2,5,1), false, (2908323117/3465055000)⟩, ⟨areaIndex (2,4,1), false, (220/251)⟩, ⟨areaIndex (2,4,5), false, (69/100)⟩, ⟨areaIndex (2,3,7), false, (41580/63001)⟩, ⟨areaIndex (2,3,1), false, (41580/63001)⟩, ⟨areaIndex (2,3,5), false, (189/251)⟩, ⟨areaIndex (2,3,4), false, (41580/63001)⟩, ⟨areaIndex (0,5,8), false, (220/251)⟩, ⟨areaIndex (0,4,8), false, (189/251)⟩, ⟨areaIndex (0,4,5), false, (69/100)⟩, ⟨areaIndex (0,3,4), false, (2908323117/3465055000)⟩, ⟨areaIndex (6,7,8), true, (93/1000)⟩, ⟨areaIndex (5,6,7), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (4,7,8), true, (93/1000)⟩, ⟨areaIndex (4,6,7), true, (93/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,6), true, (279/1000)⟩, ⟨areaIndex (4,5,1), true, (279/1000)⟩, ⟨areaIndex (3,6,8), true, (93/1000)⟩, ⟨areaIndex (3,6,7), true, (93/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,7), true, (93/1000)⟩, ⟨areaIndex (3,5,6), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,6), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,5), true, (279/1000)⟩, ⟨areaIndex (2,6,8), true, (93/1000)⟩, ⟨areaIndex (2,6,7), true, (93/1000)⟩, ⟨areaIndex (2,1,9), true, (93/1000)⟩, ⟨areaIndex (2,5,1), true, (190743992899/759275000000)⟩, ⟨areaIndex (2,4,8), true, (279/1000)⟩, ⟨areaIndex (2,4,6), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (23343/55000)⟩, ⟨areaIndex (2,4,5), true, (279/1000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,7), true, (279/1000)⟩, ⟨areaIndex (2,3,4), true, (279/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,6,7), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,5,1), true, (93/1000)⟩, ⟨areaIndex (0,4,7), true, (93/1000)⟩, ⟨areaIndex (0,4,5), true, (279/1000)⟩, ⟨areaIndex (0,3,8), true, (93/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,5), true, (23343/55000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,5), true, (556731883/3465055000)⟩, ⟨areaIndex (0,2,4), true, (556731883/3465055000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds (p.upper_in_radial_octagon 0 p.upperP) (p.upper_in_radial_octagon 1 p.upperQ)
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,8) true (27134527/55220000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((27134527/55220000))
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
    cap_seed hs (2,5,1) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((2908323117/3465055000))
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
    cap_seed hs (2,3,7) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 3 7 true
              [(1,[2, 9]), (-1,[1, 9])] ((41580/63001))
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
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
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
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (3,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨4,2,5,1,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨4,2,5,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨4,3,5,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨5,0,3,4,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨5,3,4,1,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨7,2,3,4,5⟩
def clause : Clause := [(rel.index facts false).getD []]
end C7

namespace C8
def rel : Relation := Relation.six 0 3 2 4 5 6
def clause : Clause := [(rel.index facts false).getD []]
end C8

namespace C9
def rel : Relation := Relation.six 6 7 2 4 5 1
def clause : Clause := [(rel.index facts true).getD []]
end C9

namespace C10
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C10

namespace C11
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C11

namespace C12
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C12

namespace C13
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C13

namespace C14
def rel : Relation := Relation.supportPent (1,2,3,7,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C14

namespace C15
def rel : Relation := Relation.supportPent (5,6,3,8,4) true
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
def terms : SignedPoly := earSupportTerms (1,5,4,6,2) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C19

namespace C20
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C22

namespace C23
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def rel : Relation := Relation.six 2 8 3 4 5 6
def clause : Clause := [(rel.index facts false).getD []]
end C25

namespace C26
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def rel : Relation := Relation.six 4 7 2 3 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C27

namespace C28
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def rel : Relation := Relation.six 1 7 2 4 5 6
def clause : Clause := [(rel.index facts false).getD []]
end C34

namespace C35
def rel : Relation := Relation.six 2 5 0 3 6 8
def clause : Clause := [(rel.index facts false).getD []]
end C35

namespace C36
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def rel : Relation := Relation.plucker ⟨1,0,2,3,5⟩
def clause : Clause := [(rel.index facts false).getD []]
end C39

namespace C40
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [(rel.index facts false).getD []]
end C40

namespace C41
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C42

namespace C43
def rel : Relation := Relation.six 3 5 0 2 4 6
def clause : Clause := [(rel.index facts false).getD []]
end C43

namespace C44
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C45

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel true (by decide) (by decide +kernel),
    equation_clause hs C2.rel false (by decide) (by decide +kernel),
    equation_clause hs C3.rel false (by decide) (by decide +kernel),
    equation_clause hs C4.rel false (by decide) (by decide +kernel),
    equation_clause hs C5.rel true (by decide) (by decide +kernel),
    equation_clause hs C6.rel true (by decide) (by decide +kernel),
    equation_clause hs C7.rel false (by decide) (by decide +kernel),
    equation_clause hs C8.rel false (by decide) (by decide +kernel),
    equation_clause hs C9.rel true (by decide) (by decide +kernel),
    equation_clause hs C10.rel true (by decide) (by decide +kernel),
    equation_clause hs C11.rel true (by decide) (by decide +kernel),
    equation_clause hs C12.rel true (by decide) (by decide +kernel),
    equation_clause hs C13.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (1,2,3,7,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,6,3,8,4) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C16.terms (by simpa [C16.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C17.terms (by
      have h := p.upper_area.1
      norm_num [C17.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C18.terms (by
      have h := p.upper_area.2
      norm_num [C18.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 1 5 4 6 2 false (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (1,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,6) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,6,2) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,6,2) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    equation_clause hs C20.rel true (by decide) (by decide +kernel),
    equation_clause hs C21.rel true (by decide) (by decide +kernel),
    equation_clause hs C22.rel false (by decide) (by decide +kernel),
    equation_clause hs C23.rel true (by decide) (by decide +kernel),
    equation_clause hs C24.rel true (by decide) (by decide +kernel),
    equation_clause hs C25.rel false (by decide) (by decide +kernel),
    equation_clause hs C26.rel true (by decide) (by decide +kernel),
    equation_clause hs C27.rel false (by decide) (by decide +kernel),
    equation_clause hs C28.rel true (by decide) (by decide +kernel),
    equation_clause hs C29.rel true (by decide) (by decide +kernel),
    equation_clause hs C30.rel true (by decide) (by decide +kernel),
    equation_clause hs C31.rel true (by decide) (by decide +kernel),
    equation_clause hs C32.rel true (by decide) (by decide +kernel),
    equation_clause hs C33.rel true (by decide) (by decide +kernel),
    equation_clause hs C34.rel false (by decide) (by decide +kernel),
    equation_clause hs C35.rel false (by decide) (by decide +kernel),
    equation_clause hs C36.rel true (by decide) (by decide +kernel),
    equation_clause hs C37.rel true (by decide) (by decide +kernel),
    equation_clause hs C38.rel true (by decide) (by decide +kernel),
    equation_clause hs C39.rel false (by decide) (by decide +kernel),
    equation_clause hs C40.rel false (by decide) (by decide +kernel),
    equation_clause hs C41.rel false (by decide) (by decide +kernel),
    equation_clause hs C42.rel false (by decide) (by decide +kernel),
    equation_clause hs C43.rel false (by decide) (by decide +kernel),
    equation_clause hs C44.rel true (by decide) (by decide +kernel),
    equation_clause hs C45.rel true (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [2, 27, 21], ⟨areaIndex (3,4,7), false, (194791/500000)⟩⟩, ⟨.polynomial 1, [2, 22, 21], ⟨areaIndex (5,1,7), false, (194791/500000)⟩⟩, ⟨.polynomial 2, [42, 24, 41, 25, 8], ⟨areaIndex (4,1,6), true, (3269/15625)⟩⟩, ⟨.polynomial 3, [44, 23, 43, 24, 4], ⟨areaIndex (2,4,7), true, (22731/200000)⟩⟩, ⟨.polynomial 4, [37, 24, 36, 25, 5], ⟨areaIndex (3,4,7), true, (22731/200000)⟩⟩, ⟨.polynomial 5, [58, 26, 55, 32, 7], ⟨areaIndex (0,5,7), true, (22731/200000)⟩⟩, ⟨.polynomial 6, [35, 27, 33, 29, 8], ⟨areaIndex (5,1,7), true, (22731/200000)⟩⟩, ⟨.polynomial 7, [50, 28, 3, 34, 6], ⟨areaIndex (2,5,7), true, (93733/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (2,5,7), true, (93733/1000000)⟩, ⟨areaIndex (5,1,7), true, (22731/200000)⟩, ⟨areaIndex (0,5,7), true, (22731/200000)⟩, ⟨areaIndex (3,4,7), true, (22731/200000)⟩, ⟨areaIndex (2,4,7), true, (22731/200000)⟩, ⟨areaIndex (4,1,6), true, (3269/15625)⟩, ⟨areaIndex (5,1,7), false, (194791/500000)⟩, ⟨areaIndex (3,4,7), false, (194791/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [49, 60, 30, 66, 47, 61, 22], ⟨areaIndex (2,5,6), true, (54427/500000)⟩⟩, ⟨.polynomial 9, [32, 44, 46, 28, 49, 25, 15], ⟨areaIndex (1,6,7), true, (32167/250000)⟩⟩, ⟨.polynomial 10, [59, 4, 31], ⟨areaIndex (0,4,5), true, (59931/200000)⟩⟩, ⟨.polynomial 11, [6, 38, 32], ⟨areaIndex (3,4,5), true, (59931/200000)⟩⟩, ⟨.polynomial 12, [38, 37, 2], ⟨areaIndex (3,1,7), true, (78667/250000)⟩⟩, ⟨.polynomial 13, [34, 33, 6], ⟨areaIndex (4,5,1), true, (59931/200000)⟩⟩, ⟨.polynomial 14, [51, 12], ⟨areaIndex (2,1,7), true, (38887/250000)⟩⟩, ⟨.polynomial 15, [37, 15], ⟨areaIndex (5,6,8), true, (18123/125000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (5,6,8), true, (18123/125000)⟩, ⟨areaIndex (2,1,7), true, (38887/250000)⟩, ⟨areaIndex (4,5,1), true, (59931/200000)⟩, ⟨areaIndex (3,1,7), true, (78667/250000)⟩, ⟨areaIndex (3,4,5), true, (59931/200000)⟩, ⟨areaIndex (0,4,5), true, (59931/200000)⟩, ⟨areaIndex (1,6,7), true, (32167/250000)⟩, ⟨areaIndex (2,5,6), true, (54427/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [60], ⟨areaIndex (2,3,1), true, (279/1000)⟩⟩, ⟨.polynomial 17, [3], ⟨areaIndex (3,4,1), false, (140069/200000)⟩⟩, ⟨.polynomial 18, [6], ⟨areaIndex (3,5,1), false, (140069/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 0,8, true⟩, [32, 40, 13, 68, 31, 30], ⟨areaIndex (0,7,8), false, (147603/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,1, false⟩, [33, 41, 14, 69, 75, 25, 24], ⟨areaIndex (2,1,7), false, (370407/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [34, 42, 15, 70, 75, 60, 12], ⟨areaIndex (2,6,7), true, (2973/31250)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [2, 37, 67, 68, 80, 65, 64], ⟨areaIndex (2,3,6), true, (58219/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [33, 54, 62, 0, 79, 76, 12], ⟨areaIndex (0,5,6), true, (44471/200000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (0,5,6), true, (44471/200000)⟩, ⟨areaIndex (2,3,6), true, (58219/500000)⟩, ⟨areaIndex (2,6,7), true, (2973/31250)⟩, ⟨areaIndex (2,1,7), false, (370407/500000)⟩, ⟨areaIndex (0,7,8), false, (147603/200000)⟩, ⟨areaIndex (3,5,1), false, (140069/200000)⟩, ⟨areaIndex (3,4,1), false, (140069/200000)⟩, ⟨areaIndex (2,3,1), true, (279/1000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [34, 55, 63, 1, 61, 53, 10], ⟨areaIndex (5,1,6), true, (284169/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [35, 56, 64, 2, 10, 12, 45], ⟨areaIndex (1,6,7), true, (133049/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [33, 51, 4, 3, 64, 56, 44], ⟨areaIndex (4,6,8), true, (119209/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,1, false⟩, [33, 48, 19, 23, 10, 9, 8], ⟨areaIndex (3,1,7), false, (568347/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [30, 49, 55, 23, 81, 17], ⟨areaIndex (0,5,7), true, (1828/15625)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,3, true⟩, [31, 50, 56, 24, 39, 38], ⟨areaIndex (2,3,7), false, (308149/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [32, 51, 57, 25, 59, 16], ⟨areaIndex (5,1,7), true, (1828/15625)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [13, 28, 57, 62, 89, 88, 86], ⟨areaIndex (0,2,6), true, (50993/500000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (0,2,6), true, (50993/500000)⟩, ⟨areaIndex (5,1,7), true, (1828/15625)⟩, ⟨areaIndex (2,3,7), false, (308149/500000)⟩, ⟨areaIndex (0,5,7), true, (1828/15625)⟩, ⟨areaIndex (3,1,7), false, (568347/1000000)⟩, ⟨areaIndex (4,6,8), true, (119209/1000000)⟩, ⟨areaIndex (1,6,7), true, (133049/1000000)⟩, ⟨areaIndex (5,1,6), true, (284169/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [13, 7, 58, 60, 20, 64], ⟨areaIndex (3,4,6), true, (1923/20000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [14, 8, 59, 61, 14], ⟨areaIndex (5,1,6), false, (102869/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,1, false⟩, [6, 8, 59, 60, 42, 13], ⟨areaIndex (2,1,6), false, (18771/31250)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [7, 9, 60, 61, 17, 55], ⟨areaIndex (4,1,6), false, (455929/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [37, 5, 56, 57, 24, 68], ⟨areaIndex (3,4,7), true, (1828/15625)⟩⟩, ⟨.polynomial 19, [3, 2], ⟨areaIndex (2,5,1), false, (19043/25000)⟩⟩, ⟨.polynomial 20, [87, 9, 59], ⟨areaIndex (0,4,5), true, (18937/62500)⟩⟩, ⟨.polynomial 21, [16, 78, 6], ⟨areaIndex (2,3,4), true, (76397/250000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (2,3,4), true, (76397/250000)⟩, ⟨areaIndex (0,4,5), true, (18937/62500)⟩, ⟨areaIndex (2,5,1), false, (19043/25000)⟩, ⟨areaIndex (3,4,7), true, (1828/15625)⟩, ⟨areaIndex (4,1,6), false, (455929/1000000)⟩, ⟨areaIndex (2,1,6), false, (18771/31250)⟩, ⟨areaIndex (5,1,6), false, (102869/200000)⟩, ⟨areaIndex (3,4,6), true, (1923/20000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 22, [79, 74, 13], ⟨areaIndex (2,4,8), true, (305209/1000000)⟩⟩, ⟨.polynomial 0, [4, 68, 62], ⟨areaIndex (3,4,5), true, (18937/62500)⟩⟩, ⟨.polynomial 23, [70, 68, 17], ⟨areaIndex (3,5,1), true, (470169/1000000)⟩⟩, ⟨.polynomial 1, [64, 63, 12], ⟨areaIndex (4,5,1), true, (18937/62500)⟩⟩, ⟨.polynomial 24, [4, 1, 27, 2, 26], ⟨areaIndex (2,3,5), true, (325857/1000000)⟩⟩, ⟨.polynomial 2, [85, 67, 84, 1, 9], ⟨areaIndex (2,4,5), true, (321521/1000000)⟩⟩, ⟨.polynomial 4, [4, 66, 78, 67, 47], ⟨areaIndex (3,4,7), true, (117531/1000000)⟩⟩, ⟨.polynomial 5, [100, 68, 8, 74, 49], ⟨areaIndex (0,5,7), true, (117531/1000000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (0,5,7), true, (117531/1000000)⟩, ⟨areaIndex (3,4,7), true, (117531/1000000)⟩, ⟨areaIndex (2,4,5), true, (321521/1000000)⟩, ⟨areaIndex (2,3,5), true, (325857/1000000)⟩, ⟨areaIndex (4,5,1), true, (18937/62500)⟩, ⟨areaIndex (3,5,1), true, (470169/1000000)⟩, ⟨areaIndex (3,4,5), true, (18937/62500)⟩, ⟨areaIndex (2,4,8), true, (305209/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 6, [5, 69, 75, 4, 50], ⟨areaIndex (5,1,7), true, (124923/1000000)⟩⟩, ⟨.polynomial 25, [7, 83, 71, 91, 77, 8, 52], ⟨areaIndex (3,4,6), true, (1536/15625)⟩⟩, ⟨.polynomial 26, [4, 76, 72, 33, 89, 7, 32], ⟨areaIndex (2,5,6), true, (54069/250000)⟩⟩, ⟨.polynomial 27, [6, 71, 88, 4, 34, 72, 32], ⟨areaIndex (2,4,7), true, (122479/1000000)⟩⟩, ⟨.polynomial 28, [12, 3, 92, 79, 35, 73, 34], ⟨areaIndex (2,5,7), true, (36979/250000)⟩⟩, ⟨.polynomial 10, [102, 5, 74], ⟨areaIndex (0,4,5), true, (303531/1000000)⟩⟩, ⟨.polynomial 29, [31, 93, 4], ⟨areaIndex (2,3,4), true, (153871/500000)⟩⟩, ⟨.polynomial 30, [32, 4, 83], ⟨areaIndex (2,3,5), true, (212857/500000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (2,3,5), true, (212857/500000)⟩, ⟨areaIndex (2,3,4), true, (153871/500000)⟩, ⟨areaIndex (0,4,5), true, (303531/1000000)⟩, ⟨areaIndex (2,5,7), true, (36979/250000)⟩, ⟨areaIndex (2,4,7), true, (122479/1000000)⟩, ⟨areaIndex (2,5,6), true, (54069/250000)⟩, ⟨areaIndex (3,4,6), true, (1536/15625)⟩, ⟨areaIndex (5,1,7), true, (124923/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 31, [4, 3, 77], ⟨areaIndex (2,4,5), true, (72679/200000)⟩⟩, ⟨.polynomial 11, [10, 84, 78], ⟨areaIndex (3,4,5), true, (303531/1000000)⟩⟩, ⟨.polynomial 13, [79, 78, 9], ⟨areaIndex (4,5,1), true, (310923/1000000)⟩⟩, ⟨.polynomial 16, [4], ⟨areaIndex (2,3,1), true, (153871/500000)⟩⟩, ⟨.polynomial 17, [1], ⟨areaIndex (3,4,1), false, (689077/1000000)⟩⟩, ⟨.polynomial 18, [3], ⟨areaIndex (3,5,1), false, (696469/1000000)⟩⟩, ⟨.polynomial 18, [19], ⟨areaIndex (3,4,5), false, (529831/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [76, 84, 15, 112, 31, 102, 12], ⟨areaIndex (2,6,7), true, (55413/500000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (2,6,7), true, (55413/500000)⟩, ⟨areaIndex (3,4,5), false, (529831/1000000)⟩, ⟨areaIndex (3,5,1), false, (696469/1000000)⟩, ⟨areaIndex (3,4,1), false, (689077/1000000)⟩, ⟨areaIndex (2,3,1), true, (153871/500000)⟩, ⟨areaIndex (4,5,1), true, (310923/1000000)⟩, ⟨areaIndex (3,4,5), true, (303531/1000000)⟩, ⟨areaIndex (2,4,5), true, (72679/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [75, 48, 109, 40, 122, 8, 106], ⟨areaIndex (2,3,6), true, (64151/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [75, 15, 104, 0, 121, 118, 11], ⟨areaIndex (0,5,6), true, (225607/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [76, 16, 105, 1, 103, 23, 7], ⟨areaIndex (5,1,6), true, (293677/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [37, 92, 3, 2, 26, 97, 85], ⟨areaIndex (4,6,8), true, (62511/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [5, 89, 95, 21, 121, 14], ⟨areaIndex (0,5,7), true, (5111/40000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,3, true⟩, [6, 90, 96, 22, 79, 78], ⟨areaIndex (2,3,7), false, (302247/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [7, 91, 97, 23, 10, 110, 107], ⟨areaIndex (2,1,7), true, (291541/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [8, 92, 98, 24, 28, 12], ⟨areaIndex (5,1,7), true, (137103/1000000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (5,1,7), true, (137103/1000000)⟩, ⟨areaIndex (2,1,7), true, (291541/1000000)⟩, ⟨areaIndex (2,3,7), false, (302247/500000)⟩, ⟨areaIndex (0,5,7), true, (5111/40000)⟩, ⟨areaIndex (4,6,8), true, (62511/500000)⟩, ⟨areaIndex (5,1,6), true, (293677/1000000)⟩, ⟨areaIndex (0,5,6), true, (225607/1000000)⟩, ⟨areaIndex (2,3,6), true, (64151/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 2,1, true⟩, [10, 5, 98, 100, 12, 109], ⟨areaIndex (2,1,6), true, (163309/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [74, 1, 93, 94, 16, 113], ⟨areaIndex (2,4,7), true, (127291/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, false⟩, [75, 2, 94, 95, 79, 36], ⟨areaIndex (2,1,7), false, (71633/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [76, 3, 95, 96, 114, 24, 2], ⟨areaIndex (2,6,7), true, (62139/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [77, 4, 96, 97, 18, 108], ⟨areaIndex (3,4,7), true, (58809/500000)⟩⟩, ⟨.polynomial 20, [126, 8, 98], ⟨areaIndex (0,4,5), true, (12551/40000)⟩⟩, ⟨.polynomial 21, [13, 117, 28], ⟨areaIndex (2,3,4), true, (159803/500000)⟩⟩, ⟨.polynomial 32, [14, 28, 107], ⟨areaIndex (2,3,5), true, (218789/500000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (2,3,5), true, (218789/500000)⟩, ⟨areaIndex (2,3,4), true, (159803/500000)⟩, ⟨areaIndex (0,4,5), true, (12551/40000)⟩, ⟨areaIndex (3,4,7), true, (58809/500000)⟩, ⟨areaIndex (2,6,7), true, (62139/500000)⟩, ⟨areaIndex (2,1,7), false, (71633/100000)⟩, ⟨areaIndex (2,4,7), true, (127291/1000000)⟩, ⟨areaIndex (2,1,6), true, (163309/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 33, [6, 27, 101], ⟨areaIndex (2,4,5), true, (368207/1000000)⟩⟩, ⟨.polynomial 22, [120, 115, 13], ⟨areaIndex (2,4,8), true, (155511/500000)⟩⟩, ⟨.polynomial 0, [5, 109, 103], ⟨areaIndex (3,4,5), true, (151809/500000)⟩⟩, ⟨.polynomial 23, [111, 109, 16], ⟨areaIndex (3,5,1), true, (479677/1000000)⟩⟩, ⟨.polynomial 1, [105, 104, 12], ⟨areaIndex (4,5,1), true, (323103/1000000)⟩⟩, ⟨.polynomial 4, [2, 105, 117, 106, 86], ⟨areaIndex (3,4,7), true, (1838/15625)⟩⟩, ⟨.polynomial 5, [139, 107, 8, 113, 23], ⟨areaIndex (0,5,7), true, (129573/1000000)⟩⟩, ⟨.polynomial 6, [3, 108, 114, 2, 24], ⟨areaIndex (5,1,7), true, (14091/100000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (5,1,7), true, (14091/100000)⟩, ⟨areaIndex (0,5,7), true, (129573/1000000)⟩, ⟨areaIndex (3,4,7), true, (1838/15625)⟩, ⟨areaIndex (4,5,1), true, (323103/1000000)⟩, ⟨areaIndex (3,5,1), true, (479677/1000000)⟩, ⟨areaIndex (3,4,5), true, (151809/500000)⟩, ⟨areaIndex (2,4,8), true, (155511/500000)⟩, ⟨areaIndex (2,4,5), true, (368207/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 25, [5, 122, 110, 130, 116, 6, 91], ⟨areaIndex (3,4,6), true, (99017/1000000)⟩⟩, ⟨.polynomial 26, [8, 115, 111, 29, 128, 5, 28], ⟨areaIndex (2,5,6), true, (119517/500000)⟩⟩, ⟨.polynomial 27, [10, 110, 127, 4, 30, 111, 28], ⟨areaIndex (2,4,7), true, (141953/1000000)⟩⟩, ⟨.polynomial 28, [12, 3, 131, 118, 31, 112, 30], ⟨areaIndex (2,5,7), true, (164171/1000000)⟩⟩, ⟨.polynomial 34, [114, 21, 2, 112, 131, 4, 98], ⟨areaIndex (1,6,7), true, (169093/1000000)⟩⟩, ⟨.polynomial 10, [142, 6, 114], ⟨areaIndex (0,4,5), true, (315573/1000000)⟩⟩, ⟨.polynomial 29, [29, 133, 5], ⟨areaIndex (2,3,4), true, (320319/1000000)⟩⟩, ⟨.polynomial 30, [30, 5, 123], ⟨areaIndex (2,3,5), true, (28771/62500)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (2,3,5), true, (28771/62500)⟩, ⟨areaIndex (2,3,4), true, (320319/1000000)⟩, ⟨areaIndex (0,4,5), true, (315573/1000000)⟩, ⟨areaIndex (1,6,7), true, (169093/1000000)⟩, ⟨areaIndex (2,5,7), true, (164171/1000000)⟩, ⟨areaIndex (2,4,7), true, (141953/1000000)⟩, ⟨areaIndex (2,5,6), true, (119517/500000)⟩, ⟨areaIndex (3,4,6), true, (99017/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 31, [5, 4, 117], ⟨areaIndex (2,4,5), true, (99781/250000)⟩⟩, ⟨.polynomial 11, [11, 124, 118], ⟨areaIndex (3,4,5), true, (18977/62500)⟩⟩, ⟨.polynomial 13, [119, 118, 10], ⟨areaIndex (4,5,1), true, (32691/100000)⟩⟩, ⟨.polynomial 16, [4], ⟨areaIndex (2,3,1), true, (320319/1000000)⟩⟩, ⟨.polynomial 17, [1], ⟨areaIndex (3,4,1), false, (67309/100000)⟩⟩, ⟨.polynomial 18, [3], ⟨areaIndex (3,5,1), false, (43523/62500)⟩⟩, ⟨.polynomial 18, [18], ⟨areaIndex (3,4,5), false, (520323/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [114, 87, 148, 37, 161, 7, 145], ⟨areaIndex (2,3,6), true, (16497/125000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (2,3,6), true, (16497/125000)⟩, ⟨areaIndex (3,4,5), false, (520323/1000000)⟩, ⟨areaIndex (3,5,1), false, (43523/62500)⟩, ⟨areaIndex (3,4,1), false, (67309/100000)⟩, ⟨areaIndex (2,3,1), true, (320319/1000000)⟩, ⟨areaIndex (4,5,1), true, (32691/100000)⟩, ⟨areaIndex (3,4,5), true, (18977/62500)⟩, ⟨areaIndex (2,4,5), true, (99781/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [114, 15, 143, 0, 160, 157, 10], ⟨areaIndex (0,5,6), true, (22881/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [115, 16, 144, 1, 142, 21, 6], ⟨areaIndex (5,1,6), true, (149273/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [36, 131, 30, 2, 24, 136, 124], ⟨areaIndex (4,6,8), true, (63271/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,1, false⟩, [113, 128, 15, 16, 7, 6, 5], ⟨areaIndex (3,1,7), false, (276899/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [5, 129, 135, 22, 161, 14], ⟨areaIndex (0,5,7), true, (66131/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,3, true⟩, [6, 130, 136, 23, 119, 118], ⟨areaIndex (2,3,7), false, (601781/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [7, 131, 137, 24, 26, 11], ⟨areaIndex (5,1,7), true, (28833/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,1, true⟩, [9, 5, 137, 139, 11, 148], ⟨areaIndex (2,1,6), true, (170877/1000000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (2,1,6), true, (170877/1000000)⟩, ⟨areaIndex (5,1,7), true, (28833/200000)⟩, ⟨areaIndex (2,3,7), false, (601781/1000000)⟩, ⟨areaIndex (0,5,7), true, (66131/500000)⟩, ⟨areaIndex (3,1,7), false, (276899/500000)⟩, ⟨areaIndex (4,6,8), true, (63271/500000)⟩, ⟨areaIndex (5,1,6), true, (149273/500000)⟩, ⟨areaIndex (0,5,6), true, (22881/100000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [10, 6, 138, 140, 10], ⟨areaIndex (5,1,6), false, (15949/31250)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,1, false⟩, [5, 20, 138, 139, 121, 38], ⟨areaIndex (2,1,6), false, (289417/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [115, 3, 134, 135, 153, 24, 2], ⟨areaIndex (2,6,7), true, (64589/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [116, 4, 135, 136, 17, 147], ⟨areaIndex (3,4,7), true, (23527/200000)⟩⟩, ⟨.polynomial 19, [3, 2], ⟨areaIndex (2,5,1), false, (742841/1000000)⟩⟩, ⟨.polynomial 20, [166, 8, 138], ⟨areaIndex (0,4,5), true, (159131/500000)⟩⟩, ⟨.polynomial 21, [14, 157, 29], ⟨areaIndex (2,3,4), true, (323993/1000000)⟩⟩, ⟨.polynomial 32, [15, 29, 147], ⟨areaIndex (2,3,5), true, (46401/100000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (2,3,5), true, (46401/100000)⟩, ⟨areaIndex (2,3,4), true, (323993/1000000)⟩, ⟨areaIndex (0,4,5), true, (159131/500000)⟩, ⟨areaIndex (2,5,1), false, (742841/1000000)⟩, ⟨areaIndex (3,4,7), true, (23527/200000)⟩, ⟨areaIndex (2,6,7), true, (64589/500000)⟩, ⟨areaIndex (2,1,6), false, (289417/500000)⟩, ⟨areaIndex (5,1,6), false, (15949/31250)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 22, [159, 154, 13], ⟨areaIndex (2,4,8), true, (156271/500000)⟩⟩, ⟨.polynomial 0, [5, 148, 142], ⟨areaIndex (3,4,5), true, (60727/200000)⟩⟩, ⟨.polynomial 23, [150, 148, 16], ⟨areaIndex (3,5,1), true, (242273/500000)⟩⟩, ⟨.polynomial 1, [144, 143, 12], ⟨areaIndex (4,5,1), true, (66033/200000)⟩⟩, ⟨.polynomial 5, [177, 145, 6, 151, 21], ⟨areaIndex (0,5,7), true, (132743/1000000)⟩⟩, ⟨.polynomial 6, [2, 146, 152, 1, 22], ⟨areaIndex (5,1,7), true, (145617/1000000)⟩⟩, ⟨.polynomial 25, [4, 160, 148, 168, 154, 5, 129], ⟨areaIndex (3,4,6), true, (24797/250000)⟩⟩, ⟨.polynomial 26, [30, 153, 149, 27, 166, 4, 26], ⟨areaIndex (2,5,6), true, (254869/1000000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (2,5,6), true, (254869/1000000)⟩, ⟨areaIndex (3,4,6), true, (24797/250000)⟩, ⟨areaIndex (5,1,7), true, (145617/1000000)⟩, ⟨areaIndex (0,5,7), true, (132743/1000000)⟩, ⟨areaIndex (4,5,1), true, (66033/200000)⟩, ⟨areaIndex (3,5,1), true, (242273/500000)⟩, ⟨areaIndex (3,4,5), true, (60727/200000)⟩, ⟨areaIndex (2,4,8), true, (156271/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 27, [8, 148, 165, 12, 28, 149, 26], ⟨areaIndex (2,4,7), true, (9199/62500)⟩⟩, ⟨.polynomial 28, [10, 3, 169, 156, 29, 150, 28], ⟨areaIndex (2,5,7), true, (2703/15625)⟩⟩, ⟨.polynomial 10, [179, 5, 151], ⟨areaIndex (0,4,5), true, (318743/1000000)⟩⟩, ⟨.polynomial 29, [27, 170, 4], ⟨areaIndex (2,3,4), true, (81041/250000)⟩⟩, ⟨.polynomial 30, [28, 4, 160], ⟨areaIndex (2,3,5), true, (95969/200000)⟩⟩, ⟨.polynomial 31, [4, 3, 154], ⟨areaIndex (2,4,5), true, (51647/125000)⟩⟩, ⟨.polynomial 13, [155, 154, 8], ⟨areaIndex (4,5,1), true, (331617/1000000)⟩⟩, ⟨.polynomial 16, [3], ⟨areaIndex (2,3,1), true, (81041/250000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (2,3,1), true, (81041/250000)⟩, ⟨areaIndex (4,5,1), true, (331617/1000000)⟩, ⟨areaIndex (2,4,5), true, (51647/125000)⟩, ⟨areaIndex (2,3,5), true, (95969/200000)⟩, ⟨areaIndex (2,3,4), true, (81041/250000)⟩, ⟨areaIndex (0,4,5), true, (318743/1000000)⟩, ⟨areaIndex (2,5,7), true, (2703/15625)⟩, ⟨areaIndex (2,4,7), true, (9199/62500)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 17, [1], ⟨areaIndex (3,4,1), false, (668383/1000000)⟩⟩, ⟨.polynomial 18, [15], ⟨areaIndex (3,5,1), false, (139273/200000)⟩⟩, ⟨.polynomial 18, [15], ⟨areaIndex (3,4,5), false, (257727/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [150, 123, 184, 34, 197, 6, 181], ⟨areaIndex (2,3,6), true, (67023/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [150, 13, 179, 0, 196, 193, 9], ⟨areaIndex (0,5,6), true, (11497/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [151, 14, 180, 1, 178, 18, 6], ⟨areaIndex (5,1,6), true, (150213/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [32, 167, 27, 2, 21, 172, 160], ⟨areaIndex (4,6,8), true, (7933/62500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [4, 164, 170, 27, 196, 12], ⟨areaIndex (0,5,7), true, (134083/1000000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (0,5,7), true, (134083/1000000)⟩, ⟨areaIndex (4,6,8), true, (7933/62500)⟩, ⟨areaIndex (5,1,6), true, (150213/500000)⟩, ⟨areaIndex (0,5,6), true, (11497/50000)⟩, ⟨areaIndex (2,3,6), true, (67023/500000)⟩, ⟨areaIndex (3,4,5), false, (257727/500000)⟩, ⟨areaIndex (3,5,1), false, (139273/200000)⟩, ⟨areaIndex (3,4,1), false, (668383/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,3, true⟩, [5, 165, 171, 28, 154, 153], ⟨areaIndex (2,3,7), false, (600353/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [6, 166, 172, 29, 9, 185, 182], ⟨areaIndex (2,1,7), true, (73907/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [7, 167, 173, 30, 23, 11], ⟨areaIndex (5,1,7), true, (73627/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,1, true⟩, [9, 5, 173, 175, 11, 184], ⟨areaIndex (2,1,6), true, (173401/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [10, 6, 174, 176, 10], ⟨areaIndex (5,1,6), false, (102073/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, false⟩, [150, 2, 169, 170, 154, 32], ⟨areaIndex (2,1,7), false, (713279/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [151, 3, 170, 171, 189, 22, 2], ⟨areaIndex (2,6,7), true, (8259/62500)⟩⟩, ⟨.polynomial 20, [200, 7, 172], ⟨areaIndex (0,4,5), true, (320083/1000000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (0,4,5), true, (320083/1000000)⟩, ⟨areaIndex (2,6,7), true, (8259/62500)⟩, ⟨areaIndex (2,1,7), false, (713279/1000000)⟩, ⟨areaIndex (5,1,6), false, (102073/200000)⟩, ⟨areaIndex (2,1,6), true, (173401/1000000)⟩, ⟨areaIndex (5,1,7), true, (73627/500000)⟩, ⟨areaIndex (2,1,7), true, (73907/250000)⟩, ⟨areaIndex (2,3,7), false, (600353/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 21, [12, 191, 25], ⟨areaIndex (2,3,4), true, (163117/500000)⟩⟩, ⟨.polynomial 32, [13, 25, 181], ⟨areaIndex (2,3,5), true, (96383/200000)⟩⟩, ⟨.polynomial 22, [193, 188, 11], ⟨areaIndex (2,4,8), true, (9779/31250)⟩⟩, ⟨.polynomial 23, [183, 181, 13], ⟨areaIndex (3,5,1), true, (243213/500000)⟩⟩, ⟨.polynomial 1, [177, 176, 9], ⟨areaIndex (4,5,1), true, (166627/500000)⟩⟩, ⟨.polynomial 5, [210, 178, 5, 184, 18], ⟨areaIndex (0,5,7), true, (5373/40000)⟩⟩, ⟨.polynomial 6, [2, 179, 185, 1, 19], ⟨areaIndex (5,1,7), true, (147889/1000000)⟩⟩, ⟨.polynomial 25, [37, 193, 181, 201, 187, 4, 162], ⟨areaIndex (3,4,6), true, (9923/100000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (3,4,6), true, (9923/100000)⟩, ⟨areaIndex (5,1,7), true, (147889/1000000)⟩, ⟨areaIndex (0,5,7), true, (5373/40000)⟩, ⟨areaIndex (4,5,1), true, (166627/500000)⟩, ⟨areaIndex (3,5,1), true, (243213/500000)⟩, ⟨areaIndex (2,4,8), true, (9779/31250)⟩, ⟨areaIndex (2,3,5), true, (96383/200000)⟩, ⟨areaIndex (2,3,4), true, (163117/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 26, [26, 186, 182, 24, 199, 4, 23], ⟨areaIndex (2,5,6), true, (130243/500000)⟩⟩, ⟨.polynomial 27, [7, 181, 198, 45, 25, 182, 23], ⟨areaIndex (2,4,7), true, (15009/100000)⟩⟩, ⟨.polynomial 28, [9, 3, 202, 189, 26, 183, 25], ⟨areaIndex (2,5,7), true, (88171/500000)⟩⟩, ⟨.polynomial 34, [185, 17, 2, 183, 202, 4, 169], ⟨areaIndex (1,6,7), true, (87289/500000)⟩⟩, ⟨.polynomial 10, [213, 6, 185], ⟨areaIndex (0,4,5), true, (12813/40000)⟩⟩, ⟨.polynomial 29, [25, 204, 5], ⟨areaIndex (2,3,4), true, (81569/250000)⟩⟩, ⟨.polynomial 30, [26, 5, 194], ⟨areaIndex (2,3,5), true, (121883/250000)⟩⟩, ⟨.polynomial 31, [5, 4, 188], ⟨areaIndex (2,4,5), true, (52429/125000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (2,4,5), true, (52429/125000)⟩, ⟨areaIndex (2,3,5), true, (121883/250000)⟩, ⟨areaIndex (2,3,4), true, (81569/250000)⟩, ⟨areaIndex (0,4,5), true, (12813/40000)⟩, ⟨areaIndex (1,6,7), true, (87289/500000)⟩, ⟨areaIndex (2,5,7), true, (88171/500000)⟩, ⟨areaIndex (2,4,7), true, (15009/100000)⟩, ⟨areaIndex (2,5,6), true, (130243/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 13, [189, 188, 9], ⟨areaIndex (4,5,1), true, (333889/1000000)⟩⟩, ⟨.polynomial 16, [3], ⟨areaIndex (2,3,1), true, (81569/250000)⟩⟩, ⟨.polynomial 17, [1], ⟨areaIndex (3,4,1), false, (666111/1000000)⟩⟩, ⟨.polynomial 18, [15], ⟨areaIndex (3,4,5), false, (256787/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [183, 156, 217, 31, 230, 5, 214], ⟨areaIndex (2,3,6), true, (134861/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [183, 13, 212, 0, 229, 226, 8], ⟨areaIndex (0,5,6), true, (115229/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [184, 14, 213, 1, 211, 18, 5], ⟨areaIndex (5,1,6), true, (150627/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [30, 200, 24, 2, 20, 205, 193], ⟨areaIndex (4,6,8), true, (31767/250000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (4,6,8), true, (31767/250000)⟩, ⟨areaIndex (5,1,6), true, (150627/500000)⟩, ⟨areaIndex (0,5,6), true, (115229/500000)⟩, ⟨areaIndex (2,3,6), true, (134861/1000000)⟩, ⟨areaIndex (3,4,5), false, (256787/500000)⟩, ⟨areaIndex (3,4,1), false, (666111/1000000)⟩, ⟨areaIndex (2,3,1), true, (81569/250000)⟩, ⟨areaIndex (4,5,1), true, (333889/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 3,1, false⟩, [182, 197, 13, 14, 6, 5, 38], ⟨areaIndex (3,1,7), false, (550799/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [5, 198, 204, 61, 230, 12], ⟨areaIndex (0,5,7), true, (134861/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,3, true⟩, [6, 199, 205, 62, 188, 187], ⟨areaIndex (2,3,7), false, (299897/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [7, 200, 206, 63, 23, 10], ⟨areaIndex (5,1,7), true, (29709/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,1, true⟩, [42, 5, 206, 208, 10, 217], ⟨areaIndex (2,1,6), true, (1747/10000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,1, false⟩, [4, 17, 206, 207, 189, 31], ⟨areaIndex (2,1,6), false, (115191/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [183, 2, 202, 203, 221, 21, 1], ⟨areaIndex (2,6,7), true, (66631/500000)⟩⟩, ⟨.polynomial 19, [34, 1], ⟨areaIndex (2,5,1), false, (370579/500000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (2,5,1), false, (370579/500000)⟩, ⟨areaIndex (2,6,7), true, (66631/500000)⟩, ⟨areaIndex (2,1,6), false, (115191/200000)⟩, ⟨areaIndex (2,1,6), true, (1747/10000)⟩, ⟨areaIndex (5,1,7), true, (29709/200000)⟩, ⟨areaIndex (2,3,7), false, (299897/500000)⟩, ⟨areaIndex (0,5,7), true, (134861/1000000)⟩, ⟨areaIndex (3,1,7), false, (550799/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 20, [233, 6, 205], ⟨areaIndex (0,4,5), true, (320861/1000000)⟩⟩, ⟨.polynomial 21, [12, 224, 25], ⟨areaIndex (2,3,4), true, (327091/1000000)⟩⟩, ⟨.polynomial 32, [13, 25, 214], ⟨areaIndex (2,3,5), true, (488347/1000000)⟩⟩, ⟨.polynomial 22, [226, 221, 11], ⟨areaIndex (2,4,8), true, (78267/250000)⟩⟩, ⟨.polynomial 23, [216, 214, 13], ⟨areaIndex (3,5,1), true, (243627/500000)⟩⟩, ⟨.polynomial 1, [210, 209, 9], ⟨areaIndex (4,5,1), true, (66909/200000)⟩⟩, ⟨.polynomial 5, [243, 211, 5, 217, 18], ⟨areaIndex (0,5,7), true, (67479/500000)⟩⟩, ⟨.polynomial 6, [2, 212, 218, 1, 19], ⟨areaIndex (5,1,7), true, (74407/500000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (5,1,7), true, (74407/500000)⟩, ⟨areaIndex (0,5,7), true, (67479/500000)⟩, ⟨areaIndex (4,5,1), true, (66909/200000)⟩, ⟨areaIndex (3,5,1), true, (243627/500000)⟩, ⟨areaIndex (2,4,8), true, (78267/250000)⟩, ⟨areaIndex (2,3,5), true, (488347/1000000)⟩, ⟨areaIndex (2,3,4), true, (327091/1000000)⟩, ⟨areaIndex (0,4,5), true, (320861/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 35, [216, 248, 237, 5, 243, 31, 195], ⟨areaIndex (0,3,6), true, (4031/40000)⟩⟩, ⟨.polynomial 25, [71, 227, 215, 235, 221, 5, 196], ⟨areaIndex (3,4,6), true, (49623/500000)⟩⟩, ⟨.polynomial 26, [26, 220, 216, 24, 233, 5, 23], ⟨areaIndex (2,5,6), true, (16453/62500)⟩⟩, ⟨.polynomial 27, [8, 215, 232, 79, 25, 216, 57], ⟨areaIndex (2,4,7), true, (151231/1000000)⟩⟩, ⟨.polynomial 28, [10, 4, 236, 223, 26, 217, 25], ⟨areaIndex (2,5,7), true, (177883/1000000)⟩⟩, ⟨.polynomial 10, [246, 6, 218], ⟨areaIndex (0,4,5), true, (160479/500000)⟩⟩, ⟨.polynomial 29, [25, 237, 4], ⟨areaIndex (2,3,4), true, (327107/1000000)⟩⟩, ⟨.polynomial 30, [26, 4, 227], ⟨areaIndex (2,3,5), true, (491109/1000000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (2,3,5), true, (491109/1000000)⟩, ⟨areaIndex (2,3,4), true, (327107/1000000)⟩, ⟨areaIndex (0,4,5), true, (160479/500000)⟩, ⟨areaIndex (2,5,7), true, (177883/1000000)⟩, ⟨areaIndex (2,4,7), true, (151231/1000000)⟩, ⟨areaIndex (2,5,6), true, (16453/62500)⟩, ⟨areaIndex (3,4,6), true, (49623/500000)⟩, ⟨areaIndex (0,3,6), true, (4031/40000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 31, [4, 3, 221], ⟨areaIndex (2,4,5), true, (211057/500000)⟩⟩, ⟨.polynomial 13, [222, 221, 9], ⟨areaIndex (4,5,1), true, (167407/500000)⟩⟩, ⟨.polynomial 16, [3], ⟨areaIndex (2,3,1), true, (327107/1000000)⟩⟩, ⟨.polynomial 17, [1], ⟨areaIndex (3,4,1), false, (332593/500000)⟩⟩, ⟨.polynomial 18, [15], ⟨areaIndex (3,4,5), false, (256373/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [216, 189, 250, 31, 263, 5, 247], ⟨areaIndex (2,3,6), true, (135241/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [216, 12, 245, 0, 262, 259, 8], ⟨areaIndex (0,5,6), true, (5767/25000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [217, 13, 246, 1, 244, 18, 5], ⟨areaIndex (5,1,6), true, (37701/125000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (5,1,6), true, (37701/125000)⟩, ⟨areaIndex (0,5,6), true, (5767/25000)⟩, ⟨areaIndex (2,3,6), true, (135241/1000000)⟩, ⟨areaIndex (3,4,5), false, (256373/500000)⟩, ⟨areaIndex (3,4,1), false, (332593/500000)⟩, ⟨areaIndex (2,3,1), true, (327107/1000000)⟩, ⟨areaIndex (4,5,1), true, (167407/500000)⟩, ⟨areaIndex (2,4,5), true, (211057/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [29, 233, 25, 2, 20, 238, 226], ⟨areaIndex (4,6,8), true, (63561/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [4, 230, 236, 93, 262, 11], ⟨areaIndex (0,5,7), true, (135193/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,3, true⟩, [5, 231, 237, 94, 220, 219], ⟨areaIndex (2,3,7), false, (599547/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [6, 232, 238, 95, 8, 251, 248], ⟨areaIndex (2,1,7), true, (296397/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [7, 233, 239, 96, 23, 10], ⟨areaIndex (5,1,7), true, (149103/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,1, true⟩, [75, 5, 239, 241, 10, 250], ⟨areaIndex (2,1,6), true, (87613/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, false⟩, [215, 1, 234, 235, 219, 30], ⟨areaIndex (2,1,7), false, (713007/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [216, 2, 235, 236, 254, 20, 1], ⟨areaIndex (2,6,7), true, (133793/1000000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (2,6,7), true, (133793/1000000)⟩, ⟨areaIndex (2,1,7), false, (713007/1000000)⟩, ⟨areaIndex (2,1,6), true, (87613/500000)⟩, ⟨areaIndex (5,1,7), true, (149103/1000000)⟩, ⟨areaIndex (2,1,7), true, (296397/1000000)⟩, ⟨areaIndex (2,3,7), false, (599547/1000000)⟩, ⟨areaIndex (0,5,7), true, (135193/1000000)⟩, ⟨areaIndex (4,6,8), true, (63561/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 36, [23, 9, 244], ⟨areaIndex (0,3,5), true, (84891/200000)⟩⟩, ⟨.polynomial 20, [266, 7, 238], ⟨areaIndex (0,4,5), true, (321193/1000000)⟩⟩, ⟨.polynomial 21, [12, 257, 24], ⟨areaIndex (2,3,4), true, (327487/1000000)⟩⟩, ⟨.polynomial 32, [13, 24, 247], ⟨areaIndex (2,3,5), true, (491489/1000000)⟩⟩, ⟨.polynomial 22, [259, 254, 11], ⟨areaIndex (2,4,8), true, (156561/500000)⟩⟩, ⟨.polynomial 23, [249, 247, 13], ⟨areaIndex (3,5,1), true, (60951/125000)⟩⟩, ⟨.polynomial 1, [243, 242, 9], ⟨areaIndex (4,5,1), true, (335103/1000000)⟩⟩, ⟨.polynomial 5, [6, 244, 5, 250, 18], ⟨areaIndex (0,5,7), true, (67621/500000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (0,5,7), true, (67621/500000)⟩, ⟨areaIndex (4,5,1), true, (335103/1000000)⟩, ⟨areaIndex (3,5,1), true, (60951/125000)⟩, ⟨areaIndex (2,4,8), true, (156561/500000)⟩, ⟨areaIndex (2,3,5), true, (491489/1000000)⟩, ⟨areaIndex (2,3,4), true, (327487/1000000)⟩, ⟨areaIndex (0,4,5), true, (321193/1000000)⟩, ⟨areaIndex (0,3,5), true, (84891/200000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 6, [2, 245, 251, 1, 19], ⟨areaIndex (5,1,7), true, (7461/50000)⟩⟩, ⟨.polynomial 35, [249, 281, 270, 5, 276, 30, 228], ⟨areaIndex (0,3,6), true, (101429/1000000)⟩⟩, ⟨.polynomial 25, [104, 260, 248, 268, 254, 5, 229], ⟨areaIndex (3,4,6), true, (24813/250000)⟩⟩, ⟨.polynomial 26, [26, 253, 249, 24, 266, 5, 23], ⟨areaIndex (2,5,6), true, (264387/1000000)⟩⟩, ⟨.polynomial 27, [8, 248, 265, 112, 25, 249, 90], ⟨areaIndex (2,4,7), true, (151761/1000000)⟩⟩, ⟨.polynomial 28, [10, 4, 269, 256, 26, 250, 25], ⟨areaIndex (2,5,7), true, (35707/200000)⟩⟩, ⟨.polynomial 34, [252, 18, 2, 250, 269, 5, 236], ⟨areaIndex (1,6,7), true, (87797/500000)⟩⟩, ⟨.polynomial 37, [5, 24, 259], ⟨areaIndex (0,3,5), true, (425109/1000000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (0,3,5), true, (425109/1000000)⟩, ⟨areaIndex (1,6,7), true, (87797/500000)⟩, ⟨areaIndex (2,5,7), true, (35707/200000)⟩, ⟨areaIndex (2,4,7), true, (151761/1000000)⟩, ⟨areaIndex (2,5,6), true, (264387/1000000)⟩, ⟨areaIndex (3,4,6), true, (24813/250000)⟩, ⟨areaIndex (0,3,6), true, (101429/1000000)⟩, ⟨areaIndex (5,1,7), true, (7461/50000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 10, [281, 8, 253], ⟨areaIndex (0,4,5), true, (160621/500000)⟩⟩, ⟨.polynomial 29, [27, 272, 6], ⟨areaIndex (2,3,4), true, (327493/1000000)⟩⟩, ⟨.polynomial 30, [28, 6, 262], ⟨areaIndex (2,3,5), true, (123157/250000)⟩⟩, ⟨.polynomial 31, [6, 5, 256], ⟨areaIndex (2,4,5), true, (6614/15625)⟩⟩, ⟨.polynomial 13, [257, 256, 11], ⟨areaIndex (4,5,1), true, (16761/50000)⟩⟩, ⟨.polynomial 16, [3], ⟨areaIndex (2,3,1), true, (327493/1000000)⟩⟩, ⟨.polynomial 17, [1], ⟨areaIndex (3,4,1), false, (33239/50000)⟩⟩, ⟨.polynomial 18, [17], ⟨areaIndex (3,4,5), false, (64049/125000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (3,4,5), false, (64049/125000)⟩, ⟨areaIndex (3,4,1), false, (33239/50000)⟩, ⟨areaIndex (2,3,1), true, (327493/1000000)⟩, ⟨areaIndex (4,5,1), true, (16761/50000)⟩, ⟨areaIndex (2,4,5), true, (6614/15625)⟩, ⟨areaIndex (2,3,5), true, (123157/250000)⟩, ⟨areaIndex (2,3,4), true, (327493/1000000)⟩, ⟨areaIndex (0,4,5), true, (160621/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [251, 224, 285, 33, 298, 5, 282], ⟨areaIndex (2,3,6), true, (67701/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [251, 14, 280, 0, 297, 9, 8], ⟨areaIndex (0,5,6), true, (1847/8000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [252, 15, 281, 1, 279, 20, 5], ⟨areaIndex (5,1,6), true, (150881/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [32, 268, 27, 2, 22, 273, 261], ⟨areaIndex (4,6,8), true, (15893/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,1, false⟩, [250, 265, 14, 15, 6, 5, 106], ⟨areaIndex (3,1,7), false, (110039/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [5, 266, 272, 129, 13, 12], ⟨areaIndex (0,5,7), true, (135463/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,3, true⟩, [6, 267, 273, 130, 256, 255], ⟨areaIndex (2,3,7), false, (599441/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [7, 268, 274, 131, 25, 10], ⟨areaIndex (5,1,7), true, (4667/31250)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (5,1,7), true, (4667/31250)⟩, ⟨areaIndex (2,3,7), false, (599441/1000000)⟩, ⟨areaIndex (0,5,7), true, (135463/1000000)⟩, ⟨areaIndex (3,1,7), false, (110039/200000)⟩, ⟨areaIndex (4,6,8), true, (15893/125000)⟩, ⟨areaIndex (5,1,6), true, (150881/500000)⟩, ⟨areaIndex (0,5,6), true, (1847/8000)⟩, ⟨areaIndex (2,3,6), true, (67701/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 2,1, true⟩, [110, 5, 274, 276, 10, 285], ⟨areaIndex (2,1,6), true, (35093/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,1, false⟩, [4, 18, 274, 275, 257, 34], ⟨areaIndex (2,1,6), false, (575567/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [251, 2, 270, 271, 289, 22, 1], ⟨areaIndex (2,6,7), true, (2094/15625)⟩⟩, ⟨.polynomial 19, [102, 1], ⟨areaIndex (2,5,1), false, (185233/250000)⟩⟩, ⟨.polynomial 36, [26, 10, 280], ⟨areaIndex (0,3,5), true, (53163/125000)⟩⟩, ⟨.polynomial 20, [302, 7, 274], ⟨areaIndex (0,4,5), true, (321463/1000000)⟩⟩, ⟨.polynomial 21, [13, 293, 27], ⟨areaIndex (2,3,4), true, (163827/500000)⟩⟩, ⟨.polynomial 32, [14, 27, 283], ⟨areaIndex (2,3,5), true, (492789/1000000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (2,3,5), true, (492789/1000000)⟩, ⟨areaIndex (2,3,4), true, (163827/500000)⟩, ⟨areaIndex (0,4,5), true, (321463/1000000)⟩, ⟨areaIndex (0,3,5), true, (53163/125000)⟩, ⟨areaIndex (2,5,1), false, (185233/250000)⟩, ⟨areaIndex (2,6,7), true, (2094/15625)⟩, ⟨areaIndex (2,1,6), false, (575567/1000000)⟩, ⟨areaIndex (2,1,6), true, (35093/200000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 22, [295, 290, 12], ⟨areaIndex (2,4,8), true, (39143/125000)⟩⟩, ⟨.polynomial 23, [285, 283, 14], ⟨areaIndex (3,5,1), true, (243881/500000)⟩⟩, ⟨.polynomial 1, [279, 278, 10], ⟨areaIndex (4,5,1), true, (20959/62500)⟩⟩, ⟨.polynomial 5, [6, 280, 5, 286, 19], ⟨areaIndex (0,5,7), true, (135539/1000000)⟩⟩, ⟨.polynomial 6, [2, 281, 287, 1, 20], ⟨areaIndex (5,1,7), true, (29879/200000)⟩⟩, ⟨.polynomial 35, [285, 317, 306, 5, 312, 33, 264], ⟨areaIndex (0,3,6), true, (101699/1000000)⟩⟩, ⟨.polynomial 25, [140, 296, 284, 304, 290, 5, 265], ⟨areaIndex (3,4,6), true, (49627/500000)⟩⟩, ⟨.polynomial 26, [27, 289, 285, 25, 302, 5, 24], ⟨areaIndex (2,5,6), true, (132449/500000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (2,5,6), true, (132449/500000)⟩, ⟨areaIndex (3,4,6), true, (49627/500000)⟩, ⟨areaIndex (0,3,6), true, (101699/1000000)⟩, ⟨areaIndex (5,1,7), true, (29879/200000)⟩, ⟨areaIndex (0,5,7), true, (135539/1000000)⟩, ⟨areaIndex (4,5,1), true, (20959/62500)⟩, ⟨areaIndex (3,5,1), true, (243881/500000)⟩, ⟨areaIndex (2,4,8), true, (39143/125000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 27, [8, 284, 301, 148, 26, 285, 126], ⟨areaIndex (2,4,7), true, (75993/500000)⟩⟩, ⟨.polynomial 28, [10, 4, 305, 292, 27, 286, 26], ⟨areaIndex (2,5,7), true, (89411/500000)⟩⟩, ⟨.polynomial 37, [4, 24, 294], ⟨areaIndex (0,3,5), true, (212787/500000)⟩⟩, ⟨.polynomial 10, [316, 7, 288], ⟨areaIndex (0,4,5), true, (321539/1000000)⟩⟩, ⟨.polynomial 29, [27, 307, 5], ⟨areaIndex (2,3,4), true, (40957/125000)⟩⟩, ⟨.polynomial 30, [28, 5, 297], ⟨areaIndex (2,3,5), true, (4933/10000)⟩⟩, ⟨.polynomial 31, [5, 4, 291], ⟨areaIndex (2,4,5), true, (6622/15625)⟩⟩, ⟨.polynomial 13, [292, 291, 10], ⟨areaIndex (4,5,1), true, (67079/200000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (4,5,1), true, (67079/200000)⟩, ⟨areaIndex (2,4,5), true, (6622/15625)⟩, ⟨areaIndex (2,3,5), true, (4933/10000)⟩, ⟨areaIndex (2,3,4), true, (40957/125000)⟩, ⟨areaIndex (0,4,5), true, (321539/1000000)⟩, ⟨areaIndex (0,3,5), true, (212787/500000)⟩, ⟨areaIndex (2,5,7), true, (89411/500000)⟩, ⟨areaIndex (2,4,7), true, (75993/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 16, [3], ⟨areaIndex (2,3,1), true, (40957/125000)⟩⟩, ⟨.polynomial 17, [1], ⟨areaIndex (3,4,1), false, (132921/200000)⟩⟩, ⟨.polynomial 18, [16], ⟨areaIndex (3,4,5), false, (256119/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [286, 259, 320, 33, 333, 5, 317], ⟨areaIndex (2,3,6), true, (135473/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [286, 13, 315, 0, 332, 9, 8], ⟨areaIndex (0,5,6), true, (231019/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [287, 14, 316, 1, 314, 19, 5], ⟨areaIndex (5,1,6), true, (75457/250000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [31, 303, 27, 2, 21, 308, 296], ⟨areaIndex (4,6,8), true, (63577/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [4, 300, 306, 163, 12, 11], ⟨areaIndex (0,5,7), true, (135643/1000000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (0,5,7), true, (135643/1000000)⟩, ⟨areaIndex (4,6,8), true, (63577/500000)⟩, ⟨areaIndex (5,1,6), true, (75457/250000)⟩, ⟨areaIndex (0,5,6), true, (231019/1000000)⟩, ⟨areaIndex (2,3,6), true, (135473/1000000)⟩, ⟨areaIndex (3,4,5), false, (256119/500000)⟩, ⟨areaIndex (3,4,1), false, (132921/200000)⟩, ⟨areaIndex (2,3,1), true, (40957/125000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,3, true⟩, [5, 301, 307, 164, 290, 289], ⟨areaIndex (2,3,7), false, (299697/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [6, 302, 308, 165, 8, 321, 318], ⟨areaIndex (2,1,7), true, (296541/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [7, 303, 309, 166, 24, 10], ⟨areaIndex (5,1,7), true, (149449/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,1, true⟩, [145, 5, 309, 311, 10, 320], ⟨areaIndex (2,1,6), true, (175567/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, false⟩, [285, 1, 304, 305, 289, 32], ⟨areaIndex (2,1,7), false, (712971/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [286, 2, 305, 306, 324, 21, 1], ⟨areaIndex (2,6,7), true, (26823/200000)⟩⟩, ⟨.polynomial 36, [24, 9, 314], ⟨areaIndex (0,3,5), true, (212859/500000)⟩⟩, ⟨.polynomial 20, [336, 7, 308], ⟨areaIndex (0,4,5), true, (321643/1000000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (0,4,5), true, (321643/1000000)⟩, ⟨areaIndex (0,3,5), true, (212859/500000)⟩, ⟨areaIndex (2,6,7), true, (26823/200000)⟩, ⟨areaIndex (2,1,7), false, (712971/1000000)⟩, ⟨areaIndex (2,1,6), true, (175567/1000000)⟩, ⟨areaIndex (5,1,7), true, (149449/1000000)⟩, ⟨areaIndex (2,1,7), true, (296541/1000000)⟩, ⟨areaIndex (2,3,7), false, (299697/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 21, [12, 327, 25], ⟨areaIndex (2,3,4), true, (327727/1000000)⟩⟩, ⟨.polynomial 32, [13, 25, 317], ⟨areaIndex (2,3,5), true, (493371/1000000)⟩⟩, ⟨.polynomial 22, [329, 324, 11], ⟨areaIndex (2,4,8), true, (156577/500000)⟩⟩, ⟨.polynomial 23, [319, 317, 13], ⟨areaIndex (3,5,1), true, (121957/250000)⟩⟩, ⟨.polynomial 1, [313, 312, 9], ⟨areaIndex (4,5,1), true, (335449/1000000)⟩⟩, ⟨.polynomial 2, [333, 315, 332, 0, 299], ⟨areaIndex (4,1,6), true, (8673/40000)⟩⟩, ⟨.polynomial 5, [7, 315, 6, 321, 19], ⟨areaIndex (0,5,7), true, (16961/125000)⟩⟩, ⟨.polynomial 6, [3, 316, 322, 2, 20], ⟨areaIndex (5,1,7), true, (149471/1000000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (5,1,7), true, (149471/1000000)⟩, ⟨areaIndex (0,5,7), true, (16961/125000)⟩, ⟨areaIndex (4,1,6), true, (8673/40000)⟩, ⟨areaIndex (4,5,1), true, (335449/1000000)⟩, ⟨areaIndex (3,5,1), true, (121957/250000)⟩, ⟨areaIndex (2,4,8), true, (156577/500000)⟩, ⟨areaIndex (2,3,5), true, (493371/1000000)⟩, ⟨areaIndex (2,3,4), true, (327727/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 35, [320, 352, 341, 6, 347, 32, 299], ⟨areaIndex (0,3,6), true, (5091/50000)⟩⟩, ⟨.polynomial 25, [175, 331, 319, 339, 325, 6, 300], ⟨areaIndex (3,4,6), true, (19851/200000)⟩⟩, ⟨.polynomial 26, [27, 324, 320, 25, 337, 6, 24], ⟨areaIndex (2,5,6), true, (265117/1000000)⟩⟩, ⟨.polynomial 27, [9, 319, 336, 183, 26, 320, 161], ⟨areaIndex (2,4,7), true, (76043/500000)⟩⟩, ⟨.polynomial 28, [11, 4, 340, 327, 27, 321, 26], ⟨areaIndex (2,5,7), true, (89473/500000)⟩⟩, ⟨.polynomial 34, [323, 19, 2, 321, 340, 5, 307], ⟨areaIndex (1,6,7), true, (21973/125000)⟩⟩, ⟨.polynomial 37, [5, 25, 330], ⟨areaIndex (0,3,5), true, (425839/1000000)⟩⟩, ⟨.polynomial 10, [352, 8, 324], ⟨areaIndex (0,4,5), true, (40211/125000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (0,4,5), true, (40211/125000)⟩, ⟨areaIndex (0,3,5), true, (425839/1000000)⟩, ⟨areaIndex (1,6,7), true, (21973/125000)⟩, ⟨areaIndex (2,5,7), true, (89473/500000)⟩, ⟨areaIndex (2,4,7), true, (76043/500000)⟩, ⟨areaIndex (2,5,6), true, (265117/1000000)⟩, ⟨areaIndex (3,4,6), true, (19851/200000)⟩, ⟨areaIndex (0,3,6), true, (5091/50000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 29, [28, 343, 6], ⟨areaIndex (2,3,4), true, (20483/62500)⟩⟩, ⟨.polynomial 30, [29, 6, 333], ⟨areaIndex (2,3,5), true, (49359/100000)⟩⟩, ⟨.polynomial 31, [6, 5, 327], ⟨areaIndex (2,4,5), true, (13251/31250)⟩⟩, ⟨.polynomial 13, [328, 327, 11], ⟨areaIndex (4,5,1), true, (335471/1000000)⟩⟩, ⟨.polynomial 16, [3], ⟨areaIndex (2,3,1), true, (20483/62500)⟩⟩, ⟨.polynomial 17, [1], ⟨areaIndex (3,4,1), false, (664529/1000000)⟩⟩, ⟨.polynomial 18, [18], ⟨areaIndex (3,4,5), false, (128043/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [322, 295, 356, 34, 369, 5, 353], ⟨areaIndex (2,3,6), true, (8469/62500)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (2,3,6), true, (8469/62500)⟩, ⟨areaIndex (3,4,5), false, (128043/250000)⟩, ⟨areaIndex (3,4,1), false, (664529/1000000)⟩, ⟨areaIndex (2,3,1), true, (20483/62500)⟩, ⟨areaIndex (4,5,1), true, (335471/1000000)⟩, ⟨areaIndex (2,4,5), true, (13251/31250)⟩, ⟨areaIndex (2,3,5), true, (49359/100000)⟩, ⟨areaIndex (2,3,4), true, (20483/62500)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [322, 14, 351, 0, 368, 9, 8], ⟨areaIndex (0,5,6), true, (115547/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [323, 15, 352, 1, 350, 21, 5], ⟨areaIndex (5,1,6), true, (301857/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [33, 339, 28, 2, 23, 344, 332], ⟨areaIndex (4,6,8), true, (63579/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,1, false⟩, [321, 336, 14, 15, 6, 5, 177], ⟨areaIndex (3,1,7), false, (550079/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [5, 337, 343, 200, 24, 8], ⟨areaIndex (5,1,7), true, (74747/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [7, 23, 343, 19, 375, 374, 372], ⟨areaIndex (0,2,6), true, (10247/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,1, true⟩, [180, 4, 344, 346, 9, 355], ⟨areaIndex (2,1,6), true, (43903/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,1, false⟩, [3, 17, 344, 345, 327, 34], ⟨areaIndex (2,1,6), false, (575501/1000000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (2,1,6), false, (575501/1000000)⟩, ⟨areaIndex (2,1,6), true, (43903/250000)⟩, ⟨areaIndex (0,2,6), true, (10247/100000)⟩, ⟨areaIndex (5,1,7), true, (74747/500000)⟩, ⟨areaIndex (3,1,7), false, (550079/1000000)⟩, ⟨areaIndex (4,6,8), true, (63579/500000)⟩, ⟨areaIndex (5,1,6), true, (301857/1000000)⟩, ⟨areaIndex (0,5,6), true, (115547/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [321, 3, 340, 341, 359, 21, 1], ⟨areaIndex (2,6,7), true, (67079/500000)⟩⟩, ⟨.polynomial 19, [172, 1], ⟨areaIndex (2,5,1), false, (370447/500000)⟩⟩, ⟨.polynomial 36, [25, 9, 350], ⟨areaIndex (0,3,5), true, (212957/500000)⟩⟩, ⟨.polynomial 21, [11, 362, 25], ⟨areaIndex (2,3,4), true, (327759/1000000)⟩⟩, ⟨.polynomial 38, [12, 3, 349], ⟨areaIndex (2,3,7), true, (181331/500000)⟩⟩, ⟨.polynomial 22, [364, 359, 10], ⟨areaIndex (2,4,8), true, (156579/500000)⟩⟩, ⟨.polynomial 23, [354, 352, 12], ⟨areaIndex (3,5,1), true, (487857/1000000)⟩⟩, ⟨.polynomial 1, [348, 347, 10], ⟨areaIndex (4,5,1), true, (167747/500000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (4,5,1), true, (167747/500000)⟩, ⟨areaIndex (3,5,1), true, (487857/1000000)⟩, ⟨areaIndex (2,4,8), true, (156579/500000)⟩, ⟨areaIndex (2,3,7), true, (181331/500000)⟩, ⟨areaIndex (2,3,4), true, (327759/1000000)⟩, ⟨areaIndex (0,3,5), true, (212957/500000)⟩, ⟨areaIndex (2,5,1), false, (370447/500000)⟩, ⟨areaIndex (2,6,7), true, (67079/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 2, [368, 350, 367, 0, 334], ⟨areaIndex (4,1,6), true, (216831/1000000)⟩⟩, ⟨.polynomial 6, [2, 350, 356, 1, 18], ⟨areaIndex (5,1,7), true, (149503/1000000)⟩⟩, ⟨.polynomial 39, [385, 3, 378, 21, 8], ⟨areaIndex (0,3,1), true, (819/8000)⟩⟩, ⟨.polynomial 40, [0, 3, 379, 363, 193], ⟨areaIndex (0,4,1), true, (106003/1000000)⟩⟩, ⟨.polynomial 41, [23, 349, 368, 5, 10], ⟨areaIndex (3,1,9), true, (819/8000)⟩⟩, ⟨.polynomial 42, [365, 350, 0, 5, 195], ⟨areaIndex (4,1,9), true, (106003/1000000)⟩⟩, ⟨.polynomial 25, [212, 368, 356, 376, 362, 8, 337], ⟨areaIndex (3,4,6), true, (12407/125000)⟩⟩, ⟨.polynomial 43, [392, 363, 374, 12, 17, 213, 344], ⟨areaIndex (0,4,6), true, (113767/1000000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (0,4,6), true, (113767/1000000)⟩, ⟨areaIndex (3,4,6), true, (12407/125000)⟩, ⟨areaIndex (4,1,9), true, (106003/1000000)⟩, ⟨areaIndex (3,1,9), true, (819/8000)⟩, ⟨areaIndex (0,4,1), true, (106003/1000000)⟩, ⟨areaIndex (0,3,1), true, (819/8000)⟩, ⟨areaIndex (5,1,7), true, (149503/1000000)⟩, ⟨areaIndex (4,1,6), true, (216831/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 26, [29, 362, 358, 27, 375, 9, 26], ⟨areaIndex (2,5,6), true, (265213/1000000)⟩⟩, ⟨.polynomial 28, [13, 7, 377, 364, 28, 358, 27], ⟨areaIndex (2,5,7), true, (178999/1000000)⟩⟩, ⟨.polynomial 44, [2, 383, 23], ⟨areaIndex (0,4,8), true, (13357/40000)⟩⟩, ⟨.polynomial 29, [27, 378, 4], ⟨areaIndex (2,3,4), true, (4097/12500)⟩⟩, ⟨.polynomial 30, [28, 3, 368], ⟨areaIndex (2,3,5), true, (493717/1000000)⟩⟩, ⟨.polynomial 45, [4, 375, 325], ⟨areaIndex (2,5,8), true, (503197/1000000)⟩⟩, ⟨.polynomial 13, [363, 362, 12], ⟨areaIndex (4,5,1), true, (335503/1000000)⟩⟩, ⟨.polynomial 16, [3], ⟨areaIndex (2,3,1), true, (4097/12500)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (2,3,1), true, (4097/12500)⟩, ⟨areaIndex (4,5,1), true, (335503/1000000)⟩, ⟨areaIndex (2,5,8), true, (503197/1000000)⟩, ⟨areaIndex (2,3,5), true, (493717/1000000)⟩, ⟨areaIndex (2,3,4), true, (4097/12500)⟩, ⟨areaIndex (0,4,8), true, (13357/40000)⟩, ⟨areaIndex (2,5,7), true, (178999/1000000)⟩, ⟨areaIndex (2,5,6), true, (265213/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 17, [1], ⟨areaIndex (3,4,1), false, (664497/1000000)⟩⟩, ⟨.polynomial 18, [18], ⟨areaIndex (3,4,5), false, (512143/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [357, 330, 391, 33, 404, 5, 388], ⟨areaIndex (2,3,6), true, (135517/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [357, 12, 386, 0, 402, 16, 15], ⟨areaIndex (0,1,6), true, (9699/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [358, 13, 387, 1, 385, 21, 5], ⟨areaIndex (5,1,6), true, (301869/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [3, 370, 376, 233, 18, 17, 397], ⟨areaIndex (0,1,7), true, (97063/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,4, true⟩, [4, 371, 377, 234, 4], ⟨areaIndex (3,4,7), false, (326143/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [5, 372, 378, 235, 24, 8], ⟨areaIndex (5,1,7), true, (149513/1000000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (5,1,7), true, (149513/1000000)⟩, ⟨areaIndex (3,4,7), false, (326143/1000000)⟩, ⟨areaIndex (0,1,7), true, (97063/1000000)⟩, ⟨areaIndex (5,1,6), true, (301869/1000000)⟩, ⟨areaIndex (0,1,6), true, (9699/100000)⟩, ⟨areaIndex (2,3,6), true, (135517/1000000)⟩, ⟨areaIndex (3,4,5), false, (512143/1000000)⟩, ⟨areaIndex (3,4,1), false, (664497/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 2,1, true⟩, [214, 3, 378, 380, 8, 389], ⟨areaIndex (2,1,6), true, (175631/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [354, 1, 373, 374, 392, 16, 0], ⟨areaIndex (2,6,7), true, (4193/31250)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (2,6,7), true, (4193/31250)⟩, ⟨areaIndex (2,1,6), true, (175631/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-13357/40000),[])]
def factor1 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-4097/12500),[])]
def factor2 : Polynomial := [(1,[2]), (-1,[1]), ((-493717/1000000),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-4097/12500),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-156579/500000),[])]
def factor5 : Polynomial := [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1]), ((-503197/1000000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [((139273/200000),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor8 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((664497/1000000),[])]
def factor9 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-106003/1000000),[])]
def factor10 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-135517/1000000),[])]
def factor12 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-9699/100000),[])]
def factor13 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-181331/500000),[])]
def factor14 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-97063/1000000),[])]
def factor15 : Polynomial := [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3]), ((326143/1000000),[])]
def factor16 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-4193/31250),[])]
def factor17 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-265213/1000000),[])]
def factor18 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-178999/1000000),[])]
def factor19 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-216831/1000000),[])]
def factor20 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor21 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-93/1000),[])]
def factor23 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor24 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[5]),(-1,[3])]
def factor26 : Polynomial := [(1,[4]),(-1,[3])]
def factor27 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
namespace CoordinateRelation28
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation28
def factor28 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation29
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
end CoordinateRelation29
def factor29 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), (-1,[2, 3]), (1,[1, 3])]
def factor30 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor33 : Polynomial := [(-1,[6, 9]), (1,[2, 9]), (1,[7, 8]), (-1,[2, 7]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[6, 9]), (-1,[6]), (-1,[4, 9]), (-1,[7, 8]), (1,[4, 7]), (1,[8]), ((-93/1000),[])]
namespace CoordinateRelation35
def rel : Relation := Relation.quad (3,4,5,6) [7] false
end CoordinateRelation35
def factor35 : Polynomial := [((551/1000),[]), (-1,[3, 4]), (1,[2, 3]), (1,[4, 7]), (-1,[2, 7]), (-1,[6])]
def factor36 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[4, 9]), (-1,[3, 4]), (-1,[9]), (-1,[8]), ((907/1000),[]), (1,[3, 8])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state44, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨areaIndex (0,4,8), true, (13357/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((13357/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,4), true, (4097/12500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((4097/12500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,5), true, (493717/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((493717/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,1), true, (4097/12500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((4097/12500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,4,8), true, (156579/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((156579/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,8), true, (503197/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)
    change (((503197/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,5), true, (60727/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((60727/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,1), false, (664497/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((664497/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,9), true, (106003/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((106003/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,6), true, (135517/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((135517/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,6), true, (9699/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((9699/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,7), true, (181331/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((181331/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,7), true, (97063/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((97063/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,7), false, (326143/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,7)) ≤ (((326143/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,6,7), true, (4193/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((4193/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,6), true, (265213/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((265213/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,7), true, (178999/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((178999/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,6), true, (216831/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((216831/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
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
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,5,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,5,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,4,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation28.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation28.rel.index facts true).getD [] = (CoordinateRelation28.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation28.rel.terms) hs (by decide +kernel) hr
    unfold factor28
    norm_num [CoordinateRelation28.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation29.terms (by simpa [CoordinateRelation29.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation29.terms) hs (by decide +kernel) hr
    unfold factor29
    norm_num [CoordinateRelation29.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨areaIndex (0,2,1), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,6,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,6,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (3,4,5,6) [7] false (by decide +kernel)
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
  · have he := hb (⟨areaIndex (0,2,3), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,5,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,7)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((5081/40000),(255767/500000)), ((63953/500000),(36491/100000)), ((621623/1000000),(849949/1000000)), ((2147/4000),(743877/1000000)), ((534087/1000000),(761567/1000000)), ((2147/4000),(426617/500000)), ((511021/1000000),(358213/500000)), ((220149/1000000),(403057/1000000)), ((636227/1000000),(859469/1000000)), ((627087/1000000),(220/251)), ((202643/250000),1), ((127271/1000000),(387973/1000000)), ((63953/500000),(561959/1000000)), ((367227/500000),1)]

def box0 : Box := [((31/251),(31657/55000)), ((31/251),(191389/500000)), ((308611/500000),(220/251)), ((48079/100000),(220/251)), ((23343/55000),(220/251)), ((435279/1000000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((23343/44000),1), ((31/251),(54257/100000)), ((31/251),(31657/55000)), ((23343/44000),1)]
def cutGroup0 : List Cut := [⟨0,11,false,(54257/100000)⟩, ⟨1,1,false,(10051/20000)⟩, ⟨1,2,true,(9949/20000)⟩, ⟨1,3,true,(435279/1000000)⟩, ⟨2,1,false,(191389/500000)⟩, ⟨2,2,true,(308611/500000)⟩, ⟨3,5,true,(435279/1000000)⟩, ⟨4,3,true,(48079/100000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(31657/55000)), ((31/251),(191389/500000)), ((308611/500000),(220/251)), ((48079/100000),(16133/20000)), ((23343/55000),(781833/1000000)), ((435279/1000000),(858733/1000000)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((777263/1000000),1), ((31/251),(51921/100000)), ((31/251),(31657/55000)), ((273451/500000),1)]
def cutGroup1 : List Cut := [⟨4,10,true,(75537/125000)⟩, ⟨4,11,false,(51921/100000)⟩, ⟨5,10,true,(663867/1000000)⟩, ⟨6,10,true,(777263/1000000)⟩, ⟨7,4,false,(781833/1000000)⟩, ⟨8,3,false,(16133/20000)⟩, ⟨9,13,true,(273451/500000)⟩, ⟨10,5,false,(858733/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(31657/55000)), ((31/251),(191389/500000)), ((308611/500000),(220/251)), ((48079/100000),(16133/20000)), ((23343/55000),(781833/1000000)), ((435279/1000000),(858733/1000000)), ((221437/500000),(220/251)), ((44993/250000),(220/251)), ((321867/1000000),(220/251)), ((48163/100000),(220/251)), ((777263/1000000),1), ((31/251),(51921/100000)), ((31/251),(31657/55000)), ((643439/1000000),1)]
def cutGroup2 : List Cut := [⟨10,13,true,(643439/1000000)⟩, ⟨11,7,true,(44993/250000)⟩, ⟨12,6,true,(65959/500000)⟩, ⟨13,9,true,(48163/100000)⟩, ⟨14,8,true,(132017/1000000)⟩, ⟨15,8,true,(321867/1000000)⟩, ⟨16,6,true,(158659/500000)⟩, ⟨17,6,true,(221437/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(31657/55000)), ((31/251),(191389/500000)), ((308611/500000),(220/251)), ((48079/100000),(16133/20000)), ((23343/55000),(781833/1000000)), ((48079/100000),(858733/1000000)), ((221437/500000),(38297/50000)), ((185441/1000000),(485137/1000000)), ((54123/100000),(220/251)), ((274321/500000),(220/251)), ((777263/1000000),1), ((31/251),(51921/100000)), ((31/251),(31657/55000)), ((643439/1000000),1)]
def cutGroup3 : List Cut := [⟨18,8,true,(447433/1000000)⟩, ⟨19,7,false,(154709/250000)⟩, ⟨20,9,true,(274321/500000)⟩, ⟨21,7,true,(185441/1000000)⟩, ⟨22,6,false,(38297/50000)⟩, ⟨23,8,true,(54123/100000)⟩, ⟨24,7,false,(485137/1000000)⟩, ⟨25,5,true,(48079/100000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(131049/250000)), ((126491/1000000),(191389/500000)), ((308611/500000),(220/251)), ((529671/1000000),(781833/1000000)), ((48079/100000),(781833/1000000)), ((529671/1000000),(858733/1000000)), ((221437/500000),(38297/50000)), ((185441/1000000),(485137/1000000)), ((54123/100000),(220/251)), ((274321/500000),(220/251)), ((777263/1000000),1), ((31/251),(111977/250000)), ((126491/1000000),(31657/55000)), ((643439/1000000),1)]
def cutGroup4 : List Cut := [⟨26,3,false,(781833/1000000)⟩, ⟨26,4,true,(48079/100000)⟩, ⟨27,0,false,(131049/250000)⟩, ⟨28,3,true,(529671/1000000)⟩, ⟨29,5,true,(529671/1000000)⟩, ⟨30,1,true,(126491/1000000)⟩, ⟨0,11,false,(111977/250000)⟩, ⟨31,12,true,(126491/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((31/251),(131049/250000)), ((126491/1000000),(191389/500000)), ((38763/62500),(858627/1000000)), ((529671/1000000),(37353/50000)), ((48079/100000),(76399/100000)), ((529671/1000000),(427059/500000)), ((221437/500000),(38297/50000)), ((185441/1000000),(485137/1000000)), ((54123/100000),(220/251)), ((274321/500000),(220/251)), ((399697/500000),1), ((123999/1000000),(13229/31250)), ((126491/1000000),(31657/55000)), ((643439/1000000),1)]
def cutGroup5 : List Cut := [⟨32,11,true,(123999/1000000)⟩, ⟨2,2,true,(38763/62500)⟩, ⟨4,11,false,(13229/31250)⟩, ⟨6,2,false,(858627/1000000)⟩, ⟨6,10,true,(399697/500000)⟩, ⟨7,4,false,(76399/100000)⟩, ⟨8,3,false,(37353/50000)⟩, ⟨10,5,false,(427059/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((31/251),(131049/250000)), ((126491/1000000),(191389/500000)), ((38763/62500),(858627/1000000)), ((529671/1000000),(37353/50000)), ((48079/100000),(76399/100000)), ((529671/1000000),(427059/500000)), ((91481/200000),(745117/1000000)), ((216731/1000000),(485137/1000000)), ((8968/15625),(220/251)), ((622671/1000000),(220/251)), ((399697/500000),1), ((123999/1000000),(13229/31250)), ((126491/1000000),(566257/1000000)), ((72927/100000),1)]
def cutGroup6 : List Cut := [⟨10,12,false,(566257/1000000)⟩, ⟨10,13,true,(72927/100000)⟩, ⟨33,6,false,(190603/250000)⟩, ⟨34,8,true,(8968/15625)⟩, ⟨17,6,true,(91481/200000)⟩, ⟨20,9,true,(622671/1000000)⟩, ⟨21,7,true,(216731/1000000)⟩, ⟨22,6,false,(745117/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((31/251),(513083/1000000)), ((126491/1000000),(46939/125000)), ((38763/62500),(858627/1000000)), ((534087/1000000),(37353/50000)), ((529671/1000000),(76399/100000)), ((529671/1000000),(427059/500000)), ((252197/500000),(145091/200000)), ((216731/1000000),(422607/1000000)), ((18469/31250),(220/251)), ((622671/1000000),(220/251)), ((399697/500000),1), ((123999/1000000),(13229/31250)), ((126491/1000000),(566257/1000000)), ((72927/100000),1)]
def cutGroup7 : List Cut := [⟨23,8,true,(18469/31250)⟩, ⟨24,6,true,(252197/500000)⟩, ⟨24,7,false,(422607/1000000)⟩, ⟨26,4,true,(529671/1000000)⟩, ⟨27,0,false,(513083/1000000)⟩, ⟨28,1,false,(46939/125000)⟩, ⟨28,3,true,(534087/1000000)⟩, ⟨35,6,false,(145091/200000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((5081/40000),(513083/1000000)), ((63953/500000),(36491/100000)), ((621623/1000000),(858627/1000000)), ((534087/1000000),(37353/50000)), ((529671/1000000),(76399/100000)), ((534087/1000000),(427059/500000)), ((252197/500000),(145091/200000)), ((216731/1000000),(422607/1000000)), ((18469/31250),(220/251)), ((622671/1000000),(220/251)), ((399697/500000),1), ((127271/1000000),(82627/200000)), ((63953/500000),(566257/1000000)), ((72927/100000),1)]
def cutGroup8 : List Cut := [⟨29,5,true,(534087/1000000)⟩, ⟨36,0,true,(5081/40000)⟩, ⟨30,1,true,(63953/500000)⟩, ⟨0,11,false,(82627/200000)⟩, ⟨31,12,true,(63953/500000)⟩, ⟨32,11,true,(127271/1000000)⟩, ⟨2,1,false,(36491/100000)⟩, ⟨2,2,true,(621623/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((5081/40000),(513083/1000000)), ((63953/500000),(36491/100000)), ((621623/1000000),(849949/1000000)), ((534087/1000000),(743877/1000000)), ((529671/1000000),(761567/1000000)), ((534087/1000000),(426617/500000)), ((252197/500000),(145091/200000)), ((216731/1000000),(422607/1000000)), ((18469/31250),(220/251)), ((622671/1000000),(220/251)), ((202643/250000),1), ((127271/1000000),(387973/1000000)), ((63953/500000),(561959/1000000)), ((367227/500000),1)]
def cutGroup9 : List Cut := [⟨4,11,false,(387973/1000000)⟩, ⟨6,2,false,(849949/1000000)⟩, ⟨6,10,true,(202643/250000)⟩, ⟨7,4,false,(761567/1000000)⟩, ⟨8,3,false,(743877/1000000)⟩, ⟨10,5,false,(426617/500000)⟩, ⟨10,12,false,(561959/1000000)⟩, ⟨10,13,true,(367227/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((5081/40000),(255767/500000)), ((63953/500000),(36491/100000)), ((621623/1000000),(849949/1000000)), ((534087/1000000),(743877/1000000)), ((534087/1000000),(761567/1000000)), ((534087/1000000),(426617/500000)), ((511021/1000000),(145091/200000)), ((220149/1000000),(403057/1000000)), ((636227/1000000),(859469/1000000)), ((627087/1000000),(220/251)), ((202643/250000),1), ((127271/1000000),(387973/1000000)), ((63953/500000),(561959/1000000)), ((367227/500000),1)]
def cutGroup10 : List Cut := [⟨37,8,false,(859469/1000000)⟩, ⟨34,8,true,(636227/1000000)⟩, ⟨20,9,true,(627087/1000000)⟩, ⟨21,7,true,(220149/1000000)⟩, ⟨24,6,true,(511021/1000000)⟩, ⟨24,7,false,(403057/1000000)⟩, ⟨26,4,true,(534087/1000000)⟩, ⟨27,0,false,(255767/500000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨28,3,true,(2147/4000)⟩, ⟨35,6,false,(358213/500000)⟩, ⟨29,5,true,(2147/4000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state44, e.Holds (areaVars W)) :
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
  have hbox := refineBox_sound hbox hf cutCheck7
  have hbox := refineBox_sound hbox hf cutCheck8
  have hbox := refineBox_sound hbox hf cutCheck9
  have hbox := refineBox_sound hbox hf cutCheck10
  have hbox := refineBox_sound hbox hf cutCheck11
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 4)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hEHP hEHQ hAPR hCFP hCFQ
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
  exact coordinate_bounds p hs hstate44

end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (2,4,6) false, Bracket.fact (1,7,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,7,9) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,6,8) false, Bracket.fact (3,5,6) true, Bracket.fact (3,5,7) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,6,8) false :: Bracket.fact (3,5,6) true :: Bracket.fact (3,5,7) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) true hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-13742226849/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-391666775301/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 6 true
            [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6])] ((2666156831/40000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((84138605867/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 6 true
            [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6])] ((-235891695331/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((7711026623/502000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-63895830241/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-172276870663/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((7939738327777/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (0,7,9) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-2685920427/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,4,7) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-3968991271/25000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (2,1,6) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-88262371643/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (2,1,7) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((39020816363/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (2,6,8) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-27889829601/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-87593307687/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((891861837383/125500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 7 9 false
            [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9])] ((3312721487/100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-114626729509/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-46197283/7812500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb19 := (Bracket.fact (5,6,8) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (1,7,8) false) := by
    apply Bracket.fact_intro (1,7,8) false
    have hl := p.domain.abs_clearance (a := 1) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 7 8 true
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((-69864610247/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb20 := (Bracket.fact (1,7,8) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (2,4,6) false) := by
    have hp : InTriangle (W 7) (W 2) (W 4) (W 5) := ⟨Bracket.read_sound (b := (2,4,7)) (sg := true) ht20 (by decide), Bracket.read_sound (b := (4,5,7)) (sg := true) ht20 (by decide), Bracket.read_sound (b := (5,2,7)) (sg := true) ht20 (by decide)⟩
    have hout : ¬ InTriangle (W 6) (W 2) (W 4) (W 5) := by
      intro hq
      have hc := p.two_triangle_cost (i := 1) (j := 4) (k := 5) (by decide) (by decide) (by decide) hq hp
      have hcap := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
            [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((2616305393/4000000000))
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

def seeds : List Endpoint := [⟨areaIndex (4,1,9), false, (1853/4000)⟩, ⟨areaIndex (4,5,8), false, (167900809461/500000000000)⟩, ⟨areaIndex (4,5,6), false, (374028043463/1000000000000)⟩, ⟨areaIndex (4,5,1), false, (1853/4000)⟩, ⟨areaIndex (3,5,1), false, (1605019923/2000000000)⟩, ⟨areaIndex (3,4,5), false, (27718313567/62500000000)⟩, ⟨areaIndex (2,5,8), false, (820398937949/1000000000000)⟩, ⟨areaIndex (2,5,1), false, (351675619369/500000000000)⟩, ⟨areaIndex (2,4,8), false, (134434598241/250000000000)⟩, ⟨areaIndex (2,4,1), false, (419623291779/500000000000)⟩, ⟨areaIndex (2,4,5), false, (2616305393/4000000000)⟩, ⟨areaIndex (2,3,1), false, (308035818531/500000000000)⟩, ⟨areaIndex (2,3,5), false, (722043/1000000)⟩, ⟨areaIndex (2,3,4), false, (537111180711/1000000000000)⟩, ⟨areaIndex (0,5,8), false, (436421807299/500000000000)⟩, ⟨areaIndex (0,4,8), false, (308303/500000)⟩, ⟨areaIndex (0,3,7), false, (1176319379523/1568750000000)⟩, ⟨areaIndex (0,2,5), false, (283906770919/500000000000)⟩, ⟨areaIndex (5,6,7), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (4,7,8), true, (93/1000)⟩, ⟨areaIndex (4,6,8), true, (93/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,6), true, (279/1000)⟩, ⟨areaIndex (4,5,1), true, (279/1000)⟩, ⟨areaIndex (3,6,8), true, (93/1000)⟩, ⟨areaIndex (3,6,7), true, (93/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,7), true, (93/1000)⟩, ⟨areaIndex (3,5,6), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (17091697143/31250000000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (2147/4000)⟩, ⟨areaIndex (3,4,5), true, (279/1000)⟩, ⟨areaIndex (2,6,8), true, (93/1000)⟩, ⟨areaIndex (2,1,7), true, (88262371643/250000000000)⟩, ⟨areaIndex (2,5,1), true, (1383694607/4000000000)⟩, ⟨areaIndex (2,4,8), true, (279/1000)⟩, ⟨areaIndex (2,4,6), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (2147/4000)⟩, ⟨areaIndex (2,4,5), true, (340025980811/1000000000000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,7), true, (279/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (2,3,4), true, (279/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,5,8), true, (461929186359/1000000000000)⟩, ⟨areaIndex (0,5,1), true, (93/1000)⟩, ⟨areaIndex (0,4,5), true, (311521238519/1000000000000)⟩, ⟨areaIndex (0,3,8), true, (93/1000)⟩, ⟨areaIndex (0,3,7), true, (391666775301/1000000000000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,5), true, (18026417493/31250000000)⟩, ⟨areaIndex (0,2,8), true, (12874296647/125000000000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,5), true, (7180045661/40000000000)⟩, ⟨areaIndex (0,2,4), true, (3588625717/20000000000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (1853/4000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((1853/4000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,8) true (167900809461/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((167900809461/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,6) true (374028043463/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 true
              [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), (1,[]), (1,[3, 6])] ((374028043463/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (1853/4000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((1853/4000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (1605019923/2000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((1605019923/2000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (27718313567/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((27718313567/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (820398937949/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((820398937949/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (351675619369/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((351675619369/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (134434598241/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((134434598241/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (419623291779/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((419623291779/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (2616305393/4000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((2616305393/4000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (308035818531/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((308035818531/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (722043/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((722043/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (537111180711/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((537111180711/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (436421807299/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((436421807299/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (308303/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((308303/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (1176319379523/1568750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((1176319379523/1568750000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (283906770919/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((283906770919/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (17091697143/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-17091697143/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (2147/4000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-2147/4000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,7) false (88262371643/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
              [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-88262371643/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,5,1) true (1383694607/4000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-1383694607/4000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (2147/4000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-2147/4000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (340025980811/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-340025980811/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (461929186359/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-461929186359/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (311521238519/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-311521238519/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,7) true (391666775301/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
              [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-391666775301/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (18026417493/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-18026417493/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,8) true (12874296647/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-12874296647/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (7180045661/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-7180045661/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (3588625717/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-3588625717/20000000000))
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
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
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
def rel : Relation := Relation.plucker ⟨4,3,5,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,5,1,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,3,4,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,3,4,1,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨7,2,3,4,5⟩
def clause : Clause := [(rel.index facts false).getD []]
end C9

namespace C10
def rel : Relation := Relation.six 0 8 2 4 5 6
def clause : Clause := [(rel.index facts false).getD []]
end C10

namespace C11
def rel : Relation := Relation.six 2 4 0 3 6 7
def clause : Clause := [(rel.index facts false).getD []]
end C11

namespace C12
def rel : Relation := Relation.six 2 4 0 3 6 8
def clause : Clause := [(rel.index facts false).getD []]
end C12

namespace C13
def rel : Relation := Relation.six 2 8 3 4 5 6
def clause : Clause := [(rel.index facts false).getD []]
end C13

namespace C14
def rel : Relation := Relation.six 4 6 0 2 3 5
def clause : Clause := [(rel.index facts true).getD []]
end C14

namespace C15
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C15

namespace C16
def rel : Relation := Relation.six 1 7 2 4 5 6
def clause : Clause := [(rel.index facts false).getD []]
end C16

namespace C17
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C17

namespace C18
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C18

namespace C19
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def rel : Relation := Relation.affine (4,5,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def rel : Relation := Relation.supportQuad (4,5,6,3) [7] true 0
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C24

namespace C25
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C25

namespace C26
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C26

namespace C27
def terms : SignedPoly := earSupportTerms (1,5,4,6,2) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C27

namespace C28
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def rel : Relation := Relation.plucker ⟨4,2,3,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C33

namespace C34
def rel : Relation := Relation.plucker ⟨1,0,2,3,5⟩
def clause : Clause := [(rel.index facts false).getD []]
end C34

namespace C35
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [(rel.index facts false).getD []]
end C35

namespace C36
def rel : Relation := Relation.plucker ⟨1,0,4,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C36

namespace C37
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.six 5 7 2 4 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.supportPent (5,6,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨3,2,1,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C42

namespace C43
def rel : Relation := Relation.six 4 6 2 3 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C43

namespace C44
def rel : Relation := Relation.six 4 7 2 3 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C44

namespace C45
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C45

namespace C46
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨5,2,3,4,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨7,2,3,4,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨7,2,3,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨7,2,4,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.six 2 4 3 1 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.six 2 6 3 4 1 7
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨5,2,3,4,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C58

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel true (by decide) (by decide +kernel),
    equation_clause hs C2.rel false (by decide) (by decide +kernel),
    equation_clause hs C3.rel false (by decide) (by decide +kernel),
    equation_clause hs C4.rel false (by decide) (by decide +kernel),
    equation_clause hs C5.rel false (by decide) (by decide +kernel),
    equation_clause hs C6.rel false (by decide) (by decide +kernel),
    equation_clause hs C7.rel true (by decide) (by decide +kernel),
    equation_clause hs C8.rel true (by decide) (by decide +kernel),
    equation_clause hs C9.rel false (by decide) (by decide +kernel),
    equation_clause hs C10.rel false (by decide) (by decide +kernel),
    equation_clause hs C11.rel false (by decide) (by decide +kernel),
    equation_clause hs C12.rel false (by decide) (by decide +kernel),
    equation_clause hs C13.rel false (by decide) (by decide +kernel),
    equation_clause hs C14.rel true (by decide) (by decide +kernel),
    equation_clause hs C15.rel false (by decide) (by decide +kernel),
    equation_clause hs C16.rel false (by decide) (by decide +kernel),
    equation_clause hs C17.rel true (by decide) (by decide +kernel),
    equation_clause hs C18.rel true (by decide) (by decide +kernel),
    equation_clause hs C19.rel true (by decide) (by decide +kernel),
    equation_clause hs C20.rel true (by decide) (by decide +kernel),
    equation_clause hs C21.rel true (by decide) (by decide +kernel),
    equation_clause hs C22.rel true (by decide) (by decide +kernel),
    support_quad_clause p.domain hs (4,5,6,3) [7] true 0 (by decide +kernel) (by decide +kernel),
    signed_clause hs C24.terms (by simpa [C24.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C25.terms (by
      have h := p.upper_area.1
      norm_num [C25.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C26.terms (by
      have h := p.upper_area.2
      norm_num [C26.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 1 5 4 6 2 false (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (1,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,6) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,6,2) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,6,2) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    equation_clause hs C28.rel true (by decide) (by decide +kernel),
    equation_clause hs C29.rel true (by decide) (by decide +kernel),
    equation_clause hs C30.rel true (by decide) (by decide +kernel),
    equation_clause hs C31.rel true (by decide) (by decide +kernel),
    equation_clause hs C32.rel true (by decide) (by decide +kernel),
    equation_clause hs C33.rel false (by decide) (by decide +kernel),
    equation_clause hs C34.rel false (by decide) (by decide +kernel),
    equation_clause hs C35.rel false (by decide) (by decide +kernel),
    equation_clause hs C36.rel false (by decide) (by decide +kernel),
    equation_clause hs C37.rel true (by decide) (by decide +kernel),
    equation_clause hs C38.rel true (by decide) (by decide +kernel),
    equation_clause hs C39.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (5,6,3,8,4) true (by decide +kernel) (by decide +kernel),
    equation_clause hs C41.rel true (by decide) (by decide +kernel),
    equation_clause hs C42.rel false (by decide) (by decide +kernel),
    equation_clause hs C43.rel false (by decide) (by decide +kernel),
    equation_clause hs C44.rel false (by decide) (by decide +kernel),
    equation_clause hs C45.rel false (by decide) (by decide +kernel),
    equation_clause hs C46.rel true (by decide) (by decide +kernel),
    equation_clause hs C47.rel true (by decide) (by decide +kernel),
    equation_clause hs C48.rel true (by decide) (by decide +kernel),
    equation_clause hs C49.rel true (by decide) (by decide +kernel),
    equation_clause hs C50.rel true (by decide) (by decide +kernel),
    equation_clause hs C51.rel true (by decide) (by decide +kernel),
    equation_clause hs C52.rel false (by decide) (by decide +kernel),
    equation_clause hs C53.rel true (by decide) (by decide +kernel),
    equation_clause hs C54.rel true (by decide) (by decide +kernel),
    equation_clause hs C55.rel true (by decide) (by decide +kernel),
    equation_clause hs C56.rel true (by decide) (by decide +kernel),
    equation_clause hs C57.rel true (by decide) (by decide +kernel),
    equation_clause hs C58.rel true (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [5, 29, 23], ⟨areaIndex (3,4,7), false, (128747/500000)⟩⟩, ⟨.polynomial 1, [4, 24, 23], ⟨areaIndex (5,1,7), false, (1109/4000)⟩⟩, ⟨.polynomial 2, [61, 51, 58, 56, 19], ⟨areaIndex (0,3,1), true, (109711/1000000)⟩⟩, ⟨.polynomial 3, [43, 27, 42, 28, 13], ⟨areaIndex (4,1,6), true, (268623/1000000)⟩⟩, ⟨.polynomial 4, [45, 26, 44, 27, 7], ⟨areaIndex (2,4,7), true, (176017/1000000)⟩⟩, ⟨.polynomial 5, [39, 27, 38, 28, 8], ⟨areaIndex (3,4,7), true, (81883/500000)⟩⟩, ⟨.polynomial 5, [40, 28, 39, 29, 5], ⟨areaIndex (4,5,1), true, (294627/1000000)⟩⟩, ⟨.polynomial 6, [31, 29, 30, 3, 10], ⟨areaIndex (4,6,7), true, (54969/500000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (4,6,7), true, (54969/500000)⟩, ⟨areaIndex (4,5,1), true, (294627/1000000)⟩, ⟨areaIndex (3,4,7), true, (81883/500000)⟩, ⟨areaIndex (2,4,7), true, (176017/1000000)⟩, ⟨areaIndex (4,1,6), true, (268623/1000000)⟩, ⟨areaIndex (0,3,1), true, (109711/1000000)⟩, ⟨areaIndex (5,1,7), false, (1109/4000)⟩, ⟨areaIndex (3,4,7), false, (128747/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [62, 31, 58, 37, 13], ⟨areaIndex (0,5,7), true, (186289/1000000)⟩⟩, ⟨.polynomial 8, [40, 32, 38, 2, 7], ⟨areaIndex (3,4,5), true, (282291/1000000)⟩⟩, ⟨.polynomial 8, [41, 33, 39, 3, 15], ⟨areaIndex (5,1,7), true, (88237/500000)⟩⟩, ⟨.polynomial 9, [54, 34, 6, 40, 10], ⟨areaIndex (2,5,7), true, (8217/50000)⟩⟩, ⟨.polynomial 10, [53, 58, 36, 67, 51, 60, 27], ⟨areaIndex (2,5,6), true, (167557/1000000)⟩⟩, ⟨.polynomial 11, [66, 8, 40, 71, 65, 52, 26], ⟨areaIndex (0,6,7), true, (129361/1000000)⟩⟩, ⟨.polynomial 12, [40, 72, 60, 59, 65, 53, 22], ⟨areaIndex (0,3,6), true, (11921/125000)⟩⟩, ⟨.polynomial 13, [5, 50, 39, 57, 45, 53, 21], ⟨areaIndex (3,4,6), true, (47627/500000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (3,4,6), true, (47627/500000)⟩, ⟨areaIndex (0,3,6), true, (11921/125000)⟩, ⟨areaIndex (0,6,7), true, (129361/1000000)⟩, ⟨areaIndex (2,5,6), true, (167557/1000000)⟩, ⟨areaIndex (2,5,7), true, (8217/50000)⟩, ⟨areaIndex (5,1,7), true, (88237/500000)⟩, ⟨areaIndex (3,4,5), true, (282291/1000000)⟩, ⟨areaIndex (0,5,7), true, (186289/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 14, [75, 40, 70, 55, 73, 0, 28], ⟨areaIndex (0,4,6), true, (66957/500000)⟩⟩, ⟨.polynomial 15, [71, 39, 66, 11, 14, 40, 21], ⟨areaIndex (0,4,7), true, (4927/50000)⟩⟩, ⟨.polynomial 16, [42, 54, 5, 40, 57, 7, 28], ⟨areaIndex (1,6,7), true, (199511/1000000)⟩⟩, ⟨.polynomial 17, [1, 10, 42], ⟨areaIndex (0,4,5), true, (377829/1000000)⟩⟩, ⟨.polynomial 18, [3, 66, 41], ⟨areaIndex (0,4,8), true, (159957/500000)⟩⟩, ⟨.polynomial 19, [65, 60, 5], ⟨areaIndex (2,3,4), true, (140627/500000)⟩⟩, ⟨.polynomial 20, [16, 51, 45], ⟨areaIndex (3,4,5), true, (174883/500000)⟩⟩, ⟨.polynomial 21, [46, 45, 12], ⟨areaIndex (4,5,1), true, (181237/500000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (4,5,1), true, (181237/500000)⟩, ⟨areaIndex (3,4,5), true, (174883/500000)⟩, ⟨areaIndex (2,3,4), true, (140627/500000)⟩, ⟨areaIndex (0,4,8), true, (159957/500000)⟩, ⟨areaIndex (0,4,5), true, (377829/1000000)⟩, ⟨areaIndex (1,6,7), true, (199511/1000000)⟩, ⟨areaIndex (0,4,7), true, (4927/50000)⟩, ⟨areaIndex (0,4,6), true, (66957/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 22, [47, 16, 42], ⟨areaIndex (4,5,6), true, (147969/500000)⟩⟩, ⟨.polynomial 23, [2, 27], ⟨areaIndex (3,4,6), true, (107233/1000000)⟩⟩, ⟨.polynomial 24, [4], ⟨areaIndex (2,3,1), true, (140627/500000)⟩⟩, ⟨.polynomial 25, [3], ⟨areaIndex (3,4,1), false, (318763/500000)⟩⟩, ⟨.polynomial 26, [5], ⟨areaIndex (3,5,1), false, (325117/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [45, 56, 15, 14, 8, 61, 49], ⟨areaIndex (4,6,8), true, (121143/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [45, 0, 76, 13, 89, 8, 72], ⟨areaIndex (2,3,6), true, (121393/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [44, 5, 70, 0, 88, 85, 11], ⟨areaIndex (0,5,6), true, (73281/250000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (0,5,6), true, (73281/250000)⟩, ⟨areaIndex (2,3,6), true, (121393/1000000)⟩, ⟨areaIndex (4,6,8), true, (121143/1000000)⟩, ⟨areaIndex (3,5,1), false, (325117/500000)⟩, ⟨areaIndex (3,4,1), false, (318763/500000)⟩, ⟨areaIndex (2,3,1), true, (140627/500000)⟩, ⟨areaIndex (3,4,6), true, (107233/1000000)⟩, ⟨areaIndex (4,5,6), true, (147969/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [45, 6, 71, 1, 69, 63, 8], ⟨areaIndex (5,1,6), true, (96117/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 2,1, false⟩, [43, 56, 21, 28, 42, 40], ⟨areaIndex (2,1,7), false, (170837/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [39, 57, 63, 28, 88, 14], ⟨areaIndex (0,5,7), true, (100097/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [40, 58, 64, 29, 8, 75, 72], ⟨areaIndex (2,1,7), true, (358711/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, false⟩, [41, 59, 65, 30, 8, 7], ⟨areaIndex (3,1,7), false, (31951/62500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [42, 60, 66, 31, 68, 13], ⟨areaIndex (5,1,7), true, (190701/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,1, true⟩, [9, 5, 66, 68, 11, 75], ⟨areaIndex (2,1,6), true, (107887/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,1, false⟩, [2, 20, 66, 67, 50, 5], ⟨areaIndex (2,1,6), false, (532779/1000000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (2,1,6), false, (532779/1000000)⟩, ⟨areaIndex (2,1,6), true, (107887/500000)⟩, ⟨areaIndex (5,1,7), true, (190701/1000000)⟩, ⟨areaIndex (3,1,7), false, (31951/62500)⟩, ⟨areaIndex (2,1,7), true, (358711/1000000)⟩, ⟨areaIndex (0,5,7), true, (100097/500000)⟩, ⟨areaIndex (2,1,7), false, (170837/250000)⟩, ⟨areaIndex (5,1,6), true, (96117/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [3, 21, 67, 68, 73, 34], ⟨areaIndex (3,4,6), true, (127437/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [4, 22, 68, 69, 13, 63], ⟨areaIndex (4,1,6), false, (97163/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,1, true⟩, [5, 23, 69, 70, 13, 40], ⟨areaIndex (5,1,6), false, (116023/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [46, 5, 65, 66, 20, 76], ⟨areaIndex (3,4,7), true, (44493/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,6, true⟩, [47, 6, 66, 67, 19, 40], ⟨areaIndex (4,6,7), true, (56669/500000)⟩⟩, ⟨.polynomial 27, [2, 5], ⟨areaIndex (2,5,1), false, (325931/500000)⟩⟩, ⟨.polynomial 28, [28, 11, 69], ⟨areaIndex (0,4,5), true, (195867/500000)⟩⟩, ⟨.polynomial 29, [16, 86, 6], ⟨areaIndex (2,3,4), true, (34183/100000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (2,3,4), true, (34183/100000)⟩, ⟨areaIndex (0,4,5), true, (195867/500000)⟩, ⟨areaIndex (2,5,1), false, (325931/500000)⟩, ⟨areaIndex (4,6,7), true, (56669/500000)⟩, ⟨areaIndex (3,4,7), true, (44493/250000)⟩, ⟨areaIndex (5,1,6), false, (116023/250000)⟩, ⟨areaIndex (4,1,6), false, (97163/250000)⟩, ⟨areaIndex (3,4,6), true, (127437/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 0, [4, 77, 71], ⟨areaIndex (3,4,5), true, (90993/250000)⟩⟩, ⟨.polynomial 30, [79, 77, 16], ⟨areaIndex (3,5,1), true, (142617/250000)⟩⟩, ⟨.polynomial 1, [73, 72, 12], ⟨areaIndex (4,5,1), true, (376701/1000000)⟩⟩, ⟨.polynomial 31, [74, 6, 69], ⟨areaIndex (4,5,6), true, (149669/500000)⟩⟩, ⟨.polynomial 32, [85, 79, 8, 80, 15], ⟨areaIndex (3,4,6), true, (130021/1000000)⟩⟩, ⟨.polynomial 33, [5, 2, 93, 4, 25], ⟨areaIndex (2,4,5), true, (508417/1000000)⟩⟩, ⟨.polynomial 3, [94, 2, 93, 3, 64], ⟨areaIndex (4,1,6), true, (74801/250000)⟩⟩, ⟨.polynomial 4, [1, 77, 95, 78, 58], ⟨areaIndex (2,4,7), true, (209823/1000000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (2,4,7), true, (209823/1000000)⟩, ⟨areaIndex (4,1,6), true, (74801/250000)⟩, ⟨areaIndex (2,4,5), true, (508417/1000000)⟩, ⟨areaIndex (3,4,6), true, (130021/1000000)⟩, ⟨areaIndex (4,5,6), true, (149669/500000)⟩, ⟨areaIndex (4,5,1), true, (376701/1000000)⟩, ⟨areaIndex (3,5,1), true, (142617/250000)⟩, ⟨areaIndex (3,4,5), true, (90993/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 5, [7, 78, 89, 79, 59], ⟨areaIndex (3,4,7), true, (22603/125000)⟩⟩, ⟨.polynomial 6, [5, 79, 80, 2, 60], ⟨areaIndex (4,6,7), true, (751/6250)⟩⟩, ⟨.polynomial 7, [112, 81, 11, 87, 63], ⟨areaIndex (0,5,7), true, (20311/100000)⟩⟩, ⟨.polynomial 8, [9, 82, 88, 8, 64], ⟨areaIndex (5,1,7), true, (9931/50000)⟩⟩, ⟨.polynomial 34, [116, 10, 109, 33, 14], ⟨areaIndex (0,3,1), true, (121513/1000000)⟩⟩, ⟨.polynomial 35, [0, 10, 110, 94, 32], ⟨areaIndex (0,4,1), true, (29433/200000)⟩⟩, ⟨.polynomial 36, [0, 81, 109, 11, 62], ⟨areaIndex (0,5,1), true, (6573/62500)⟩⟩, ⟨.polynomial 37, [9, 91, 11, 36, 102, 13, 35], ⟨areaIndex (2,5,6), true, (289441/1000000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (2,5,6), true, (289441/1000000)⟩, ⟨areaIndex (0,5,1), true, (6573/62500)⟩, ⟨areaIndex (0,4,1), true, (29433/200000)⟩, ⟨areaIndex (0,3,1), true, (121513/1000000)⟩, ⟨areaIndex (5,1,7), true, (9931/50000)⟩, ⟨areaIndex (0,5,7), true, (20311/100000)⟩, ⟨areaIndex (4,6,7), true, (751/6250)⟩, ⟨areaIndex (3,4,7), true, (22603/125000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 15, [118, 86, 1, 7, 3, 87, 35], ⟨areaIndex (0,4,7), true, (129129/1000000)⟩⟩, ⟨.polynomial 38, [105, 83, 26, 88, 104, 5, 23], ⟨areaIndex (2,5,7), true, (227597/1000000)⟩⟩, ⟨.polynomial 16, [14, 30, 2, 88, 105, 6, 76], ⟨areaIndex (1,6,7), true, (233559/1000000)⟩⟩, ⟨.polynomial 17, [2, 8, 90], ⟨areaIndex (0,4,5), true, (425239/1000000)⟩⟩, ⟨.polynomial 19, [37, 107, 15], ⟨areaIndex (2,3,4), true, (172207/500000)⟩⟩, ⟨.polynomial 39, [38, 5, 99], ⟨areaIndex (2,3,5), true, (251917/500000)⟩⟩, ⟨.polynomial 20, [13, 99, 93], ⟨areaIndex (3,4,5), true, (45853/125000)⟩⟩, ⟨.polynomial 21, [94, 93, 11], ⟨areaIndex (4,5,1), true, (19231/50000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (4,5,1), true, (19231/50000)⟩, ⟨areaIndex (3,4,5), true, (45853/125000)⟩, ⟨areaIndex (2,3,5), true, (251917/500000)⟩, ⟨areaIndex (2,3,4), true, (172207/500000)⟩, ⟨areaIndex (0,4,5), true, (425239/1000000)⟩, ⟨areaIndex (1,6,7), true, (233559/1000000)⟩, ⟨areaIndex (2,5,7), true, (227597/1000000)⟩, ⟨areaIndex (0,4,7), true, (129129/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 22, [95, 14, 90], ⟨areaIndex (4,5,6), true, (3827/12500)⟩⟩, ⟨.polynomial 40, [0, 74], ⟨areaIndex (5,6,8), true, (102831/500000)⟩⟩, ⟨.polynomial 24, [5], ⟨areaIndex (2,3,1), true, (172207/500000)⟩⟩, ⟨.polynomial 25, [3], ⟨areaIndex (3,4,1), false, (30769/50000)⟩⟩, ⟨.polynomial 26, [5], ⟨areaIndex (3,5,1), false, (79147/125000)⟩⟩, ⟨.polynomial 26, [27], ⟨areaIndex (3,4,5), false, (107383/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [92, 4, 124, 46, 137, 8, 120], ⟨areaIndex (2,3,6), true, (136773/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [92, 26, 118, 0, 136, 133, 11], ⟨areaIndex (0,5,6), true, (77719/250000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (0,5,6), true, (77719/250000)⟩, ⟨areaIndex (2,3,6), true, (136773/1000000)⟩, ⟨areaIndex (3,4,5), false, (107383/250000)⟩, ⟨areaIndex (3,5,1), false, (79147/125000)⟩, ⟨areaIndex (3,4,1), false, (30769/50000)⟩, ⟨areaIndex (2,3,1), true, (172207/500000)⟩, ⟨areaIndex (5,6,8), true, (102831/500000)⟩, ⟨areaIndex (4,5,6), true, (3827/12500)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [93, 27, 119, 1, 117, 30, 8], ⟨areaIndex (5,1,6), true, (394657/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,1, false⟩, [91, 104, 15, 25, 6, 5, 4], ⟨areaIndex (3,1,7), false, (97597/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [4, 105, 111, 25, 7, 122, 119], ⟨areaIndex (2,1,7), true, (386693/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [5, 106, 112, 26, 33, 11], ⟨areaIndex (5,1,7), true, (20679/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,1, true⟩, [7, 3, 112, 114, 9, 121], ⟨areaIndex (2,1,6), true, (265481/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [3, 18, 112, 113, 9, 107], ⟨areaIndex (4,1,6), false, (363099/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [89, 2, 108, 109, 125, 22, 1], ⟨areaIndex (2,6,7), true, (167063/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [90, 3, 109, 110, 16, 120], ⟨areaIndex (3,4,7), true, (181397/1000000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (3,4,7), true, (181397/1000000)⟩, ⟨areaIndex (2,6,7), true, (167063/1000000)⟩, ⟨areaIndex (4,1,6), false, (363099/1000000)⟩, ⟨areaIndex (2,1,6), true, (265481/1000000)⟩, ⟨areaIndex (5,1,7), true, (20679/100000)⟩, ⟨areaIndex (2,1,7), true, (386693/1000000)⟩, ⟨areaIndex (3,1,7), false, (97597/200000)⟩, ⟨areaIndex (5,1,6), true, (394657/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 4,6, true⟩, [91, 4, 110, 111, 15, 33], ⟨areaIndex (4,6,7), true, (12153/100000)⟩⟩, ⟨.polynomial 41, [10, 2, 116], ⟨areaIndex (2,3,7), true, (99209/250000)⟩⟩, ⟨.polynomial 0, [2, 119, 113], ⟨areaIndex (3,4,5), true, (367397/1000000)⟩⟩, ⟨.polynomial 30, [121, 119, 10], ⟨areaIndex (3,5,1), true, (580657/1000000)⟩⟩, ⟨.polynomial 1, [115, 114, 8], ⟨areaIndex (4,5,1), true, (39279/100000)⟩⟩, ⟨.polynomial 31, [116, 4, 111], ⟨areaIndex (4,5,6), true, (30753/100000)⟩⟩, ⟨.polynomial 42, [19, 121, 4, 122, 12], ⟨areaIndex (2,3,6), true, (141267/1000000)⟩⟩, ⟨.polynomial 32, [128, 122, 7, 123, 13], ⟨areaIndex (3,4,6), true, (4277/31250)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (3,4,6), true, (4277/31250)⟩, ⟨areaIndex (2,3,6), true, (141267/1000000)⟩, ⟨areaIndex (4,5,6), true, (30753/100000)⟩, ⟨areaIndex (4,5,1), true, (39279/100000)⟩, ⟨areaIndex (3,5,1), true, (580657/1000000)⟩, ⟨areaIndex (3,4,5), true, (367397/1000000)⟩, ⟨areaIndex (2,3,7), true, (99209/250000)⟩, ⟨areaIndex (4,6,7), true, (12153/100000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 33, [106, 20, 136, 5, 3], ⟨areaIndex (2,3,4), false, (104537/200000)⟩⟩, ⟨.polynomial 3, [137, 3, 136, 4, 11], ⟨areaIndex (2,4,5), true, (55521/100000)⟩⟩, ⟨.polynomial 3, [138, 4, 137, 5, 108], ⟨areaIndex (4,1,6), true, (61643/200000)⟩⟩, ⟨.polynomial 5, [8, 121, 132, 122, 102], ⟨areaIndex (3,4,7), true, (22689/125000)⟩⟩, ⟨.polynomial 6, [6, 122, 123, 1, 103], ⟨areaIndex (4,6,7), true, (61807/500000)⟩⟩, ⟨.polynomial 8, [9, 124, 130, 8, 23], ⟨areaIndex (5,1,7), true, (42153/200000)⟩⟩, ⟨.polynomial 37, [4, 130, 8, 27, 141, 10, 26], ⟨areaIndex (2,5,6), true, (10743/31250)⟩⟩, ⟨.polynomial 43, [11, 142, 140, 7, 28, 9, 17], ⟨areaIndex (2,3,5), true, (570817/1000000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (2,3,5), true, (570817/1000000)⟩, ⟨areaIndex (2,5,6), true, (10743/31250)⟩, ⟨areaIndex (5,1,7), true, (42153/200000)⟩, ⟨areaIndex (4,6,7), true, (61807/500000)⟩, ⟨areaIndex (3,4,7), true, (22689/125000)⟩, ⟨areaIndex (4,1,6), true, (61643/200000)⟩, ⟨areaIndex (2,4,5), true, (55521/100000)⟩, ⟨areaIndex (2,3,4), false, (104537/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 44, [0, 126, 141, 4, 29, 127, 27], ⟨areaIndex (2,4,7), true, (233593/1000000)⟩⟩, ⟨.polynomial 38, [145, 123, 20, 128, 144, 3, 19], ⟨areaIndex (2,5,7), true, (259457/1000000)⟩⟩, ⟨.polynomial 16, [12, 23, 3, 128, 145, 4, 116], ⟨areaIndex (1,6,7), true, (13033/50000)⟩⟩, ⟨.polynomial 19, [12, 146, 11], ⟨areaIndex (2,3,4), true, (371131/1000000)⟩⟩, ⟨.polynomial 39, [13, 5, 138], ⟨areaIndex (2,3,5), true, (578043/1000000)⟩⟩, ⟨.polynomial 45, [14, 22, 136], ⟨areaIndex (2,3,7), true, (40133/100000)⟩⟩, ⟨.polynomial 46, [5, 4, 133], ⟨areaIndex (2,4,5), true, (11721/20000)⟩⟩, ⟨.polynomial 20, [11, 140, 134], ⟨areaIndex (3,4,5), true, (45939/125000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (3,4,5), true, (45939/125000)⟩, ⟨areaIndex (2,4,5), true, (11721/20000)⟩, ⟨areaIndex (2,3,7), true, (40133/100000)⟩, ⟨areaIndex (2,3,5), true, (578043/1000000)⟩, ⟨areaIndex (2,3,4), true, (371131/1000000)⟩, ⟨areaIndex (1,6,7), true, (13033/50000)⟩, ⟨areaIndex (2,5,7), true, (259457/1000000)⟩, ⟨areaIndex (2,4,7), true, (233593/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 47, [16, 140, 13], ⟨areaIndex (3,4,1), true, (538079/1000000)⟩⟩, ⟨.polynomial 48, [141, 140, 6], ⟨areaIndex (3,1,7), true, (22333/50000)⟩⟩, ⟨.polynomial 21, [137, 136, 12], ⟨areaIndex (4,5,1), true, (79353/200000)⟩⟩, ⟨.polynomial 22, [138, 14, 133], ⟨areaIndex (4,5,6), true, (154807/500000)⟩⟩, ⟨.polynomial 40, [0, 117], ⟨areaIndex (5,6,8), true, (103991/500000)⟩⟩, ⟨.polynomial 24, [9], ⟨areaIndex (2,3,1), true, (371131/1000000)⟩⟩, ⟨.polynomial 25, [3], ⟨areaIndex (3,4,1), false, (120647/200000)⟩⟩, ⟨.polynomial 25, [6], ⟨areaIndex (4,5,1), false, (461921/1000000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (4,5,1), false, (461921/1000000)⟩, ⟨areaIndex (3,4,1), false, (120647/200000)⟩, ⟨areaIndex (2,3,1), true, (371131/1000000)⟩, ⟨areaIndex (5,6,8), true, (103991/500000)⟩, ⟨areaIndex (4,5,6), true, (154807/500000)⟩, ⟨areaIndex (4,5,1), true, (79353/200000)⟩, ⟨areaIndex (3,1,7), true, (22333/50000)⟩, ⟨areaIndex (3,4,1), true, (538079/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 26, [8], ⟨areaIndex (3,5,1), false, (79061/125000)⟩⟩, ⟨.polynomial 26, [29], ⟨areaIndex (3,4,5), false, (419343/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [136, 5, 168, 42, 181, 13, 164], ⟨areaIndex (2,3,6), true, (3617/25000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [26, 27, 162, 0, 160, 31, 8], ⟨areaIndex (5,1,6), true, (200881/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,4, false⟩, [134, 147, 18, 19, 16, 12], ⟨areaIndex (3,4,7), true, (9201/50000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,1, false⟩, [135, 148, 19, 20, 7, 6, 4], ⟨areaIndex (3,1,7), false, (95637/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,4, true⟩, [4, 149, 155, 1, 18, 136], ⟨areaIndex (2,4,7), false, (281653/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [5, 150, 156, 2, 9, 167, 164], ⟨areaIndex (2,1,7), true, (196917/500000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (2,1,7), true, (196917/500000)⟩, ⟨areaIndex (2,4,7), false, (281653/1000000)⟩, ⟨areaIndex (3,1,7), false, (95637/200000)⟩, ⟨areaIndex (3,4,7), true, (9201/50000)⟩, ⟨areaIndex (5,1,6), true, (200881/500000)⟩, ⟨areaIndex (2,3,6), true, (3617/25000)⟩, ⟨areaIndex (3,4,5), false, (419343/1000000)⟩, ⟨areaIndex (3,5,1), false, (79061/125000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [6, 151, 157, 3, 36, 13], ⟨areaIndex (5,1,7), true, (3387/15625)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,1, true⟩, [8, 5, 157, 159, 11, 166], ⟨areaIndex (2,1,6), true, (286609/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [4, 23, 157, 158, 12, 20], ⟨areaIndex (2,3,6), true, (18779/125000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [5, 24, 158, 159, 18, 6], ⟨areaIndex (3,4,6), true, (140437/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [6, 25, 159, 160, 13, 154], ⟨areaIndex (4,1,6), false, (87627/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 1,7, false⟩, [7, 26, 160, 161, 7], ⟨areaIndex (1,6,7), false, (58437/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,5, false⟩, [14, 5, 156, 157, 144, 171], ⟨areaIndex (2,5,7), false, (10033/31250)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [15, 6, 157, 158, 174, 32, 5], ⟨areaIndex (2,6,7), true, (182469/1000000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (2,6,7), true, (182469/1000000)⟩, ⟨areaIndex (2,5,7), false, (10033/31250)⟩, ⟨areaIndex (1,6,7), false, (58437/200000)⟩, ⟨areaIndex (4,1,6), false, (87627/250000)⟩, ⟨areaIndex (3,4,6), true, (140437/1000000)⟩, ⟨areaIndex (2,3,6), true, (18779/125000)⟩, ⟨areaIndex (2,1,6), true, (286609/1000000)⟩, ⟨areaIndex (5,1,7), true, (3387/15625)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 4,6, true⟩, [16, 7, 158, 159, 20, 37], ⟨areaIndex (4,6,7), true, (124389/1000000)⟩⟩, ⟨.polynomial 41, [6, 1, 164], ⟨areaIndex (2,3,7), true, (425701/1000000)⟩⟩, ⟨.polynomial 0, [13, 167, 161], ⟨areaIndex (3,4,5), true, (18501/50000)⟩⟩, ⟨.polynomial 49, [7, 167, 40], ⟨areaIndex (3,4,1), true, (135413/250000)⟩⟩, ⟨.polynomial 30, [170, 168, 16], ⟨areaIndex (3,5,1), true, (293881/500000)⟩⟩, ⟨.polynomial 1, [164, 163, 12], ⟨areaIndex (4,5,1), true, (25173/62500)⟩⟩, ⟨.polynomial 31, [165, 5, 160], ⟨areaIndex (4,5,6), true, (310389/1000000)⟩⟩, ⟨.polynomial 42, [25, 170, 5, 171, 17], ⟨areaIndex (2,3,6), true, (38743/250000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (2,3,6), true, (38743/250000)⟩, ⟨areaIndex (4,5,6), true, (310389/1000000)⟩, ⟨areaIndex (4,5,1), true, (25173/62500)⟩, ⟨areaIndex (3,5,1), true, (293881/500000)⟩, ⟨areaIndex (3,4,1), true, (135413/250000)⟩, ⟨areaIndex (3,4,5), true, (18501/50000)⟩, ⟨areaIndex (2,3,7), true, (425701/1000000)⟩, ⟨areaIndex (4,6,7), true, (124389/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 32, [4, 171, 19, 172, 18], ⟨areaIndex (3,4,6), true, (35283/250000)⟩⟩, ⟨.polynomial 3, [185, 2, 184, 3, 155], ⟨areaIndex (4,1,6), true, (311979/1000000)⟩⟩, ⟨.polynomial 50, [156, 25, 183, 7, 4], ⟨areaIndex (2,3,5), false, (354667/500000)⟩⟩, ⟨.polynomial 8, [6, 170, 176, 5, 25], ⟨areaIndex (5,1,7), true, (8787/40000)⟩⟩, ⟨.polynomial 9, [10, 171, 43, 177, 13], ⟨areaIndex (3,4,7), true, (190977/1000000)⟩⟩, ⟨.polynomial 51, [11, 171, 21, 0, 23], ⟨areaIndex (2,4,7), true, (240081/1000000)⟩⟩, ⟨.polynomial 52, [12, 2, 22, 179, 24], ⟨areaIndex (2,5,7), true, (272159/1000000)⟩⟩, ⟨.polynomial 53, [0, 173, 23, 174, 24], ⟨areaIndex (5,1,7), true, (109953/500000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (5,1,7), true, (109953/500000)⟩, ⟨areaIndex (2,5,7), true, (272159/1000000)⟩, ⟨areaIndex (2,4,7), true, (240081/1000000)⟩, ⟨areaIndex (3,4,7), true, (190977/1000000)⟩, ⟨areaIndex (5,1,7), true, (8787/40000)⟩, ⟨areaIndex (2,3,5), false, (354667/500000)⟩, ⟨areaIndex (4,1,6), true, (311979/1000000)⟩, ⟨areaIndex (3,4,6), true, (35283/250000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 54, [180, 2, 179, 192, 38, 191, 18], ⟨areaIndex (2,3,4), true, (194713/500000)⟩⟩, ⟨.polynomial 55, [175, 9, 39, 192, 4, 23, 34], ⟨areaIndex (2,6,7), true, (183489/1000000)⟩⟩, ⟨.polynomial 37, [43, 182, 11, 36, 193, 13, 35], ⟨areaIndex (2,5,6), true, (371927/1000000)⟩⟩, ⟨.polynomial 43, [14, 194, 192, 10, 37, 12, 22], ⟨areaIndex (2,3,5), true, (38993/62500)⟩⟩, ⟨.polynomial 43, [9, 23, 15, 195, 193, 11, 13], ⟨areaIndex (2,3,1), false, (233811/500000)⟩⟩, ⟨.polynomial 44, [1, 179, 194, 8, 39, 180, 36], ⟨areaIndex (2,4,7), true, (62689/250000)⟩⟩, ⟨.polynomial 56, [5, 6, 198, 187, 40, 181, 39], ⟨areaIndex (2,5,7), true, (28193/100000)⟩⟩, ⟨.polynomial 16, [16, 31, 4, 181, 198, 7, 169], ⟨areaIndex (1,6,7), true, (135521/500000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (1,6,7), true, (135521/500000)⟩, ⟨areaIndex (2,5,7), true, (28193/100000)⟩, ⟨areaIndex (2,4,7), true, (62689/250000)⟩, ⟨areaIndex (2,3,1), false, (233811/500000)⟩, ⟨areaIndex (2,3,5), true, (38993/62500)⟩, ⟨areaIndex (2,5,6), true, (371927/1000000)⟩, ⟨areaIndex (2,6,7), true, (183489/1000000)⟩, ⟨areaIndex (2,3,4), true, (194713/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 16, [170, 26, 5, 182, 199, 8, 32], ⟨areaIndex (4,5,6), false, (10797/31250)⟩⟩, ⟨.polynomial 45, [17, 7, 188], ⟨areaIndex (2,3,7), true, (431461/1000000)⟩⟩, ⟨.polynomial 46, [172, 4, 185], ⟨areaIndex (2,5,7), false, (310321/1000000)⟩⟩, ⟨.polynomial 20, [14, 192, 186], ⟨areaIndex (3,4,5), true, (376977/1000000)⟩⟩, ⟨.polynomial 47, [19, 192, 18], ⟨areaIndex (3,4,1), true, (546111/1000000)⟩⟩, ⟨.polynomial 21, [188, 187, 13], ⟨areaIndex (4,5,1), true, (202953/500000)⟩⟩, ⟨.polynomial 24, [13], ⟨areaIndex (2,3,1), true, (194713/500000)⟩⟩, ⟨.polynomial 24, [10], ⟨areaIndex (2,3,4), false, (233811/500000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (2,3,4), false, (233811/500000)⟩, ⟨areaIndex (2,3,1), true, (194713/500000)⟩, ⟨areaIndex (4,5,1), true, (202953/500000)⟩, ⟨areaIndex (3,4,1), true, (546111/1000000)⟩, ⟨areaIndex (3,4,5), true, (376977/1000000)⟩, ⟨areaIndex (2,5,7), false, (310321/1000000)⟩, ⟨areaIndex (2,3,7), true, (431461/1000000)⟩, ⟨areaIndex (4,5,6), false, (10797/31250)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 25, [2], ⟨areaIndex (3,4,1), false, (297047/500000)⟩⟩, ⟨.polynomial 26, [5], ⟨areaIndex (3,5,1), false, (623023/1000000)⟩⟩, ⟨.polynomial 26, [29], ⟨areaIndex (3,4,5), false, (206119/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [3, 26, 210, 27, 208, 30, 5], ⟨areaIndex (5,1,6), true, (206949/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,4, false⟩, [182, 195, 13, 14, 19, 8], ⟨areaIndex (3,4,7), true, (199893/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,5, false⟩, [183, 196, 14, 15, 17, 2], ⟨areaIndex (3,5,7), false, (171/1600)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,1, false⟩, [184, 197, 15, 16, 7, 5, 4], ⟨areaIndex (3,1,7), false, (466599/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [4, 198, 204, 2, 34, 9], ⟨areaIndex (5,1,7), true, (224169/1000000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (5,1,7), true, (224169/1000000)⟩, ⟨areaIndex (3,1,7), false, (466599/1000000)⟩, ⟨areaIndex (3,5,7), false, (171/1600)⟩, ⟨areaIndex (3,4,7), true, (199893/1000000)⟩, ⟨areaIndex (5,1,6), true, (206949/500000)⟩, ⟨areaIndex (3,4,5), false, (206119/500000)⟩, ⟨areaIndex (3,5,1), false, (623023/1000000)⟩, ⟨areaIndex (3,4,1), false, (297047/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [1, 16, 203, 204, 9, 14], ⟨areaIndex (2,3,6), true, (81807/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [2, 17, 204, 205, 12, 4], ⟨areaIndex (3,4,6), true, (148689/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [3, 18, 205, 206, 37, 4], ⟨areaIndex (3,5,6), true, (46829/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,7, false⟩, [4, 19, 206, 207, 6, 201], ⟨areaIndex (4,6,7), true, (134651/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,7, true⟩, [5, 20, 207, 208, 209, 4], ⟨areaIndex (5,6,7), true, (49351/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 5,1, false⟩, [20, 0, 1, 204, 15, 9], ⟨areaIndex (5,1,7), true, (227367/1000000)⟩⟩, ⟨.polynomial 29, [5, 221, 4], ⟨areaIndex (2,3,4), true, (405303/1000000)⟩⟩, ⟨.polynomial 0, [10, 212, 206], ⟨areaIndex (3,4,5), true, (385893/1000000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (3,4,5), true, (385893/1000000)⟩, ⟨areaIndex (2,3,4), true, (405303/1000000)⟩, ⟨areaIndex (5,1,7), true, (227367/1000000)⟩, ⟨areaIndex (5,6,7), true, (49351/500000)⟩, ⟨areaIndex (4,6,7), true, (134651/1000000)⟩, ⟨areaIndex (3,5,6), true, (46829/500000)⟩, ⟨areaIndex (3,4,6), true, (148689/1000000)⟩, ⟨areaIndex (2,3,6), true, (81807/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 30, [5, 212, 12], ⟨areaIndex (3,5,1), true, (150139/250000)⟩⟩, ⟨.polynomial 1, [208, 207, 3], ⟨areaIndex (4,5,1), true, (413367/1000000)⟩⟩, ⟨.polynomial 57, [3, 1, 19, 2, 17], ⟨areaIndex (2,3,5), true, (331331/500000)⟩⟩, ⟨.polynomial 50, [0, 1, 224, 3, 17], ⟨areaIndex (2,4,5), true, (653927/1000000)⟩⟩, ⟨.polynomial 50, [198, 18, 1, 2, 225], ⟨areaIndex (3,4,5), false, (386161/1000000)⟩⟩, ⟨.polynomial 58, [2, 212, 1, 218, 0], ⟨areaIndex (2,5,7), true, (317077/1000000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (2,5,7), true, (317077/1000000)⟩, ⟨areaIndex (3,4,5), false, (386161/1000000)⟩, ⟨areaIndex (2,4,5), true, (653927/1000000)⟩, ⟨areaIndex (2,3,5), true, (331331/500000)⟩, ⟨areaIndex (4,5,1), true, (413367/1000000)⟩, ⟨areaIndex (3,5,1), true, (150139/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAPR hCFP hCFQ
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
  exact false_of_endpoints (index := areaIndex (2,5,7))
    (l := 0) (u := 27) (low := (317077/1000000)) (high := (310321/1000000))
    hstate23 (by decide +kernel) (by decide +kernel) (by norm_num)

end Stage1

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 4)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7))) : False := by
  have hbox := Stage0.phaseOne_box p hc hEHP hEHQ hAPR hCFP hCFQ
  exact Stage1.excluded p hc hbox hEHP hEHQ hAPR hCFP hCFQ

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_EF.Rpmmpm
