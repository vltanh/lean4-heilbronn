module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCEF
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors

/-! The scalar contradiction of the BC/EF route rpmppp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_EF.Rpmppp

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

def facts : List SFact := [Bracket.fact (6,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (7,9,2) true, Bracket.fact (7,9,0) true, Bracket.fact (6,9,2) true, Bracket.fact (6,9,0) true, Bracket.fact (7,8,1) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (4,6,2) false, Bracket.fact (4,6,0) false, Bracket.fact (7,2,4) true, Bracket.fact (7,2,1) false, Bracket.fact (6,2,1) false, Bracket.fact (7,0,4) true, Bracket.fact (7,0,3) true, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (5,6,8) true, Bracket.fact (7,0,5) false, Bracket.fact (6,0,5) false, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) true, Bracket.fact (3,5,6) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 4)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBPR : OrientHolds true (Bracket.eval W (2,6,8)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,6,8) true :: Bracket.fact (3,5,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) true hBPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) true hCFP, base_holds p hc⟩⟩⟩⟩⟩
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
  have hf11 : SFact.Holds W (Bracket.fact (4,6,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 4) (W 6) (W 8) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 1 (j := 1) (k := 3) (by decide) (by decide)) ((hP 1).le) (p.vertex_edge_nonneg 1 3)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 4 6 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,8,2)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (8,4,2)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (4,6,2) false
    exact h
  let tb12 := (Bracket.fact (4,6,2) false) :: tb11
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
  exact ht21

def seeds : List Endpoint := [⟨areaIndex (5,1,8), false, (2908323117/3465055000)⟩, ⟨areaIndex (4,5,1), false, (31657/55000)⟩, ⟨areaIndex (3,1,8), false, (69/100)⟩, ⟨areaIndex (3,4,5), false, (31657/55000)⟩, ⟨areaIndex (2,5,1), false, (2908323117/3465055000)⟩, ⟨areaIndex (2,4,5), false, (69/100)⟩, ⟨areaIndex (2,3,8), false, (5983173/13805000)⟩, ⟨areaIndex (2,3,5), false, (189/251)⟩, ⟨areaIndex (2,3,4), false, (41580/63001)⟩, ⟨areaIndex (0,3,8), false, (31657/55000)⟩, ⟨areaIndex (0,3,5), false, (220/251)⟩, ⟨areaIndex (0,2,4), false, (69/100)⟩, ⟨areaIndex (5,7,9), true, (93/1000)⟩, ⟨areaIndex (5,6,8), true, (93/1000)⟩, ⟨areaIndex (5,6,7), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (5,1,7), true, (93/1000)⟩, ⟨areaIndex (4,7,8), true, (93/1000)⟩, ⟨areaIndex (4,6,8), true, (93/1000)⟩, ⟨areaIndex (4,6,7), true, (93/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,8), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,6), true, (279/1000)⟩, ⟨areaIndex (4,5,1), true, (279/1000)⟩, ⟨areaIndex (3,6,8), true, (93/1000)⟩, ⟨areaIndex (3,6,7), true, (93/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,8), true, (93/1000)⟩, ⟨areaIndex (3,5,6), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,7), true, (93/1000)⟩, ⟨areaIndex (3,4,6), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (23343/55000)⟩, ⟨areaIndex (2,6,8), true, (93/1000)⟩, ⟨areaIndex (2,6,7), true, (93/1000)⟩, ⟨areaIndex (2,5,7), true, (93/1000)⟩, ⟨areaIndex (2,5,1), true, (190743992899/759275000000)⟩, ⟨areaIndex (2,4,8), true, (93/1000)⟩, ⟨areaIndex (2,4,6), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (23343/55000)⟩, ⟨areaIndex (2,4,5), true, (279/1000)⟩, ⟨areaIndex (2,3,8), true, (279/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (2,3,5), true, (279/1000)⟩, ⟨areaIndex (2,3,4), true, (279/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,5,1), true, (93/1000)⟩, ⟨areaIndex (0,4,8), true, (93/1000)⟩, ⟨areaIndex (0,4,7), true, (93/1000)⟩, ⟨areaIndex (0,4,5), true, (279/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,5), true, (23343/55000)⟩, ⟨areaIndex (0,3,4), true, (279/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,5), true, (556731883/3465055000)⟩, ⟨areaIndex (0,2,4), true, (556731883/3465055000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds (p.upper_in_radial_octagon 0 p.upperP) (p.upper_in_radial_octagon 1 p.upperQ)
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((2908323117/3465055000))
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
    cap_seed hs (2,5,1) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,8) true (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 3 8 true
              [(1,[2, 11]), (-1,[1, 11])] ((5983173/13805000))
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
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,3,4,5,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨4,2,5,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C4

namespace C5
def rel : Relation := Relation.six 0 3 2 5 6 8
def clause : Clause := [(rel.index facts false).getD []]
end C5

namespace C6
def rel : Relation := Relation.six 0 4 2 3 6 8
def clause : Clause := [(rel.index facts true).getD []]
end C6

namespace C7
def rel : Relation := Relation.six 6 7 2 4 5 1
def clause : Clause := [(rel.index facts true).getD []]
end C7

namespace C8
def rel : Relation := Relation.six 6 8 2 3 4 1
def clause : Clause := [(rel.index facts true).getD []]
end C8

namespace C9
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C9

namespace C10
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C10

namespace C11
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C11

namespace C12
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C12

namespace C13
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C13

namespace C14
def rel : Relation := Relation.supportPent (0,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C14

namespace C15
def rel : Relation := Relation.supportPent (1,2,6,7,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C15

namespace C16
def rel : Relation := Relation.supportPent (5,4,8,3,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C16

namespace C17
def rel : Relation := Relation.supportPent (1,7,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C17

namespace C18
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C18

namespace C19
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C19

namespace C20
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C20

namespace C21
def terms : SignedPoly := [((249/1000),[]), (-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C21

namespace C22
def terms : SignedPoly := [((249/1000),[]), (-1,[(8,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C22

namespace C23
def terms : SignedPoly := [((249/1000),[]), (-1,[(4,5,9)])]
def clause : Clause := [(terms.index facts).getD []]
end C23

namespace C24
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C24

namespace C25
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [(rel.index facts false).getD []]
end C30

namespace C31
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C33

namespace C34
def rel : Relation := Relation.plucker ⟨4,2,1,6,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.plucker ⟨4,2,1,7,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.plucker ⟨5,0,4,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C36

namespace C37
def rel : Relation := Relation.plucker ⟨5,4,1,6,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.six 3 1 2 4 6 8
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def rel : Relation := Relation.six 4 7 3 5 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C39

namespace C40
def rel : Relation := Relation.six 5 7 2 4 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.quad (4,5,9,1) [7] false
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def rel : Relation := Relation.supportPent (5,6,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C46

namespace C47
def rel : Relation := Relation.six 5 6 4 1 7 8
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.six 6 8 2 3 5 1
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.affine (0,2,3,1)
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨7,3,4,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.six 3 1 0 4 5 8
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨1,3,4,5,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C54

namespace C55
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨3,2,1,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C56

namespace C57
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C57

namespace C58
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [(rel.index facts false).getD []]
end C60

namespace C61
def rel : Relation := Relation.six 6 8 0 2 3 5
def clause : Clause := [(rel.index facts false).getD []]
end C61

namespace C62
def rel : Relation := Relation.affine (0,2,3,5)
def clause : Clause := [(rel.index facts true).getD []]
end C62

namespace C63
def rel : Relation := Relation.affine (2,3,6,8)
def clause : Clause := [(rel.index facts false).getD []]
end C63

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel true (by decide) (by decide +kernel),
    equation_clause hs C2.rel false (by decide) (by decide +kernel),
    equation_clause hs C3.rel false (by decide) (by decide +kernel),
    equation_clause hs C4.rel false (by decide) (by decide +kernel),
    equation_clause hs C5.rel false (by decide) (by decide +kernel),
    equation_clause hs C6.rel true (by decide) (by decide +kernel),
    equation_clause hs C7.rel true (by decide) (by decide +kernel),
    equation_clause hs C8.rel true (by decide) (by decide +kernel),
    equation_clause hs C9.rel true (by decide) (by decide +kernel),
    equation_clause hs C10.rel true (by decide) (by decide +kernel),
    equation_clause hs C11.rel true (by decide) (by decide +kernel),
    equation_clause hs C12.rel true (by decide) (by decide +kernel),
    equation_clause hs C13.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (0,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,2,6,7,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,4,8,3,6) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,7,4,8,3) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C18.terms (by simpa [C18.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C19.terms (by
      have h := p.upper_area.1
      norm_num [C19.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C20.terms (by
      have h := p.upper_area.2
      norm_num [C20.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C21.terms (by
      have hO := p.occupied_ear 1 0 (by decide) (triangleTests_sound (a := 2) (b := 3) (c := 8) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 1) (j := 0) (by decide) hO
      change sarea (W 0) (W 2) (W 3) < 249/1000 at hcap
      norm_num [C21.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C22.terms (by
      have hO := p.occupied_ear 1 0 (by decide) (triangleTests_sound (a := 2) (b := 3) (c := 8) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 1) (j := 3) (by decide) hO
      change sarea (W 8) (W 4) (W 5) < 249/1000 at hcap
      norm_num [C22.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C23.terms (by
      have hO := p.occupied_ear 1 0 (by decide) (triangleTests_sound (a := 2) (b := 3) (c := 8) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 1) (j := 4) (by decide) hO
      change sarea (W 4) (W 5) (W 9) < 249/1000 at hcap
      norm_num [C23.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 0 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    equation_clause hs C25.rel true (by decide) (by decide +kernel),
    equation_clause hs C26.rel true (by decide) (by decide +kernel),
    equation_clause hs C27.rel true (by decide) (by decide +kernel),
    equation_clause hs C28.rel true (by decide) (by decide +kernel),
    equation_clause hs C29.rel true (by decide) (by decide +kernel),
    equation_clause hs C30.rel false (by decide) (by decide +kernel),
    equation_clause hs C31.rel true (by decide) (by decide +kernel),
    equation_clause hs C32.rel true (by decide) (by decide +kernel),
    equation_clause hs C33.rel false (by decide) (by decide +kernel),
    equation_clause hs C34.rel true (by decide) (by decide +kernel),
    equation_clause hs C35.rel true (by decide) (by decide +kernel),
    equation_clause hs C36.rel false (by decide) (by decide +kernel),
    equation_clause hs C37.rel true (by decide) (by decide +kernel),
    equation_clause hs C38.rel true (by decide) (by decide +kernel),
    equation_clause hs C39.rel false (by decide) (by decide +kernel),
    equation_clause hs C40.rel true (by decide) (by decide +kernel),
    equation_clause hs C41.rel true (by decide) (by decide +kernel),
    equation_clause hs C42.rel true (by decide) (by decide +kernel),
    equation_clause hs C43.rel true (by decide) (by decide +kernel),
    quad_cost_clause p.domain hs (4,5,9,1) [7] false (by decide +kernel),
    support_pent_clause p.domain hs (5,6,3,8,4) true (by decide +kernel) (by decide +kernel),
    equation_clause hs C46.rel false (by decide) (by decide +kernel),
    equation_clause hs C47.rel true (by decide) (by decide +kernel),
    equation_clause hs C48.rel true (by decide) (by decide +kernel),
    equation_clause hs C49.rel true (by decide) (by decide +kernel),
    equation_clause hs C50.rel true (by decide) (by decide +kernel),
    equation_clause hs C51.rel true (by decide) (by decide +kernel),
    equation_clause hs C52.rel true (by decide) (by decide +kernel),
    equation_clause hs C53.rel true (by decide) (by decide +kernel),
    equation_clause hs C54.rel false (by decide) (by decide +kernel),
    equation_clause hs C55.rel true (by decide) (by decide +kernel),
    equation_clause hs C56.rel false (by decide) (by decide +kernel),
    equation_clause hs C57.rel false (by decide) (by decide +kernel),
    equation_clause hs C58.rel true (by decide) (by decide +kernel),
    equation_clause hs C59.rel true (by decide) (by decide +kernel),
    equation_clause hs C60.rel false (by decide) (by decide +kernel),
    equation_clause hs C61.rel false (by decide) (by decide +kernel),
    equation_clause hs C62.rel true (by decide) (by decide +kernel),
    equation_clause hs C63.rel false (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [1, 22, 20], ⟨areaIndex (5,1,7), false, (194791/500000)⟩⟩, ⟨.polynomial 1, [59, 42, 56, 47, 12], ⟨areaIndex (2,3,1), true, (11851/125000)⟩⟩, ⟨.polynomial 2, [47, 41, 45, 44, 10], ⟨areaIndex (2,5,8), true, (157257/1000000)⟩⟩, ⟨.polynomial 3, [45, 23, 44, 25, 4], ⟨areaIndex (2,4,7), true, (22731/200000)⟩⟩, ⟨.polynomial 4, [38, 25, 35, 28, 7], ⟨areaIndex (4,1,8), true, (22731/200000)⟩⟩, ⟨.polynomial 5, [18, 63, 40, 58, 2, 57, 14], ⟨areaIndex (2,5,6), true, (109011/1000000)⟩⟩, ⟨.polynomial 6, [50, 55, 31, 63, 41, 60, 12], ⟨areaIndex (0,4,6), true, (1143/10000)⟩⟩, ⟨.polynomial 7, [31, 43, 45, 26, 48, 21, 12], ⟨areaIndex (1,6,7), true, (32167/250000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (1,6,7), true, (32167/250000)⟩, ⟨areaIndex (0,4,6), true, (1143/10000)⟩, ⟨areaIndex (2,5,6), true, (109011/1000000)⟩, ⟨areaIndex (4,1,8), true, (22731/200000)⟩, ⟨areaIndex (2,4,7), true, (22731/200000)⟩, ⟨areaIndex (2,5,8), true, (157257/1000000)⟩, ⟨areaIndex (2,3,1), true, (11851/125000)⟩, ⟨areaIndex (5,1,7), false, (194791/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [42, 43, 49, 33, 6, 26, 16], ⟨areaIndex (1,6,8), true, (13297/100000)⟩⟩, ⟨.polynomial 9, [61, 2, 42], ⟨areaIndex (0,3,4), true, (3003/10000)⟩⟩, ⟨.polynomial 10, [17, 54, 4], ⟨areaIndex (3,5,6), false, (275489/500000)⟩⟩, ⟨.polynomial 11, [7, 48, 33], ⟨areaIndex (2,4,5), true, (59931/200000)⟩⟩, ⟨.polynomial 12, [39, 38, 4], ⟨areaIndex (3,1,7), true, (78667/250000)⟩⟩, ⟨.polynomial 13, [40, 38, 4], ⟨areaIndex (3,1,8), true, (31897/100000)⟩⟩, ⟨.polynomial 14, [67, 23], ⟨areaIndex (0,5,8), true, (185623/1000000)⟩⟩, ⟨.polynomial 15, [53, 14], ⟨areaIndex (2,1,7), true, (38887/250000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (2,1,7), true, (38887/250000)⟩, ⟨areaIndex (0,5,8), true, (185623/1000000)⟩, ⟨areaIndex (3,1,8), true, (31897/100000)⟩, ⟨areaIndex (3,1,7), true, (78667/250000)⟩, ⟨areaIndex (2,4,5), true, (59931/200000)⟩, ⟨areaIndex (3,5,6), false, (275489/500000)⟩, ⟨areaIndex (0,3,4), true, (3003/10000)⟩, ⟨areaIndex (1,6,8), true, (13297/100000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [39, 5], ⟨areaIndex (3,4,5), true, (128733/1000000)⟩⟩, ⟨.polynomial 17, [4, 19], ⟨areaIndex (1,7,8), true, (25607/250000)⟩⟩, ⟨.polynomial 18, [64], ⟨areaIndex (2,3,1), true, (279/1000)⟩⟩, ⟨.polynomial 19, [43], ⟨areaIndex (3,4,1), false, (721/1000)⟩⟩, ⟨.polynomial 20, [3], ⟨areaIndex (3,5,1), false, (871267/1000000)⟩⟩, ⟨.polynomial 21, [], ⟨areaIndex (0,2,3), false, (249/1000)⟩⟩, ⟨.polynomial 22, [], ⟨areaIndex (4,5,8), false, (249/1000)⟩⟩, ⟨.polynomial 23, [], ⟨areaIndex (4,5,9), false, (249/1000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (4,5,9), false, (249/1000)⟩, ⟨areaIndex (4,5,8), false, (249/1000)⟩, ⟨areaIndex (0,2,3), false, (249/1000)⟩, ⟨areaIndex (3,5,1), false, (871267/1000000)⟩, ⟨areaIndex (3,4,1), false, (721/1000)⟩, ⟨areaIndex (2,3,1), true, (279/1000)⟩, ⟨areaIndex (1,7,8), true, (25607/250000)⟩, ⟨areaIndex (3,4,5), true, (128733/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [32, 57, 64, 68, 62, 54, 48], ⟨areaIndex (5,1,6), true, (279539/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [31, 50, 60, 69, 82, 15, 74], ⟨areaIndex (0,4,6), true, (76001/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,5, true⟩, [32, 51, 61, 70, 82, 79, 11], ⟨areaIndex (0,5,6), true, (222619/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 3,5, true⟩, [33, 52, 62, 71, 34, 55], ⟨areaIndex (3,5,6), false, (409881/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,1, false⟩, [34, 53, 63, 72, 69, 62, 23], ⟨areaIndex (4,1,6), true, (247021/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,7, false⟩, [35, 54, 64, 73, 25, 61, 46], ⟨areaIndex (4,6,7), true, (12179/125000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 1,7, true⟩, [36, 55, 65, 74, 14, 17, 12], ⟨areaIndex (1,6,7), true, (19921/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,1, false⟩, [36, 53, 68, 27, 12, 11, 10], ⟨areaIndex (3,1,7), false, (347989/500000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (3,1,7), false, (347989/500000)⟩, ⟨areaIndex (1,6,7), true, (19921/125000)⟩, ⟨areaIndex (4,6,7), true, (12179/125000)⟩, ⟨areaIndex (4,1,6), true, (247021/1000000)⟩, ⟨areaIndex (3,5,6), false, (409881/1000000)⟩, ⟨areaIndex (0,5,6), true, (222619/1000000)⟩, ⟨areaIndex (0,4,6), true, (76001/500000)⟩, ⟨areaIndex (5,1,6), true, (279539/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [12, 3, 59, 65, 13, 73], ⟨areaIndex (2,1,6), true, (37583/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [13, 4, 60, 66, 36, 34], ⟨areaIndex (4,5,6), false, (501339/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [2, 3, 60, 61, 14, 54], ⟨areaIndex (4,1,6), false, (257943/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [3, 4, 61, 62, 66, 30, 52], ⟨areaIndex (4,6,8), true, (1197/12500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [37, 52, 56, 58, 24, 77], ⟨areaIndex (2,4,7), true, (1828/15625)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,5, true⟩, [3, 51, 7, 59, 88, 10], ⟨areaIndex (0,5,7), true, (93051/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,4, true⟩, [4, 52, 8, 60, 43, 78], ⟨areaIndex (2,4,7), false, (208377/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,1, true⟩, [5, 53, 9, 61, 80, 77, 6], ⟨areaIndex (2,1,7), true, (110391/500000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (2,1,7), true, (110391/500000)⟩, ⟨areaIndex (2,4,7), false, (208377/500000)⟩, ⟨areaIndex (0,5,7), true, (93051/1000000)⟩, ⟨areaIndex (2,4,7), true, (1828/15625)⟩, ⟨areaIndex (4,6,8), true, (1197/12500)⟩, ⟨areaIndex (4,1,6), false, (257943/500000)⟩, ⟨areaIndex (4,5,6), false, (501339/1000000)⟩, ⟨areaIndex (2,1,6), true, (37583/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 5,1, false⟩, [6, 54, 10, 62, 64, 15], ⟨areaIndex (5,1,7), true, (10361/100000)⟩⟩, ⟨.polynomial 24, [94, 50], ⟨areaIndex (0,5,8), true, (2939/12500)⟩⟩, ⟨.polynomial 25, [94, 16, 75], ⟨areaIndex (0,3,4), true, (169001/500000)⟩⟩, ⟨.polynomial 26, [93, 5, 65], ⟨areaIndex (0,4,5), true, (279051/1000000)⟩⟩, ⟨.polynomial 27, [7, 81, 66], ⟨areaIndex (2,4,5), true, (18937/62500)⟩⟩, ⟨.polynomial 28, [78, 72, 16], ⟨areaIndex (3,4,1), true, (433021/1000000)⟩⟩, ⟨.polynomial 29, [75, 73, 21], ⟨areaIndex (3,5,1), true, (465539/1000000)⟩⟩, ⟨.polynomial 30, [74, 73, 16], ⟨areaIndex (3,1,7), true, (43171/125000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (3,1,7), true, (43171/125000)⟩, ⟨areaIndex (3,5,1), true, (465539/1000000)⟩, ⟨areaIndex (3,4,1), true, (433021/1000000)⟩, ⟨areaIndex (2,4,5), true, (18937/62500)⟩, ⟨areaIndex (0,4,5), true, (279051/1000000)⟩, ⟨areaIndex (0,3,4), true, (169001/500000)⟩, ⟨areaIndex (0,5,8), true, (2939/12500)⟩, ⟨areaIndex (5,1,7), true, (10361/100000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 0, [70, 68, 7], ⟨areaIndex (4,5,1), true, (28961/100000)⟩⟩, ⟨.polynomial 31, [71, 19, 63], ⟨areaIndex (4,5,6), true, (35429/125000)⟩⟩, ⟨.polynomial 32, [33, 36, 81, 3, 30], ⟨areaIndex (3,5,8), true, (117/1000)⟩⟩, ⟨.polynomial 33, [8, 72, 7, 82, 54], ⟨areaIndex (0,4,8), true, (997/10000)⟩⟩, ⟨.polynomial 3, [7, 72, 93, 74, 53], ⟨areaIndex (2,4,7), true, (117531/1000000)⟩⟩, ⟨.polynomial 34, [94, 17, 93, 48, 18], ⟨areaIndex (2,4,8), true, (9927/100000)⟩⟩, ⟨.polynomial 35, [95, 71, 0, 74, 15], ⟨areaIndex (4,1,8), true, (58431/500000)⟩⟩, ⟨.polynomial 36, [11, 69, 28, 77, 21], ⟨areaIndex (0,5,7), true, (93061/1000000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (0,5,7), true, (93061/1000000)⟩, ⟨areaIndex (4,1,8), true, (58431/500000)⟩, ⟨areaIndex (2,4,8), true, (9927/100000)⟩, ⟨areaIndex (2,4,7), true, (117531/1000000)⟩, ⟨areaIndex (0,4,8), true, (997/10000)⟩, ⟨areaIndex (3,5,8), true, (117/1000)⟩, ⟨areaIndex (4,5,6), true, (35429/125000)⟩, ⟨areaIndex (4,5,1), true, (28961/100000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 37, [7, 70, 78, 31, 22], ⟨areaIndex (5,1,7), true, (52789/500000)⟩⟩, ⟨.polynomial 38, [21, 38, 92, 11, 3, 84, 59], ⟨areaIndex (2,4,6), true, (110463/1000000)⟩⟩, ⟨.polynomial 39, [11, 75, 44, 80, 7, 78, 58], ⟨areaIndex (3,4,7), true, (99889/1000000)⟩⟩, ⟨.polynomial 40, [100, 73, 26, 81, 1, 2, 24], ⟨areaIndex (2,5,7), true, (63109/500000)⟩⟩, ⟨.polynomial 8, [14, 95, 101, 85, 41, 24, 68], ⟨areaIndex (1,6,8), true, (161303/1000000)⟩⟩, ⟨.polynomial 41, [111, 5, 83], ⟨areaIndex (0,4,5), true, (279061/1000000)⟩⟩, ⟨.polynomial 42, [106, 4, 95], ⟨areaIndex (2,3,4), true, (296463/1000000)⟩⟩, ⟨.polynomial 11, [10, 3, 85], ⟨areaIndex (2,4,5), true, (336749/1000000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (2,4,5), true, (336749/1000000)⟩, ⟨areaIndex (2,3,4), true, (296463/1000000)⟩, ⟨areaIndex (0,4,5), true, (279061/1000000)⟩, ⟨areaIndex (1,6,8), true, (161303/1000000)⟩, ⟨areaIndex (2,5,7), true, (63109/500000)⟩, ⟨areaIndex (3,4,7), true, (99889/1000000)⟩, ⟨areaIndex (2,4,6), true, (110463/1000000)⟩, ⟨areaIndex (5,1,7), true, (52789/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 13, [91, 89, 3], ⟨areaIndex (3,1,8), true, (347303/1000000)⟩⟩, ⟨.polynomial 43, [87, 85, 8], ⟨areaIndex (4,5,1), true, (145789/500000)⟩⟩, ⟨.polynomial 44, [42], ⟨areaIndex (4,1,9), true, (1/5)⟩⟩, ⟨.polynomial 45, [17, 44], ⟨areaIndex (5,6,8), true, (53611/250000)⟩⟩, ⟨.polynomial 16, [18, 40], ⟨areaIndex (3,4,5), true, (16987/100000)⟩⟩, ⟨.polynomial 17, [21, 71], ⟨areaIndex (1,7,8), true, (112421/1000000)⟩⟩, ⟨.polynomial 18, [7], ⟨areaIndex (2,3,1), true, (296463/1000000)⟩⟩, ⟨.polynomial 19, [5], ⟨areaIndex (3,4,1), false, (354211/500000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (3,4,1), false, (354211/500000)⟩, ⟨areaIndex (2,3,1), true, (296463/1000000)⟩, ⟨areaIndex (1,7,8), true, (112421/1000000)⟩, ⟨areaIndex (3,4,5), true, (16987/100000)⟩, ⟨areaIndex (5,6,8), true, (53611/250000)⟩, ⟨areaIndex (4,1,9), true, (1/5)⟩, ⟨areaIndex (4,5,1), true, (145789/500000)⟩, ⟨areaIndex (3,1,8), true, (347303/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 19, [26], ⟨areaIndex (4,5,1), false, (566979/1000000)⟩⟩, ⟨.polynomial 20, [4], ⟨areaIndex (3,5,1), false, (83013/100000)⟩⟩, ⟨.polynomial 20, [27], ⟨areaIndex (3,4,5), false, (534461/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [83, 108, 17, 119, 113, 28, 9], ⟨areaIndex (5,1,6), true, (36597/125000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [82, 101, 111, 120, 133, 33, 24], ⟨areaIndex (0,4,6), true, (163917/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,5, true⟩, [83, 102, 112, 121, 133, 130, 35], ⟨areaIndex (0,5,6), true, (5831/25000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 3,5, true⟩, [84, 103, 113, 122, 85, 27], ⟨areaIndex (3,5,6), false, (404731/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,1, false⟩, [85, 104, 114, 123, 120, 33, 24], ⟨areaIndex (4,1,6), true, (125349/500000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (4,1,6), true, (125349/500000)⟩, ⟨areaIndex (3,5,6), false, (404731/1000000)⟩, ⟨areaIndex (0,5,6), true, (5831/25000)⟩, ⟨areaIndex (0,4,6), true, (163917/1000000)⟩, ⟨areaIndex (5,1,6), true, (36597/125000)⟩, ⟨areaIndex (3,4,5), false, (534461/1000000)⟩, ⟨areaIndex (3,5,1), false, (83013/100000)⟩, ⟨areaIndex (4,5,1), false, (566979/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 4,7, false⟩, [86, 105, 115, 124, 27, 21, 97], ⟨areaIndex (4,6,7), true, (49871/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 1,7, true⟩, [87, 106, 116, 125, 41, 33, 11], ⟨areaIndex (1,6,7), true, (92829/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,1, false⟩, [87, 104, 22, 29, 11, 10, 8], ⟨areaIndex (3,1,7), false, (328011/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [11, 3, 110, 116, 12, 124], ⟨areaIndex (2,1,6), true, (160629/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [12, 4, 111, 117, 9, 11], ⟨areaIndex (4,5,6), false, (6013/12500)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [2, 3, 111, 112, 13, 105], ⟨areaIndex (4,1,6), false, (247191/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [3, 4, 112, 113, 117, 31, 103], ⟨areaIndex (4,6,8), true, (48191/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [14, 30, 107, 109, 23, 128], ⟨areaIndex (2,4,7), true, (31213/250000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (2,4,7), true, (31213/250000)⟩, ⟨areaIndex (4,6,8), true, (48191/500000)⟩, ⟨areaIndex (4,1,6), false, (247191/500000)⟩, ⟨areaIndex (4,5,6), false, (6013/12500)⟩, ⟨areaIndex (2,1,6), true, (160629/1000000)⟩, ⟨areaIndex (3,1,7), false, (328011/500000)⟩, ⟨areaIndex (1,6,7), true, (92829/500000)⟩, ⟨areaIndex (4,6,7), true, (49871/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 0,5, true⟩, [3, 102, 7, 110, 26, 10], ⟨areaIndex (0,5,7), true, (99043/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,1, true⟩, [4, 103, 8, 111, 130, 127, 5], ⟨areaIndex (2,1,7), true, (230411/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 5,1, false⟩, [5, 104, 9, 112, 24, 14], ⟨areaIndex (5,1,7), true, (112973/1000000)⟩⟩, ⟨.polynomial 25, [143, 14, 124], ⟨areaIndex (0,3,4), true, (349917/1000000)⟩⟩, ⟨.polynomial 26, [142, 3, 114], ⟨areaIndex (0,4,5), true, (285043/1000000)⟩⟩, ⟨.polynomial 27, [5, 33, 115], ⟨areaIndex (2,4,5), true, (34407/100000)⟩⟩, ⟨.polynomial 28, [127, 121, 14], ⟨areaIndex (3,4,1), true, (218349/500000)⟩⟩, ⟨.polynomial 29, [124, 122, 19], ⟨areaIndex (3,5,1), true, (59847/125000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (3,5,1), true, (59847/125000)⟩, ⟨areaIndex (3,4,1), true, (218349/500000)⟩, ⟨areaIndex (2,4,5), true, (34407/100000)⟩, ⟨areaIndex (0,4,5), true, (285043/1000000)⟩, ⟨areaIndex (0,3,4), true, (349917/1000000)⟩, ⟨areaIndex (5,1,7), true, (112973/1000000)⟩, ⟨areaIndex (2,1,7), true, (230411/1000000)⟩, ⟨areaIndex (0,5,7), true, (99043/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 30, [123, 122, 14], ⟨areaIndex (3,1,7), true, (185829/500000)⟩⟩, ⟨.polynomial 0, [119, 117, 6], ⟨areaIndex (4,5,1), true, (298973/1000000)⟩⟩, ⟨.polynomial 31, [120, 17, 112], ⟨areaIndex (4,5,6), true, (142871/500000)⟩⟩, ⟨.polynomial 32, [30, 34, 130, 3, 27], ⟨areaIndex (3,5,8), true, (146131/1000000)⟩⟩, ⟨.polynomial 33, [8, 121, 7, 131, 25], ⟨areaIndex (0,4,8), true, (110487/1000000)⟩⟩, ⟨.polynomial 46, [38, 122, 7, 132, 26], ⟨areaIndex (2,4,8), true, (111457/1000000)⟩⟩, ⟨.polynomial 3, [8, 122, 143, 124, 29], ⟨areaIndex (2,4,7), true, (31513/250000)⟩⟩, ⟨.polynomial 4, [8, 124, 134, 5, 28], ⟨areaIndex (4,1,8), true, (128011/1000000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (4,1,8), true, (128011/1000000)⟩, ⟨areaIndex (2,4,7), true, (31513/250000)⟩, ⟨areaIndex (2,4,8), true, (111457/1000000)⟩, ⟨areaIndex (0,4,8), true, (110487/1000000)⟩, ⟨areaIndex (3,5,8), true, (146131/1000000)⟩, ⟨areaIndex (4,5,6), true, (142871/500000)⟩, ⟨areaIndex (4,5,1), true, (298973/1000000)⟩, ⟨areaIndex (3,1,7), true, (185829/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 36, [11, 118, 26, 126, 19], ⟨areaIndex (0,5,7), true, (501/5000)⟩⟩, ⟨.polynomial 37, [7, 119, 127, 29, 20], ⟨areaIndex (5,1,7), true, (114403/1000000)⟩⟩, ⟨.polynomial 38, [19, 35, 141, 11, 4, 133, 108], ⟨areaIndex (2,4,6), true, (28823/250000)⟩⟩, ⟨.polynomial 39, [11, 124, 42, 129, 7, 127, 107], ⟨areaIndex (3,4,7), true, (107723/1000000)⟩⟩, ⟨.polynomial 47, [128, 40, 125, 32, 4, 122, 23], ⟨areaIndex (1,7,8), true, (122809/1000000)⟩⟩, ⟨.polynomial 40, [150, 123, 25, 131, 2, 3, 23], ⟨areaIndex (2,5,7), true, (68367/500000)⟩⟩, ⟨.polynomial 48, [14, 145, 148, 135, 39, 42, 117], ⟨areaIndex (1,6,8), true, (17459/100000)⟩⟩, ⟨.polynomial 49, [89, 166, 40], ⟨areaIndex (0,3,1), true, (140463/1000000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (0,3,1), true, (140463/1000000)⟩, ⟨areaIndex (1,6,8), true, (17459/100000)⟩, ⟨areaIndex (2,5,7), true, (68367/500000)⟩, ⟨areaIndex (1,7,8), true, (122809/1000000)⟩, ⟨areaIndex (3,4,7), true, (107723/1000000)⟩, ⟨areaIndex (2,4,6), true, (28823/250000)⟩, ⟨areaIndex (5,1,7), true, (114403/1000000)⟩, ⟨areaIndex (0,5,7), true, (501/5000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 41, [162, 7, 134], ⟨areaIndex (0,4,5), true, (1431/5000)⟩⟩, ⟨.polynomial 42, [157, 6, 146], ⟨areaIndex (2,3,4), true, (75323/250000)⟩⟩, ⟨.polynomial 11, [11, 4, 136], ⟨areaIndex (2,4,5), true, (177893/500000)⟩⟩, ⟨.polynomial 13, [142, 140, 4], ⟨areaIndex (3,1,8), true, (36059/100000)⟩⟩, ⟨.polynomial 43, [138, 136, 10], ⟨areaIndex (4,5,1), true, (300403/1000000)⟩⟩, ⟨.polynomial 45, [18, 94], ⟨areaIndex (5,6,8), true, (216191/1000000)⟩⟩, ⟨.polynomial 16, [19, 39], ⟨areaIndex (3,4,5), true, (172693/1000000)⟩⟩, ⟨.polynomial 18, [5], ⟨areaIndex (2,3,1), true, (75323/250000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (2,3,1), true, (75323/250000)⟩, ⟨areaIndex (3,4,5), true, (172693/1000000)⟩, ⟨areaIndex (5,6,8), true, (216191/1000000)⟩, ⟨areaIndex (4,5,1), true, (300403/1000000)⟩, ⟨areaIndex (3,1,8), true, (36059/100000)⟩, ⟨areaIndex (2,4,5), true, (177893/500000)⟩, ⟨areaIndex (2,3,4), true, (75323/250000)⟩, ⟨areaIndex (0,4,5), true, (1431/5000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 19, [3], ⟨areaIndex (3,4,1), false, (699597/1000000)⟩⟩, ⟨.polynomial 19, [26], ⟨areaIndex (4,5,1), false, (281651/500000)⟩⟩, ⟨.polynomial 20, [3], ⟨areaIndex (3,5,1), false, (827307/1000000)⟩⟩, ⟨.polynomial 20, [27], ⟨areaIndex (3,4,5), false, (65153/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [132, 157, 17, 168, 162, 28, 7], ⟨areaIndex (5,1,6), true, (2979/10000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [131, 150, 160, 169, 182, 33, 24], ⟨areaIndex (0,4,6), true, (21579/125000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,1, false⟩, [132, 151, 161, 170, 167, 31, 22], ⟨areaIndex (4,1,6), true, (257851/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,7, false⟩, [133, 152, 162, 171, 24, 19, 144], ⟨areaIndex (4,6,7), true, (103251/1000000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (4,6,7), true, (103251/1000000)⟩, ⟨areaIndex (4,1,6), true, (257851/1000000)⟩, ⟨areaIndex (0,4,6), true, (21579/125000)⟩, ⟨areaIndex (5,1,6), true, (2979/10000)⟩, ⟨areaIndex (3,4,5), false, (65153/125000)⟩, ⟨areaIndex (3,5,1), false, (827307/1000000)⟩, ⟨areaIndex (4,5,1), false, (281651/500000)⟩, ⟨areaIndex (3,4,1), false, (699597/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 1,7, true⟩, [134, 153, 163, 172, 38, 31, 19], ⟨areaIndex (1,6,7), true, (3114/15625)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,1, false⟩, [134, 151, 19, 26, 9, 8, 6], ⟨areaIndex (3,1,7), false, (162471/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [9, 3, 157, 163, 10, 171], ⟨areaIndex (2,1,6), true, (83733/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [10, 4, 158, 164, 10], ⟨areaIndex (3,4,6), false, (174373/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [11, 5, 159, 165, 13, 9], ⟨areaIndex (3,5,6), false, (389453/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [12, 6, 160, 166, 9, 11], ⟨areaIndex (4,5,6), false, (29557/62500)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [4, 5, 160, 161, 13, 154], ⟨areaIndex (4,1,6), false, (486061/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [5, 6, 161, 162, 166, 31, 152], ⟨areaIndex (4,6,8), true, (9801/100000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (4,6,8), true, (9801/100000)⟩, ⟨areaIndex (4,1,6), false, (486061/1000000)⟩, ⟨areaIndex (4,5,6), false, (29557/62500)⟩, ⟨areaIndex (3,5,6), false, (389453/1000000)⟩, ⟨areaIndex (3,4,6), false, (174373/500000)⟩, ⟨areaIndex (2,1,6), true, (83733/500000)⟩, ⟨areaIndex (3,1,7), false, (162471/250000)⟩, ⟨areaIndex (1,6,7), true, (3114/15625)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [14, 30, 156, 158, 21, 177], ⟨areaIndex (2,4,7), true, (12881/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [15, 31, 157, 159, 168, 37, 21], ⟨areaIndex (3,7,8), true, (2919/20000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,5, true⟩, [4, 152, 10, 160, 25, 60], ⟨areaIndex (0,5,7), true, (102149/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,1, true⟩, [5, 153, 11, 161, 180, 177, 8], ⟨areaIndex (2,1,7), true, (118141/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 3,4, true⟩, [6, 154, 12, 162, 16, 8], ⟨areaIndex (3,4,7), false, (76961/200000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 5,1, false⟩, [7, 155, 13, 163, 24, 16], ⟨areaIndex (5,1,7), true, (58829/500000)⟩⟩, ⟨.polynomial 25, [194, 16, 175], ⟨areaIndex (0,3,4), true, (44829/125000)⟩⟩, ⟨.polynomial 26, [193, 4, 165], ⟨areaIndex (0,4,5), true, (288149/1000000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (0,4,5), true, (288149/1000000)⟩, ⟨areaIndex (0,3,4), true, (44829/125000)⟩, ⟨areaIndex (5,1,7), true, (58829/500000)⟩, ⟨areaIndex (3,4,7), false, (76961/200000)⟩, ⟨areaIndex (2,1,7), true, (118141/500000)⟩, ⟨areaIndex (0,5,7), true, (102149/1000000)⟩, ⟨areaIndex (3,7,8), true, (2919/20000)⟩, ⟨areaIndex (2,4,7), true, (12881/100000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 27, [7, 34, 166], ⟨areaIndex (2,4,5), true, (22409/62500)⟩⟩, ⟨.polynomial 28, [178, 172, 18], ⟨areaIndex (3,4,1), true, (443851/1000000)⟩⟩, ⟨.polynomial 29, [175, 173, 21], ⟨areaIndex (3,5,1), true, (4839/10000)⟩⟩, ⟨.polynomial 30, [174, 173, 18], ⟨areaIndex (3,1,7), true, (24081/62500)⟩⟩, ⟨.polynomial 0, [170, 168, 6], ⟨areaIndex (4,5,1), true, (151829/500000)⟩⟩, ⟨.polynomial 31, [171, 21, 163], ⟨areaIndex (4,5,6), true, (289251/1000000)⟩⟩, ⟨.polynomial 32, [31, 34, 181, 3, 29], ⟨areaIndex (3,5,8), true, (19167/125000)⟩⟩, ⟨.polynomial 33, [8, 172, 7, 182, 27], ⟨areaIndex (0,4,8), true, (57701/500000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (0,4,8), true, (57701/500000)⟩, ⟨areaIndex (3,5,8), true, (19167/125000)⟩, ⟨areaIndex (4,5,6), true, (289251/1000000)⟩, ⟨areaIndex (4,5,1), true, (151829/500000)⟩, ⟨areaIndex (3,1,7), true, (24081/62500)⟩, ⟨areaIndex (3,5,1), true, (4839/10000)⟩, ⟨areaIndex (3,4,1), true, (443851/1000000)⟩, ⟨areaIndex (2,4,5), true, (22409/62500)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 46, [38, 173, 7, 183, 28], ⟨areaIndex (2,4,8), true, (29433/250000)⟩⟩, ⟨.polynomial 3, [8, 173, 194, 175, 31], ⟨areaIndex (2,4,7), true, (25853/200000)⟩⟩, ⟨.polynomial 4, [8, 175, 185, 5, 30], ⟨areaIndex (4,1,8), true, (1067/8000)⟩⟩, ⟨.polynomial 36, [11, 169, 77, 177, 21], ⟨areaIndex (0,5,7), true, (102533/1000000)⟩⟩, ⟨.polynomial 37, [7, 170, 178, 31, 22], ⟨areaIndex (5,1,7), true, (59149/500000)⟩⟩, ⟨.polynomial 50, [9, 174, 19, 177, 16], ⟨areaIndex (1,7,8), true, (128391/1000000)⟩⟩, ⟨.polynomial 51, [14, 42, 179, 46, 6, 11, 37], ⟨areaIndex (0,5,8), true, (247013/1000000)⟩⟩, ⟨.polynomial 52, [14, 186, 9, 39, 52, 12, 38], ⟨areaIndex (2,5,6), true, (125989/500000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (2,5,6), true, (125989/500000)⟩, ⟨areaIndex (0,5,8), true, (247013/1000000)⟩, ⟨areaIndex (1,7,8), true, (128391/1000000)⟩, ⟨areaIndex (5,1,7), true, (59149/500000)⟩, ⟨areaIndex (0,5,7), true, (102533/1000000)⟩, ⟨areaIndex (4,1,8), true, (1067/8000)⟩, ⟨areaIndex (2,4,7), true, (25853/200000)⟩, ⟨areaIndex (2,4,8), true, (29433/250000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 38, [24, 40, 195, 14, 7, 187, 162], ⟨areaIndex (2,4,6), true, (14811/125000)⟩⟩, ⟨.polynomial 39, [14, 178, 45, 183, 10, 181, 161], ⟨areaIndex (3,4,7), true, (110561/1000000)⟩⟩, ⟨.polynomial 40, [203, 176, 31, 184, 1, 5, 27], ⟨areaIndex (2,5,7), true, (28417/200000)⟩⟩, ⟨.polynomial 48, [16, 198, 201, 188, 43, 45, 170], ⟨areaIndex (1,6,8), true, (177297/1000000)⟩⟩, ⟨.polynomial 49, [142, 219, 44], ⟨areaIndex (0,3,1), true, (36323/250000)⟩⟩, ⟨.polynomial 41, [215, 9, 187], ⟨areaIndex (0,4,5), true, (288533/1000000)⟩⟩, ⟨.polynomial 42, [210, 5, 199], ⟨areaIndex (2,3,4), true, (38061/125000)⟩⟩, ⟨.polynomial 11, [13, 4, 189], ⟨areaIndex (2,4,5), true, (7287/20000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (2,4,5), true, (7287/20000)⟩, ⟨areaIndex (2,3,4), true, (38061/125000)⟩, ⟨areaIndex (0,4,5), true, (288533/1000000)⟩, ⟨areaIndex (0,3,1), true, (36323/250000)⟩, ⟨areaIndex (1,6,8), true, (177297/1000000)⟩, ⟨areaIndex (2,5,7), true, (28417/200000)⟩, ⟨areaIndex (3,4,7), true, (110561/1000000)⟩, ⟨areaIndex (2,4,6), true, (14811/125000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 13, [195, 193, 4], ⟨areaIndex (3,1,8), true, (363297/1000000)⟩⟩, ⟨.polynomial 43, [191, 189, 12], ⟨areaIndex (4,5,1), true, (152149/500000)⟩⟩, ⟨.polynomial 45, [20, 147], ⟨areaIndex (5,6,8), true, (109423/500000)⟩⟩, ⟨.polynomial 16, [21, 38], ⟨areaIndex (3,4,5), true, (89567/500000)⟩⟩, ⟨.polynomial 18, [5], ⟨areaIndex (2,3,1), true, (38061/125000)⟩⟩, ⟨.polynomial 19, [3], ⟨areaIndex (3,4,1), false, (347851/500000)⟩⟩, ⟨.polynomial 19, [28], ⟨areaIndex (4,5,1), false, (556149/1000000)⟩⟩, ⟨.polynomial 20, [3], ⟨areaIndex (3,5,1), false, (410433/500000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (3,5,1), false, (410433/500000)⟩, ⟨areaIndex (4,5,1), false, (556149/1000000)⟩, ⟨areaIndex (3,4,1), false, (347851/500000)⟩, ⟨areaIndex (2,3,1), true, (38061/125000)⟩, ⟨areaIndex (3,4,5), true, (89567/500000)⟩, ⟨areaIndex (5,6,8), true, (109423/500000)⟩, ⟨areaIndex (4,5,1), true, (152149/500000)⟩, ⟨areaIndex (3,1,8), true, (363297/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 20, [29], ⟨areaIndex (3,4,5), false, (5161/10000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [185, 210, 16, 221, 215, 30, 7], ⟨areaIndex (5,1,6), true, (300471/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [184, 203, 213, 222, 235, 35, 26], ⟨areaIndex (0,4,6), true, (177307/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,5, true⟩, [185, 204, 214, 223, 235, 232, 20], ⟨areaIndex (0,5,6), true, (14737/62500)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,1, false⟩, [186, 205, 215, 224, 221, 34, 25], ⟨areaIndex (4,1,6), true, (16403/62500)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,7, false⟩, [187, 206, 216, 225, 27, 19, 198], ⟨areaIndex (4,6,7), true, (104549/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 1,7, true⟩, [188, 207, 217, 226, 42, 34, 24], ⟨areaIndex (1,6,7), true, (51667/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,1, false⟩, [188, 205, 20, 29, 10, 9, 7], ⟨areaIndex (3,1,7), false, (128683/200000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (3,1,7), false, (128683/200000)⟩, ⟨areaIndex (1,6,7), true, (51667/250000)⟩, ⟨areaIndex (4,6,7), true, (104549/1000000)⟩, ⟨areaIndex (4,1,6), true, (16403/62500)⟩, ⟨areaIndex (0,5,6), true, (14737/62500)⟩, ⟨areaIndex (0,4,6), true, (177307/1000000)⟩, ⟨areaIndex (5,1,6), true, (300471/1000000)⟩, ⟨areaIndex (3,4,5), false, (5161/10000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [10, 3, 211, 217, 11, 225], ⟨areaIndex (2,1,6), true, (429/2500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [11, 4, 212, 218, 11], ⟨areaIndex (3,4,6), false, (170127/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [12, 5, 213, 219, 14, 10], ⟨areaIndex (3,5,6), false, (377523/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [13, 6, 214, 220, 10, 12], ⟨areaIndex (4,5,6), false, (58337/125000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [4, 5, 214, 215, 14, 208], ⟨areaIndex (4,1,6), false, (96229/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [5, 6, 215, 216, 220, 34, 206], ⟨areaIndex (4,6,8), true, (19767/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [15, 33, 210, 212, 22, 231], ⟨areaIndex (2,4,7), true, (65949/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [16, 34, 211, 213, 30, 31, 6], ⟨areaIndex (2,6,7), true, (149691/1000000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (2,6,7), true, (149691/1000000)⟩, ⟨areaIndex (2,4,7), true, (65949/500000)⟩, ⟨areaIndex (4,6,8), true, (19767/200000)⟩, ⟨areaIndex (4,1,6), false, (96229/200000)⟩, ⟨areaIndex (4,5,6), false, (58337/125000)⟩, ⟨areaIndex (3,5,6), false, (377523/1000000)⟩, ⟨areaIndex (3,4,6), false, (170127/500000)⟩, ⟨areaIndex (2,1,6), true, (429/2500)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [17, 35, 212, 214, 223, 41, 23], ⟨areaIndex (3,7,8), true, (2317/15625)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,5, true⟩, [5, 207, 11, 215, 27, 13], ⟨areaIndex (0,5,7), true, (104483/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,1, true⟩, [6, 208, 12, 216, 235, 232, 9], ⟨areaIndex (2,1,7), true, (29977/125000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 3,4, true⟩, [7, 209, 13, 217, 18, 9], ⟨areaIndex (3,4,7), false, (189107/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 5,1, false⟩, [8, 210, 14, 218, 26, 18], ⟨areaIndex (5,1,7), true, (60257/500000)⟩⟩, ⟨.polynomial 25, [249, 18, 230], ⟨areaIndex (0,3,4), true, (363307/1000000)⟩⟩, ⟨.polynomial 26, [248, 4, 220], ⟨areaIndex (0,4,5), true, (290483/1000000)⟩⟩, ⟨.polynomial 53, [243, 7, 225], ⟨areaIndex (2,3,7), true, (335691/1000000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (2,3,7), true, (335691/1000000)⟩, ⟨areaIndex (0,4,5), true, (290483/1000000)⟩, ⟨areaIndex (0,3,4), true, (363307/1000000)⟩, ⟨areaIndex (5,1,7), true, (60257/500000)⟩, ⟨areaIndex (3,4,7), false, (189107/500000)⟩, ⟨areaIndex (2,1,7), true, (29977/125000)⟩, ⟨areaIndex (0,5,7), true, (104483/1000000)⟩, ⟨areaIndex (3,7,8), true, (2317/15625)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 27, [9, 37, 222], ⟨areaIndex (2,4,5), true, (366983/1000000)⟩⟩, ⟨.polynomial 28, [234, 228, 20], ⟨areaIndex (3,4,1), true, (7007/15625)⟩⟩, ⟨.polynomial 29, [231, 229, 24], ⟨areaIndex (3,5,1), true, (486471/1000000)⟩⟩, ⟨.polynomial 30, [230, 229, 20], ⟨areaIndex (3,1,7), true, (98167/250000)⟩⟩, ⟨.polynomial 0, [226, 224, 7], ⟨areaIndex (4,5,1), true, (153257/500000)⟩⟩, ⟨.polynomial 31, [227, 23, 219], ⟨areaIndex (4,5,6), true, (290549/1000000)⟩⟩, ⟨.polynomial 32, [34, 37, 237, 3, 32], ⟨areaIndex (3,5,8), true, (79287/500000)⟩⟩, ⟨.polynomial 33, [9, 228, 8, 238, 30], ⟨areaIndex (0,4,8), true, (117811/1000000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (0,4,8), true, (117811/1000000)⟩, ⟨areaIndex (3,5,8), true, (79287/500000)⟩, ⟨areaIndex (4,5,6), true, (290549/1000000)⟩, ⟨areaIndex (4,5,1), true, (153257/500000)⟩, ⟨areaIndex (3,1,7), true, (98167/250000)⟩, ⟨areaIndex (3,5,1), true, (486471/1000000)⟩, ⟨areaIndex (3,4,1), true, (7007/15625)⟩, ⟨areaIndex (2,4,5), true, (366983/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 46, [41, 229, 7, 239, 31], ⟨areaIndex (2,4,8), true, (120997/1000000)⟩⟩, ⟨.polynomial 3, [8, 229, 250, 231, 34], ⟨areaIndex (2,4,7), true, (132339/1000000)⟩⟩, ⟨.polynomial 4, [8, 231, 241, 5, 33], ⟨areaIndex (4,1,8), true, (68021/500000)⟩⟩, ⟨.polynomial 36, [12, 225, 31, 233, 23], ⟨areaIndex (0,5,7), true, (13109/125000)⟩⟩, ⟨.polynomial 37, [7, 226, 234, 34, 24], ⟨areaIndex (5,1,7), true, (24191/200000)⟩⟩, ⟨.polynomial 54, [10, 2, 44, 8, 39], ⟨areaIndex (5,1,8), true, (255189/1000000)⟩⟩, ⟨.polynomial 50, [10, 231, 21, 234, 18], ⟨areaIndex (1,7,8), true, (133017/1000000)⟩⟩, ⟨.polynomial 51, [16, 46, 236, 50, 7, 12, 41], ⟨areaIndex (0,5,8), true, (63373/250000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (0,5,8), true, (63373/250000)⟩, ⟨areaIndex (1,7,8), true, (133017/1000000)⟩, ⟨areaIndex (5,1,8), true, (255189/1000000)⟩, ⟨areaIndex (5,1,7), true, (24191/200000)⟩, ⟨areaIndex (0,5,7), true, (13109/125000)⟩, ⟨areaIndex (4,1,8), true, (68021/500000)⟩, ⟨areaIndex (2,4,7), true, (132339/1000000)⟩, ⟨areaIndex (2,4,8), true, (120997/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 52, [15, 243, 10, 43, 55, 13, 42], ⟨areaIndex (2,5,6), true, (10363/40000)⟩⟩, ⟨.polynomial 38, [27, 44, 252, 15, 8, 244, 219], ⟨areaIndex (2,4,6), true, (24073/200000)⟩⟩, ⟨.polynomial 39, [15, 235, 49, 240, 11, 238, 218], ⟨areaIndex (3,4,7), true, (111727/1000000)⟩⟩, ⟨.polynomial 40, [260, 233, 34, 241, 1, 6, 30], ⟨areaIndex (2,5,7), true, (72731/500000)⟩⟩, ⟨.polynomial 48, [17, 255, 258, 245, 47, 49, 227], ⟨areaIndex (1,6,8), true, (35921/200000)⟩⟩, ⟨.polynomial 49, [199, 276, 48], ⟨areaIndex (0,3,1), true, (18561/125000)⟩⟩, ⟨.polynomial 41, [272, 10, 244], ⟨areaIndex (0,4,5), true, (36359/125000)⟩⟩, ⟨.polynomial 42, [267, 5, 256], ⟨areaIndex (2,3,4), true, (61273/200000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (2,3,4), true, (61273/200000)⟩, ⟨areaIndex (0,4,5), true, (36359/125000)⟩, ⟨areaIndex (0,3,1), true, (18561/125000)⟩, ⟨areaIndex (1,6,8), true, (35921/200000)⟩, ⟨areaIndex (2,5,7), true, (72731/500000)⟩, ⟨areaIndex (3,4,7), true, (111727/1000000)⟩, ⟨areaIndex (2,4,6), true, (24073/200000)⟩, ⟨areaIndex (2,5,6), true, (10363/40000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 11, [14, 4, 246], ⟨areaIndex (2,4,5), true, (370801/1000000)⟩⟩, ⟨.polynomial 13, [252, 250, 4], ⟨areaIndex (3,1,8), true, (73121/200000)⟩⟩, ⟨.polynomial 43, [248, 246, 13], ⟨areaIndex (4,5,1), true, (61391/200000)⟩⟩, ⟨.polynomial 45, [21, 204], ⟨areaIndex (5,6,8), true, (54957/250000)⟩⟩, ⟨.polynomial 16, [22, 41], ⟨areaIndex (3,4,5), true, (91663/500000)⟩⟩, ⟨.polynomial 18, [5], ⟨areaIndex (2,3,1), true, (61273/200000)⟩⟩, ⟨.polynomial 19, [3], ⟨areaIndex (3,4,1), false, (138609/200000)⟩⟩, ⟨.polynomial 19, [29], ⟨areaIndex (4,5,1), false, (8618/15625)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (4,5,1), false, (8618/15625)⟩, ⟨areaIndex (3,4,1), false, (138609/200000)⟩, ⟨areaIndex (2,3,1), true, (61273/200000)⟩, ⟨areaIndex (3,4,5), true, (91663/500000)⟩, ⟨areaIndex (5,6,8), true, (54957/250000)⟩, ⟨areaIndex (4,5,1), true, (61391/200000)⟩, ⟨areaIndex (3,1,8), true, (73121/200000)⟩, ⟨areaIndex (2,4,5), true, (370801/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 20, [3], ⟨areaIndex (3,5,1), false, (408337/500000)⟩⟩, ⟨.polynomial 20, [30], ⟨areaIndex (3,4,5), false, (513529/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [240, 259, 269, 278, 291, 36, 26], ⟨areaIndex (0,4,6), true, (89843/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,5, true⟩, [241, 260, 270, 279, 291, 288, 19], ⟨areaIndex (0,5,6), true, (118591/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,1, false⟩, [242, 261, 271, 280, 277, 34, 25], ⟨areaIndex (4,1,6), true, (264957/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,7, false⟩, [243, 262, 272, 281, 27, 18, 254], ⟨areaIndex (4,6,7), true, (105459/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 5,1, false⟩, [244, 263, 273, 282, 276, 35, 24], ⟨areaIndex (5,1,6), true, (6051/20000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 1,7, true⟩, [245, 264, 274, 283, 44, 35, 24], ⟨areaIndex (1,6,7), true, (211649/1000000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (1,6,7), true, (211649/1000000)⟩, ⟨areaIndex (5,1,6), true, (6051/20000)⟩, ⟨areaIndex (4,6,7), true, (105459/1000000)⟩, ⟨areaIndex (4,1,6), true, (264957/1000000)⟩, ⟨areaIndex (0,5,6), true, (118591/500000)⟩, ⟨areaIndex (0,4,6), true, (89843/500000)⟩, ⟨areaIndex (3,4,5), false, (513529/1000000)⟩, ⟨areaIndex (3,5,1), false, (408337/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 3,1, false⟩, [245, 262, 20, 30, 10, 9, 7], ⟨areaIndex (3,1,7), false, (319623/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [10, 4, 268, 274, 11, 282], ⟨areaIndex (2,1,6), true, (87039/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [11, 5, 269, 275, 11], ⟨areaIndex (3,4,6), false, (20943/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [12, 6, 270, 276, 14, 10], ⟨areaIndex (3,5,6), false, (370263/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [13, 7, 271, 277, 10, 12], ⟨areaIndex (4,5,6), false, (463003/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [4, 5, 271, 272, 15, 45], ⟨areaIndex (2,3,6), true, (2919/31250)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [5, 6, 272, 273, 15, 266], ⟨areaIndex (4,1,6), false, (238931/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [6, 7, 273, 274, 278, 36, 264], ⟨areaIndex (4,6,8), true, (99261/1000000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (4,6,8), true, (99261/1000000)⟩, ⟨areaIndex (4,1,6), false, (238931/500000)⟩, ⟨areaIndex (2,3,6), true, (2919/31250)⟩, ⟨areaIndex (4,5,6), false, (463003/1000000)⟩, ⟨areaIndex (3,5,6), false, (370263/1000000)⟩, ⟨areaIndex (3,4,6), false, (20943/62500)⟩, ⟨areaIndex (2,1,6), true, (87039/500000)⟩, ⟨areaIndex (3,1,7), false, (319623/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [16, 35, 268, 270, 23, 289], ⟨areaIndex (2,4,7), true, (26817/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [17, 36, 269, 271, 31, 32, 7], ⟨areaIndex (2,6,7), true, (15281/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [18, 37, 270, 272, 281, 43, 24], ⟨areaIndex (3,7,8), true, (75011/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,5, true⟩, [6, 265, 13, 273, 28, 15], ⟨areaIndex (0,5,7), true, (53033/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,1, true⟩, [7, 266, 14, 274, 293, 290, 10], ⟨areaIndex (2,1,7), true, (60483/250000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 3,4, true⟩, [8, 267, 15, 275, 19, 10], ⟨areaIndex (3,4,7), false, (374539/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 5,1, false⟩, [9, 268, 16, 276, 27, 15], ⟨areaIndex (5,1,7), true, (61213/500000)⟩⟩, ⟨.polynomial 25, [307, 20, 288], ⟨areaIndex (0,3,4), true, (182843/500000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (0,3,4), true, (182843/500000)⟩, ⟨areaIndex (5,1,7), true, (61213/500000)⟩, ⟨areaIndex (3,4,7), false, (374539/1000000)⟩, ⟨areaIndex (2,1,7), true, (60483/250000)⟩, ⟨areaIndex (0,5,7), true, (53033/500000)⟩, ⟨areaIndex (3,7,8), true, (75011/500000)⟩, ⟨areaIndex (2,6,7), true, (15281/100000)⟩, ⟨areaIndex (2,4,7), true, (26817/200000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 26, [306, 4, 278], ⟨areaIndex (0,4,5), true, (146033/500000)⟩⟩, ⟨.polynomial 55, [11, 39, 290], ⟨areaIndex (2,3,4), true, (306773/1000000)⟩⟩, ⟨.polynomial 53, [12, 8, 284], ⟨areaIndex (2,3,7), true, (169609/500000)⟩⟩, ⟨.polynomial 27, [10, 39, 281], ⟨areaIndex (2,4,5), true, (372547/1000000)⟩⟩, ⟨.polynomial 28, [293, 287, 23], ⟨areaIndex (3,4,1), true, (450957/1000000)⟩⟩, ⟨.polynomial 29, [290, 288, 22], ⟨areaIndex (3,5,1), true, (9771/20000)⟩⟩, ⟨.polynomial 30, [289, 288, 22], ⟨areaIndex (3,1,7), true, (397649/1000000)⟩⟩, ⟨.polynomial 0, [285, 283, 8], ⟨areaIndex (4,5,1), true, (154213/500000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (4,5,1), true, (154213/500000)⟩, ⟨areaIndex (3,1,7), true, (397649/1000000)⟩, ⟨areaIndex (3,5,1), true, (9771/20000)⟩, ⟨areaIndex (3,4,1), true, (450957/1000000)⟩, ⟨areaIndex (2,4,5), true, (372547/1000000)⟩, ⟨areaIndex (2,3,7), true, (169609/500000)⟩, ⟨areaIndex (2,3,4), true, (306773/1000000)⟩, ⟨areaIndex (0,4,5), true, (146033/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 31, [286, 26, 278], ⟨areaIndex (4,5,6), true, (291459/1000000)⟩⟩, ⟨.polynomial 56, [35, 291, 6, 292, 24], ⟨areaIndex (2,3,6), true, (93921/1000000)⟩⟩, ⟨.polynomial 32, [37, 40, 297, 4, 35], ⟨areaIndex (3,5,8), true, (162269/1000000)⟩⟩, ⟨.polynomial 33, [11, 288, 10, 298, 33], ⟨areaIndex (0,4,8), true, (59559/500000)⟩⟩, ⟨.polynomial 46, [10, 289, 8, 299, 34], ⟨areaIndex (2,4,8), true, (7689/62500)⟩⟩, ⟨.polynomial 3, [9, 289, 310, 291, 37], ⟨areaIndex (2,4,7), true, (6719/50000)⟩⟩, ⟨.polynomial 4, [9, 291, 301, 6, 36], ⟨areaIndex (4,1,8), true, (34381/250000)⟩⟩, ⟨.polynomial 36, [14, 285, 35, 293, 26], ⟨areaIndex (0,5,7), true, (53153/500000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (0,5,7), true, (53153/500000)⟩, ⟨areaIndex (4,1,8), true, (34381/250000)⟩, ⟨areaIndex (2,4,7), true, (6719/50000)⟩, ⟨areaIndex (2,4,8), true, (7689/62500)⟩, ⟨areaIndex (0,4,8), true, (59559/500000)⟩, ⟨areaIndex (3,5,8), true, (162269/1000000)⟩, ⟨areaIndex (2,3,6), true, (93921/1000000)⟩, ⟨areaIndex (4,5,6), true, (291459/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 37, [8, 286, 294, 33, 27], ⟨areaIndex (5,1,7), true, (61361/500000)⟩⟩, ⟨.polynomial 54, [11, 2, 47, 9, 42], ⟨areaIndex (5,1,8), true, (5193/20000)⟩⟩, ⟨.polynomial 50, [11, 291, 23, 294, 20], ⟨areaIndex (1,7,8), true, (135989/1000000)⟩⟩, ⟨.polynomial 51, [18, 49, 296, 53, 7, 13, 44], ⟨areaIndex (0,5,8), true, (25797/100000)⟩⟩, ⟨.polynomial 52, [16, 303, 11, 46, 58, 14, 45], ⟨areaIndex (2,5,6), true, (131841/500000)⟩⟩, ⟨.polynomial 38, [29, 47, 312, 16, 8, 304, 279], ⟨areaIndex (2,4,6), true, (24287/200000)⟩⟩, ⟨.polynomial 39, [16, 295, 52, 300, 11, 298, 278], ⟨areaIndex (3,4,7), true, (56311/500000)⟩⟩, ⟨.polynomial 40, [320, 293, 37, 301, 1, 6, 32], ⟨areaIndex (2,5,7), true, (147663/1000000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (2,5,7), true, (147663/1000000)⟩, ⟨areaIndex (3,4,7), true, (56311/500000)⟩, ⟨areaIndex (2,4,6), true, (24287/200000)⟩, ⟨areaIndex (2,5,6), true, (131841/500000)⟩, ⟨areaIndex (0,5,8), true, (25797/100000)⟩, ⟨areaIndex (1,7,8), true, (135989/1000000)⟩, ⟨areaIndex (5,1,8), true, (5193/20000)⟩, ⟨areaIndex (5,1,7), true, (61361/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 48, [18, 315, 318, 305, 50, 52, 287], ⟨areaIndex (1,6,8), true, (180807/1000000)⟩⟩, ⟨.polynomial 49, [259, 336, 51], ⟨areaIndex (0,3,1), true, (30073/200000)⟩⟩, ⟨.polynomial 41, [332, 10, 304], ⟨areaIndex (0,4,5), true, (146153/500000)⟩⟩, ⟨.polynomial 42, [17, 5, 316], ⟨areaIndex (2,3,4), true, (77089/250000)⟩⟩, ⟨.polynomial 57, [18, 34, 310], ⟨areaIndex (2,3,7), true, (339731/1000000)⟩⟩, ⟨.polynomial 11, [15, 5, 307], ⟨areaIndex (2,4,5), true, (375043/1000000)⟩⟩, ⟨.polynomial 13, [313, 311, 5], ⟨areaIndex (3,1,8), true, (366807/1000000)⟩⟩, ⟨.polynomial 43, [309, 307, 14], ⟨areaIndex (4,5,1), true, (154361/500000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (4,5,1), true, (154361/500000)⟩, ⟨areaIndex (3,1,8), true, (366807/1000000)⟩, ⟨areaIndex (2,4,5), true, (375043/1000000)⟩, ⟨areaIndex (2,3,7), true, (339731/1000000)⟩, ⟨areaIndex (2,3,4), true, (77089/250000)⟩, ⟨areaIndex (0,4,5), true, (146153/500000)⟩, ⟨areaIndex (0,3,1), true, (30073/200000)⟩, ⟨areaIndex (1,6,8), true, (180807/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 45, [23, 265], ⟨areaIndex (5,6,8), true, (220517/1000000)⟩⟩, ⟨.polynomial 16, [24, 45], ⟨areaIndex (3,4,5), true, (11623/62500)⟩⟩, ⟨.polynomial 18, [6], ⟨areaIndex (2,3,1), true, (77089/250000)⟩⟩, ⟨.polynomial 19, [3], ⟨areaIndex (3,4,1), false, (345639/500000)⟩⟩, ⟨.polynomial 19, [31], ⟨areaIndex (4,5,1), false, (549043/1000000)⟩⟩, ⟨.polynomial 20, [3], ⟨areaIndex (3,5,1), false, (50877/62500)⟩⟩, ⟨.polynomial 20, [32], ⟨areaIndex (3,4,5), false, (10229/20000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [301, 320, 330, 29, 352, 39, 27], ⟨areaIndex (0,4,6), true, (90471/500000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (0,4,6), true, (90471/500000)⟩, ⟨areaIndex (3,4,5), false, (10229/20000)⟩, ⟨areaIndex (3,5,1), false, (50877/62500)⟩, ⟨areaIndex (4,5,1), false, (549043/1000000)⟩, ⟨areaIndex (3,4,1), false, (345639/500000)⟩, ⟨areaIndex (2,3,1), true, (77089/250000)⟩, ⟨areaIndex (3,4,5), true, (11623/62500)⟩, ⟨areaIndex (5,6,8), true, (220517/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 0,5, true⟩, [302, 321, 331, 30, 352, 349, 20], ⟨areaIndex (0,5,6), true, (4767/20000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,1, false⟩, [303, 322, 332, 31, 338, 36, 26], ⟨areaIndex (4,1,6), true, (266341/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,7, false⟩, [304, 323, 333, 32, 28, 19, 315], ⟨areaIndex (4,6,7), true, (106089/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 5,1, false⟩, [305, 324, 334, 33, 337, 37, 25], ⟨areaIndex (5,1,6), true, (75993/250000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 1,7, true⟩, [306, 325, 335, 34, 47, 37, 25], ⟨areaIndex (1,6,7), true, (53717/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,1, false⟩, [306, 323, 21, 31, 10, 9, 7], ⟨areaIndex (3,1,7), false, (159121/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [10, 4, 329, 335, 11, 343], ⟨areaIndex (2,1,6), true, (5497/31250)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [11, 5, 330, 336, 11], ⟨areaIndex (3,4,6), false, (331937/1000000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (3,4,6), false, (331937/1000000)⟩, ⟨areaIndex (2,1,6), true, (5497/31250)⟩, ⟨areaIndex (3,1,7), false, (159121/250000)⟩, ⟨areaIndex (1,6,7), true, (53717/250000)⟩, ⟨areaIndex (5,1,6), true, (75993/250000)⟩, ⟨areaIndex (4,6,7), true, (106089/1000000)⟩, ⟨areaIndex (4,1,6), true, (266341/1000000)⟩, ⟨areaIndex (0,5,6), true, (4767/20000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [12, 6, 331, 337, 14, 10], ⟨areaIndex (3,5,6), false, (182931/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [13, 7, 332, 338, 10, 12], ⟨areaIndex (4,5,6), false, (92139/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [4, 5, 332, 333, 15, 21], ⟨areaIndex (2,3,6), true, (18939/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [5, 6, 333, 334, 15, 327], ⟨areaIndex (4,1,6), false, (475677/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [6, 7, 334, 335, 339, 37, 325], ⟨areaIndex (4,6,8), true, (19901/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [16, 36, 329, 331, 23, 350], ⟨areaIndex (2,4,7), true, (135417/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [17, 37, 330, 332, 32, 33, 7], ⟨areaIndex (2,6,7), true, (30951/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [18, 38, 331, 333, 342, 44, 24], ⟨areaIndex (3,7,8), true, (18889/125000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (3,7,8), true, (18889/125000)⟩, ⟨areaIndex (2,6,7), true, (30951/200000)⟩, ⟨areaIndex (2,4,7), true, (135417/1000000)⟩, ⟨areaIndex (4,6,8), true, (19901/200000)⟩, ⟨areaIndex (4,1,6), false, (475677/1000000)⟩, ⟨areaIndex (2,3,6), true, (18939/200000)⟩, ⟨areaIndex (4,5,6), false, (92139/200000)⟩, ⟨areaIndex (3,5,6), false, (182931/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 0,5, true⟩, [6, 326, 13, 334, 29, 15], ⟨areaIndex (0,5,7), true, (53561/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,1, true⟩, [7, 327, 14, 335, 354, 351, 10], ⟨areaIndex (2,1,7), true, (121707/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 3,4, true⟩, [8, 328, 15, 336, 19, 10], ⟨areaIndex (3,4,7), false, (371967/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 5,1, false⟩, [9, 329, 16, 337, 27, 15], ⟨areaIndex (5,1,7), true, (123683/1000000)⟩⟩, ⟨.polynomial 25, [368, 20, 349], ⟨areaIndex (0,3,4), true, (183471/500000)⟩⟩, ⟨.polynomial 26, [367, 4, 339], ⟨areaIndex (0,4,5), true, (146561/500000)⟩⟩, ⟨.polynomial 55, [11, 40, 351], ⟨areaIndex (2,3,4), true, (30913/100000)⟩⟩, ⟨.polynomial 53, [12, 8, 345], ⟨areaIndex (2,3,7), true, (6849/20000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (2,3,7), true, (6849/20000)⟩, ⟨areaIndex (2,3,4), true, (30913/100000)⟩, ⟨areaIndex (0,4,5), true, (146561/500000)⟩, ⟨areaIndex (0,3,4), true, (183471/500000)⟩, ⟨areaIndex (5,1,7), true, (123683/1000000)⟩, ⟨areaIndex (3,4,7), false, (371967/1000000)⟩, ⟨areaIndex (2,1,7), true, (121707/500000)⟩, ⟨areaIndex (0,5,7), true, (53561/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 27, [10, 40, 342], ⟨areaIndex (2,4,5), true, (4701/12500)⟩⟩, ⟨.polynomial 28, [354, 348, 23], ⟨areaIndex (3,4,1), true, (452341/1000000)⟩⟩, ⟨.polynomial 29, [351, 349, 22], ⟨areaIndex (3,5,1), true, (122493/250000)⟩⟩, ⟨.polynomial 30, [350, 349, 22], ⟨areaIndex (3,1,7), true, (100217/250000)⟩⟩, ⟨.polynomial 0, [346, 344, 8], ⟨areaIndex (4,5,1), true, (309683/1000000)⟩⟩, ⟨.polynomial 31, [347, 26, 339], ⟨areaIndex (4,5,6), true, (292089/1000000)⟩⟩, ⟨.polynomial 56, [35, 352, 6, 353, 24], ⟨areaIndex (2,3,6), true, (23773/250000)⟩⟩, ⟨.polynomial 32, [37, 40, 358, 4, 35], ⟨areaIndex (3,5,8), true, (41149/250000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (3,5,8), true, (41149/250000)⟩, ⟨areaIndex (2,3,6), true, (23773/250000)⟩, ⟨areaIndex (4,5,6), true, (292089/1000000)⟩, ⟨areaIndex (4,5,1), true, (309683/1000000)⟩, ⟨areaIndex (3,1,7), true, (100217/250000)⟩, ⟨areaIndex (3,5,1), true, (122493/250000)⟩, ⟨areaIndex (3,4,1), true, (452341/1000000)⟩, ⟨areaIndex (2,4,5), true, (4701/12500)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 33, [11, 349, 10, 359, 33], ⟨areaIndex (0,4,8), true, (120023/1000000)⟩⟩, ⟨.polynomial 46, [10, 350, 8, 360, 34], ⟨areaIndex (2,4,8), true, (24919/200000)⟩⟩, ⟨.polynomial 3, [9, 350, 371, 352, 37], ⟨areaIndex (2,4,7), true, (16949/125000)⟩⟩, ⟨.polynomial 4, [9, 352, 362, 6, 36], ⟨areaIndex (4,1,8), true, (138563/1000000)⟩⟩, ⟨.polynomial 36, [14, 346, 35, 354, 26], ⟨areaIndex (0,5,7), true, (107287/1000000)⟩⟩, ⟨.polynomial 37, [8, 347, 355, 33, 27], ⟨areaIndex (5,1,7), true, (123877/1000000)⟩⟩, ⟨.polynomial 54, [11, 2, 47, 9, 42], ⟨areaIndex (5,1,8), true, (32817/125000)⟩⟩, ⟨.polynomial 50, [11, 352, 23, 355, 20], ⟨areaIndex (1,7,8), true, (138007/1000000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (1,7,8), true, (138007/1000000)⟩, ⟨areaIndex (5,1,8), true, (32817/125000)⟩, ⟨areaIndex (5,1,7), true, (123877/1000000)⟩, ⟨areaIndex (0,5,7), true, (107287/1000000)⟩, ⟨areaIndex (4,1,8), true, (138563/1000000)⟩, ⟨areaIndex (2,4,7), true, (16949/125000)⟩, ⟨areaIndex (2,4,8), true, (24919/200000)⟩, ⟨areaIndex (0,4,8), true, (120023/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 51, [18, 49, 357, 54, 7, 13, 44], ⟨areaIndex (0,5,8), true, (260837/1000000)⟩⟩, ⟨.polynomial 52, [16, 364, 11, 46, 59, 14, 45], ⟨areaIndex (2,5,6), true, (133479/500000)⟩⟩, ⟨.polynomial 38, [29, 47, 373, 16, 8, 365, 340], ⟨areaIndex (2,4,6), true, (122229/1000000)⟩⟩, ⟨.polynomial 39, [16, 356, 52, 361, 11, 359, 339], ⟨areaIndex (3,4,7), true, (113171/1000000)⟩⟩, ⟨.polynomial 40, [381, 354, 37, 362, 1, 6, 32], ⟨areaIndex (2,5,7), true, (373/2500)⟩⟩, ⟨.polynomial 48, [18, 376, 379, 366, 50, 52, 348], ⟨areaIndex (1,6,8), true, (90923/500000)⟩⟩, ⟨.polynomial 49, [320, 397, 51], ⟨areaIndex (0,3,1), true, (38089/250000)⟩⟩, ⟨.polynomial 41, [393, 10, 365], ⟨areaIndex (0,4,5), true, (293287/1000000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (0,4,5), true, (293287/1000000)⟩, ⟨areaIndex (0,3,1), true, (38089/250000)⟩, ⟨areaIndex (1,6,8), true, (90923/500000)⟩, ⟨areaIndex (2,5,7), true, (373/2500)⟩, ⟨areaIndex (3,4,7), true, (113171/1000000)⟩, ⟨areaIndex (2,4,6), true, (122229/1000000)⟩, ⟨areaIndex (2,5,6), true, (133479/500000)⟩, ⟨areaIndex (0,5,8), true, (260837/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 42, [17, 5, 377], ⟨areaIndex (2,3,4), true, (310321/1000000)⟩⟩, ⟨.polynomial 57, [18, 34, 371], ⟨areaIndex (2,3,7), true, (342847/1000000)⟩⟩, ⟨.polynomial 11, [15, 5, 368], ⟨areaIndex (2,4,5), true, (5903/15625)⟩⟩, ⟨.polynomial 13, [374, 372, 5], ⟨areaIndex (3,1,8), true, (183923/500000)⟩⟩, ⟨.polynomial 43, [370, 368, 14], ⟨areaIndex (4,5,1), true, (309877/1000000)⟩⟩, ⟨.polynomial 45, [23, 326], ⟨areaIndex (5,6,8), true, (110497/500000)⟩⟩, ⟨.polynomial 16, [24, 45], ⟨areaIndex (3,4,5), true, (187627/1000000)⟩⟩, ⟨.polynomial 18, [6], ⟨areaIndex (2,3,1), true, (310321/1000000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (2,3,1), true, (310321/1000000)⟩, ⟨areaIndex (3,4,5), true, (187627/1000000)⟩, ⟨areaIndex (5,6,8), true, (110497/500000)⟩, ⟨areaIndex (4,5,1), true, (309877/1000000)⟩, ⟨areaIndex (3,1,8), true, (183923/500000)⟩, ⟨areaIndex (2,4,5), true, (5903/15625)⟩, ⟨areaIndex (2,3,7), true, (342847/1000000)⟩, ⟨areaIndex (2,3,4), true, (310321/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 19, [3], ⟨areaIndex (3,4,1), false, (690123/1000000)⟩⟩, ⟨.polynomial 19, [31], ⟨areaIndex (4,5,1), false, (547659/1000000)⟩⟩, ⟨.polynomial 20, [3], ⟨areaIndex (3,5,1), false, (812373/1000000)⟩⟩, ⟨.polynomial 20, [32], ⟨areaIndex (3,4,5), false, (127507/250000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [362, 381, 391, 29, 413, 39, 27], ⟨areaIndex (0,4,6), true, (5679/31250)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,5, true⟩, [363, 382, 392, 30, 413, 410, 20], ⟨areaIndex (0,5,6), true, (119621/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,1, false⟩, [364, 383, 393, 31, 399, 36, 26], ⟨areaIndex (4,1,6), true, (267231/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,7, false⟩, [365, 384, 394, 32, 28, 19, 376], ⟨areaIndex (4,6,7), true, (106467/1000000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (4,6,7), true, (106467/1000000)⟩, ⟨areaIndex (4,1,6), true, (267231/1000000)⟩, ⟨areaIndex (0,5,6), true, (119621/500000)⟩, ⟨areaIndex (0,4,6), true, (5679/31250)⟩, ⟨areaIndex (3,4,5), false, (127507/250000)⟩, ⟨areaIndex (3,5,1), false, (812373/1000000)⟩, ⟨areaIndex (4,5,1), false, (547659/1000000)⟩, ⟨areaIndex (3,4,1), false, (690123/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 5,1, false⟩, [366, 385, 395, 33, 398, 37, 25], ⟨areaIndex (5,1,6), true, (304933/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 1,7, true⟩, [367, 386, 396, 34, 47, 37, 25], ⟨areaIndex (1,6,7), true, (217029/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,1, false⟩, [367, 384, 21, 31, 10, 9, 7], ⟨areaIndex (3,1,7), false, (31731/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [10, 4, 390, 396, 11, 404], ⟨areaIndex (2,1,6), true, (177357/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [11, 5, 391, 397, 11], ⟨areaIndex (3,4,6), false, (82473/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [12, 6, 392, 398, 14, 10], ⟨areaIndex (3,5,6), false, (181523/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [13, 7, 393, 399, 10, 12], ⟨areaIndex (4,5,6), false, (229643/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [4, 5, 393, 394, 15, 21], ⟨areaIndex (2,3,6), true, (47859/500000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (2,3,6), true, (47859/500000)⟩, ⟨areaIndex (4,5,6), false, (229643/500000)⟩, ⟨areaIndex (3,5,6), false, (181523/500000)⟩, ⟨areaIndex (3,4,6), false, (82473/250000)⟩, ⟨areaIndex (2,1,6), true, (177357/1000000)⟩, ⟨areaIndex (3,1,7), false, (31731/50000)⟩, ⟨areaIndex (1,6,7), true, (217029/1000000)⟩, ⟨areaIndex (5,1,6), true, (304933/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [5, 6, 394, 395, 15, 388], ⟨areaIndex (4,1,6), false, (118557/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [6, 7, 395, 396, 400, 37, 386], ⟨areaIndex (4,6,8), true, (99677/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [16, 36, 390, 392, 23, 411], ⟨areaIndex (2,4,7), true, (68113/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [17, 37, 391, 393, 32, 33, 7], ⟨areaIndex (2,6,7), true, (156167/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [18, 38, 392, 394, 403, 44, 24], ⟨areaIndex (3,7,8), true, (15183/100000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,5, true⟩, [6, 387, 13, 395, 29, 15], ⟨areaIndex (0,5,7), true, (10783/100000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,1, true⟩, [7, 388, 14, 396, 415, 412, 10], ⟨areaIndex (2,1,7), true, (48901/200000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 3,4, true⟩, [8, 389, 15, 397, 19, 10], ⟨areaIndex (3,4,7), false, (185139/500000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (3,4,7), false, (185139/500000)⟩, ⟨areaIndex (2,1,7), true, (48901/200000)⟩, ⟨areaIndex (0,5,7), true, (10783/100000)⟩, ⟨areaIndex (3,7,8), true, (15183/100000)⟩, ⟨areaIndex (2,6,7), true, (156167/1000000)⟩, ⟨areaIndex (2,4,7), true, (68113/500000)⟩, ⟨areaIndex (4,6,8), true, (99677/1000000)⟩, ⟨areaIndex (4,1,6), false, (118557/250000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 5,1, false⟩, [9, 390, 16, 398, 27, 15], ⟨areaIndex (5,1,7), true, (124491/1000000)⟩⟩, ⟨.polynomial 25, [429, 20, 410], ⟨areaIndex (0,3,4), true, (22983/62500)⟩⟩, ⟨.polynomial 58, [430, 20, 407], ⟨areaIndex (0,3,5), true, (212621/500000)⟩⟩, ⟨.polynomial 26, [429, 5, 401], ⟨areaIndex (0,4,5), true, (29383/100000)⟩⟩, ⟨.polynomial 55, [12, 41, 413], ⟨areaIndex (2,3,4), true, (310947/1000000)⟩⟩, ⟨.polynomial 53, [13, 9, 407], ⟨areaIndex (2,3,7), true, (68977/200000)⟩⟩, ⟨.polynomial 27, [11, 41, 404], ⟨areaIndex (2,4,5), true, (189213/500000)⟩⟩, ⟨.polynomial 28, [416, 410, 24], ⟨areaIndex (3,4,1), true, (453231/1000000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (3,4,1), true, (453231/1000000)⟩, ⟨areaIndex (2,4,5), true, (189213/500000)⟩, ⟨areaIndex (2,3,7), true, (68977/200000)⟩, ⟨areaIndex (2,3,4), true, (310947/1000000)⟩, ⟨areaIndex (0,4,5), true, (29383/100000)⟩, ⟨areaIndex (0,3,5), true, (212621/500000)⟩, ⟨areaIndex (0,3,4), true, (22983/62500)⟩, ⟨areaIndex (5,1,7), true, (124491/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 29, [413, 411, 23], ⟨areaIndex (3,5,1), true, (490933/1000000)⟩⟩, ⟨.polynomial 30, [412, 411, 23], ⟨areaIndex (3,1,7), true, (403029/1000000)⟩⟩, ⟨.polynomial 0, [408, 406, 9], ⟨areaIndex (4,5,1), true, (310491/1000000)⟩⟩, ⟨.polynomial 31, [409, 27, 401], ⟨areaIndex (4,5,6), true, (292467/1000000)⟩⟩, ⟨.polynomial 56, [36, 414, 6, 415, 25], ⟨areaIndex (2,3,6), true, (6001/62500)⟩⟩, ⟨.polynomial 32, [38, 41, 420, 4, 36], ⟨areaIndex (3,5,8), true, (33233/200000)⟩⟩, ⟨.polynomial 33, [12, 411, 10, 421, 34], ⟨areaIndex (0,4,8), true, (12063/100000)⟩⟩, ⟨.polynomial 46, [10, 412, 8, 422, 35], ⟨areaIndex (2,4,8), true, (62851/500000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (2,4,8), true, (62851/500000)⟩, ⟨areaIndex (0,4,8), true, (12063/100000)⟩, ⟨areaIndex (3,5,8), true, (33233/200000)⟩, ⟨areaIndex (2,3,6), true, (6001/62500)⟩, ⟨areaIndex (4,5,6), true, (292467/1000000)⟩, ⟨areaIndex (4,5,1), true, (310491/1000000)⟩, ⟨areaIndex (3,1,7), true, (403029/1000000)⟩, ⟨areaIndex (3,5,1), true, (490933/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 3, [9, 412, 433, 414, 38], ⟨areaIndex (2,4,7), true, (136333/1000000)⟩⟩, ⟨.polynomial 4, [9, 414, 424, 6, 37], ⟨areaIndex (4,1,8), true, (139259/1000000)⟩⟩, ⟨.polynomial 36, [14, 408, 36, 416, 27], ⟨areaIndex (0,5,7), true, (5397/50000)⟩⟩, ⟨.polynomial 37, [8, 409, 417, 34, 28], ⟨areaIndex (5,1,7), true, (15577/125000)⟩⟩, ⟨.polynomial 54, [11, 2, 48, 9, 43], ⟨areaIndex (5,1,8), true, (264561/1000000)⟩⟩, ⟨.polynomial 50, [11, 414, 24, 417, 21], ⟨areaIndex (1,7,8), true, (139359/1000000)⟩⟩, ⟨.polynomial 51, [18, 50, 419, 55, 7, 13, 45], ⟨areaIndex (0,5,8), true, (262959/1000000)⟩⟩, ⟨.polynomial 52, [16, 426, 11, 47, 60, 14, 46], ⟨areaIndex (2,5,6), true, (269457/1000000)⟩⟩]
def state49 : List Endpoint := [⟨areaIndex (2,5,6), true, (269457/1000000)⟩, ⟨areaIndex (0,5,8), true, (262959/1000000)⟩, ⟨areaIndex (1,7,8), true, (139359/1000000)⟩, ⟨areaIndex (5,1,8), true, (264561/1000000)⟩, ⟨areaIndex (5,1,7), true, (15577/125000)⟩, ⟨areaIndex (0,5,7), true, (5397/50000)⟩, ⟨areaIndex (4,1,8), true, (139259/1000000)⟩, ⟨areaIndex (2,4,7), true, (136333/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 38, [30, 48, 435, 16, 8, 427, 402], ⟨areaIndex (2,4,6), true, (61429/500000)⟩⟩, ⟨.polynomial 39, [16, 418, 53, 423, 11, 421, 401], ⟨areaIndex (3,4,7), true, (56783/500000)⟩⟩, ⟨.polynomial 40, [443, 416, 38, 424, 1, 6, 33], ⟨areaIndex (2,5,7), true, (150297/1000000)⟩⟩, ⟨.polynomial 48, [18, 438, 441, 428, 51, 53, 410], ⟨areaIndex (1,6,8), true, (182737/1000000)⟩⟩, ⟨.polynomial 49, [382, 459, 52], ⟨areaIndex (0,3,1), true, (154321/1000000)⟩⟩, ⟨.polynomial 41, [455, 10, 427], ⟨areaIndex (0,4,5), true, (14697/50000)⟩⟩, ⟨.polynomial 42, [17, 5, 439], ⟨areaIndex (2,3,4), true, (155937/500000)⟩⟩, ⟨.polynomial 57, [18, 35, 433], ⟨areaIndex (2,3,7), true, (345183/1000000)⟩⟩]
def state50 : List Endpoint := [⟨areaIndex (2,3,7), true, (345183/1000000)⟩, ⟨areaIndex (2,3,4), true, (155937/500000)⟩, ⟨areaIndex (0,4,5), true, (14697/50000)⟩, ⟨areaIndex (0,3,1), true, (154321/1000000)⟩, ⟨areaIndex (1,6,8), true, (182737/1000000)⟩, ⟨areaIndex (2,5,7), true, (150297/1000000)⟩, ⟨areaIndex (3,4,7), true, (56783/500000)⟩, ⟨areaIndex (2,4,6), true, (61429/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 11, [15, 5, 430], ⟨areaIndex (2,4,5), true, (37963/100000)⟩⟩, ⟨.polynomial 13, [436, 434, 5], ⟨areaIndex (3,1,8), true, (368737/1000000)⟩⟩, ⟨.polynomial 43, [432, 430, 14], ⟨areaIndex (4,5,1), true, (38827/125000)⟩⟩, ⟨.polynomial 45, [23, 388], ⟨areaIndex (5,6,8), true, (1383/6250)⟩⟩, ⟨.polynomial 16, [24, 46], ⟨areaIndex (3,4,5), true, (7547/40000)⟩⟩, ⟨.polynomial 18, [6], ⟨areaIndex (2,3,1), true, (155937/500000)⟩⟩, ⟨.polynomial 19, [3], ⟨areaIndex (3,4,1), false, (86173/125000)⟩⟩, ⟨.polynomial 19, [31], ⟨areaIndex (4,5,1), false, (546769/1000000)⟩⟩]
def state51 : List Endpoint := [⟨areaIndex (4,5,1), false, (546769/1000000)⟩, ⟨areaIndex (3,4,1), false, (86173/125000)⟩, ⟨areaIndex (2,3,1), true, (155937/500000)⟩, ⟨areaIndex (3,4,5), true, (7547/40000)⟩, ⟨areaIndex (5,6,8), true, (1383/6250)⟩, ⟨areaIndex (4,5,1), true, (38827/125000)⟩, ⟨areaIndex (3,1,8), true, (368737/1000000)⟩, ⟨areaIndex (2,4,5), true, (37963/100000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 20, [3], ⟨areaIndex (3,5,1), false, (32453/40000)⟩⟩, ⟨.polynomial 20, [32], ⟨areaIndex (3,4,5), false, (509067/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [424, 443, 453, 29, 475, 40, 27], ⟨areaIndex (0,4,6), true, (182243/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,5, true⟩, [425, 444, 454, 30, 475, 40, 20], ⟨areaIndex (0,5,6), true, (120051/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,1, false⟩, [426, 445, 455, 31, 461, 36, 26], ⟨areaIndex (4,1,6), true, (13391/50000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,7, false⟩, [427, 446, 456, 32, 28, 19, 438], ⟨areaIndex (4,6,7), true, (106711/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 5,1, false⟩, [428, 447, 457, 33, 460, 37, 25], ⟨areaIndex (5,1,6), true, (76403/250000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 1,7, true⟩, [429, 448, 458, 34, 48, 37, 25], ⟨areaIndex (1,6,7), true, (218499/1000000)⟩⟩]
def state52 : List Endpoint := [⟨areaIndex (1,6,7), true, (218499/1000000)⟩, ⟨areaIndex (5,1,6), true, (76403/250000)⟩, ⟨areaIndex (4,6,7), true, (106711/1000000)⟩, ⟨areaIndex (4,1,6), true, (13391/50000)⟩, ⟨areaIndex (0,5,6), true, (120051/500000)⟩, ⟨areaIndex (0,4,6), true, (182243/1000000)⟩, ⟨areaIndex (3,4,5), false, (509067/1000000)⟩, ⟨areaIndex (3,5,1), false, (32453/40000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 3,1, false⟩, [429, 446, 21, 31, 10, 9, 7], ⟨areaIndex (3,1,7), false, (19793/31250)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [10, 4, 452, 458, 11, 466], ⟨areaIndex (2,1,6), true, (35683/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [11, 5, 453, 459, 11], ⟨areaIndex (3,4,6), false, (82141/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [12, 6, 454, 460, 14, 10], ⟨areaIndex (3,5,6), false, (361229/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [13, 7, 455, 461, 10, 12], ⟨areaIndex (4,5,6), false, (229181/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [4, 5, 455, 456, 15, 21], ⟨areaIndex (2,3,6), true, (96477/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [5, 6, 456, 457, 15, 450], ⟨areaIndex (4,1,6), false, (236641/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [6, 7, 457, 458, 462, 37, 448], ⟨areaIndex (4,6,8), true, (6237/62500)⟩⟩]
def state53 : List Endpoint := [⟨areaIndex (4,6,8), true, (6237/62500)⟩, ⟨areaIndex (4,1,6), false, (236641/500000)⟩, ⟨areaIndex (2,3,6), true, (96477/1000000)⟩, ⟨areaIndex (4,5,6), false, (229181/500000)⟩, ⟨areaIndex (3,5,6), false, (361229/1000000)⟩, ⟨areaIndex (3,4,6), false, (82141/250000)⟩, ⟨areaIndex (2,1,6), true, (35683/200000)⟩, ⟨areaIndex (3,1,7), false, (19793/31250)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [16, 36, 452, 454, 23, 473], ⟨areaIndex (2,4,7), true, (3419/25000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [17, 37, 453, 455, 32, 33, 7], ⟨areaIndex (2,6,7), true, (78621/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [18, 38, 454, 456, 465, 44, 24], ⟨areaIndex (3,7,8), true, (19043/125000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,5, true⟩, [6, 449, 13, 457, 29, 15], ⟨areaIndex (0,5,7), true, (21671/200000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,1, true⟩, [7, 450, 14, 458, 477, 474, 10], ⟨areaIndex (2,1,7), true, (245277/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 3,4, true⟩, [8, 451, 15, 459, 19, 10], ⟨areaIndex (3,4,7), false, (92289/250000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 5,1, false⟩, [9, 452, 16, 460, 27, 15], ⟨areaIndex (5,1,7), true, (12503/100000)⟩⟩, ⟨.polynomial 25, [491, 20, 472], ⟨areaIndex (0,3,4), true, (368243/1000000)⟩⟩]
def state54 : List Endpoint := [⟨areaIndex (0,3,4), true, (368243/1000000)⟩, ⟨areaIndex (5,1,7), true, (12503/100000)⟩, ⟨areaIndex (3,4,7), false, (92289/250000)⟩, ⟨areaIndex (2,1,7), true, (245277/1000000)⟩, ⟨areaIndex (0,5,7), true, (21671/200000)⟩, ⟨areaIndex (3,7,8), true, (19043/125000)⟩, ⟨areaIndex (2,6,7), true, (78621/500000)⟩, ⟨areaIndex (2,4,7), true, (3419/25000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 58, [492, 20, 469], ⟨areaIndex (0,3,5), true, (213051/500000)⟩⟩, ⟨.polynomial 26, [491, 5, 463], ⟨areaIndex (0,4,5), true, (58871/200000)⟩⟩, ⟨.polynomial 55, [12, 41, 475], ⟨areaIndex (2,3,4), true, (62467/200000)⟩⟩, ⟨.polynomial 53, [13, 9, 469], ⟨areaIndex (2,3,7), true, (346719/1000000)⟩⟩, ⟨.polynomial 27, [11, 41, 466], ⟨areaIndex (2,4,5), true, (380057/1000000)⟩⟩, ⟨.polynomial 28, [478, 472, 24], ⟨areaIndex (3,4,1), true, (22691/50000)⟩⟩, ⟨.polynomial 29, [475, 473, 23], ⟨areaIndex (3,5,1), true, (122903/250000)⟩⟩, ⟨.polynomial 30, [474, 473, 23], ⟨areaIndex (3,1,7), true, (404499/1000000)⟩⟩]
def state55 : List Endpoint := [⟨areaIndex (3,1,7), true, (404499/1000000)⟩, ⟨areaIndex (3,5,1), true, (122903/250000)⟩, ⟨areaIndex (3,4,1), true, (22691/50000)⟩, ⟨areaIndex (2,4,5), true, (380057/1000000)⟩, ⟨areaIndex (2,3,7), true, (346719/1000000)⟩, ⟨areaIndex (2,3,4), true, (62467/200000)⟩, ⟨areaIndex (0,4,5), true, (58871/200000)⟩, ⟨areaIndex (0,3,5), true, (213051/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 0, [470, 468, 9], ⟨areaIndex (4,5,1), true, (31103/100000)⟩⟩, ⟨.polynomial 31, [471, 27, 463], ⟨areaIndex (4,5,6), true, (292711/1000000)⟩⟩, ⟨.polynomial 56, [36, 476, 6, 477, 25], ⟨areaIndex (2,3,6), true, (48351/500000)⟩⟩, ⟨.polynomial 32, [38, 41, 482, 4, 36], ⟨areaIndex (3,5,8), true, (83619/500000)⟩⟩, ⟨.polynomial 33, [12, 473, 10, 483, 34], ⟨areaIndex (0,4,8), true, (15131/125000)⟩⟩, ⟨.polynomial 46, [10, 474, 8, 484, 35], ⟨areaIndex (2,4,8), true, (126491/1000000)⟩⟩, ⟨.polynomial 3, [9, 474, 495, 476, 38], ⟨areaIndex (2,4,7), true, (136833/1000000)⟩⟩, ⟨.polynomial 4, [9, 476, 486, 6, 37], ⟨areaIndex (4,1,8), true, (8733/62500)⟩⟩]
def state56 : List Endpoint := [⟨areaIndex (4,1,8), true, (8733/62500)⟩, ⟨areaIndex (2,4,7), true, (136833/1000000)⟩, ⟨areaIndex (2,4,8), true, (126491/1000000)⟩, ⟨areaIndex (0,4,8), true, (15131/125000)⟩, ⟨areaIndex (3,5,8), true, (83619/500000)⟩, ⟨areaIndex (2,3,6), true, (48351/500000)⟩, ⟨areaIndex (4,5,6), true, (292711/1000000)⟩, ⟨areaIndex (4,5,1), true, (31103/100000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 37, [7, 470, 478, 33, 27], ⟨areaIndex (5,1,7), true, (62557/500000)⟩⟩, ⟨.polynomial 54, [10, 1, 47, 8, 42], ⟨areaIndex (5,1,8), true, (53201/200000)⟩⟩, ⟨.polynomial 50, [10, 475, 23, 478, 20], ⟨areaIndex (1,7,8), true, (140283/1000000)⟩⟩, ⟨.polynomial 51, [17, 49, 480, 54, 6, 12, 44], ⟨areaIndex (0,5,8), true, (33073/125000)⟩⟩, ⟨.polynomial 52, [15, 487, 10, 46, 59, 13, 45], ⟨areaIndex (2,5,6), true, (33913/125000)⟩⟩, ⟨.polynomial 38, [29, 47, 496, 15, 7, 488, 463], ⟨areaIndex (2,4,6), true, (3083/25000)⟩⟩, ⟨.polynomial 39, [15, 479, 52, 484, 10, 482, 462], ⟨areaIndex (3,4,7), true, (113859/1000000)⟩⟩, ⟨.polynomial 40, [504, 477, 37, 485, 1, 6, 32], ⟨areaIndex (2,5,7), true, (9441/62500)⟩⟩]
def state57 : List Endpoint := [⟨areaIndex (2,5,7), true, (9441/62500)⟩, ⟨areaIndex (3,4,7), true, (113859/1000000)⟩, ⟨areaIndex (2,4,6), true, (3083/25000)⟩, ⟨areaIndex (2,5,6), true, (33913/125000)⟩, ⟨areaIndex (0,5,8), true, (33073/125000)⟩, ⟨areaIndex (1,7,8), true, (140283/1000000)⟩, ⟨areaIndex (5,1,8), true, (53201/200000)⟩, ⟨areaIndex (5,1,7), true, (62557/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 48, [17, 499, 502, 489, 50, 52, 471], ⟨areaIndex (1,6,8), true, (36679/200000)⟩⟩, ⟨.polynomial 49, [443, 520, 51], ⟨areaIndex (0,3,1), true, (77937/500000)⟩⟩, ⟨.polynomial 42, [15, 4, 499], ⟨areaIndex (2,3,4), true, (156511/500000)⟩⟩, ⟨.polynomial 57, [16, 33, 493], ⟨areaIndex (2,3,7), true, (5421/15625)⟩⟩, ⟨.polynomial 11, [13, 4, 490], ⟨areaIndex (2,4,5), true, (380889/1000000)⟩⟩, ⟨.polynomial 13, [496, 494, 4], ⟨areaIndex (3,1,8), true, (73879/200000)⟩⟩, ⟨.polynomial 43, [492, 490, 13], ⟨areaIndex (4,5,1), true, (155557/500000)⟩⟩, ⟨.polynomial 45, [21, 448], ⟨areaIndex (5,6,8), true, (27683/125000)⟩⟩]
def state58 : List Endpoint := [⟨areaIndex (5,6,8), true, (27683/125000)⟩, ⟨areaIndex (4,5,1), true, (155557/500000)⟩, ⟨areaIndex (3,1,8), true, (73879/200000)⟩, ⟨areaIndex (2,4,5), true, (380889/1000000)⟩, ⟨areaIndex (2,3,7), true, (5421/15625)⟩, ⟨areaIndex (2,3,4), true, (156511/500000)⟩, ⟨areaIndex (0,3,1), true, (77937/500000)⟩, ⟨areaIndex (1,6,8), true, (36679/200000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 16, [22, 44], ⟨areaIndex (3,4,5), true, (23669/125000)⟩⟩, ⟨.polynomial 18, [6], ⟨areaIndex (2,3,1), true, (156511/500000)⟩⟩, ⟨.polynomial 19, [3], ⟨areaIndex (3,4,1), false, (344443/500000)⟩⟩, ⟨.polynomial 19, [29], ⟨areaIndex (4,5,1), false, (27309/50000)⟩⟩, ⟨.polynomial 20, [3], ⟨areaIndex (3,5,1), false, (101331/125000)⟩⟩, ⟨.polynomial 20, [30], ⟨areaIndex (3,4,5), false, (127097/250000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,5, true⟩, [484, 503, 513, 27, 534, 37, 18], ⟨areaIndex (0,5,6), true, (240811/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,1, false⟩, [485, 504, 514, 28, 520, 33, 23], ⟨areaIndex (4,1,6), true, (134107/500000)⟩⟩]
def state59 : List Endpoint := [⟨areaIndex (4,1,6), true, (134107/500000)⟩, ⟨areaIndex (0,5,6), true, (240811/1000000)⟩, ⟨areaIndex (3,4,5), false, (127097/250000)⟩, ⟨areaIndex (3,5,1), false, (101331/125000)⟩, ⟨areaIndex (4,5,1), false, (27309/50000)⟩, ⟨areaIndex (3,4,1), false, (344443/500000)⟩, ⟨areaIndex (2,3,1), true, (156511/500000)⟩, ⟨areaIndex (3,4,5), true, (23669/125000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 4,7, false⟩, [486, 505, 515, 29, 25, 17, 497], ⟨areaIndex (4,6,7), true, (106881/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 5,1, false⟩, [487, 506, 516, 30, 519, 34, 23], ⟨areaIndex (5,1,6), true, (306101/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 1,7, true⟩, [488, 507, 517, 31, 45, 34, 23], ⟨areaIndex (1,6,7), true, (219507/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,1, false⟩, [488, 505, 19, 28, 9, 8, 6], ⟨areaIndex (3,1,7), false, (632541/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [9, 4, 511, 517, 10, 525], ⟨areaIndex (2,1,6), true, (17917/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [10, 5, 512, 518, 10], ⟨areaIndex (3,4,6), false, (40959/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [11, 6, 513, 519, 13, 9], ⟨areaIndex (3,5,6), false, (360027/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [12, 7, 514, 520, 9, 11], ⟨areaIndex (4,5,6), false, (114433/250000)⟩⟩]
def state60 : List Endpoint := [⟨areaIndex (4,5,6), false, (114433/250000)⟩, ⟨areaIndex (3,5,6), false, (360027/1000000)⟩, ⟨areaIndex (3,4,6), false, (40959/125000)⟩, ⟨areaIndex (2,1,6), true, (17917/100000)⟩, ⟨areaIndex (3,1,7), false, (632541/1000000)⟩, ⟨areaIndex (1,6,7), true, (219507/1000000)⟩, ⟨areaIndex (5,1,6), true, (306101/1000000)⟩, ⟨areaIndex (4,6,7), true, (106881/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [4, 5, 514, 515, 14, 20], ⟨areaIndex (2,3,6), true, (12129/125000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [5, 6, 515, 516, 14, 509], ⟨areaIndex (4,1,6), false, (94529/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [6, 7, 516, 517, 521, 34, 507], ⟨areaIndex (4,6,8), true, (9987/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [15, 34, 511, 513, 22, 532], ⟨areaIndex (2,4,7), true, (68561/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [16, 35, 512, 514, 30, 31, 7], ⟨areaIndex (2,6,7), true, (158027/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [17, 36, 513, 515, 524, 41, 23], ⟨areaIndex (3,7,8), true, (152703/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,1, true⟩, [6, 508, 13, 516, 535, 532, 9], ⟨areaIndex (2,1,7), true, (245821/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 3,4, true⟩, [7, 509, 14, 517, 17, 9], ⟨areaIndex (3,4,7), false, (368379/1000000)⟩⟩]
def state61 : List Endpoint := [⟨areaIndex (3,4,7), false, (368379/1000000)⟩, ⟨areaIndex (2,1,7), true, (245821/1000000)⟩, ⟨areaIndex (3,7,8), true, (152703/1000000)⟩, ⟨areaIndex (2,6,7), true, (158027/1000000)⟩, ⟨areaIndex (2,4,7), true, (68561/500000)⟩, ⟨areaIndex (4,6,8), true, (9987/100000)⟩, ⟨areaIndex (4,1,6), false, (94529/200000)⟩, ⟨areaIndex (2,3,6), true, (12129/125000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 5,1, false⟩, [8, 510, 15, 518, 25, 14], ⟨areaIndex (5,1,7), true, (125403/1000000)⟩⟩, ⟨.polynomial 58, [549, 18, 526], ⟨areaIndex (0,3,5), true, (426811/1000000)⟩⟩, ⟨.polynomial 55, [9, 36, 531], ⟨areaIndex (2,3,4), true, (39169/125000)⟩⟩, ⟨.polynomial 59, [10, 38, 528], ⟨areaIndex (2,3,5), true, (57667/125000)⟩⟩, ⟨.polynomial 53, [11, 7, 526], ⟨areaIndex (2,3,7), true, (348059/1000000)⟩⟩, ⟨.polynomial 27, [9, 37, 523], ⟨areaIndex (2,4,5), true, (190589/500000)⟩⟩, ⟨.polynomial 28, [535, 529, 22], ⟨areaIndex (3,4,1), true, (227107/500000)⟩⟩, ⟨.polynomial 29, [532, 530, 21], ⟨areaIndex (3,5,1), true, (492101/1000000)⟩⟩]
def state62 : List Endpoint := [⟨areaIndex (3,5,1), true, (492101/1000000)⟩, ⟨areaIndex (3,4,1), true, (227107/500000)⟩, ⟨areaIndex (2,4,5), true, (190589/500000)⟩, ⟨areaIndex (2,3,7), true, (348059/1000000)⟩, ⟨areaIndex (2,3,5), true, (57667/125000)⟩, ⟨areaIndex (2,3,4), true, (39169/125000)⟩, ⟨areaIndex (0,3,5), true, (426811/1000000)⟩, ⟨areaIndex (5,1,7), true, (125403/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 30, [531, 530, 21], ⟨areaIndex (3,1,7), true, (405507/1000000)⟩⟩, ⟨.polynomial 0, [527, 525, 8], ⟨areaIndex (4,5,1), true, (311403/1000000)⟩⟩, ⟨.polynomial 31, [528, 25, 520], ⟨areaIndex (4,5,6), true, (292881/1000000)⟩⟩, ⟨.polynomial 56, [33, 533, 6, 534, 23], ⟨areaIndex (2,3,6), true, (24299/250000)⟩⟩, ⟨.polynomial 32, [35, 38, 539, 4, 33], ⟨areaIndex (3,5,8), true, (5249/31250)⟩⟩, ⟨.polynomial 46, [10, 530, 7, 540, 31], ⟨areaIndex (2,4,8), true, (127051/1000000)⟩⟩, ⟨.polynomial 3, [8, 530, 551, 532, 34], ⟨areaIndex (2,4,7), true, (137171/1000000)⟩⟩, ⟨.polynomial 4, [8, 532, 542, 5, 33], ⟨areaIndex (4,1,8), true, (28011/200000)⟩⟩]
def state63 : List Endpoint := [⟨areaIndex (4,1,8), true, (28011/200000)⟩, ⟨areaIndex (2,4,7), true, (137171/1000000)⟩, ⟨areaIndex (2,4,8), true, (127051/1000000)⟩, ⟨areaIndex (3,5,8), true, (5249/31250)⟩, ⟨areaIndex (2,3,6), true, (24299/250000)⟩, ⟨areaIndex (4,5,6), true, (292881/1000000)⟩, ⟨areaIndex (4,5,1), true, (311403/1000000)⟩, ⟨areaIndex (3,1,7), true, (405507/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 37, [6, 526, 534, 30, 24], ⟨areaIndex (5,1,7), true, (125461/1000000)⟩⟩, ⟨.polynomial 60, [47, 7, 561, 10, 36], ⟨areaIndex (0,4,1), true, (55993/500000)⟩⟩, ⟨.polynomial 54, [10, 2, 44, 8, 39], ⟨areaIndex (5,1,8), true, (66757/250000)⟩⟩, ⟨.polynomial 50, [10, 532, 21, 535, 19], ⟨areaIndex (1,7,8), true, (35231/250000)⟩⟩, ⟨.polynomial 52, [14, 543, 9, 42, 54, 12, 41], ⟨areaIndex (2,5,6), true, (272633/1000000)⟩⟩, ⟨.polynomial 38, [26, 43, 552, 14, 7, 544, 519], ⟨areaIndex (2,4,6), true, (2473/20000)⟩⟩, ⟨.polynomial 39, [14, 535, 48, 540, 9, 538, 518], ⟨areaIndex (3,4,7), true, (114067/1000000)⟩⟩, ⟨.polynomial 40, [560, 533, 34, 541, 1, 6, 29], ⟨areaIndex (2,5,7), true, (151587/1000000)⟩⟩]
def state64 : List Endpoint := [⟨areaIndex (2,5,7), true, (151587/1000000)⟩, ⟨areaIndex (3,4,7), true, (114067/1000000)⟩, ⟨areaIndex (2,4,6), true, (2473/20000)⟩, ⟨areaIndex (2,5,6), true, (272633/1000000)⟩, ⟨areaIndex (1,7,8), true, (35231/250000)⟩, ⟨areaIndex (5,1,8), true, (66757/250000)⟩, ⟨areaIndex (0,4,1), true, (55993/500000)⟩, ⟨areaIndex (5,1,7), true, (125461/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 61, [578, 48, 22, 555, 576, 545, 527], ⟨areaIndex (0,6,8), true, (99911/1000000)⟩⟩, ⟨.polynomial 62, [499, 531, 21], ⟨areaIndex (0,2,5), false, (664159/1000000)⟩⟩, ⟨.polynomial 49, [500, 577, 48], ⟨areaIndex (0,3,1), true, (78511/500000)⟩⟩, ⟨.polynomial 42, [15, 5, 556], ⟨areaIndex (2,3,4), true, (156923/500000)⟩⟩, ⟨.polynomial 57, [16, 31, 550], ⟨areaIndex (2,3,7), true, (348223/1000000)⟩⟩, ⟨.polynomial 63, [17, 560, 550], ⟨areaIndex (2,3,8), true, (70799/250000)⟩⟩, ⟨.polynomial 43, [548, 546, 13], ⟨areaIndex (4,5,1), true, (311461/1000000)⟩⟩, ⟨.polynomial 16, [20, 40], ⟨areaIndex (3,4,5), true, (94903/500000)⟩⟩]
def state65 : List Endpoint := [⟨areaIndex (3,4,5), true, (94903/500000)⟩, ⟨areaIndex (4,5,1), true, (311461/1000000)⟩, ⟨areaIndex (2,3,8), true, (70799/250000)⟩, ⟨areaIndex (2,3,7), true, (348223/1000000)⟩, ⟨areaIndex (2,3,4), true, (156923/500000)⟩, ⟨areaIndex (0,3,1), true, (78511/500000)⟩, ⟨areaIndex (0,2,5), false, (664159/1000000)⟩, ⟨areaIndex (0,6,8), true, (99911/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 18, [4], ⟨areaIndex (2,3,1), true, (156923/500000)⟩⟩, ⟨.polynomial 19, [2], ⟨areaIndex (3,4,1), false, (688539/1000000)⟩⟩, ⟨.polynomial 19, [27], ⟨areaIndex (4,5,1), false, (272893/500000)⟩⟩, ⟨.polynomial 20, [3], ⟨areaIndex (3,5,1), false, (405097/500000)⟩⟩, ⟨.polynomial 20, [28], ⟨areaIndex (3,4,5), false, (507899/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [540, 562, 16, 25, 588, 10, 581], ⟨areaIndex (0,1,6), true, (5809/50000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,1, false⟩, [540, 559, 569, 26, 575, 31, 22], ⟨areaIndex (4,1,6), true, (53697/200000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,7, false⟩, [541, 560, 570, 27, 24, 16, 552], ⟨areaIndex (4,6,7), true, (53499/500000)⟩⟩]
def state66 : List Endpoint := [⟨areaIndex (4,6,7), true, (53499/500000)⟩, ⟨areaIndex (4,1,6), true, (53697/200000)⟩, ⟨areaIndex (0,1,6), true, (5809/50000)⟩, ⟨areaIndex (3,4,5), false, (507899/1000000)⟩, ⟨areaIndex (3,5,1), false, (405097/500000)⟩, ⟨areaIndex (4,5,1), false, (272893/500000)⟩, ⟨areaIndex (3,4,1), false, (688539/1000000)⟩, ⟨areaIndex (2,3,1), true, (156923/500000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 5,1, false⟩, [542, 561, 571, 28, 574, 32, 21], ⟨areaIndex (5,1,6), true, (76613/250000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 1,7, true⟩, [543, 562, 572, 29, 42, 32, 21], ⟨areaIndex (1,6,7), true, (110103/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,1, false⟩, [543, 560, 18, 27, 9, 8, 6], ⟨areaIndex (3,1,7), false, (631967/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [9, 4, 566, 572, 597, 596, 594], ⟨areaIndex (0,2,6), true, (5107/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [10, 5, 567, 573, 11, 581], ⟨areaIndex (2,1,6), true, (22463/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [11, 6, 568, 574, 11], ⟨areaIndex (3,4,6), false, (163527/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [12, 7, 569, 575, 9, 11], ⟨areaIndex (4,5,6), false, (91459/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [4, 5, 569, 570, 14, 18], ⟨areaIndex (2,3,6), true, (97429/1000000)⟩⟩]
def state67 : List Endpoint := [⟨areaIndex (2,3,6), true, (97429/1000000)⟩, ⟨areaIndex (4,5,6), false, (91459/200000)⟩, ⟨areaIndex (3,4,6), false, (163527/500000)⟩, ⟨areaIndex (2,1,6), true, (22463/125000)⟩, ⟨areaIndex (0,2,6), true, (5107/50000)⟩, ⟨areaIndex (3,1,7), false, (631967/1000000)⟩, ⟨areaIndex (1,6,7), true, (110103/500000)⟩, ⟨areaIndex (5,1,6), true, (76613/250000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [5, 6, 570, 571, 14, 564], ⟨areaIndex (4,1,6), false, (472203/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [6, 7, 571, 572, 576, 33, 562], ⟨areaIndex (4,6,8), true, (24981/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [15, 33, 566, 568, 28, 29, 5], ⟨areaIndex (2,6,7), true, (158587/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [4, 561, 11, 569, 33, 595, 13], ⟨areaIndex (0,1,7), true, (4063/40000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 3,4, true⟩, [5, 562, 12, 570, 15, 6], ⟨areaIndex (3,4,7), false, (36783/100000)⟩⟩]
def state68 : List Endpoint := [⟨areaIndex (3,4,7), false, (36783/100000)⟩, ⟨areaIndex (0,1,7), true, (4063/40000)⟩, ⟨areaIndex (2,6,7), true, (158587/1000000)⟩, ⟨areaIndex (4,6,8), true, (24981/250000)⟩, ⟨areaIndex (4,1,6), false, (472203/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-70799/250000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-127051/1000000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor3 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((688539/1000000),[])]
def factor4 : Polynomial := [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), ((907/1000),[]), (1,[3, 10])]
def factor5 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-1/5),[])]
def factor6 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-97429/1000000),[])]
def factor8 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-24981/250000),[])]
def factor9 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-5809/50000),[])]
def factor10 : Polynomial := [(-1,[7]), (1,[2, 7]), (1,[3, 6]), (-1,[2, 3]), ((163527/500000),[])]
def factor11 : Polynomial := [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6]), ((-76613/250000),[])]
def factor12 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-348223/1000000),[])]
def factor13 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-4063/40000),[])]
def factor15 : Polynomial := [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3]), ((36783/100000),[])]
def factor16 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-158587/1000000),[])]
def factor17 : Polynomial := [(-1,[6, 9]), (1,[2, 9]), (1,[7, 8]), (-1,[2, 7]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[6, 9]), (-1,[5, 6]), (-1,[7, 8]), (1,[5, 8]), ((-110103/500000),[])]
def factor19 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-272633/1000000),[])]
def factor20 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-151587/1000000),[])]
def factor21 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-53697/200000),[])]
def factor22 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-99911/1000000),[])]
def factor24 : Polynomial := [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[5]),(-1,[3])]
def factor27 : Polynomial := [(1,[2]),(-1,[4])]
def factor28 : Polynomial := [(1,[4]),(-1,[3])]
def factor29 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
namespace CoordinateRelation30
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation30
def factor30 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation31
def rel : Relation := Relation.quad (3,4,5,6) [7] false
end CoordinateRelation31
def factor31 : Polynomial := [((551/1000),[]), (-1,[3, 4]), (1,[2, 3]), (1,[4, 7]), (-1,[2, 7]), (-1,[6])]
namespace CoordinateRelation32
def rel : Relation := Relation.quad (4,5,9,1) [7] false
end CoordinateRelation32
def factor32 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[12]), ((551/1000),[]), (1,[5, 12]), (-1,[5])]
namespace CoordinateRelation33
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation33
def factor33 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
namespace CoordinateRelation34
def terms : SignedPoly := earSupportTerms (0,2,6,7,5) true (26142769/25000000)
end CoordinateRelation34
def factor34 : Polynomial := [((-664159/1000000),[4, 9]), ((-4769397/12500000),[0, 4]), ((664159/1000000),[8]), ((4769397/12500000),[0, 8]), ((-26142769/25000000),[1]), ((26142769/25000000),[1, 9])]
namespace CoordinateRelation35
def terms : SignedPoly := earSupportTerms (1,2,6,7,5) true (1270129/1000000)
end CoordinateRelation35
def factor35 : Polynomial := [((-2908323117/3465055000),[4, 9]), ((298548745019/693011000000),[5, 8]), ((-298548745019/693011000000),[4, 5]), ((2908323117/3465055000),[8]), ((-1270129/1000000),[1]), ((1270129/1000000),[1, 9])]
def factor36 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor39 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), ((688539/1000000),[])]
def factor40 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor41 : Polynomial := [(1,[6, 9]), (-1,[6]), (-1,[4, 9]), (-1,[7, 8]), (1,[4, 7]), (1,[8]), ((-93/1000),[])]
def factor42 : Polynomial := [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6]), ((472203/1000000),[])]
namespace CoordinateRelation43
def rel : Relation := Relation.quad (4,5,6,8) [7] false
end CoordinateRelation43
def factor43 : Polynomial := [(1,[4, 7]), (-1,[3, 4]), (-1,[6]), ((551/1000),[]), (1,[6, 11]), (-1,[11]), (-1,[7, 10]), (1,[3, 10])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state68, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨areaIndex (2,3,8), true, (70799/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((70799/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,4,8), true, (127051/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((127051/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,1), false, (688539/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((688539/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,5,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,9), true, (1/5)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((1/5):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,6), true, (97429/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((97429/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,6,8), true, (24981/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((24981/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,6), true, (5809/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((5809/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,6), false, (163527/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,6)) ≤ (((163527/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,1,6), true, (76613/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change (((76613/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,7), true, (348223/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((348223/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,7,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,7), true, (4063/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((4063/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,7), false, (36783/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,7)) ≤ (((36783/100000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,6,7), true, (158587/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((158587/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,6,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (1,6,7), true, (110103/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,7) true hs (by decide) (by decide +kernel)
    change (((110103/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,6), true, (272633/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((272633/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,7), true, (151587/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((151587/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,6), true, (53697/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((53697/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,6,8), true, (99911/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((99911/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,6,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,8)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,5,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation30.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation30.rel.index facts true).getD [] = (CoordinateRelation30.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation30.rel.terms) hs (by decide +kernel) hr
    unfold factor30
    norm_num [CoordinateRelation30.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,4,5,6) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation31.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation31.rel.index facts true).getD [] = (CoordinateRelation31.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation31.rel.terms) hs (by decide +kernel) hr
    unfold factor31
    norm_num [CoordinateRelation31.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (4,5,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation32.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation32.rel.index facts true).getD [] = (CoordinateRelation32.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation32.rel.terms) hs (by decide +kernel) hr
    unfold factor32
    norm_num [CoordinateRelation32.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation33.terms (by simpa [CoordinateRelation33.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation33.terms) hs (by decide +kernel) hr
    unfold factor33
    norm_num [CoordinateRelation33.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := ear_support_clause hs 0 2 6 7 5 true (639/2000) (1991/5000) (3049/10000) (26142769/25000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (0,2,6) true (639/2000) (5107/50000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (0,2,6), true, (5107/50000)⟩) (by decide +kernel)))
      (square_floor hs (2,6,7) true (1991/5000) (158587/1000000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (2,6,7), true, (158587/1000000)⟩) (by decide +kernel)))
      (square_floor hs (6,7,5) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (6,7,5), true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation34.terms) hs (by decide +kernel) hr
    have hU := hb (⟨areaIndex (0,2,5), false, (664159/1000000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,2,5)) ≤ (((664159/1000000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds false (Bracket.eval W (0,5,7)) :=
      Bracket.read_sound (b := (0,5,7)) (sg := false) hs (by decide +kernel)
    have hy : 0 ≤ sgArea false (Bracket.eval W (0,5,7)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor34
    norm_num [CoordinateRelation34.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have hr := ear_support_clause hs 1 2 6 7 5 true (4239/10000) (1991/5000) (3049/10000) (1270129/1000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (1,2,6) true (4239/10000) (22463/125000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (1,2,6), true, (22463/125000)⟩) (by decide +kernel)))
      (square_floor hs (2,6,7) true (1991/5000) (158587/1000000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (2,6,7), true, (158587/1000000)⟩) (by decide +kernel)))
      (square_floor hs (6,7,5) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (6,7,5), true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation35.terms) hs (by decide +kernel) hr
    have hU := hb (⟨areaIndex (2,5,1), false, (2908323117/3465055000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (2,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (2,5,1)) ≤ (((2908323117/3465055000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (5,1,7)) :=
      Bracket.read_sound (b := (5,1,7)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (5,1,7)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor35
    norm_num [CoordinateRelation35.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := hb (⟨areaIndex (0,2,3), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,2,1), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,5,1), true, (311461/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change (((311461/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,1)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,7,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,6,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,6), false, (472203/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,1,6)) ≤ (((472203/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (4,5,6,8) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation43.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation43.rel.index facts true).getD [] = (CoordinateRelation43.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation43.rel.terms) hs (by decide +kernel) hr
    unfold factor43
    norm_num [CoordinateRelation43.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((134657/1000000),(514349/1000000)), ((13137/100000),(49581/200000)), ((331779/500000),(383569/500000)), ((661707/1000000),(365583/500000)), ((661707/1000000),(765287/1000000)), ((661707/1000000),(155273/200000)), ((110409/200000),(38157/62500)), ((10419/62500),(3667/15625)), ((658909/1000000),(92307/125000)), ((46237/62500),(426727/500000)), ((464741/500000),1), ((216667/500000),(537347/1000000)), ((13137/100000),(109509/250000)), ((864439/1000000),1)]

def box0 : Box := [((31/251),(31657/55000)), ((31/251),(192239/500000)), ((307761/500000),(203537/250000)), ((308991/500000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((443301/500000),1), ((11753/31250),(31657/55000)), ((31/251),(31657/55000)), ((23343/44000),1)]
def cutGroup0 : List Cut := [⟨0,1,false,(192239/500000)⟩, ⟨0,2,true,(307761/500000)⟩, ⟨0,11,true,(11753/31250)⟩, ⟨1,3,true,(521049/1000000)⟩, ⟨1,10,true,(128911/200000)⟩, ⟨2,2,false,(203537/250000)⟩, ⟨2,3,true,(308991/500000)⟩, ⟨2,10,true,(443301/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(31657/55000)), ((31/251),(192239/500000)), ((307761/500000),(203537/250000)), ((308991/500000),(853519/1000000)), ((23343/55000),(839997/1000000)), ((23343/55000),(870201/1000000)), ((174059/1000000),(796159/1000000)), ((14107/100000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((443301/500000),1), ((11753/31250),(31657/55000)), ((31/251),(31657/55000)), ((162081/250000),1)]
def cutGroup1 : List Cut := [⟨3,3,false,(853519/1000000)⟩, ⟨4,4,false,(839997/1000000)⟩, ⟨5,13,true,(162081/250000)⟩, ⟨6,5,false,(870201/1000000)⟩, ⟨7,7,true,(14107/100000)⟩, ⟨8,6,false,(796159/1000000)⟩, ⟨9,6,true,(19449/125000)⟩, ⟨10,6,true,(174059/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(31657/55000)), ((31/251),(192239/500000)), ((307761/500000),(203537/250000)), ((308991/500000),(853519/1000000)), ((23343/55000),(839997/1000000)), ((23343/55000),(870201/1000000)), ((338317/1000000),(183441/250000)), ((14107/100000),(151657/200000)), ((333999/1000000),(405331/500000)), ((504201/1000000),(220/251)), ((443301/500000),1), ((11753/31250),(31657/55000)), ((31/251),(31657/55000)), ((162081/250000),1)]
def cutGroup2 : List Cut := [⟨11,7,false,(782091/1000000)⟩, ⟨12,9,true,(504201/1000000)⟩, ⟨13,8,false,(405331/500000)⟩, ⟨14,8,true,(4251/31250)⟩, ⟨15,8,true,(333999/1000000)⟩, ⟨16,6,true,(338317/1000000)⟩, ⟨17,6,false,(183441/250000)⟩, ⟨18,7,false,(151657/200000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(31657/55000)), ((31/251),(192239/500000)), ((307761/500000),(203537/250000)), ((308991/500000),(853519/1000000)), ((23343/55000),(839997/1000000)), ((23343/55000),(870201/1000000)), ((472109/1000000),(729897/1000000)), ((14107/100000),(338429/1000000)), ((426813/1000000),(405331/500000)), ((600033/1000000),(220/251)), ((443301/500000),1), ((11753/31250),(31657/55000)), ((31/251),(31657/55000)), ((162081/250000),1)]
def cutGroup3 : List Cut := [⟨19,6,true,(109647/250000)⟩, ⟨20,8,true,(426813/1000000)⟩, ⟨21,7,false,(743/1250)⟩, ⟨22,9,true,(600033/1000000)⟩, ⟨23,7,false,(475671/1000000)⟩, ⟨24,6,true,(472109/1000000)⟩, ⟨24,7,false,(338429/1000000)⟩, ⟨25,6,false,(729897/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(543081/1000000)), ((31/251),(362649/1000000)), ((307761/500000),(203537/250000)), ((308991/500000),(203537/250000)), ((308991/500000),(203537/250000)), ((308991/500000),(842577/1000000)), ((472109/1000000),(170759/250000)), ((14107/100000),(338429/1000000)), ((426813/1000000),(405331/500000)), ((600033/1000000),(220/251)), ((443301/500000),1), ((11753/31250),(31657/55000)), ((31/251),(31657/55000)), ((162081/250000),1)]
def cutGroup4 : List Cut := [⟨26,5,true,(308991/500000)⟩, ⟨27,4,false,(203537/250000)⟩, ⟨28,3,false,(203537/250000)⟩, ⟨28,4,true,(308991/500000)⟩, ⟨29,0,false,(543081/1000000)⟩, ⟨30,1,false,(362649/1000000)⟩, ⟨31,6,false,(170759/250000)⟩, ⟨32,5,false,(842577/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((134657/1000000),(543081/1000000)), ((13137/100000),(80533/250000)), ((308991/500000),(203537/250000)), ((308991/500000),(203537/250000)), ((308991/500000),(203537/250000)), ((308991/500000),(842577/1000000)), ((472109/1000000),(170759/250000)), ((14107/100000),(338429/1000000)), ((243541/500000),(405331/500000)), ((600033/1000000),(220/251)), ((443301/500000),1), ((11753/31250),(31657/55000)), ((13137/100000),(31657/55000)), ((379103/500000),1)]
def cutGroup5 : List Cut := [⟨32,13,true,(379103/500000)⟩, ⟨33,2,true,(308991/500000)⟩, ⟨34,8,true,(459809/1000000)⟩, ⟨35,8,true,(243541/500000)⟩, ⟨36,0,true,(134657/1000000)⟩, ⟨37,1,true,(13137/100000)⟩, ⟨38,12,true,(13137/100000)⟩, ⟨0,1,false,(80533/250000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((134657/1000000),(543081/1000000)), ((13137/100000),(80533/250000)), ((311693/500000),(383569/500000)), ((661707/1000000),(365583/500000)), ((308991/500000),(203537/250000)), ((308991/500000),(155387/200000)), ((472109/1000000),(170759/250000)), ((14107/100000),(338429/1000000)), ((243541/500000),(405331/500000)), ((600033/1000000),(220/251)), ((464741/500000),1), ((41477/100000),(567211/1000000)), ((13137/100000),(31657/55000)), ((379103/500000),1)]
def cutGroup6 : List Cut := [⟨0,2,true,(311693/500000)⟩, ⟨0,11,true,(41477/100000)⟩, ⟨2,2,false,(383569/500000)⟩, ⟨2,3,true,(661707/1000000)⟩, ⟨2,10,true,(464741/500000)⟩, ⟨2,11,false,(567211/1000000)⟩, ⟨3,3,false,(365583/500000)⟩, ⟨3,5,false,(155387/200000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((134657/1000000),(543081/1000000)), ((13137/100000),(80533/250000)), ((311693/500000),(383569/500000)), ((661707/1000000),(365583/500000)), ((308991/500000),(382991/500000)), ((308991/500000),(155273/200000)), ((472109/1000000),(170759/250000)), ((76623/500000),(338429/1000000)), ((243541/500000),(92307/125000)), ((600033/1000000),(426727/500000)), ((464741/500000),1), ((41477/100000),(537347/1000000)), ((13137/100000),(261269/500000)), ((411863/500000),1)]
def cutGroup7 : List Cut := [⟨4,4,false,(382991/500000)⟩, ⟨4,11,false,(537347/1000000)⟩, ⟨39,5,false,(155273/200000)⟩, ⟨5,13,true,(411863/500000)⟩, ⟨6,12,false,(261269/500000)⟩, ⟨7,7,true,(76623/500000)⟩, ⟨13,8,false,(92307/125000)⟩, ⟨40,9,false,(426727/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((134657/1000000),(543081/1000000)), ((13137/100000),(868/3125)), ((311693/500000),(383569/500000)), ((661707/1000000),(365583/500000)), ((308991/500000),(382991/500000)), ((308991/500000),(155273/200000)), ((110409/200000),(653019/1000000)), ((10419/62500),(3667/15625)), ((658909/1000000),(92307/125000)), ((46237/62500),(426727/500000)), ((464741/500000),1), ((41477/100000),(537347/1000000)), ((13137/100000),(261269/500000)), ((411863/500000),1)]
def cutGroup8 : List Cut := [⟨17,6,false,(653019/1000000)⟩, ⟨41,8,true,(658909/1000000)⟩, ⟨19,6,true,(239287/500000)⟩, ⟨42,7,true,(10419/62500)⟩, ⟨22,9,true,(46237/62500)⟩, ⟨24,1,false,(868/3125)⟩, ⟨24,6,true,(110409/200000)⟩, ⟨24,7,false,(3667/15625)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((134657/1000000),(514349/1000000)), ((13137/100000),(49581/200000)), ((331779/500000),(383569/500000)), ((661707/1000000),(365583/500000)), ((661707/1000000),(765287/1000000)), ((661707/1000000),(155273/200000)), ((110409/200000),(38157/62500)), ((10419/62500),(3667/15625)), ((658909/1000000),(92307/125000)), ((46237/62500),(426727/500000)), ((464741/500000),1), ((216667/500000),(537347/1000000)), ((13137/100000),(261269/500000)), ((411863/500000),1)]
def cutGroup9 : List Cut := [⟨24,11,true,(216667/500000)⟩, ⟨26,5,true,(661707/1000000)⟩, ⟨28,4,true,(661707/1000000)⟩, ⟨29,0,false,(514349/1000000)⟩, ⟨30,1,false,(49581/200000)⟩, ⟨31,2,true,(331779/500000)⟩, ⟨31,4,false,(765287/1000000)⟩, ⟨31,6,false,(38157/62500)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def cutGroup10 : List Cut := [⟨32,12,false,(109509/250000)⟩, ⟨32,13,true,(864439/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state68, e.Holds (areaVars W)) :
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
  exact hbox

theorem coordinate_false (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state68, e.Holds (areaVars W)) : False := by
  have hbox := coordinate_bounds p hs hb
  have hf := coordinateFactors_hold p hs hb
  exact factor43.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor43 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 4)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBPR : OrientHolds true (Bracket.eval W (2,6,8)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : False := by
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
  exact coordinate_false p hs hstate68

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_EF.Rpmppp
