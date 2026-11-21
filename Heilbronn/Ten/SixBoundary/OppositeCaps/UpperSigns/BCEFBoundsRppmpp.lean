module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCEF
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors

/-! The scalar contradiction of the BC/EF route BoundsRppmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_EF.BoundsRppmpp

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

def facts : List SFact := [Bracket.fact (1,8,7) true, Bracket.fact (2,4,6) false, Bracket.fact (7,9,4) false, Bracket.fact (6,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (7,9,2) true, Bracket.fact (7,9,0) true, Bracket.fact (6,9,2) true, Bracket.fact (6,9,0) true, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (7,2,1) false, Bracket.fact (6,2,1) false, Bracket.fact (7,0,3) true, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (5,6,8) true, Bracket.fact (7,0,5) false, Bracket.fact (2,7,4) false, Bracket.fact (6,0,5) false, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 4)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, base_holds p hc⟩⟩⟩⟩⟩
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
  have hf3 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    have hout : ¬ InTriangle (W 8) (W 6) (W 5) (W 0) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hP 3)) (p.vertex_edge_nonneg 3 5) (p.vertex_edge_nonneg 3 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 5 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,8)) (sg := true) ht3 (by decide)) (Bracket.read_sound (b := (0,6,8)) (sg := true) ht3 (by decide))
    apply Bracket.fact_intro (5,6,8) true
    change 0 < sarea (W 5) (W 6) (W 8)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb4 := (Bracket.fact (5,6,8) true) :: tb3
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
  have hf5 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    have hout : ¬ InTriangle (W 8) (W 6) (W 1) (W 0) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hP 3)) (p.vertex_edge_nonneg 3 7) (p.vertex_edge_nonneg 3 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 1 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (1,0,8)) (sg := true) ht5 (by decide)) (Bracket.read_sound (b := (0,6,8)) (sg := true) ht5 (by decide))
    apply Bracket.fact_intro (1,6,8) true
    change 0 < sarea (W 1) (W 6) (W 8)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb6 := (Bracket.fact (1,6,8) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (7,0,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 0) (W 7) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 2 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 2).le) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 7 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,1,3)) (sg := true) ht6 (by decide)) (Bracket.read_sound (b := (1,0,3)) (sg := true) ht6 (by decide))
    apply Bracket.fact_intro (7,0,3) true
    change 0 < sarea (W 7) (W 0) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb7 := (Bracket.fact (7,0,3) true) :: tb6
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
  have hf9 : SFact.Holds W (Bracket.fact (7,8,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        ((hQ 0)) (p.vertex_edge_nonneg 0 3) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,0)) (sg := true) ht9 (by decide)) (Bracket.read_sound (b := (4,7,0)) (sg := true) ht9 (by decide))
    apply Bracket.fact_intro (7,8,0) false
    exact h
  let tb10 := (Bracket.fact (7,8,0) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (7,8,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hQ 1)) (p.vertex_edge_nonneg 1 3) (p.vertex_edge_nonneg 1 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,2)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (4,7,2)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (7,8,2) false
    exact h
  let tb11 := (Bracket.fact (7,8,2) false) :: tb10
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
  have hf15 : SFact.Holds W (Bracket.fact (6,9,8) false) := by
    have hout : ¬ InTriangle (W 8) (W 6) (W 9) (W 1) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hP 3)) (p.vertex_edge_nonneg 3 6) (p.vertex_edge_nonneg 3 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,8)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (1,6,8)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (6,9,8) false
    exact h
  let tb16 := (Bracket.fact (6,9,8) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (6,9,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 6) (W 9) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        ((hP 4)) (p.vertex_edge_nonneg 4 6) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,4)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (1,6,4)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (6,9,4) false
    exact h
  let tb17 := (Bracket.fact (6,9,4) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (7,9,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 7) (W 9) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        ((hQ 4)) (p.vertex_edge_nonneg 4 6) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 9 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,4)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (1,7,4)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (7,9,4) false
    exact h
  let tb18 := (Bracket.fact (7,9,4) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (2,4,6) false) := by
    have hp : InTriangle (W 7) (W 2) (W 4) (W 5) := ⟨Bracket.read_sound (b := (2,4,7)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (4,5,7)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (5,2,7)) (sg := true) ht18 (by decide)⟩
    have hout : ¬ InTriangle (W 6) (W 2) (W 4) (W 5) := by
      intro hq
      have hc := p.two_triangle_cost (i := 1) (j := 4) (k := 5) (by decide) (by decide) (by decide) hq hp
      have hcap := p.long_triangle_caps.2.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (5,2,6)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (2,4,6) false
    exact h
  let tb19 := (Bracket.fact (2,4,6) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (1,8,7) true) := by
    have hp : InTriangle (W 6) (W 8) (W 1) (W 3) := ⟨Bracket.read_sound (b := (8,1,6)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (1,3,6)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (3,8,6)) (sg := true) ht19 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 8) (W 1) (W 3) := by
      intro hq
      have hc := p.two_triangle_cost (i := 3) (j := 7) (k := 2) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.1
      rw [sarea_cycle (V 2) (V 3) (V 7)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 1 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (1,3,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (3,8,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (1,8,7) true
    change 0 < sarea (W 1) (W 8) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb20 := (Bracket.fact (1,8,7) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨areaIndex (3,1,8), false, (69/100)⟩, ⟨areaIndex (3,4,1), false, (220/251)⟩, ⟨areaIndex (3,4,5), false, (31657/55000)⟩, ⟨areaIndex (2,4,1), false, (220/251)⟩, ⟨areaIndex (2,3,4), false, (41580/63001)⟩, ⟨areaIndex (0,4,1), false, (189/251)⟩, ⟨areaIndex (0,4,5), false, (69/100)⟩, ⟨areaIndex (0,3,8), false, (31657/55000)⟩, ⟨areaIndex (0,3,4), false, (2908323117/3465055000)⟩, ⟨areaIndex (1,7,8), true, (93/1000)⟩, ⟨areaIndex (5,6,7), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (4,7,8), true, (93/1000)⟩, ⟨areaIndex (4,1,9), true, (93/1000)⟩, ⟨areaIndex (4,1,8), true, (279/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,1), true, (31/251)⟩, ⟨areaIndex (3,6,8), true, (93/1000)⟩, ⟨areaIndex (3,6,7), true, (93/1000)⟩, ⟨areaIndex (3,1,7), true, (279/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,7), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (347/500)⟩, ⟨areaIndex (2,5,1), true, (190743992899/759275000000)⟩, ⟨areaIndex (2,4,7), true, (93/1000)⟩, ⟨areaIndex (2,4,6), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (23343/55000)⟩, ⟨areaIndex (2,4,5), true, (279/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (2,3,4), true, (279/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,1,6), true, (93/1000)⟩, ⟨areaIndex (0,4,7), true, (93/1000)⟩, ⟨areaIndex (0,4,1), true, (279/1000)⟩, ⟨areaIndex (0,4,5), true, (279/1000)⟩, ⟨areaIndex (0,3,8), true, (279/1000)⟩, ⟨areaIndex (0,3,7), true, (279/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,1), true, (93/1000)⟩, ⟨areaIndex (0,3,5), true, (23343/55000)⟩, ⟨areaIndex (0,2,7), true, (93/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,5), true, (556731883/3465055000)⟩, ⟨areaIndex (0,2,4), true, (556731883/3465055000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds (p.upper_in_radial_octagon 0 p.upperP) (p.upper_in_radial_octagon 1 p.upperQ)
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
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
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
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
    cap_seed hs (0,3,8) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((31657/55000))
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
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (190743992899/759275000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-190743992899/759275000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨3,0,2,4,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,0,4,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨4,0,3,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [(rel.index facts false).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨7,0,3,4,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C6

namespace C7
def rel : Relation := Relation.six 0 6 3 4 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C7

namespace C8
def rel : Relation := Relation.six 2 4 3 1 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C8

namespace C9
def rel : Relation := Relation.six 2 6 0 3 4 1
def clause : Clause := [(rel.index facts true).getD []]
end C9

namespace C10
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C10

namespace C11
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C11

namespace C12
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C12

namespace C13
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C13

namespace C14
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C14

namespace C15
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C15

namespace C16
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C16

namespace C17
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C17

namespace C18
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C18

namespace C19
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [(rel.index facts false).getD []]
end C22

namespace C23
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def rel : Relation := Relation.six 4 1 0 5 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.six 4 1 2 5 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def rel : Relation := Relation.six 5 6 0 4 1 7
def clause : Clause := [(rel.index facts false).getD []]
end C27

namespace C28
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C30

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel false (by decide) (by decide +kernel),
    equation_clause hs C2.rel true (by decide) (by decide +kernel),
    equation_clause hs C3.rel true (by decide) (by decide +kernel),
    equation_clause hs C4.rel false (by decide) (by decide +kernel),
    equation_clause hs C5.rel false (by decide) (by decide +kernel),
    equation_clause hs C6.rel false (by decide) (by decide +kernel),
    equation_clause hs C7.rel false (by decide) (by decide +kernel),
    equation_clause hs C8.rel true (by decide) (by decide +kernel),
    equation_clause hs C9.rel true (by decide) (by decide +kernel),
    equation_clause hs C10.rel true (by decide) (by decide +kernel),
    equation_clause hs C11.rel true (by decide) (by decide +kernel),
    equation_clause hs C12.rel true (by decide) (by decide +kernel),
    equation_clause hs C13.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C15.terms (by simpa [C15.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C16.terms (by
      have h := p.upper_area.1
      norm_num [C16.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    equation_clause hs C17.rel true (by decide) (by decide +kernel),
    equation_clause hs C18.rel true (by decide) (by decide +kernel),
    equation_clause hs C19.rel true (by decide) (by decide +kernel),
    equation_clause hs C20.rel true (by decide) (by decide +kernel),
    equation_clause hs C21.rel true (by decide) (by decide +kernel),
    equation_clause hs C22.rel false (by decide) (by decide +kernel),
    equation_clause hs C23.rel true (by decide) (by decide +kernel),
    equation_clause hs C24.rel true (by decide) (by decide +kernel),
    equation_clause hs C25.rel true (by decide) (by decide +kernel),
    equation_clause hs C26.rel true (by decide) (by decide +kernel),
    equation_clause hs C27.rel false (by decide) (by decide +kernel),
    equation_clause hs C28.rel true (by decide) (by decide +kernel),
    equation_clause hs C29.rel true (by decide) (by decide +kernel),
    equation_clause hs C30.rel true (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [1, 20, 15], ⟨areaIndex (3,4,7), false, (100899/200000)⟩⟩, ⟨.polynomial 0, [2, 25, 16], ⟨areaIndex (3,1,7), false, (138099/200000)⟩⟩, ⟨.polynomial 1, [50, 27, 43, 34, 10], ⟨areaIndex (2,3,1), true, (107811/1000000)⟩⟩, ⟨.polynomial 2, [44, 26, 41, 28, 3], ⟨areaIndex (0,3,4), true, (9161/31250)⟩⟩, ⟨.polynomial 3, [29, 23, 28, 25, 2], ⟨areaIndex (3,4,6), true, (105997/1000000)⟩⟩, ⟨.polynomial 4, [1, 20, 40, 30, 10], ⟨areaIndex (3,4,7), true, (121921/1000000)⟩⟩, ⟨.polynomial 5, [51, 31, 42, 3, 9], ⟨areaIndex (0,3,1), true, (53977/500000)⟩⟩, ⟨.polynomial 6, [46, 22, 42, 27, 6], ⟨areaIndex (0,1,7), true, (102863/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (0,1,7), true, (102863/1000000)⟩, ⟨areaIndex (0,3,1), true, (53977/500000)⟩, ⟨areaIndex (3,4,7), true, (121921/1000000)⟩, ⟨areaIndex (3,4,6), true, (105997/1000000)⟩, ⟨areaIndex (0,3,4), true, (9161/31250)⟩, ⟨areaIndex (2,3,1), true, (107811/1000000)⟩, ⟨areaIndex (3,1,7), false, (138099/200000)⟩, ⟨areaIndex (3,4,7), false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [33, 41, 22, 48, 31, 42, 8], ⟨areaIndex (0,4,6), true, (71839/500000)⟩⟩, ⟨.polynomial 8, [30, 36, 28, 38, 29, 37, 13], ⟨areaIndex (1,6,7), true, (3507/31250)⟩⟩, ⟨.polynomial 9, [35, 54, 46, 41, 3, 38, 18], ⟨areaIndex (2,1,6), true, (29943/250000)⟩⟩, ⟨.polynomial 10, [51, 2, 6], ⟨areaIndex (0,3,4), true, (13707/40000)⟩⟩, ⟨.polynomial 11, [47, 4, 27], ⟨areaIndex (0,4,1), true, (288863/1000000)⟩⟩, ⟨.polynomial 12, [44, 41, 8], ⟨areaIndex (2,3,4), true, (291997/1000000)⟩⟩, ⟨.polynomial 13, [35, 33, 4], ⟨areaIndex (3,1,7), true, (18639/62500)⟩⟩, ⟨.polynomial 14, [2, 21], ⟨areaIndex (0,5,1), true, (23507/250000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (0,5,1), true, (23507/250000)⟩, ⟨areaIndex (3,1,7), true, (18639/62500)⟩, ⟨areaIndex (2,3,4), true, (291997/1000000)⟩, ⟨areaIndex (0,4,1), true, (288863/1000000)⟩, ⟨areaIndex (0,3,4), true, (13707/40000)⟩, ⟨areaIndex (2,1,6), true, (29943/250000)⟩, ⟨areaIndex (1,6,7), true, (3507/31250)⟩, ⟨areaIndex (0,4,6), true, (71839/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [2], ⟨areaIndex (2,3,1), true, (291997/1000000)⟩⟩, ⟨.polynomial 16, [42], ⟨areaIndex (4,5,1), false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [25, 36, 51, 58, 5, 43, 32], ⟨areaIndex (4,1,6), true, (347647/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [26, 37, 52, 59, 54, 13, 31], ⟨areaIndex (4,6,7), true, (12209/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [27, 38, 53, 60, 12, 5, 29], ⟨areaIndex (1,6,7), true, (15969/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [26, 36, 13, 56, 65, 49, 10], ⟨areaIndex (2,6,7), true, (48153/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [27, 37, 14, 57, 10, 47], ⟨areaIndex (3,4,7), true, (128037/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,1, false⟩, [28, 38, 15, 58, 16, 24], ⟨areaIndex (3,1,7), false, (646653/1000000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (3,1,7), false, (646653/1000000)⟩, ⟨areaIndex (3,4,7), true, (128037/1000000)⟩, ⟨areaIndex (2,6,7), true, (48153/500000)⟩, ⟨areaIndex (1,6,7), true, (15969/125000)⟩, ⟨areaIndex (4,6,7), true, (12209/125000)⟩, ⟨areaIndex (4,1,6), true, (347647/1000000)⟩, ⟨areaIndex (4,5,1), false, (153/500)⟩, ⟨areaIndex (2,3,1), true, (291997/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [28, 19, 52, 55, 70, 66, 61], ⟨areaIndex (0,5,6), true, (214509/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [29, 20, 53, 56, 70, 18, 12], ⟨areaIndex (0,1,6), true, (61353/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [30, 21, 54, 57, 69, 65, 61], ⟨areaIndex (0,6,7), true, (119209/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [31, 22, 55, 58, 53, 49, 44], ⟨areaIndex (5,1,6), true, (186419/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [29, 9, 49, 23, 76, 75, 73], ⟨areaIndex (0,2,6), true, (5009/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [30, 10, 50, 24, 31, 11], ⟨areaIndex (4,5,6), false, (481909/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [6, 9, 49, 51, 55, 7], ⟨areaIndex (3,4,6), true, (118223/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,2, false⟩, [1, 41, 11, 47, 78, 77, 2], ⟨areaIndex (0,2,7), true, (124113/1000000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (0,2,7), true, (124113/1000000)⟩, ⟨areaIndex (3,4,6), true, (118223/1000000)⟩, ⟨areaIndex (4,5,6), false, (481909/1000000)⟩, ⟨areaIndex (0,2,6), true, (5009/50000)⟩, ⟨areaIndex (5,1,6), true, (186419/1000000)⟩, ⟨areaIndex (0,6,7), true, (119209/1000000)⟩, ⟨areaIndex (0,1,6), true, (61353/500000)⟩, ⟨areaIndex (0,5,6), true, (214509/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [2, 42, 12, 48, 19, 16, 6], ⟨areaIndex (0,1,7), true, (68581/500000)⟩⟩, ⟨.polynomial 17, [73, 24, 2], ⟨areaIndex (0,3,4), true, (354901/1000000)⟩⟩, ⟨.polynomial 18, [74, 7, 53], ⟨areaIndex (0,3,7), true, (305209/1000000)⟩⟩, ⟨.polynomial 19, [70, 2, 50], ⟨areaIndex (0,4,1), true, (161581/500000)⟩⟩, ⟨.polynomial 20, [67, 64, 5], ⟨areaIndex (2,3,4), true, (304223/1000000)⟩⟩, ⟨.polynomial 21, [38, 6, 58], ⟨areaIndex (4,1,6), false, (83159/125000)⟩⟩, ⟨.polynomial 22, [59, 57, 17], ⟨areaIndex (3,1,7), true, (39219/125000)⟩⟩, ⟨.polynomial 23, [55, 19, 49], ⟨areaIndex (4,5,6), true, (35459/125000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (4,5,6), true, (35459/125000)⟩, ⟨areaIndex (3,1,7), true, (39219/125000)⟩, ⟨areaIndex (4,1,6), false, (83159/125000)⟩, ⟨areaIndex (2,3,4), true, (304223/1000000)⟩, ⟨areaIndex (0,4,1), true, (161581/500000)⟩, ⟨areaIndex (0,3,7), true, (305209/1000000)⟩, ⟨areaIndex (0,3,4), true, (354901/1000000)⟩, ⟨areaIndex (0,1,7), true, (68581/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 4, [6, 55, 75, 65, 45], ⟨areaIndex (3,4,7), true, (129547/1000000)⟩⟩, ⟨.polynomial 5, [86, 66, 5, 24, 44], ⟨areaIndex (0,3,1), true, (36259/200000)⟩⟩, ⟨.polynomial 7, [67, 75, 56, 82, 65, 16, 42], ⟨areaIndex (0,4,6), true, (73841/500000)⟩⟩, ⟨.polynomial 24, [73, 64, 3, 26, 71, 65, 44], ⟨areaIndex (2,5,6), true, (84569/500000)⟩⟩, ⟨.polynomial 25, [19, 59, 54, 8, 17, 61, 6], ⟨areaIndex (0,5,7), true, (97293/1000000)⟩⟩, ⟨.polynomial 26, [1, 60, 55, 74, 23, 62, 7], ⟨areaIndex (2,5,7), true, (100853/1000000)⟩⟩, ⟨.polynomial 27, [10, 56, 61, 21, 81, 18, 16], ⟨areaIndex (0,1,7), true, (17467/125000)⟩⟩, ⟨.polynomial 10, [87, 4, 16], ⟨areaIndex (0,3,4), true, (71781/200000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (0,3,4), true, (71781/200000)⟩, ⟨areaIndex (0,1,7), true, (17467/125000)⟩, ⟨areaIndex (2,5,7), true, (100853/1000000)⟩, ⟨areaIndex (0,5,7), true, (97293/1000000)⟩, ⟨areaIndex (2,5,6), true, (84569/500000)⟩, ⟨areaIndex (0,4,6), true, (73841/500000)⟩, ⟨areaIndex (0,3,1), true, (36259/200000)⟩, ⟨areaIndex (3,4,7), true, (129547/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 28, [83, 3, 64], ⟨areaIndex (0,4,5), true, (283293/1000000)⟩⟩, ⟨.polynomial 11, [84, 2, 64], ⟨areaIndex (0,4,1), true, (40717/125000)⟩⟩, ⟨.polynomial 29, [77, 4, 66], ⟨areaIndex (2,4,5), true, (286853/1000000)⟩⟩, ⟨.polynomial 14, [1, 57], ⟨areaIndex (0,5,1), true, (106031/1000000)⟩⟩, ⟨.polynomial 15, [15], ⟨areaIndex (2,3,1), true, (304223/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [60, 71, 86, 93, 3, 78, 67], ⟨areaIndex (4,1,6), true, (70721/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [61, 72, 87, 94, 89, 13, 66], ⟨areaIndex (4,6,7), true, (19781/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [62, 73, 88, 95, 8, 16, 64], ⟨areaIndex (1,6,7), true, (136219/1000000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (1,6,7), true, (136219/1000000)⟩, ⟨areaIndex (4,6,7), true, (19781/200000)⟩, ⟨areaIndex (4,1,6), true, (70721/200000)⟩, ⟨areaIndex (2,3,1), true, (304223/1000000)⟩, ⟨areaIndex (0,5,1), true, (106031/1000000)⟩, ⟨areaIndex (2,4,5), true, (286853/1000000)⟩, ⟨areaIndex (0,4,1), true, (40717/125000)⟩, ⟨areaIndex (0,4,5), true, (283293/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [62, 72, 11, 91, 27, 84, 12], ⟨areaIndex (2,6,7), true, (104229/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [62, 72, 10, 92, 9, 82], ⟨areaIndex (3,4,7), true, (65021/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,1, false⟩, [63, 73, 11, 93, 16, 59], ⟨areaIndex (3,1,7), false, (127519/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [63, 28, 87, 90, 105, 101, 10], ⟨areaIndex (0,5,6), true, (107557/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [64, 29, 88, 91, 105, 18, 10], ⟨areaIndex (0,1,6), true, (34559/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [65, 30, 89, 92, 29, 26, 96], ⟨areaIndex (0,6,7), true, (5139/40000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [63, 8, 83, 31, 64, 44], ⟨areaIndex (4,5,6), false, (478149/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [4, 7, 82, 84, 88, 5], ⟨areaIndex (3,4,6), true, (24039/200000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (3,4,6), true, (24039/200000)⟩, ⟨areaIndex (4,5,6), false, (478149/1000000)⟩, ⟨areaIndex (0,6,7), true, (5139/40000)⟩, ⟨areaIndex (0,1,6), true, (34559/250000)⟩, ⟨areaIndex (0,5,6), true, (107557/500000)⟩, ⟨areaIndex (3,1,7), false, (127519/200000)⟩, ⟨areaIndex (3,4,7), true, (65021/500000)⟩, ⟨areaIndex (2,6,7), true, (104229/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 0,2, false⟩, [1, 74, 9, 80, 111, 110, 35], ⟨areaIndex (0,2,7), true, (124457/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [2, 75, 10, 81, 15, 13, 4], ⟨areaIndex (0,1,7), true, (155027/1000000)⟩⟩, ⟨.polynomial 17, [106, 23, 2], ⟨areaIndex (0,3,4), true, (360877/1000000)⟩⟩, ⟨.polynomial 18, [107, 5, 86], ⟨areaIndex (0,3,7), true, (12579/40000)⟩⟩, ⟨.polynomial 19, [103, 2, 83], ⟨areaIndex (0,4,1), true, (341027/1000000)⟩⟩, ⟨.polynomial 20, [100, 97, 5], ⟨areaIndex (2,3,4), true, (61239/200000)⟩⟩, ⟨.polynomial 21, [71, 6, 91], ⟨areaIndex (4,1,6), false, (6633/10000)⟩⟩, ⟨.polynomial 22, [92, 90, 15], ⟨areaIndex (3,1,7), true, (322219/1000000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (3,1,7), true, (322219/1000000)⟩, ⟨areaIndex (4,1,6), false, (6633/10000)⟩, ⟨areaIndex (2,3,4), true, (61239/200000)⟩, ⟨areaIndex (0,4,1), true, (341027/1000000)⟩, ⟨areaIndex (0,3,7), true, (12579/40000)⟩, ⟨areaIndex (0,3,4), true, (360877/1000000)⟩, ⟨areaIndex (0,1,7), true, (155027/1000000)⟩, ⟨areaIndex (0,2,7), true, (124457/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 23, [88, 17, 82], ⟨areaIndex (4,5,6), true, (56981/200000)⟩⟩, ⟨.polynomial 4, [6, 88, 108, 98, 78], ⟨areaIndex (3,4,7), true, (26057/200000)⟩⟩, ⟨.polynomial 5, [119, 99, 5, 21, 77], ⟨areaIndex (0,3,1), true, (192003/1000000)⟩⟩, ⟨.polynomial 7, [100, 108, 89, 115, 98, 14, 75], ⟨areaIndex (0,4,6), true, (5991/40000)⟩⟩, ⟨.polynomial 24, [25, 97, 3, 23, 104, 98, 77], ⟨areaIndex (2,5,6), true, (174357/1000000)⟩⟩, ⟨.polynomial 25, [17, 92, 87, 8, 15, 94, 6], ⟨areaIndex (0,5,7), true, (101897/1000000)⟩⟩, ⟨.polynomial 26, [1, 93, 88, 107, 21, 95, 7], ⟨areaIndex (2,5,7), true, (323/3125)⟩⟩, ⟨.polynomial 10, [119, 3, 15], ⟨areaIndex (0,3,4), true, (36297/100000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (0,3,4), true, (36297/100000)⟩, ⟨areaIndex (2,5,7), true, (323/3125)⟩, ⟨areaIndex (0,5,7), true, (101897/1000000)⟩, ⟨areaIndex (2,5,6), true, (174357/1000000)⟩, ⟨areaIndex (0,4,6), true, (5991/40000)⟩, ⟨areaIndex (0,3,1), true, (192003/1000000)⟩, ⟨areaIndex (3,4,7), true, (26057/200000)⟩, ⟨areaIndex (4,5,6), true, (56981/200000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 28, [115, 2, 96], ⟨areaIndex (0,4,5), true, (287897/1000000)⟩⟩, ⟨.polynomial 29, [108, 2, 97], ⟨areaIndex (2,4,5), true, (3617/12500)⟩⟩, ⟨.polynomial 14, [13, 88], ⟨areaIndex (0,5,1), true, (3469/31250)⟩⟩, ⟨.polynomial 15, [13], ⟨areaIndex (2,3,1), true, (61239/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [91, 102, 117, 124, 15, 109, 98], ⟨areaIndex (4,1,6), true, (14243/40000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [92, 103, 118, 125, 120, 11, 97], ⟨areaIndex (4,6,7), true, (6189/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [93, 104, 119, 126, 20, 14, 95], ⟨areaIndex (1,6,7), true, (70029/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [93, 103, 9, 122, 58, 115, 10], ⟨areaIndex (2,6,7), true, (104933/1000000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (2,6,7), true, (104933/1000000)⟩, ⟨areaIndex (1,6,7), true, (70029/500000)⟩, ⟨areaIndex (4,6,7), true, (6189/62500)⟩, ⟨areaIndex (4,1,6), true, (14243/40000)⟩, ⟨areaIndex (2,3,1), true, (61239/200000)⟩, ⟨areaIndex (0,5,1), true, (3469/31250)⟩, ⟨areaIndex (2,4,5), true, (3617/12500)⟩, ⟨areaIndex (0,4,5), true, (287897/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [93, 103, 22, 123, 8, 113], ⟨areaIndex (3,4,7), true, (8159/62500)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,1, false⟩, [94, 104, 23, 124, 14, 90], ⟨areaIndex (3,1,7), false, (636273/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [94, 26, 118, 121, 136, 132, 9], ⟨areaIndex (0,5,6), true, (215763/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [95, 27, 119, 122, 136, 16, 22], ⟨areaIndex (0,1,6), true, (1419/10000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [96, 28, 120, 123, 27, 24, 127], ⟨areaIndex (0,6,7), true, (129937/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [94, 8, 114, 29, 95, 75], ⟨areaIndex (4,5,6), false, (238771/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [4, 7, 113, 115, 119, 5], ⟨areaIndex (3,4,6), true, (60259/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,2, false⟩, [1, 105, 9, 111, 142, 141, 66], ⟨areaIndex (0,2,7), true, (124503/1000000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (0,2,7), true, (124503/1000000)⟩, ⟨areaIndex (3,4,6), true, (60259/500000)⟩, ⟨areaIndex (4,5,6), false, (238771/500000)⟩, ⟨areaIndex (0,6,7), true, (129937/1000000)⟩, ⟨areaIndex (0,1,6), true, (1419/10000)⟩, ⟨areaIndex (0,5,6), true, (215763/1000000)⟩, ⟨areaIndex (3,1,7), false, (636273/1000000)⟩, ⟨areaIndex (3,4,7), true, (8159/62500)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [2, 106, 10, 112, 27, 13, 4], ⟨areaIndex (0,1,7), true, (161819/1000000)⟩⟩, ⟨.polynomial 17, [137, 21, 2], ⟨areaIndex (0,3,4), true, (363293/1000000)⟩⟩, ⟨.polynomial 18, [138, 5, 117], ⟨areaIndex (0,3,7), true, (315937/1000000)⟩⟩, ⟨.polynomial 19, [134, 2, 114], ⟨areaIndex (0,4,1), true, (347819/1000000)⟩⟩, ⟨.polynomial 20, [131, 128, 5], ⟨areaIndex (2,3,4), true, (153259/500000)⟩⟩, ⟨.polynomial 21, [102, 6, 122], ⟨areaIndex (4,1,6), false, (662977/1000000)⟩⟩, ⟨.polynomial 22, [123, 121, 15], ⟨areaIndex (3,1,7), true, (163029/500000)⟩⟩, ⟨.polynomial 23, [119, 17, 113], ⟨areaIndex (4,5,6), true, (8907/31250)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (4,5,6), true, (8907/31250)⟩, ⟨areaIndex (3,1,7), true, (163029/500000)⟩, ⟨areaIndex (4,1,6), false, (662977/1000000)⟩, ⟨areaIndex (2,3,4), true, (153259/500000)⟩, ⟨areaIndex (0,4,1), true, (347819/1000000)⟩, ⟨areaIndex (0,3,7), true, (315937/1000000)⟩, ⟨areaIndex (0,3,4), true, (363293/1000000)⟩, ⟨areaIndex (0,1,7), true, (161819/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 4, [6, 119, 139, 129, 109], ⟨areaIndex (3,4,7), true, (16323/125000)⟩⟩, ⟨.polynomial 5, [150, 130, 5, 21, 108], ⟨areaIndex (0,3,1), true, (195143/1000000)⟩⟩, ⟨.polynomial 7, [131, 139, 120, 146, 129, 14, 106], ⟨areaIndex (0,4,6), true, (150269/1000000)⟩⟩, ⟨.polynomial 24, [25, 128, 3, 23, 135, 129, 108], ⟨areaIndex (2,5,6), true, (35061/200000)⟩⟩, ⟨.polynomial 25, [17, 123, 118, 8, 15, 125, 6], ⟨areaIndex (0,5,7), true, (103263/1000000)⟩⟩, ⟨.polynomial 26, [1, 124, 119, 138, 21, 126, 7], ⟨areaIndex (2,5,7), true, (51837/500000)⟩⟩, ⟨.polynomial 10, [150, 3, 15], ⟨areaIndex (0,3,4), true, (363787/1000000)⟩⟩, ⟨.polynomial 28, [146, 2, 127], ⟨areaIndex (0,4,5), true, (289263/1000000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (0,4,5), true, (289263/1000000)⟩, ⟨areaIndex (0,3,4), true, (363787/1000000)⟩, ⟨areaIndex (2,5,7), true, (51837/500000)⟩, ⟨areaIndex (0,5,7), true, (103263/1000000)⟩, ⟨areaIndex (2,5,6), true, (35061/200000)⟩, ⟨areaIndex (0,4,6), true, (150269/1000000)⟩, ⟨areaIndex (0,3,1), true, (195143/1000000)⟩, ⟨areaIndex (3,4,7), true, (16323/125000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 29, [139, 2, 128], ⟨areaIndex (2,4,5), true, (144837/500000)⟩⟩, ⟨.polynomial 14, [13, 119], ⟨areaIndex (0,5,1), true, (113219/1000000)⟩⟩, ⟨.polynomial 15, [13], ⟨areaIndex (2,3,1), true, (153259/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [122, 133, 148, 155, 15, 140, 129], ⟨areaIndex (4,1,6), true, (357173/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [123, 134, 149, 156, 151, 11, 128], ⟨areaIndex (4,6,7), true, (1548/15625)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [124, 135, 150, 157, 20, 14, 126], ⟨areaIndex (1,6,7), true, (5671/40000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [124, 134, 9, 153, 89, 146, 10], ⟨areaIndex (2,6,7), true, (105061/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [124, 134, 22, 154, 8, 144], ⟨areaIndex (3,4,7), true, (26129/200000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (3,4,7), true, (26129/200000)⟩, ⟨areaIndex (2,6,7), true, (105061/1000000)⟩, ⟨areaIndex (1,6,7), true, (5671/40000)⟩, ⟨areaIndex (4,6,7), true, (1548/15625)⟩, ⟨areaIndex (4,1,6), true, (357173/1000000)⟩, ⟨areaIndex (2,3,1), true, (153259/500000)⟩, ⟨areaIndex (0,5,1), true, (113219/1000000)⟩, ⟨areaIndex (2,4,5), true, (144837/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 3,1, false⟩, [125, 135, 23, 155, 14, 121], ⟨areaIndex (3,1,7), false, (127177/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [125, 26, 149, 152, 167, 163, 9], ⟨areaIndex (0,5,6), true, (43191/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [126, 27, 150, 153, 167, 16, 22], ⟨areaIndex (0,1,6), true, (143299/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [127, 28, 151, 154, 27, 24, 158], ⟨areaIndex (0,6,7), true, (65083/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [125, 8, 145, 29, 126, 106], ⟨areaIndex (4,5,6), false, (477443/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [4, 7, 144, 146, 150, 5], ⟨areaIndex (3,4,6), true, (60303/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,2, false⟩, [1, 136, 9, 142, 173, 172, 97], ⟨areaIndex (0,2,7), true, (62257/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [2, 137, 10, 143, 27, 13, 4], ⟨areaIndex (0,1,7), true, (6591/40000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (0,1,7), true, (6591/40000)⟩, ⟨areaIndex (0,2,7), true, (62257/500000)⟩, ⟨areaIndex (3,4,6), true, (60303/500000)⟩, ⟨areaIndex (4,5,6), false, (477443/1000000)⟩, ⟨areaIndex (0,6,7), true, (65083/500000)⟩, ⟨areaIndex (0,1,6), true, (143299/1000000)⟩, ⟨areaIndex (0,5,6), true, (43191/200000)⟩, ⟨areaIndex (3,1,7), false, (127177/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 17, [168, 21, 2], ⟨areaIndex (0,3,4), true, (2911/8000)⟩⟩, ⟨.polynomial 18, [169, 5, 148], ⟨areaIndex (0,3,7), true, (158083/500000)⟩⟩, ⟨.polynomial 19, [165, 2, 145], ⟨areaIndex (0,4,1), true, (14031/40000)⟩⟩, ⟨.polynomial 20, [162, 159, 5], ⟨areaIndex (2,3,4), true, (153303/500000)⟩⟩, ⟨.polynomial 21, [133, 6, 153], ⟨areaIndex (4,1,6), false, (662889/1000000)⟩⟩, ⟨.polynomial 22, [154, 152, 15], ⟨areaIndex (3,1,7), true, (13111/40000)⟩⟩, ⟨.polynomial 23, [150, 17, 144], ⟨areaIndex (4,5,6), true, (17817/62500)⟩⟩, ⟨.polynomial 4, [6, 150, 170, 160, 140], ⟨areaIndex (3,4,7), true, (26131/200000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (3,4,7), true, (26131/200000)⟩, ⟨areaIndex (4,5,6), true, (17817/62500)⟩, ⟨areaIndex (3,1,7), true, (13111/40000)⟩, ⟨areaIndex (4,1,6), false, (662889/1000000)⟩, ⟨areaIndex (2,3,4), true, (153303/500000)⟩, ⟨areaIndex (0,4,1), true, (14031/40000)⟩, ⟨areaIndex (0,3,7), true, (158083/500000)⟩, ⟨areaIndex (0,3,4), true, (2911/8000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 5, [181, 161, 5, 21, 139], ⟨areaIndex (0,3,1), true, (39261/200000)⟩⟩, ⟨.polynomial 7, [162, 170, 151, 177, 160, 14, 137], ⟨areaIndex (0,4,6), true, (150457/1000000)⟩⟩, ⟨.polynomial 24, [25, 159, 3, 23, 166, 160, 139], ⟨areaIndex (2,5,6), true, (8773/50000)⟩⟩, ⟨.polynomial 25, [17, 154, 149, 8, 15, 156, 6], ⟨areaIndex (0,5,7), true, (103761/1000000)⟩⟩, ⟨.polynomial 26, [1, 155, 150, 169, 21, 157, 7], ⟨areaIndex (2,5,7), true, (51867/500000)⟩⟩, ⟨.polynomial 10, [181, 3, 15], ⟨areaIndex (0,3,4), true, (364063/1000000)⟩⟩, ⟨.polynomial 28, [177, 2, 158], ⟨areaIndex (0,4,5), true, (289761/1000000)⟩⟩, ⟨.polynomial 29, [170, 2, 159], ⟨areaIndex (2,4,5), true, (144867/500000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (2,4,5), true, (144867/500000)⟩, ⟨areaIndex (0,4,5), true, (289761/1000000)⟩, ⟨areaIndex (0,3,4), true, (364063/1000000)⟩, ⟨areaIndex (2,5,7), true, (51867/500000)⟩, ⟨areaIndex (0,5,7), true, (103761/1000000)⟩, ⟨areaIndex (2,5,6), true, (8773/50000)⟩, ⟨areaIndex (0,4,6), true, (150457/1000000)⟩, ⟨areaIndex (0,3,1), true, (39261/200000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 14, [13, 150], ⟨areaIndex (0,5,1), true, (114181/1000000)⟩⟩, ⟨.polynomial 15, [13], ⟨areaIndex (2,3,1), true, (153303/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [153, 164, 179, 186, 15, 171, 160], ⟨areaIndex (4,1,6), true, (7153/20000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [154, 165, 180, 187, 182, 11, 159], ⟨areaIndex (4,6,7), true, (24771/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [155, 166, 181, 188, 20, 14, 157], ⟨areaIndex (1,6,7), true, (142531/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [155, 165, 9, 184, 120, 177, 10], ⟨areaIndex (2,6,7), true, (105081/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [155, 165, 22, 185, 8, 175], ⟨areaIndex (3,4,7), true, (130679/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,1, false⟩, [156, 166, 23, 186, 14, 152], ⟨areaIndex (3,1,7), false, (635741/1000000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (3,1,7), false, (635741/1000000)⟩, ⟨areaIndex (3,4,7), true, (130679/1000000)⟩, ⟨areaIndex (2,6,7), true, (105081/1000000)⟩, ⟨areaIndex (1,6,7), true, (142531/1000000)⟩, ⟨areaIndex (4,6,7), true, (24771/250000)⟩, ⟨areaIndex (4,1,6), true, (7153/20000)⟩, ⟨areaIndex (2,3,1), true, (153303/500000)⟩, ⟨areaIndex (0,5,1), true, (114181/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [156, 26, 180, 183, 198, 194, 9], ⟨areaIndex (0,5,6), true, (8641/40000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [157, 27, 181, 184, 198, 16, 22], ⟨areaIndex (0,1,6), true, (3597/25000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [158, 28, 182, 185, 27, 24, 189], ⟨areaIndex (0,6,7), true, (26041/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [156, 8, 176, 29, 157, 137], ⟨areaIndex (4,5,6), false, (59677/125000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [4, 7, 175, 177, 181, 5], ⟨areaIndex (3,4,6), true, (60319/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,2, false⟩, [1, 167, 9, 173, 204, 203, 128], ⟨areaIndex (0,2,7), true, (124517/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [2, 168, 10, 174, 27, 13, 4], ⟨areaIndex (0,1,7), true, (83027/500000)⟩⟩, ⟨.polynomial 17, [199, 21, 2], ⟨areaIndex (0,3,4), true, (72819/200000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (0,3,4), true, (72819/200000)⟩, ⟨areaIndex (0,1,7), true, (83027/500000)⟩, ⟨areaIndex (0,2,7), true, (124517/1000000)⟩, ⟨areaIndex (3,4,6), true, (60319/500000)⟩, ⟨areaIndex (4,5,6), false, (59677/125000)⟩, ⟨areaIndex (0,6,7), true, (26041/200000)⟩, ⟨areaIndex (0,1,6), true, (3597/25000)⟩, ⟨areaIndex (0,5,6), true, (8641/40000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 18, [200, 5, 179], ⟨areaIndex (0,3,7), true, (63241/200000)⟩⟩, ⟨.polynomial 19, [196, 2, 176], ⟨areaIndex (0,4,1), true, (176027/500000)⟩⟩, ⟨.polynomial 20, [193, 190, 5], ⟨areaIndex (2,3,4), true, (153319/500000)⟩⟩, ⟨.polynomial 21, [164, 6, 184], ⟨areaIndex (4,1,6), false, (662857/1000000)⟩⟩, ⟨.polynomial 22, [185, 183, 15], ⟨areaIndex (3,1,7), true, (328531/1000000)⟩⟩, ⟨.polynomial 23, [181, 17, 175], ⟨areaIndex (4,5,6), true, (71271/250000)⟩⟩, ⟨.polynomial 4, [6, 181, 201, 191, 171], ⟨areaIndex (3,4,7), true, (130683/1000000)⟩⟩, ⟨.polynomial 5, [212, 192, 5, 21, 170], ⟨areaIndex (0,3,1), true, (49197/250000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (0,3,1), true, (49197/250000)⟩, ⟨areaIndex (3,4,7), true, (130683/1000000)⟩, ⟨areaIndex (4,5,6), true, (71271/250000)⟩, ⟨areaIndex (3,1,7), true, (328531/1000000)⟩, ⟨areaIndex (4,1,6), false, (662857/1000000)⟩, ⟨areaIndex (2,3,4), true, (153319/500000)⟩, ⟨areaIndex (0,4,1), true, (176027/500000)⟩, ⟨areaIndex (0,3,7), true, (63241/200000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 7, [193, 201, 182, 208, 191, 14, 168], ⟨areaIndex (0,4,6), true, (18817/125000)⟩⟩, ⟨.polynomial 24, [25, 190, 3, 23, 197, 191, 170], ⟨areaIndex (2,5,6), true, (175499/1000000)⟩⟩, ⟨.polynomial 25, [17, 185, 180, 8, 15, 187, 6], ⟨areaIndex (0,5,7), true, (51981/500000)⟩⟩, ⟨.polynomial 26, [1, 186, 181, 200, 21, 188, 7], ⟨areaIndex (2,5,7), true, (25937/250000)⟩⟩, ⟨.polynomial 10, [212, 3, 15], ⟨areaIndex (0,3,4), true, (182087/500000)⟩⟩, ⟨.polynomial 28, [208, 2, 189], ⟨areaIndex (0,4,5), true, (144981/500000)⟩⟩, ⟨.polynomial 29, [201, 2, 190], ⟨areaIndex (2,4,5), true, (72437/250000)⟩⟩, ⟨.polynomial 14, [13, 181], ⟨areaIndex (0,5,1), true, (57299/500000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (0,5,1), true, (57299/500000)⟩, ⟨areaIndex (2,4,5), true, (72437/250000)⟩, ⟨areaIndex (0,4,5), true, (144981/500000)⟩, ⟨areaIndex (0,3,4), true, (182087/500000)⟩, ⟨areaIndex (2,5,7), true, (25937/250000)⟩, ⟨areaIndex (0,5,7), true, (51981/500000)⟩, ⟨areaIndex (2,5,6), true, (175499/1000000)⟩, ⟨areaIndex (0,4,6), true, (18817/125000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 15, [13], ⟨areaIndex (2,3,1), true, (153319/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [184, 195, 210, 217, 15, 202, 191], ⟨areaIndex (4,1,6), true, (357857/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [185, 196, 211, 218, 213, 11, 190], ⟨areaIndex (4,6,7), true, (6193/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [186, 197, 212, 219, 20, 14, 188], ⟨areaIndex (1,6,7), true, (142859/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [186, 196, 9, 215, 151, 208, 10], ⟨areaIndex (2,6,7), true, (105087/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [186, 196, 22, 216, 8, 206], ⟨areaIndex (3,4,7), true, (32673/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,1, false⟩, [187, 197, 23, 217, 14, 183], ⟨areaIndex (3,1,7), false, (317841/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [187, 26, 211, 214, 229, 225, 9], ⟨areaIndex (0,5,6), true, (108027/500000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (0,5,6), true, (108027/500000)⟩, ⟨areaIndex (3,1,7), false, (317841/500000)⟩, ⟨areaIndex (3,4,7), true, (32673/250000)⟩, ⟨areaIndex (2,6,7), true, (105087/1000000)⟩, ⟨areaIndex (1,6,7), true, (142859/1000000)⟩, ⟨areaIndex (4,6,7), true, (6193/62500)⟩, ⟨areaIndex (4,1,6), true, (357857/1000000)⟩, ⟨areaIndex (2,3,1), true, (153319/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [188, 27, 212, 215, 229, 16, 22], ⟨areaIndex (0,1,6), true, (2252/15625)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [189, 28, 213, 216, 27, 24, 220], ⟨areaIndex (0,6,7), true, (130213/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [187, 8, 207, 29, 188, 168], ⟨areaIndex (4,5,6), false, (238703/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [4, 7, 206, 208, 212, 5], ⟨areaIndex (3,4,6), true, (30163/250000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,2, false⟩, [1, 198, 9, 204, 235, 234, 159], ⟨areaIndex (0,2,7), true, (62259/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [2, 199, 10, 205, 27, 13, 4], ⟨areaIndex (0,1,7), true, (166607/1000000)⟩⟩, ⟨.polynomial 17, [230, 21, 2], ⟨areaIndex (0,3,4), true, (91047/250000)⟩⟩, ⟨.polynomial 18, [231, 5, 210], ⟨areaIndex (0,3,7), true, (316213/1000000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (0,3,7), true, (316213/1000000)⟩, ⟨areaIndex (0,3,4), true, (91047/250000)⟩, ⟨areaIndex (0,1,7), true, (166607/1000000)⟩, ⟨areaIndex (0,2,7), true, (62259/500000)⟩, ⟨areaIndex (3,4,6), true, (30163/250000)⟩, ⟨areaIndex (4,5,6), false, (238703/500000)⟩, ⟨areaIndex (0,6,7), true, (130213/1000000)⟩, ⟨areaIndex (0,1,6), true, (2252/15625)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 19, [227, 2, 207], ⟨areaIndex (0,4,1), true, (352607/1000000)⟩⟩, ⟨.polynomial 20, [224, 221, 5], ⟨areaIndex (2,3,4), true, (76663/250000)⟩⟩, ⟨.polynomial 21, [195, 6, 215], ⟨areaIndex (4,1,6), false, (662843/1000000)⟩⟩, ⟨.polynomial 22, [216, 214, 15], ⟨areaIndex (3,1,7), true, (328859/1000000)⟩⟩, ⟨.polynomial 23, [212, 17, 206], ⟨areaIndex (4,5,6), true, (8909/31250)⟩⟩, ⟨.polynomial 4, [6, 212, 232, 222, 202], ⟨areaIndex (3,4,7), true, (65347/500000)⟩⟩, ⟨.polynomial 5, [243, 223, 5, 21, 201], ⟨areaIndex (0,3,1), true, (98497/500000)⟩⟩, ⟨.polynomial 7, [224, 232, 213, 239, 222, 14, 199], ⟨areaIndex (0,4,6), true, (150569/1000000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (0,4,6), true, (150569/1000000)⟩, ⟨areaIndex (0,3,1), true, (98497/500000)⟩, ⟨areaIndex (3,4,7), true, (65347/500000)⟩, ⟨areaIndex (4,5,6), true, (8909/31250)⟩, ⟨areaIndex (3,1,7), true, (328859/1000000)⟩, ⟨areaIndex (4,1,6), false, (662843/1000000)⟩, ⟨areaIndex (2,3,4), true, (76663/250000)⟩, ⟨areaIndex (0,4,1), true, (352607/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 24, [25, 221, 3, 23, 228, 222, 201], ⟨areaIndex (2,5,6), true, (175513/1000000)⟩⟩, ⟨.polynomial 25, [17, 216, 211, 8, 15, 218, 6], ⟨areaIndex (0,5,7), true, (6503/62500)⟩⟩, ⟨.polynomial 26, [1, 217, 212, 231, 21, 219, 7], ⟨areaIndex (2,5,7), true, (103753/1000000)⟩⟩, ⟨.polynomial 10, [243, 3, 15], ⟨areaIndex (0,3,4), true, (364221/1000000)⟩⟩, ⟨.polynomial 28, [239, 2, 220], ⟨areaIndex (0,4,5), true, (4532/15625)⟩⟩, ⟨.polynomial 29, [232, 2, 221], ⟨areaIndex (2,4,5), true, (289753/1000000)⟩⟩, ⟨.polynomial 14, [13, 212], ⟨areaIndex (0,5,1), true, (57389/500000)⟩⟩, ⟨.polynomial 15, [13], ⟨areaIndex (2,3,1), true, (76663/250000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (2,3,1), true, (76663/250000)⟩, ⟨areaIndex (0,5,1), true, (57389/500000)⟩, ⟨areaIndex (2,4,5), true, (289753/1000000)⟩, ⟨areaIndex (0,4,5), true, (4532/15625)⟩, ⟨areaIndex (0,3,4), true, (364221/1000000)⟩, ⟨areaIndex (2,5,7), true, (103753/1000000)⟩, ⟨areaIndex (0,5,7), true, (6503/62500)⟩, ⟨areaIndex (2,5,6), true, (175513/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [215, 226, 241, 248, 15, 233, 222], ⟨areaIndex (4,1,6), true, (178973/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [216, 227, 242, 249, 244, 11, 221], ⟨areaIndex (4,6,7), true, (9909/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [217, 228, 243, 250, 20, 14, 219], ⟨areaIndex (1,6,7), true, (71501/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [217, 227, 9, 246, 182, 239, 10], ⟨areaIndex (2,6,7), true, (105089/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [217, 227, 22, 247, 8, 237], ⟨areaIndex (3,4,7), true, (65349/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,1, false⟩, [218, 228, 23, 248, 14, 214], ⟨areaIndex (3,1,7), false, (79457/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [218, 26, 242, 245, 260, 256, 9], ⟨areaIndex (0,5,6), true, (108033/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [219, 27, 243, 246, 260, 16, 22], ⟨areaIndex (0,1,6), true, (28847/200000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (0,1,6), true, (28847/200000)⟩, ⟨areaIndex (0,5,6), true, (108033/500000)⟩, ⟨areaIndex (3,1,7), false, (79457/125000)⟩, ⟨areaIndex (3,4,7), true, (65349/500000)⟩, ⟨areaIndex (2,6,7), true, (105089/1000000)⟩, ⟨areaIndex (1,6,7), true, (71501/500000)⟩, ⟨areaIndex (4,6,7), true, (9909/100000)⟩, ⟨areaIndex (4,1,6), true, (178973/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [220, 28, 244, 247, 27, 24, 251], ⟨areaIndex (0,6,7), true, (26043/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [218, 8, 238, 29, 219, 199], ⟨areaIndex (4,5,6), false, (238701/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [4, 7, 237, 239, 243, 5], ⟨areaIndex (3,4,6), true, (120657/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [1, 229, 9, 235, 26, 12, 3], ⟨areaIndex (0,1,7), true, (83423/500000)⟩⟩, ⟨.polynomial 17, [260, 20, 1], ⟨areaIndex (0,3,4), true, (182113/500000)⟩⟩, ⟨.polynomial 19, [256, 1, 236], ⟨areaIndex (0,4,1), true, (176423/500000)⟩⟩, ⟨.polynomial 20, [253, 250, 3], ⟨areaIndex (2,3,4), true, (306657/1000000)⟩⟩, ⟨.polynomial 21, [224, 4, 244], ⟨areaIndex (4,1,6), false, (331419/500000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (4,1,6), false, (331419/500000)⟩, ⟨areaIndex (2,3,4), true, (306657/1000000)⟩, ⟨areaIndex (0,4,1), true, (176423/500000)⟩, ⟨areaIndex (0,3,4), true, (182113/500000)⟩, ⟨areaIndex (0,1,7), true, (83423/500000)⟩, ⟨areaIndex (3,4,6), true, (120657/1000000)⟩, ⟨areaIndex (4,5,6), false, (238701/500000)⟩, ⟨areaIndex (0,6,7), true, (26043/200000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 22, [245, 243, 13], ⟨areaIndex (3,1,7), true, (164501/500000)⟩⟩, ⟨.polynomial 23, [241, 15, 235], ⟨areaIndex (4,5,6), true, (28509/100000)⟩⟩, ⟨.polynomial 4, [5, 241, 261, 251, 231], ⟨areaIndex (3,4,7), true, (130699/1000000)⟩⟩, ⟨.polynomial 5, [272, 252, 5, 19, 230], ⟨areaIndex (0,3,1), true, (197083/1000000)⟩⟩, ⟨.polynomial 7, [253, 261, 242, 268, 251, 12, 228], ⟨areaIndex (0,4,6), true, (150583/1000000)⟩⟩, ⟨.polynomial 24, [23, 250, 3, 21, 257, 251, 230], ⟨areaIndex (2,5,6), true, (87759/500000)⟩⟩, ⟨.polynomial 25, [15, 245, 240, 8, 13, 247, 6], ⟨areaIndex (0,5,7), true, (26021/250000)⟩⟩, ⟨.polynomial 26, [1, 246, 241, 260, 19, 248, 7], ⟨areaIndex (2,5,7), true, (20751/200000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (2,5,7), true, (20751/200000)⟩, ⟨areaIndex (0,5,7), true, (26021/250000)⟩, ⟨areaIndex (2,5,6), true, (87759/500000)⟩, ⟨areaIndex (0,4,6), true, (150583/1000000)⟩, ⟨areaIndex (0,3,1), true, (197083/1000000)⟩, ⟨areaIndex (3,4,7), true, (130699/1000000)⟩, ⟨areaIndex (4,5,6), true, (28509/100000)⟩, ⟨areaIndex (3,1,7), true, (164501/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 10, [272, 3, 13], ⟨areaIndex (0,3,4), true, (4553/12500)⟩⟩, ⟨.polynomial 28, [268, 2, 249], ⟨areaIndex (0,4,5), true, (72521/250000)⟩⟩, ⟨.polynomial 29, [261, 2, 250], ⟨areaIndex (2,4,5), true, (57951/200000)⟩⟩, ⟨.polynomial 14, [13, 241], ⟨areaIndex (0,5,1), true, (14357/125000)⟩⟩, ⟨.polynomial 15, [13], ⟨areaIndex (2,3,1), true, (306657/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [244, 255, 270, 277, 15, 262, 251], ⟨areaIndex (4,1,6), true, (71597/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [245, 256, 271, 278, 273, 11, 250], ⟨areaIndex (4,6,7), true, (99091/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [246, 257, 272, 279, 19, 14, 248], ⟨areaIndex (1,6,7), true, (143063/1000000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (1,6,7), true, (143063/1000000)⟩, ⟨areaIndex (4,6,7), true, (99091/1000000)⟩, ⟨areaIndex (4,1,6), true, (71597/200000)⟩, ⟨areaIndex (2,3,1), true, (306657/1000000)⟩, ⟨areaIndex (0,5,1), true, (14357/125000)⟩, ⟨areaIndex (2,4,5), true, (57951/200000)⟩, ⟨areaIndex (0,4,5), true, (72521/250000)⟩, ⟨areaIndex (0,3,4), true, (4553/12500)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [245, 255, 20, 275, 7, 265], ⟨areaIndex (3,4,7), true, (130701/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,1, false⟩, [246, 256, 21, 276, 13, 242], ⟨areaIndex (3,1,7), false, (127129/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [246, 23, 270, 273, 288, 284, 8], ⟨areaIndex (0,5,6), true, (216071/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [247, 24, 271, 274, 288, 15, 21], ⟨areaIndex (0,1,6), true, (144281/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [245, 6, 265, 25, 246, 226], ⟨areaIndex (4,5,6), false, (2387/5000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [3, 5, 264, 266, 270, 4], ⟨areaIndex (3,4,6), true, (6033/50000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [4, 6, 265, 267, 269, 260, 258], ⟨areaIndex (4,6,8), true, (120213/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [2, 257, 8, 263, 25, 11, 3], ⟨areaIndex (0,1,7), true, (166949/1000000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (0,1,7), true, (166949/1000000)⟩, ⟨areaIndex (4,6,8), true, (120213/1000000)⟩, ⟨areaIndex (3,4,6), true, (6033/50000)⟩, ⟨areaIndex (4,5,6), false, (2387/5000)⟩, ⟨areaIndex (0,1,6), true, (144281/1000000)⟩, ⟨areaIndex (0,5,6), true, (216071/1000000)⟩, ⟨areaIndex (3,1,7), false, (127129/200000)⟩, ⟨areaIndex (3,4,7), true, (130701/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 19, [283, 0, 263], ⟨areaIndex (0,4,1), true, (352949/1000000)⟩⟩, ⟨.polynomial 20, [280, 277, 3], ⟨areaIndex (2,3,4), true, (15333/50000)⟩⟩, ⟨.polynomial 21, [251, 4, 271], ⟨areaIndex (4,1,6), false, (132567/200000)⟩⟩, ⟨.polynomial 22, [272, 270, 11], ⟨areaIndex (3,1,7), true, (329063/1000000)⟩⟩, ⟨.polynomial 23, [268, 13, 262], ⟨areaIndex (4,5,6), true, (285091/1000000)⟩⟩, ⟨.polynomial 5, [298, 278, 4, 16, 256], ⟨areaIndex (0,3,1), true, (98561/500000)⟩⟩, ⟨.polynomial 7, [279, 287, 268, 294, 277, 10, 254], ⟨areaIndex (0,4,6), true, (15059/100000)⟩⟩, ⟨.polynomial 24, [20, 276, 2, 18, 283, 277, 256], ⟨areaIndex (2,5,6), true, (175521/1000000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (2,5,6), true, (175521/1000000)⟩, ⟨areaIndex (0,4,6), true, (15059/100000)⟩, ⟨areaIndex (0,3,1), true, (98561/500000)⟩, ⟨areaIndex (4,5,6), true, (285091/1000000)⟩, ⟨areaIndex (3,1,7), true, (329063/1000000)⟩, ⟨areaIndex (4,1,6), false, (132567/200000)⟩, ⟨areaIndex (2,3,4), true, (15333/50000)⟩, ⟨areaIndex (0,4,1), true, (352949/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 25, [13, 271, 266, 7, 39, 273, 5], ⟨areaIndex (0,5,7), true, (1041/10000)⟩⟩, ⟨.polynomial 26, [1, 272, 267, 286, 45, 274, 6], ⟨areaIndex (2,5,7), true, (25939/250000)⟩⟩, ⟨.polynomial 10, [298, 3, 12], ⟨areaIndex (0,3,4), true, (1457/4000)⟩⟩, ⟨.polynomial 29, [286, 1, 275], ⟨areaIndex (2,4,5), true, (72439/250000)⟩⟩, ⟨.polynomial 14, [11, 266], ⟨areaIndex (0,5,1), true, (114889/1000000)⟩⟩, ⟨.polynomial 15, [11], ⟨areaIndex (2,3,1), true, (15333/50000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [269, 280, 295, 302, 13, 287, 276], ⟨areaIndex (4,1,6), true, (179001/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [270, 281, 296, 303, 15, 11, 272], ⟨areaIndex (1,6,7), true, (14309/100000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (1,6,7), true, (14309/100000)⟩, ⟨areaIndex (4,1,6), true, (179001/500000)⟩, ⟨areaIndex (2,3,1), true, (15333/50000)⟩, ⟨areaIndex (0,5,1), true, (114889/1000000)⟩, ⟨areaIndex (2,4,5), true, (72439/250000)⟩, ⟨areaIndex (0,3,4), true, (1457/4000)⟩, ⟨areaIndex (2,5,7), true, (25939/250000)⟩, ⟨areaIndex (0,5,7), true, (1041/10000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [270, 280, 7, 299, 235, 292, 8], ⟨areaIndex (2,6,7), true, (10509/100000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [270, 280, 17, 300, 6, 290], ⟨areaIndex (3,4,7), true, (65351/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,1, false⟩, [271, 281, 18, 301, 12, 267], ⟨areaIndex (3,1,7), false, (15891/25000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [271, 21, 295, 298, 312, 13, 18], ⟨areaIndex (0,1,6), true, (144301/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [269, 5, 289, 22, 270, 250], ⟨areaIndex (4,5,6), false, (477399/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [2, 5, 288, 290, 294, 3], ⟨areaIndex (3,4,6), true, (120661/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [1, 280, 31, 286, 21, 9, 2], ⟨areaIndex (0,1,7), true, (83497/500000)⟩⟩, ⟨.polynomial 19, [306, 0, 286], ⟨areaIndex (0,4,1), true, (176497/500000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (0,4,1), true, (176497/500000)⟩, ⟨areaIndex (0,1,7), true, (83497/500000)⟩, ⟨areaIndex (3,4,6), true, (120661/1000000)⟩, ⟨areaIndex (4,5,6), false, (477399/1000000)⟩, ⟨areaIndex (0,1,6), true, (144301/1000000)⟩, ⟨areaIndex (3,1,7), false, (15891/25000)⟩, ⟨areaIndex (3,4,7), true, (65351/500000)⟩, ⟨areaIndex (2,6,7), true, (10509/100000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 20, [303, 300, 2], ⟨areaIndex (2,3,4), true, (306661/1000000)⟩⟩, ⟨.polynomial 30, [304, 8, 292], ⟨areaIndex (2,3,7), true, (29109/100000)⟩⟩, ⟨.polynomial 21, [275, 4, 295], ⟨areaIndex (4,1,6), false, (331417/500000)⟩⟩, ⟨.polynomial 5, [320, 300, 3, 13, 278], ⟨areaIndex (0,3,1), true, (98569/500000)⟩⟩, ⟨.polynomial 24, [16, 297, 23, 14, 304, 298, 277], ⟨areaIndex (2,5,6), true, (87761/500000)⟩⟩, ⟨.polynomial 26, [0, 292, 287, 306, 12, 294, 2], ⟨areaIndex (2,5,7), true, (103757/1000000)⟩⟩, ⟨.polynomial 14, [6, 284], ⟨areaIndex (0,5,1), true, (14363/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [286, 297, 312, 319, 7, 304, 293], ⟨areaIndex (4,1,6), true, (358009/1000000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (4,1,6), true, (358009/1000000)⟩, ⟨areaIndex (0,5,1), true, (14363/125000)⟩, ⟨areaIndex (2,5,7), true, (103757/1000000)⟩, ⟨areaIndex (2,5,6), true, (87761/500000)⟩, ⟨areaIndex (0,3,1), true, (98569/500000)⟩, ⟨areaIndex (4,1,6), false, (331417/500000)⟩, ⟨areaIndex (2,3,7), true, (29109/100000)⟩, ⟨areaIndex (2,3,4), true, (306661/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [284, 10, 308, 311, 325, 4, 8], ⟨areaIndex (0,1,6), true, (14431/100000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [12, 291, 42, 297, 9, 2, 0], ⟨areaIndex (0,1,7), true, (167013/1000000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (0,1,7), true, (167013/1000000)⟩, ⟨areaIndex (0,1,6), true, (14431/100000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def factor0 : Polynomial := [(1,[5]), (-1,[0]), ((-176497/500000),[])]
def factor1 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-306661/1000000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]
def factor4 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-14431/100000),[])]
def factor7 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-29109/100000),[])]
def factor8 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-167013/1000000),[])]
def factor9 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-87761/500000),[])]
def factor10 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-103757/1000000),[])]
def factor11 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-358009/1000000),[])]
def factor12 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[5]),(-1,[3])]
def factor15 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation16
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation16
def factor16 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation17
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
end CoordinateRelation17
def factor17 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), (-1,[2, 3]), (1,[1, 3])]
namespace CoordinateRelation18
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation18
def factor18 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor19 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-120213/1000000),[])]
def factor20 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-120661/1000000),[])]
def factor21 : Polynomial := [(-1,[6, 9]), (1,[2, 9]), (1,[7, 8]), (-1,[2, 7]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[6, 9]), (-1,[6]), (-1,[4, 9]), (-1,[7, 8]), (1,[4, 7]), (1,[8]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state35, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨areaIndex (0,4,1), true, (176497/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((176497/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,4), true, (306661/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((306661/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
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
  · have he := hb (⟨areaIndex (3,4,1), true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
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
  · have he := hb (⟨areaIndex (0,1,6), true, (14431/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((14431/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,7), true, (29109/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((29109/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,7), true, (167013/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((167013/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,6), true, (87761/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((87761/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,7), true, (103757/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((103757/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,6), true, (358009/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((358009/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,4,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation16.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation16.rel.index facts true).getD [] = (CoordinateRelation16.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation16.rel.terms) hs (by decide +kernel) hr
    unfold factor16
    norm_num [CoordinateRelation16.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation17.terms (by simpa [CoordinateRelation17.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation17.terms) hs (by decide +kernel) hr
    unfold factor17
    norm_num [CoordinateRelation17.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation18.terms (by simpa [CoordinateRelation18.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation18.terms) hs (by decide +kernel) hr
    unfold factor18
    norm_num [CoordinateRelation18.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨areaIndex (4,6,8), true, (120213/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((120213/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,6), true, (120661/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((120661/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,6,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,6,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,6,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(523501/1000000)), ((31/251),(470329/1000000)), ((531951/1000000),(220/251)), ((531951/1000000),(220/251)), ((531951/1000000),(220/251)), ((531951/1000000),(220/251)), ((88279/250000),(189449/250000)), ((31/251),(479011/1000000)), ((418301/1000000),(220/251)), ((193679/500000),(156699/200000)), ((702049/1000000),1), ((31/251),(31657/55000)), ((31/251),(31657/55000)), ((702049/1000000),1)]

def box0 : Box := [((31/251),(523501/1000000)), ((31/251),(263311/500000)), ((236689/500000),(220/251)), ((490979/1000000),(220/251)), ((23343/55000),(220/251)), ((476499/1000000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((81711/125000),1), ((31/251),(31657/55000)), ((31/251),(31657/55000)), ((656369/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(523501/1000000)⟩, ⟨0,5,true,(476499/1000000)⟩, ⟨1,1,false,(263311/500000)⟩, ⟨1,2,true,(236689/500000)⟩, ⟨2,10,true,(81711/125000)⟩, ⟨3,3,true,(490979/1000000)⟩, ⟨4,13,true,(571287/1000000)⟩, ⟨5,13,true,(656369/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(523501/1000000)), ((31/251),(263311/500000)), ((236689/500000),(220/251)), ((490979/1000000),(220/251)), ((23343/55000),(220/251)), ((476499/1000000),(220/251)), ((88279/250000),(220/251)), ((31/251),(259243/500000)), ((343589/1000000),(220/251)), ((386579/1000000),(156699/200000)), ((81711/125000),1), ((31/251),(31657/55000)), ((31/251),(31657/55000)), ((656369/1000000),1)]
def cutGroup1 : List Cut := [⟨6,6,true,(191649/1000000)⟩, ⟨7,9,true,(386579/1000000)⟩, ⟨8,8,true,(1109/5000)⟩, ⟨9,6,true,(5253/15625)⟩, ⟨10,8,true,(343589/1000000)⟩, ⟨11,7,false,(259243/500000)⟩, ⟨12,9,false,(156699/200000)⟩, ⟨13,6,true,(88279/250000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(523501/1000000)), ((31/251),(470329/1000000)), ((490979/1000000),(220/251)), ((529671/1000000),(220/251)), ((490979/1000000),(220/251)), ((529671/1000000),(220/251)), ((88279/250000),(220/251)), ((31/251),(259243/500000)), ((343589/1000000),(220/251)), ((386579/1000000),(156699/200000)), ((668809/1000000),1), ((31/251),(31657/55000)), ((31/251),(31657/55000)), ((702049/1000000),1)]
def cutGroup2 : List Cut := [⟨14,5,true,(490979/1000000)⟩, ⟨15,4,true,(490979/1000000)⟩, ⟨16,1,false,(470329/1000000)⟩, ⟨16,3,true,(529671/1000000)⟩, ⟨17,5,true,(529671/1000000)⟩, ⟨18,2,true,(490979/1000000)⟩, ⟨2,10,true,(668809/1000000)⟩, ⟨5,13,true,(702049/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(523501/1000000)), ((31/251),(470329/1000000)), ((529671/1000000),(220/251)), ((529671/1000000),(220/251)), ((529671/1000000),(220/251)), ((529671/1000000),(220/251)), ((88279/250000),(766083/1000000)), ((31/251),(502281/1000000)), ((402881/1000000),(220/251)), ((386579/1000000),(156699/200000)), ((668809/1000000),1), ((31/251),(31657/55000)), ((31/251),(31657/55000)), ((702049/1000000),1)]
def cutGroup3 : List Cut := [⟨19,6,false,(840353/1000000)⟩, ⟨20,6,false,(811891/1000000)⟩, ⟨7,2,true,(495033/1000000)⟩, ⟨21,6,false,(766083/1000000)⟩, ⟨22,8,true,(402881/1000000)⟩, ⟨23,7,false,(502281/1000000)⟩, ⟨15,4,true,(529671/1000000)⟩, ⟨18,2,true,(529671/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(523501/1000000)), ((31/251),(470329/1000000)), ((529671/1000000),(220/251)), ((531951/1000000),(220/251)), ((531951/1000000),(220/251)), ((531951/1000000),(220/251)), ((88279/250000),(189449/250000)), ((31/251),(479011/1000000)), ((418301/1000000),(220/251)), ((193679/500000),(156699/200000)), ((702049/1000000),1), ((31/251),(31657/55000)), ((31/251),(31657/55000)), ((702049/1000000),1)]
def cutGroup4 : List Cut := [⟨2,10,true,(702049/1000000)⟩, ⟨3,3,true,(531951/1000000)⟩, ⟨21,6,false,(189449/250000)⟩, ⟨22,8,true,(418301/1000000)⟩, ⟨24,9,true,(193679/500000)⟩, ⟨23,7,false,(479011/1000000)⟩, ⟨14,5,true,(531951/1000000)⟩, ⟨15,4,true,(531951/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def cutGroup5 : List Cut := [⟨18,2,true,(531951/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state35, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := p.coarseBox_holds (p.upper_in_radial_octagon 0 p.upperP) (p.upper_in_radial_octagon 1 p.upperQ)
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  have hbox := refineBox_sound hbox hf cutCheck5
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 4)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hEHP hEHQ hAEP hAEQ hAPR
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
  exact coordinate_bounds p hs hstate35


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (1,8,7) true, Bracket.fact (2,4,6) false, Bracket.fact (7,9,4) false, Bracket.fact (7,9,2) true, Bracket.fact (6,9,2) true, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,9,8) false, Bracket.fact (7,0,9) false, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (5,6,8) true, Bracket.fact (7,0,5) false, Bracket.fact (2,7,4) false, Bracket.fact (4,6,9) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (0,6,9) true, Bracket.fact (0,5,6) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-25012768942051/251000000000000))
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
            [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6])] ((1319219/630010000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((227388783219/690250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,6,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((11206661/251000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,1,6) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-17141225448141/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,1,7) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-38552759283219/690250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (4,6,9) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,7,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 2) (W 7) (W 0) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 4 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 4).le) (p.vertex_edge_nonneg 4 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 2 7 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,0,4)) (sg := true) ht6 (by decide)) (Bracket.read_sound (b := (0,2,4)) (sg := true) ht6 (by decide))
    apply Bracket.fact_intro (2,7,4) false
    exact h
  let tb7 := (Bracket.fact (2,7,4) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (7,0,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 7) (W 0) (W 2) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        ((hQ 5)) (p.vertex_edge_nonneg 5 0) (p.vertex_edge_nonneg 5 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 0 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,5)) (sg := true) ht7 (by decide)) (Bracket.read_sound (b := (2,7,5)) (sg := true) ht7 (by decide))
    apply Bracket.fact_intro (7,0,5) false
    exact h
  let tb8 := (Bracket.fact (7,0,5) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    have hout : ¬ InTriangle (W 8) (W 6) (W 5) (W 0) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hP 3)) (p.vertex_edge_nonneg 3 5) (p.vertex_edge_nonneg 3 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 5 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,8)) (sg := true) ht8 (by decide)) (Bracket.read_sound (b := (0,6,8)) (sg := true) ht8 (by decide))
    apply Bracket.fact_intro (5,6,8) true
    change 0 < sarea (W 5) (W 6) (W 8)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb9 := (Bracket.fact (5,6,8) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (6,0,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 0) (W 6) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 2 (j := 1) (k := 6) (by decide) (by decide)) ((hP 2).le) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 6 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,1,3)) (sg := true) ht9 (by decide)) (Bracket.read_sound (b := (1,0,3)) (sg := true) ht9 (by decide))
    apply Bracket.fact_intro (6,0,3) true
    change 0 < sarea (W 6) (W 0) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb10 := (Bracket.fact (6,0,3) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    have hout : ¬ InTriangle (W 8) (W 6) (W 1) (W 0) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hP 3)) (p.vertex_edge_nonneg 3 7) (p.vertex_edge_nonneg 3 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 1 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (1,0,8)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (0,6,8)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (1,6,8) true
    change 0 < sarea (W 1) (W 6) (W 8)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb11 := (Bracket.fact (1,6,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (7,0,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 7) (W 0) (W 6) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        ((hQ 6)) (p.vertex_edge_nonneg 6 0) ((hP 6).le)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 0 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,6,9)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (6,7,9)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (7,0,9) false
    exact h
  let tb12 := (Bracket.fact (7,0,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (6,9,8) false) := by
    have hout : ¬ InTriangle (W 8) (W 6) (W 9) (W 0) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hP 3)) (p.vertex_edge_nonneg 3 6) (p.vertex_edge_nonneg 3 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,0,8)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (0,6,8)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (6,9,8) false
    exact h
  let tb13 := (Bracket.fact (6,9,8) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (7,8,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        ((hQ 0)) (p.vertex_edge_nonneg 0 3) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,0)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (4,7,0)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (7,8,0) false
    exact h
  let tb14 := (Bracket.fact (7,8,0) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (7,8,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hQ 1)) (p.vertex_edge_nonneg 1 3) (p.vertex_edge_nonneg 1 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,2)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (4,7,2)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (7,8,2) false
    exact h
  let tb15 := (Bracket.fact (7,8,2) false) :: tb14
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
  have hf17 : SFact.Holds W (Bracket.fact (7,9,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 7) (W 9) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        ((hQ 4)) (p.vertex_edge_nonneg 4 6) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 9 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,4)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (1,7,4)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (7,9,4) false
    exact h
  let tb18 := (Bracket.fact (7,9,4) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (2,4,6) false) := by
    have hp : InTriangle (W 7) (W 2) (W 4) (W 5) := ⟨Bracket.read_sound (b := (2,4,7)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (4,5,7)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (5,2,7)) (sg := true) ht18 (by decide)⟩
    have hout : ¬ InTriangle (W 6) (W 2) (W 4) (W 5) := by
      intro hq
      have hc := p.two_triangle_cost (i := 1) (j := 4) (k := 5) (by decide) (by decide) (by decide) hq hp
      have hcap := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
            [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((165464542533349/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
      change (347/500:ℝ) ≤ sarea (W 2) (W 4) (W 5) at hc
      norm_num [vertices,sixConfig,nConfig] at hc hcap
      linarith only [hc,hcap]
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (5,2,6)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (2,4,6) false
    exact h
  let tb19 := (Bracket.fact (2,4,6) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (1,8,7) true) := by
    have hp : InTriangle (W 6) (W 8) (W 1) (W 3) := ⟨Bracket.read_sound (b := (8,1,6)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (1,3,6)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (3,8,6)) (sg := true) ht19 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 8) (W 1) (W 3) := by
      intro hq
      have hc := p.two_triangle_cost (i := 3) (j := 7) (k := 2) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.1
      rw [sarea_cycle (V 2) (V 3) (V 7)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 1 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (1,3,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (3,8,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (1,8,7) true
    change 0 < sarea (W 1) (W 8) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb20 := (Bracket.fact (1,8,7) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨areaIndex (4,5,6), false, (24796073854333/50200000000000)⟩, ⟨areaIndex (3,1,8), false, (69/100)⟩, ⟨areaIndex (3,4,1), false, (220/251)⟩, ⟨areaIndex (3,4,5), false, (468049/1000000)⟩, ⟨areaIndex (2,4,1), false, (220/251)⟩, ⟨areaIndex (2,4,5), false, (165464542533349/251000000000000)⟩, ⟨areaIndex (2,3,5), false, (189/251)⟩, ⟨areaIndex (2,3,4), false, (41580/63001)⟩, ⟨areaIndex (0,4,1), false, (189/251)⟩, ⟨areaIndex (0,4,5), false, (165464542533349/251000000000000)⟩, ⟨areaIndex (0,3,8), false, (142856531/251000000)⟩, ⟨areaIndex (0,3,4), false, (52473361281/63001000000)⟩, ⟨areaIndex (0,2,4), false, (173070487840921/251000000000000)⟩, ⟨areaIndex (1,7,8), true, (93/1000)⟩, ⟨areaIndex (5,6,7), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (5,1,6), true, (12089817289/62500000000)⟩, ⟨areaIndex (4,7,8), true, (93/1000)⟩, ⟨areaIndex (4,6,7), true, (93/1000)⟩, ⟨areaIndex (4,1,8), true, (279/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,6), true, (279/1000)⟩, ⟨areaIndex (4,5,1), true, (31/251)⟩, ⟨areaIndex (3,6,8), true, (93/1000)⟩, ⟨areaIndex (3,6,7), true, (93/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (531951/1000000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,7), true, (93/1000)⟩, ⟨areaIndex (3,4,6), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (347/500)⟩, ⟨areaIndex (2,6,7), true, (93/1000)⟩, ⟨areaIndex (2,5,1), true, (85535457466651/251000000000000)⟩, ⟨areaIndex (2,4,7), true, (93/1000)⟩, ⟨areaIndex (2,4,6), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (531951/1000000)⟩, ⟨areaIndex (2,4,5), true, (279/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (2,3,4), true, (279/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,1,6), true, (93/1000)⟩, ⟨areaIndex (0,5,7), true, (93/1000)⟩, ⟨areaIndex (0,4,7), true, (93/1000)⟩, ⟨areaIndex (0,4,1), true, (279/1000)⟩, ⟨areaIndex (0,4,5), true, (279/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,5), true, (531951/1000000)⟩, ⟨areaIndex (0,3,4), true, (85535457466651/251000000000000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,5), true, (10959110731/63001000000)⟩, ⟨areaIndex (0,2,4), true, (10959110731/63001000000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,6) true (24796073854333/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 true
              [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), (1,[]), (1,[3, 6])] ((24796073854333/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (468049/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((468049/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (165464542533349/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((165464542533349/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (165464542533349/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((165464542533349/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (142856531/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((142856531/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (52473361281/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52473361281/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (173070487840921/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((173070487840921/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,6) true (12089817289/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-12089817289/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (531951/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-531951/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (85535457466651/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-85535457466651/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (531951/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-531951/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (531951/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-531951/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (85535457466651/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-85535457466651/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (10959110731/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-10959110731/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (10959110731/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-10959110731/63001000000))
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
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨4,0,3,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [(rel.index facts false).getD []]
end C5

namespace C6
def rel : Relation := Relation.six 0 3 2 4 5 6
def clause : Clause := [(rel.index facts false).getD []]
end C6

namespace C7
def rel : Relation := Relation.six 0 6 3 4 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C7

namespace C8
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [(rel.index facts true).getD []]
end C8

namespace C9
def rel : Relation := Relation.six 4 1 2 5 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C9

namespace C10
def rel : Relation := Relation.six 5 6 0 4 1 7
def clause : Clause := [(rel.index facts false).getD []]
end C10

namespace C11
def rel : Relation := Relation.six 6 7 2 4 5 1
def clause : Clause := [(rel.index facts true).getD []]
end C11

namespace C12
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C12

namespace C13
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C13

namespace C14
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C14

namespace C15
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C15

namespace C16
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C16

namespace C17
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C17

namespace C18
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C18

namespace C19
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨5,0,4,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C24

namespace C25
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def rel : Relation := Relation.six 6 7 2 3 5 1
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C28

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel true (by decide) (by decide +kernel),
    equation_clause hs C2.rel true (by decide) (by decide +kernel),
    equation_clause hs C3.rel true (by decide) (by decide +kernel),
    equation_clause hs C4.rel false (by decide) (by decide +kernel),
    equation_clause hs C5.rel false (by decide) (by decide +kernel),
    equation_clause hs C6.rel false (by decide) (by decide +kernel),
    equation_clause hs C7.rel false (by decide) (by decide +kernel),
    equation_clause hs C8.rel true (by decide) (by decide +kernel),
    equation_clause hs C9.rel true (by decide) (by decide +kernel),
    equation_clause hs C10.rel false (by decide) (by decide +kernel),
    equation_clause hs C11.rel true (by decide) (by decide +kernel),
    equation_clause hs C12.rel true (by decide) (by decide +kernel),
    equation_clause hs C13.rel true (by decide) (by decide +kernel),
    equation_clause hs C14.rel true (by decide) (by decide +kernel),
    equation_clause hs C15.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C17.terms (by simpa [C17.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C18.terms (by
      have h := p.upper_area.1
      norm_num [C18.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    equation_clause hs C19.rel true (by decide) (by decide +kernel),
    equation_clause hs C20.rel true (by decide) (by decide +kernel),
    equation_clause hs C21.rel true (by decide) (by decide +kernel),
    equation_clause hs C22.rel true (by decide) (by decide +kernel),
    equation_clause hs C23.rel true (by decide) (by decide +kernel),
    equation_clause hs C24.rel false (by decide) (by decide +kernel),
    equation_clause hs C25.rel true (by decide) (by decide +kernel),
    equation_clause hs C26.rel true (by decide) (by decide +kernel),
    equation_clause hs C27.rel true (by decide) (by decide +kernel),
    equation_clause hs C28.rel true (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [2, 30, 26], ⟨areaIndex (4,1,6), false, (138099/200000)⟩⟩, ⟨.polynomial 1, [3, 30, 21], ⟨areaIndex (3,1,7), false, (138099/200000)⟩⟩, ⟨.polynomial 2, [55, 38, 52, 41, 14], ⟨areaIndex (2,3,1), true, (109377/1000000)⟩⟩, ⟨.polynomial 3, [34, 28, 32, 29, 1], ⟨areaIndex (3,4,6), true, (105997/1000000)⟩⟩, ⟨.polynomial 4, [52, 24, 47, 35, 12], ⟨areaIndex (3,4,7), true, (127803/1000000)⟩⟩, ⟨.polynomial 5, [55, 36, 49, 2, 9], ⟨areaIndex (0,3,1), true, (27113/250000)⟩⟩, ⟨.polynomial 6, [43, 52, 28, 59, 41, 53, 17], ⟨areaIndex (2,5,6), true, (60851/500000)⟩⟩, ⟨.polynomial 7, [38, 47, 26, 53, 35, 48, 8], ⟨areaIndex (0,4,6), true, (71839/500000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (0,4,6), true, (71839/500000)⟩, ⟨areaIndex (2,5,6), true, (60851/500000)⟩, ⟨areaIndex (0,3,1), true, (27113/250000)⟩, ⟨areaIndex (3,4,7), true, (127803/1000000)⟩, ⟨areaIndex (3,4,6), true, (105997/1000000)⟩, ⟨areaIndex (2,3,1), true, (109377/1000000)⟩, ⟨areaIndex (3,1,7), false, (138099/200000)⟩, ⟨areaIndex (4,1,6), false, (138099/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [53, 34, 30, 2, 0, 35, 10], ⟨areaIndex (0,5,6), true, (37831/250000)⟩⟩, ⟨.polynomial 9, [2, 29, 23, 45, 41, 32, 8], ⟨areaIndex (2,5,7), true, (3271/31250)⟩⟩, ⟨.polynomial 10, [54, 24, 30, 1, 53, 26, 10], ⟨areaIndex (0,1,7), true, (117441/1000000)⟩⟩, ⟨.polynomial 11, [34, 43, 44, 29, 47, 25, 16], ⟨areaIndex (1,6,7), true, (2196/15625)⟩⟩, ⟨.polynomial 12, [58, 4, 8], ⟨areaIndex (0,3,4), true, (13707/40000)⟩⟩, ⟨.polynomial 13, [56, 2, 33], ⟨areaIndex (0,4,1), true, (303441/1000000)⟩⟩, ⟨.polynomial 14, [52, 49, 10], ⟨areaIndex (2,3,4), true, (291997/1000000)⟩⟩, ⟨.polynomial 15, [49, 5, 36], ⟨areaIndex (2,4,5), true, (18167/62500)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (2,4,5), true, (18167/62500)⟩, ⟨areaIndex (2,3,4), true, (291997/1000000)⟩, ⟨areaIndex (0,4,1), true, (303441/1000000)⟩, ⟨areaIndex (0,3,4), true, (13707/40000)⟩, ⟨areaIndex (1,6,7), true, (2196/15625)⟩, ⟨areaIndex (0,1,7), true, (117441/1000000)⟩, ⟨areaIndex (2,5,7), true, (3271/31250)⟩, ⟨areaIndex (0,5,6), true, (37831/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [2, 25], ⟨areaIndex (0,5,1), true, (107903/1000000)⟩⟩, ⟨.polynomial 17, [2], ⟨areaIndex (2,3,1), true, (291997/1000000)⟩⟩, ⟨.polynomial 18, [49], ⟨areaIndex (4,5,1), false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [29, 43, 59, 65, 5, 50, 38], ⟨areaIndex (4,1,6), true, (70161/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [30, 44, 60, 66, 63, 15, 37], ⟨areaIndex (4,6,7), true, (49343/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [30, 42, 63, 64, 70, 56, 14], ⟨areaIndex (2,6,7), true, (97049/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [30, 42, 11, 65, 9, 53], ⟨areaIndex (3,4,7), true, (128037/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,1, false⟩, [31, 43, 12, 66, 17, 25], ⟨areaIndex (3,1,7), false, (10103/15625)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (3,1,7), false, (10103/15625)⟩, ⟨areaIndex (3,4,7), true, (128037/1000000)⟩, ⟨areaIndex (2,6,7), true, (97049/1000000)⟩, ⟨areaIndex (4,6,7), true, (49343/500000)⟩, ⟨areaIndex (4,1,6), true, (70161/200000)⟩, ⟨areaIndex (4,5,1), false, (153/500)⟩, ⟨areaIndex (2,3,1), true, (291997/1000000)⟩, ⟨areaIndex (0,5,1), true, (107903/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [31, 20, 59, 62, 75, 71, 69], ⟨areaIndex (0,5,6), true, (299/1250)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [32, 21, 60, 63, 75, 19, 11], ⟨areaIndex (0,1,6), true, (12483/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [28, 6, 52, 22, 79, 78, 76], ⟨areaIndex (0,2,6), true, (101589/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [29, 7, 53, 23, 30, 8], ⟨areaIndex (4,5,6), false, (39879/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,1, false⟩, [30, 8, 54, 24, 55, 51], ⟨areaIndex (5,1,6), true, (22601/100000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [5, 17, 54, 55, 60, 6], ⟨areaIndex (3,4,6), true, (59117/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,5, true⟩, [2, 44, 9, 51, 75, 5], ⟨areaIndex (0,5,7), true, (120847/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [3, 45, 10, 52, 17, 14, 5], ⟨areaIndex (0,1,7), true, (3149/20000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (0,1,7), true, (3149/20000)⟩, ⟨areaIndex (0,5,7), true, (120847/1000000)⟩, ⟨areaIndex (3,4,6), true, (59117/500000)⟩, ⟨areaIndex (5,1,6), true, (22601/100000)⟩, ⟨areaIndex (4,5,6), false, (39879/100000)⟩, ⟨areaIndex (0,2,6), true, (101589/1000000)⟩, ⟨areaIndex (0,1,6), true, (12483/100000)⟩, ⟨areaIndex (0,5,6), true, (299/1250)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 3,1, true⟩, [4, 46, 11, 53, 63, 59, 58], ⟨areaIndex (3,1,7), true, (17089/50000)⟩⟩, ⟨.polynomial 19, [79, 25, 3], ⟨areaIndex (0,3,4), true, (11091/31250)⟩⟩, ⟨.polynomial 20, [77, 3, 55], ⟨areaIndex (0,4,5), true, (306847/1000000)⟩⟩, ⟨.polynomial 21, [78, 3, 55], ⟨areaIndex (0,4,1), true, (6869/20000)⟩⟩, ⟨.polynomial 22, [74, 71, 6], ⟨areaIndex (2,3,4), true, (152117/500000)⟩⟩, ⟨.polynomial 0, [39, 7, 63], ⟨areaIndex (4,1,6), false, (665261/1000000)⟩⟩, ⟨.polynomial 23, [59, 17, 52], ⟨areaIndex (4,5,6), true, (142343/500000)⟩⟩, ⟨.polynomial 4, [5, 59, 82, 70, 47], ⟨areaIndex (3,4,7), true, (32387/250000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (3,4,7), true, (32387/250000)⟩, ⟨areaIndex (4,5,6), true, (142343/500000)⟩, ⟨areaIndex (4,1,6), false, (665261/1000000)⟩, ⟨areaIndex (2,3,4), true, (152117/500000)⟩, ⟨areaIndex (0,4,1), true, (6869/20000)⟩, ⟨areaIndex (0,4,5), true, (306847/1000000)⟩, ⟨areaIndex (0,3,4), true, (11091/31250)⟩, ⟨areaIndex (3,1,7), true, (17089/50000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 24, [5, 54, 15, 61, 12], ⟨areaIndex (0,5,7), true, (127341/1000000)⟩⟩, ⟨.polynomial 5, [91, 72, 5, 23, 45], ⟨areaIndex (0,3,1), true, (94027/500000)⟩⟩, ⟨.polynomial 7, [73, 82, 61, 88, 70, 16, 43], ⟨areaIndex (0,4,6), true, (2312/15625)⟩⟩, ⟨.polynomial 25, [27, 69, 4, 25, 78, 70, 45], ⟨areaIndex (2,5,6), true, (45531/250000)⟩⟩, ⟨.polynomial 9, [0, 64, 58, 80, 22, 67, 6], ⟨areaIndex (2,5,7), true, (117841/1000000)⟩⟩, ⟨.polynomial 10, [9, 59, 65, 20, 88, 16, 17], ⟨areaIndex (0,1,7), true, (188583/1000000)⟩⟩, ⟨.polynomial 12, [92, 3, 16], ⟨areaIndex (0,3,4), true, (179601/500000)⟩⟩, ⟨.polynomial 26, [90, 6, 68], ⟨areaIndex (0,4,5), true, (313341/1000000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (0,4,5), true, (313341/1000000)⟩, ⟨areaIndex (0,3,4), true, (179601/500000)⟩, ⟨areaIndex (0,1,7), true, (188583/1000000)⟩, ⟨areaIndex (2,5,7), true, (117841/1000000)⟩, ⟨areaIndex (2,5,6), true, (45531/250000)⟩, ⟨areaIndex (0,4,6), true, (2312/15625)⟩, ⟨areaIndex (0,3,1), true, (94027/500000)⟩, ⟨areaIndex (0,5,7), true, (127341/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 13, [91, 2, 68], ⟨areaIndex (0,4,1), true, (374583/1000000)⟩⟩, ⟨.polynomial 15, [83, 4, 70], ⟨areaIndex (2,4,5), true, (303841/1000000)⟩⟩, ⟨.polynomial 16, [1, 59], ⟨areaIndex (0,5,1), true, (133201/1000000)⟩⟩, ⟨.polynomial 17, [14], ⟨areaIndex (2,3,1), true, (152117/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [62, 76, 92, 98, 3, 83, 71], ⟨areaIndex (4,1,6), true, (36243/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [63, 77, 93, 99, 96, 13, 70], ⟨areaIndex (4,6,7), true, (24743/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [64, 78, 94, 100, 8, 21, 67], ⟨areaIndex (1,6,7), true, (149269/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [64, 76, 14, 98, 28, 90, 11], ⟨areaIndex (2,6,7), true, (3337/31250)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (2,6,7), true, (3337/31250)⟩, ⟨areaIndex (1,6,7), true, (149269/1000000)⟩, ⟨areaIndex (4,6,7), true, (24743/250000)⟩, ⟨areaIndex (4,1,6), true, (36243/100000)⟩, ⟨areaIndex (2,3,1), true, (152117/500000)⟩, ⟨areaIndex (0,5,1), true, (133201/1000000)⟩, ⟨areaIndex (2,4,5), true, (303841/1000000)⟩, ⟨areaIndex (0,4,1), true, (374583/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [64, 76, 10, 99, 9, 87], ⟨areaIndex (3,4,7), true, (65039/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,1, false⟩, [65, 77, 11, 100, 15, 59], ⟨areaIndex (3,1,7), false, (15919/25000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [65, 28, 93, 96, 109, 105, 10], ⟨areaIndex (0,5,6), true, (244039/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [66, 29, 94, 97, 109, 17, 10], ⟨areaIndex (0,1,6), true, (18259/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [62, 7, 86, 30, 63, 41], ⟨areaIndex (4,5,6), false, (24783/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,1, false⟩, [63, 8, 87, 31, 88, 84], ⟨areaIndex (5,1,6), true, (116533/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [4, 7, 87, 88, 93, 5], ⟨areaIndex (3,4,6), true, (60179/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,5, true⟩, [2, 77, 9, 84, 15, 4], ⟨areaIndex (0,5,7), true, (5229/40000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (0,5,7), true, (5229/40000)⟩, ⟨areaIndex (3,4,6), true, (60179/500000)⟩, ⟨areaIndex (5,1,6), true, (116533/500000)⟩, ⟨areaIndex (4,5,6), false, (24783/62500)⟩, ⟨areaIndex (0,1,6), true, (18259/125000)⟩, ⟨areaIndex (0,5,6), true, (244039/1000000)⟩, ⟨areaIndex (3,1,7), false, (15919/25000)⟩, ⟨areaIndex (3,4,7), true, (65039/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [3, 78, 10, 85, 15, 13, 4], ⟨areaIndex (0,1,7), true, (3013/15625)⟩⟩, ⟨.polynomial 19, [111, 22, 2], ⟨areaIndex (0,3,4), true, (180663/500000)⟩⟩, ⟨.polynomial 20, [109, 2, 87], ⟨areaIndex (0,4,5), true, (12669/40000)⟩⟩, ⟨.polynomial 21, [110, 2, 87], ⟨areaIndex (0,4,1), true, (23677/62500)⟩⟩, ⟨.polynomial 22, [106, 103, 5], ⟨areaIndex (2,3,4), true, (153179/500000)⟩⟩, ⟨.polynomial 0, [71, 6, 95], ⟨areaIndex (4,1,6), false, (663137/1000000)⟩⟩, ⟨.polynomial 23, [91, 16, 84], ⟨areaIndex (4,5,6), true, (71243/250000)⟩⟩, ⟨.polynomial 4, [5, 91, 114, 102, 79], ⟨areaIndex (3,4,7), true, (130341/1000000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (3,4,7), true, (130341/1000000)⟩, ⟨areaIndex (4,5,6), true, (71243/250000)⟩, ⟨areaIndex (4,1,6), false, (663137/1000000)⟩, ⟨areaIndex (2,3,4), true, (153179/500000)⟩, ⟨areaIndex (0,4,1), true, (23677/62500)⟩, ⟨areaIndex (0,4,5), true, (12669/40000)⟩, ⟨areaIndex (0,3,4), true, (180663/500000)⟩, ⟨areaIndex (0,1,7), true, (3013/15625)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 24, [5, 86, 13, 93, 11], ⟨areaIndex (0,5,7), true, (131519/1000000)⟩⟩, ⟨.polynomial 5, [123, 104, 5, 21, 77], ⟨areaIndex (0,3,1), true, (20513/100000)⟩⟩, ⟨.polynomial 7, [105, 114, 93, 120, 102, 14, 75], ⟨areaIndex (0,4,6), true, (150831/1000000)⟩⟩, ⟨.polynomial 25, [25, 101, 4, 23, 110, 102, 77], ⟨areaIndex (2,5,6), true, (46899/250000)⟩⟩, ⟨.polynomial 9, [0, 96, 90, 112, 20, 99, 6], ⟨areaIndex (2,5,7), true, (120799/1000000)⟩⟩, ⟨.polynomial 10, [9, 91, 97, 18, 120, 15, 16], ⟨areaIndex (0,1,7), true, (200747/1000000)⟩⟩, ⟨.polynomial 27, [105, 22, 111, 103, 26, 92, 84], ⟨areaIndex (1,6,7), true, (77551/500000)⟩⟩, ⟨.polynomial 12, [125, 4, 16], ⟨areaIndex (0,3,4), true, (364189/1000000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (0,3,4), true, (364189/1000000)⟩, ⟨areaIndex (1,6,7), true, (77551/500000)⟩, ⟨areaIndex (0,1,7), true, (200747/1000000)⟩, ⟨areaIndex (2,5,7), true, (120799/1000000)⟩, ⟨areaIndex (2,5,6), true, (46899/250000)⟩, ⟨areaIndex (0,4,6), true, (150831/1000000)⟩, ⟨areaIndex (0,3,1), true, (20513/100000)⟩, ⟨areaIndex (0,5,7), true, (131519/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 26, [123, 7, 101], ⟨areaIndex (0,4,5), true, (317519/1000000)⟩⟩, ⟨.polynomial 13, [124, 3, 101], ⟨areaIndex (0,4,1), true, (386747/1000000)⟩⟩, ⟨.polynomial 15, [116, 5, 103], ⟨areaIndex (2,4,5), true, (306799/1000000)⟩⟩, ⟨.polynomial 17, [14], ⟨areaIndex (2,3,1), true, (153179/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [94, 108, 124, 130, 2, 115, 103], ⟨areaIndex (4,1,6), true, (364417/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [95, 109, 125, 131, 128, 13, 102], ⟨areaIndex (4,6,7), true, (99101/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [95, 107, 13, 129, 59, 121, 10], ⟨areaIndex (2,6,7), true, (26889/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [95, 107, 9, 130, 7, 118], ⟨areaIndex (3,4,7), true, (65347/500000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (3,4,7), true, (65347/500000)⟩, ⟨areaIndex (2,6,7), true, (26889/250000)⟩, ⟨areaIndex (4,6,7), true, (99101/1000000)⟩, ⟨areaIndex (4,1,6), true, (364417/1000000)⟩, ⟨areaIndex (2,3,1), true, (153179/500000)⟩, ⟨areaIndex (2,4,5), true, (306799/1000000)⟩, ⟨areaIndex (0,4,1), true, (386747/1000000)⟩, ⟨areaIndex (0,4,5), true, (317519/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 3,1, false⟩, [96, 108, 10, 131, 14, 90], ⟨areaIndex (3,1,7), false, (634651/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [96, 26, 124, 127, 140, 136, 8], ⟨areaIndex (0,5,6), true, (244627/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [97, 27, 125, 128, 140, 16, 8], ⟨areaIndex (0,1,6), true, (9387/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [93, 6, 117, 28, 94, 72], ⟨areaIndex (4,5,6), false, (79227/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,1, false⟩, [94, 7, 118, 29, 119, 115], ⟨areaIndex (5,1,6), true, (7321/31250)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [4, 14, 118, 119, 124, 5], ⟨areaIndex (3,4,6), true, (7553/62500)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,5, true⟩, [2, 108, 8, 115, 13, 4], ⟨areaIndex (0,5,7), true, (65987/500000)⟩⟩, ⟨.polynomial 19, [141, 20, 1], ⟨areaIndex (0,3,4), true, (364679/1000000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (0,3,4), true, (364679/1000000)⟩, ⟨areaIndex (0,5,7), true, (65987/500000)⟩, ⟨areaIndex (3,4,6), true, (7553/62500)⟩, ⟨areaIndex (5,1,6), true, (7321/31250)⟩, ⟨areaIndex (4,5,6), false, (79227/200000)⟩, ⟨areaIndex (0,1,6), true, (9387/62500)⟩, ⟨areaIndex (0,5,6), true, (244627/1000000)⟩, ⟨areaIndex (3,1,7), false, (634651/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 20, [139, 1, 117], ⟨areaIndex (0,4,5), true, (158987/500000)⟩⟩, ⟨.polynomial 22, [135, 132, 3], ⟨areaIndex (2,3,4), true, (9589/31250)⟩⟩, ⟨.polynomial 0, [100, 4, 124], ⟨areaIndex (4,1,6), false, (662647/1000000)⟩⟩, ⟨.polynomial 23, [120, 13, 113], ⟨areaIndex (4,5,6), true, (285101/1000000)⟩⟩, ⟨.polynomial 4, [4, 120, 143, 131, 108], ⟨areaIndex (3,4,7), true, (26151/200000)⟩⟩, ⟨.polynomial 24, [4, 115, 11, 122, 9], ⟨areaIndex (0,5,7), true, (1651/12500)⟩⟩, ⟨.polynomial 5, [152, 133, 20, 18, 106], ⟨areaIndex (0,3,1), true, (104407/500000)⟩⟩, ⟨.polynomial 7, [134, 143, 122, 149, 131, 12, 104], ⟨areaIndex (0,4,6), true, (75693/500000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (0,4,6), true, (75693/500000)⟩, ⟨areaIndex (0,3,1), true, (104407/500000)⟩, ⟨areaIndex (0,5,7), true, (1651/12500)⟩, ⟨areaIndex (3,4,7), true, (26151/200000)⟩, ⟨areaIndex (4,5,6), true, (285101/1000000)⟩, ⟨areaIndex (4,1,6), false, (662647/1000000)⟩, ⟨areaIndex (2,3,4), true, (9589/31250)⟩, ⟨areaIndex (0,4,5), true, (158987/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 25, [21, 130, 4, 20, 139, 131, 106], ⟨areaIndex (2,5,6), true, (37729/200000)⟩⟩, ⟨.polynomial 9, [0, 125, 119, 141, 18, 128, 6], ⟨areaIndex (2,5,7), true, (121179/1000000)⟩⟩, ⟨.polynomial 10, [24, 120, 126, 16, 149, 13, 14], ⟨areaIndex (0,1,7), true, (101613/500000)⟩⟩, ⟨.polynomial 27, [134, 20, 140, 132, 23, 121, 113], ⟨areaIndex (1,6,7), true, (155909/1000000)⟩⟩, ⟨.polynomial 12, [154, 4, 14], ⟨areaIndex (0,3,4), true, (182617/500000)⟩⟩, ⟨.polynomial 26, [152, 7, 130], ⟨areaIndex (0,4,5), true, (994/3125)⟩⟩, ⟨.polynomial 13, [153, 3, 130], ⟨areaIndex (0,4,1), true, (194613/500000)⟩⟩, ⟨.polynomial 15, [145, 5, 132], ⟨areaIndex (2,4,5), true, (307179/1000000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (2,4,5), true, (307179/1000000)⟩, ⟨areaIndex (0,4,1), true, (194613/500000)⟩, ⟨areaIndex (0,4,5), true, (994/3125)⟩, ⟨areaIndex (0,3,4), true, (182617/500000)⟩, ⟨areaIndex (1,6,7), true, (155909/1000000)⟩, ⟨areaIndex (0,1,7), true, (101613/500000)⟩, ⟨areaIndex (2,5,7), true, (121179/1000000)⟩, ⟨areaIndex (2,5,6), true, (37729/200000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 17, [14], ⟨areaIndex (2,3,1), true, (9589/31250)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [123, 137, 153, 159, 2, 144, 132], ⟨areaIndex (4,1,6), true, (182411/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [124, 138, 154, 160, 157, 13, 131], ⟨areaIndex (4,6,7), true, (99169/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [124, 136, 13, 158, 88, 150, 10], ⟨areaIndex (2,6,7), true, (13463/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [124, 136, 9, 159, 7, 147], ⟨areaIndex (3,4,7), true, (130823/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,1, false⟩, [125, 137, 10, 160, 14, 119], ⟨areaIndex (3,1,7), false, (158549/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [125, 24, 153, 156, 169, 165, 8], ⟨areaIndex (0,5,6), true, (122353/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [126, 25, 154, 157, 169, 16, 8], ⟨areaIndex (0,1,6), true, (151061/1000000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (0,1,6), true, (151061/1000000)⟩, ⟨areaIndex (0,5,6), true, (122353/500000)⟩, ⟨areaIndex (3,1,7), false, (158549/250000)⟩, ⟨areaIndex (3,4,7), true, (130823/1000000)⟩, ⟨areaIndex (2,6,7), true, (13463/125000)⟩, ⟨areaIndex (4,6,7), true, (99169/1000000)⟩, ⟨areaIndex (4,1,6), true, (182411/500000)⟩, ⟨areaIndex (2,3,1), true, (9589/31250)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [122, 6, 146, 26, 123, 101], ⟨areaIndex (4,5,6), false, (79209/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,1, false⟩, [123, 7, 147, 27, 148, 144], ⟨areaIndex (5,1,6), true, (234517/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [4, 14, 147, 148, 153, 5], ⟨areaIndex (3,4,6), true, (120953/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,5, true⟩, [2, 137, 8, 144, 13, 4], ⟨areaIndex (0,5,7), true, (66077/500000)⟩⟩, ⟨.polynomial 19, [170, 20, 1], ⟨areaIndex (0,3,4), true, (365339/1000000)⟩⟩, ⟨.polynomial 20, [168, 1, 146], ⟨areaIndex (0,4,5), true, (159077/500000)⟩⟩, ⟨.polynomial 22, [164, 161, 3], ⟨areaIndex (2,3,4), true, (306953/1000000)⟩⟩, ⟨.polynomial 0, [129, 4, 153], ⟨areaIndex (4,1,6), false, (331271/500000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (4,1,6), false, (331271/500000)⟩, ⟨areaIndex (2,3,4), true, (306953/1000000)⟩, ⟨areaIndex (0,4,5), true, (159077/500000)⟩, ⟨areaIndex (0,3,4), true, (365339/1000000)⟩, ⟨areaIndex (0,5,7), true, (66077/500000)⟩, ⟨areaIndex (3,4,6), true, (120953/1000000)⟩, ⟨areaIndex (5,1,6), true, (234517/1000000)⟩, ⟨areaIndex (4,5,6), false, (79209/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 23, [149, 13, 142], ⟨areaIndex (4,5,6), true, (285169/1000000)⟩⟩, ⟨.polynomial 4, [4, 149, 172, 160, 137], ⟨areaIndex (3,4,7), true, (32709/250000)⟩⟩, ⟨.polynomial 24, [4, 144, 11, 151, 9], ⟨areaIndex (0,5,7), true, (132171/1000000)⟩⟩, ⟨.polynomial 5, [181, 162, 20, 18, 135], ⟨areaIndex (0,3,1), true, (209899/1000000)⟩⟩, ⟨.polynomial 7, [163, 172, 151, 178, 160, 12, 133], ⟨areaIndex (0,4,6), true, (151503/1000000)⟩⟩, ⟨.polynomial 25, [21, 159, 4, 20, 168, 160, 135], ⟨areaIndex (2,5,6), true, (188869/1000000)⟩⟩, ⟨.polynomial 9, [0, 154, 148, 170, 18, 157, 6], ⟨areaIndex (2,5,7), true, (121257/1000000)⟩⟩, ⟨.polynomial 10, [24, 149, 155, 16, 178, 13, 14], ⟨areaIndex (0,1,7), true, (20393/100000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (0,1,7), true, (20393/100000)⟩, ⟨areaIndex (2,5,7), true, (121257/1000000)⟩, ⟨areaIndex (2,5,6), true, (188869/1000000)⟩, ⟨areaIndex (0,4,6), true, (151503/1000000)⟩, ⟨areaIndex (0,3,1), true, (209899/1000000)⟩, ⟨areaIndex (0,5,7), true, (132171/1000000)⟩, ⟨areaIndex (3,4,7), true, (32709/250000)⟩, ⟨areaIndex (4,5,6), true, (285169/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 27, [163, 20, 169, 161, 23, 150, 142], ⟨areaIndex (1,6,7), true, (78037/500000)⟩⟩, ⟨.polynomial 12, [183, 4, 14], ⟨areaIndex (0,3,4), true, (22841/62500)⟩⟩, ⟨.polynomial 26, [181, 7, 159], ⟨areaIndex (0,4,5), true, (318171/1000000)⟩⟩, ⟨.polynomial 13, [182, 3, 159], ⟨areaIndex (0,4,1), true, (38993/100000)⟩⟩, ⟨.polynomial 15, [174, 5, 161], ⟨areaIndex (2,4,5), true, (307257/1000000)⟩⟩, ⟨.polynomial 17, [14], ⟨areaIndex (2,3,1), true, (306953/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [152, 166, 182, 188, 2, 173, 161], ⟨areaIndex (4,1,6), true, (364937/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [153, 167, 183, 189, 186, 13, 160], ⟨areaIndex (4,6,7), true, (49591/500000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (4,6,7), true, (49591/500000)⟩, ⟨areaIndex (4,1,6), true, (364937/1000000)⟩, ⟨areaIndex (2,3,1), true, (306953/1000000)⟩, ⟨areaIndex (2,4,5), true, (307257/1000000)⟩, ⟨areaIndex (0,4,1), true, (38993/100000)⟩, ⟨areaIndex (0,4,5), true, (318171/1000000)⟩, ⟨areaIndex (0,3,4), true, (22841/62500)⟩, ⟨areaIndex (1,6,7), true, (78037/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [153, 165, 13, 187, 117, 179, 10], ⟨areaIndex (2,6,7), true, (13467/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [153, 165, 9, 188, 7, 176], ⟨areaIndex (3,4,7), true, (130851/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,1, false⟩, [154, 166, 10, 189, 14, 148], ⟨areaIndex (3,1,7), false, (317031/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [154, 24, 182, 185, 198, 194, 8], ⟨areaIndex (0,5,6), true, (244719/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [155, 25, 183, 186, 198, 16, 8], ⟨areaIndex (0,1,6), true, (151313/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [151, 6, 175, 26, 152, 130], ⟨areaIndex (4,5,6), false, (15841/40000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,1, false⟩, [152, 7, 176, 27, 177, 173], ⟨areaIndex (5,1,6), true, (234587/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [4, 14, 176, 177, 182, 5], ⟨areaIndex (3,4,6), true, (120983/1000000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (3,4,6), true, (120983/1000000)⟩, ⟨areaIndex (5,1,6), true, (234587/1000000)⟩, ⟨areaIndex (4,5,6), false, (15841/40000)⟩, ⟨areaIndex (0,1,6), true, (151313/1000000)⟩, ⟨areaIndex (0,5,6), true, (244719/1000000)⟩, ⟨areaIndex (3,1,7), false, (317031/500000)⟩, ⟨areaIndex (3,4,7), true, (130851/1000000)⟩, ⟨areaIndex (2,6,7), true, (13467/125000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 0,5, true⟩, [2, 166, 8, 173, 13, 4], ⟨areaIndex (0,5,7), true, (26437/200000)⟩⟩, ⟨.polynomial 19, [199, 20, 1], ⟨areaIndex (0,3,4), true, (182743/500000)⟩⟩, ⟨.polynomial 20, [197, 1, 175], ⟨areaIndex (0,4,5), true, (63637/200000)⟩⟩, ⟨.polynomial 22, [193, 190, 3], ⟨areaIndex (2,3,4), true, (306983/1000000)⟩⟩, ⟨.polynomial 0, [158, 4, 182], ⟨areaIndex (4,1,6), false, (41407/62500)⟩⟩, ⟨.polynomial 23, [178, 13, 171], ⟨areaIndex (4,5,6), true, (142591/500000)⟩⟩, ⟨.polynomial 4, [4, 178, 201, 189, 166], ⟨areaIndex (3,4,7), true, (65427/500000)⟩⟩, ⟨.polynomial 24, [4, 173, 11, 180, 9], ⟨areaIndex (0,5,7), true, (33047/250000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (0,5,7), true, (33047/250000)⟩, ⟨areaIndex (3,4,7), true, (65427/500000)⟩, ⟨areaIndex (4,5,6), true, (142591/500000)⟩, ⟨areaIndex (4,1,6), false, (41407/62500)⟩, ⟨areaIndex (2,3,4), true, (306983/1000000)⟩, ⟨areaIndex (0,4,5), true, (63637/200000)⟩, ⟨areaIndex (0,3,4), true, (182743/500000)⟩, ⟨areaIndex (0,5,7), true, (26437/200000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 5, [210, 191, 20, 18, 164], ⟨areaIndex (0,3,1), true, (13137/62500)⟩⟩, ⟨.polynomial 7, [192, 201, 180, 207, 189, 12, 162], ⟨areaIndex (0,4,6), true, (151537/1000000)⟩⟩, ⟨.polynomial 25, [21, 188, 4, 20, 197, 189, 164], ⟨areaIndex (2,5,6), true, (47229/250000)⟩⟩, ⟨.polynomial 9, [0, 183, 177, 199, 18, 186, 6], ⟨areaIndex (2,5,7), true, (4851/40000)⟩⟩, ⟨.polynomial 10, [24, 178, 184, 16, 207, 13, 14], ⟨areaIndex (0,1,7), true, (1633/8000)⟩⟩, ⟨.polynomial 27, [192, 20, 198, 190, 23, 179, 171], ⟨areaIndex (1,6,7), true, (15611/100000)⟩⟩, ⟨.polynomial 12, [212, 4, 14], ⟨areaIndex (0,3,4), true, (4569/12500)⟩⟩, ⟨.polynomial 26, [210, 7, 188], ⟨areaIndex (0,4,5), true, (79547/250000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (0,4,5), true, (79547/250000)⟩, ⟨areaIndex (0,3,4), true, (4569/12500)⟩, ⟨areaIndex (1,6,7), true, (15611/100000)⟩, ⟨areaIndex (0,1,7), true, (1633/8000)⟩, ⟨areaIndex (2,5,7), true, (4851/40000)⟩, ⟨areaIndex (2,5,6), true, (47229/250000)⟩, ⟨areaIndex (0,4,6), true, (151537/1000000)⟩, ⟨areaIndex (0,3,1), true, (13137/62500)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 13, [211, 3, 188], ⟨areaIndex (0,4,1), true, (3121/8000)⟩⟩, ⟨.polynomial 15, [203, 5, 190], ⟨areaIndex (2,4,5), true, (12291/40000)⟩⟩, ⟨.polynomial 17, [14], ⟨areaIndex (2,3,1), true, (306983/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [181, 195, 211, 217, 2, 202, 190], ⟨areaIndex (4,1,6), true, (364969/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [182, 196, 212, 218, 215, 13, 189], ⟨areaIndex (4,6,7), true, (19837/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [182, 194, 13, 216, 146, 208, 10], ⟨areaIndex (2,6,7), true, (107743/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [182, 194, 9, 217, 7, 205], ⟨areaIndex (3,4,7), true, (130859/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,1, false⟩, [183, 195, 10, 218, 14, 177], ⟨areaIndex (3,1,7), false, (317013/500000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (3,1,7), false, (317013/500000)⟩, ⟨areaIndex (3,4,7), true, (130859/1000000)⟩, ⟨areaIndex (2,6,7), true, (107743/1000000)⟩, ⟨areaIndex (4,6,7), true, (19837/200000)⟩, ⟨areaIndex (4,1,6), true, (364969/1000000)⟩, ⟨areaIndex (2,3,1), true, (306983/1000000)⟩, ⟨areaIndex (2,4,5), true, (12291/40000)⟩, ⟨areaIndex (0,4,1), true, (3121/8000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [183, 24, 211, 214, 227, 223, 8], ⟨areaIndex (0,5,6), true, (122361/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [184, 25, 212, 215, 227, 16, 8], ⟨areaIndex (0,1,6), true, (151381/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [180, 6, 204, 26, 181, 159], ⟨areaIndex (4,5,6), false, (19801/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,1, false⟩, [181, 7, 205, 27, 206, 202], ⟨areaIndex (5,1,6), true, (234607/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [4, 14, 205, 206, 211, 5], ⟨areaIndex (3,4,6), true, (120991/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,5, true⟩, [2, 195, 8, 202, 13, 4], ⟨areaIndex (0,5,7), true, (132191/1000000)⟩⟩, ⟨.polynomial 19, [228, 20, 1], ⟨areaIndex (0,3,4), true, (45691/125000)⟩⟩, ⟨.polynomial 20, [226, 1, 204], ⟨areaIndex (0,4,5), true, (318191/1000000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (0,4,5), true, (318191/1000000)⟩, ⟨areaIndex (0,3,4), true, (45691/125000)⟩, ⟨areaIndex (0,5,7), true, (132191/1000000)⟩, ⟨areaIndex (3,4,6), true, (120991/1000000)⟩, ⟨areaIndex (5,1,6), true, (234607/1000000)⟩, ⟨areaIndex (4,5,6), false, (19801/50000)⟩, ⟨areaIndex (0,1,6), true, (151381/1000000)⟩, ⟨areaIndex (0,5,6), true, (122361/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 22, [222, 219, 3], ⟨areaIndex (2,3,4), true, (306991/1000000)⟩⟩, ⟨.polynomial 0, [187, 4, 211], ⟨areaIndex (4,1,6), false, (82813/125000)⟩⟩, ⟨.polynomial 23, [207, 13, 200], ⟨areaIndex (4,5,6), true, (57037/200000)⟩⟩, ⟨.polynomial 4, [4, 207, 230, 218, 195], ⟨areaIndex (3,4,7), true, (6543/50000)⟩⟩, ⟨.polynomial 24, [4, 202, 11, 209, 9], ⟨areaIndex (0,5,7), true, (4131/31250)⟩⟩, ⟨.polynomial 5, [239, 220, 20, 18, 193], ⟨areaIndex (0,3,1), true, (210273/1000000)⟩⟩, ⟨.polynomial 7, [221, 230, 209, 236, 218, 12, 191], ⟨areaIndex (0,4,6), true, (151547/1000000)⟩⟩, ⟨.polynomial 25, [21, 217, 4, 20, 226, 218, 193], ⟨areaIndex (2,5,6), true, (2952/15625)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (2,5,6), true, (2952/15625)⟩, ⟨areaIndex (0,4,6), true, (151547/1000000)⟩, ⟨areaIndex (0,3,1), true, (210273/1000000)⟩, ⟨areaIndex (0,5,7), true, (4131/31250)⟩, ⟨areaIndex (3,4,7), true, (6543/50000)⟩, ⟨areaIndex (4,5,6), true, (57037/200000)⟩, ⟨areaIndex (4,1,6), false, (82813/125000)⟩, ⟨areaIndex (2,3,4), true, (306991/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 9, [0, 212, 206, 228, 18, 215, 6], ⟨areaIndex (2,5,7), true, (379/3125)⟩⟩, ⟨.polynomial 10, [24, 207, 213, 16, 236, 13, 14], ⟨areaIndex (0,1,7), true, (204179/1000000)⟩⟩, ⟨.polynomial 27, [221, 20, 227, 219, 23, 208, 200], ⟨areaIndex (1,6,7), true, (156119/1000000)⟩⟩, ⟨.polynomial 12, [241, 4, 14], ⟨areaIndex (0,3,4), true, (182769/500000)⟩⟩, ⟨.polynomial 26, [239, 7, 217], ⟨areaIndex (0,4,5), true, (19887/62500)⟩⟩, ⟨.polynomial 13, [240, 3, 217], ⟨areaIndex (0,4,1), true, (390179/1000000)⟩⟩, ⟨.polynomial 15, [232, 5, 219], ⟨areaIndex (2,4,5), true, (3841/12500)⟩⟩, ⟨.polynomial 17, [14], ⟨areaIndex (2,3,1), true, (306991/1000000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (2,3,1), true, (306991/1000000)⟩, ⟨areaIndex (2,4,5), true, (3841/12500)⟩, ⟨areaIndex (0,4,1), true, (390179/1000000)⟩, ⟨areaIndex (0,4,5), true, (19887/62500)⟩, ⟨areaIndex (0,3,4), true, (182769/500000)⟩, ⟨areaIndex (1,6,7), true, (156119/1000000)⟩, ⟨areaIndex (0,1,7), true, (204179/1000000)⟩, ⟨areaIndex (2,5,7), true, (379/3125)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [210, 224, 240, 246, 2, 231, 219], ⟨areaIndex (4,1,6), true, (182489/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [211, 225, 241, 247, 244, 13, 218], ⟨areaIndex (4,6,7), true, (49593/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [211, 223, 13, 245, 175, 237, 10], ⟨areaIndex (2,6,7), true, (3367/31250)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [211, 223, 9, 246, 7, 234], ⟨areaIndex (3,4,7), true, (130861/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,1, false⟩, [212, 224, 10, 247, 14, 206], ⟨areaIndex (3,1,7), false, (19813/31250)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [207, 4, 231, 24, 208, 186], ⟨areaIndex (4,5,6), false, (198009/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,1, false⟩, [208, 5, 232, 25, 233, 229], ⟨areaIndex (5,1,6), true, (58653/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [2, 12, 232, 233, 238, 3], ⟨areaIndex (3,4,6), true, (120993/1000000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (3,4,6), true, (120993/1000000)⟩, ⟨areaIndex (5,1,6), true, (58653/250000)⟩, ⟨areaIndex (4,5,6), false, (198009/500000)⟩, ⟨areaIndex (3,1,7), false, (19813/31250)⟩, ⟨areaIndex (3,4,7), true, (130861/1000000)⟩, ⟨areaIndex (2,6,7), true, (3367/31250)⟩, ⟨areaIndex (4,6,7), true, (49593/500000)⟩, ⟨areaIndex (4,1,6), true, (182489/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 0,5, true⟩, [2, 222, 6, 229, 11, 31], ⟨areaIndex (0,5,7), true, (132193/1000000)⟩⟩, ⟨.polynomial 22, [247, 244, 1], ⟨areaIndex (2,3,4), true, (306993/1000000)⟩⟩, ⟨.polynomial 0, [212, 2, 236], ⟨areaIndex (4,1,6), false, (331251/500000)⟩⟩, ⟨.polynomial 23, [232, 9, 225], ⟨areaIndex (4,5,6), true, (142593/500000)⟩⟩, ⟨.polynomial 5, [262, 243, 14, 12, 216], ⟨areaIndex (0,3,1), true, (26287/125000)⟩⟩, ⟨.polynomial 25, [14, 239, 1, 13, 248, 240, 215], ⟨areaIndex (2,5,6), true, (47233/250000)⟩⟩, ⟨.polynomial 9, [0, 234, 228, 250, 11, 237, 3], ⟨areaIndex (2,5,7), true, (121281/1000000)⟩⟩, ⟨.polynomial 10, [17, 229, 235, 38, 258, 8, 9], ⟨areaIndex (0,1,7), true, (102097/500000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (0,1,7), true, (102097/500000)⟩, ⟨areaIndex (2,5,7), true, (121281/1000000)⟩, ⟨areaIndex (2,5,6), true, (47233/250000)⟩, ⟨areaIndex (0,3,1), true, (26287/125000)⟩, ⟨areaIndex (4,5,6), true, (142593/500000)⟩, ⟨areaIndex (4,1,6), false, (331251/500000)⟩, ⟨areaIndex (2,3,4), true, (306993/1000000)⟩, ⟨areaIndex (0,5,7), true, (132193/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 27, [243, 13, 249, 241, 16, 230, 222], ⟨areaIndex (1,6,7), true, (3903/25000)⟩⟩, ⟨.polynomial 13, [260, 1, 237], ⟨areaIndex (0,4,1), true, (195097/500000)⟩⟩, ⟨.polynomial 15, [252, 3, 239], ⟨areaIndex (2,4,5), true, (307281/1000000)⟩⟩, ⟨.polynomial 17, [9], ⟨areaIndex (2,3,1), true, (306993/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [230, 244, 260, 266, 2, 251, 239], ⟨areaIndex (4,1,6), true, (18249/50000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [230, 242, 12, 264, 194, 256, 7], ⟨areaIndex (2,6,7), true, (21549/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,1, false⟩, [230, 242, 6, 265, 9, 224], ⟨areaIndex (3,1,7), false, (634013/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,1, false⟩, [225, 2, 249, 15, 250, 246], ⟨areaIndex (5,1,6), true, (234613/1000000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (5,1,6), true, (234613/1000000)⟩, ⟨areaIndex (3,1,7), false, (634013/1000000)⟩, ⟨areaIndex (2,6,7), true, (21549/200000)⟩, ⟨areaIndex (4,1,6), true, (18249/50000)⟩, ⟨areaIndex (2,3,1), true, (306993/1000000)⟩, ⟨areaIndex (2,4,5), true, (307281/1000000)⟩, ⟨areaIndex (0,4,1), true, (195097/500000)⟩, ⟨areaIndex (1,6,7), true, (3903/25000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [1, 7, 249, 250, 255, 20], ⟨areaIndex (3,4,6), true, (60497/500000)⟩⟩, ⟨.polynomial 28, [263, 3, 250], ⟨areaIndex (2,3,7), true, (58749/200000)⟩⟩, ⟨.polynomial 25, [7, 252, 14, 6, 261, 253, 228], ⟨areaIndex (2,5,6), true, (188933/1000000)⟩⟩, ⟨.polynomial 10, [9, 241, 247, 50, 270, 3, 21], ⟨areaIndex (0,1,7), true, (102099/500000)⟩⟩, ⟨.polynomial 13, [271, 0, 248], ⟨areaIndex (0,4,1), true, (195099/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [239, 253, 269, 275, 0, 260, 248], ⟨areaIndex (4,1,6), true, (364981/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,1, false⟩, [232, 0, 256, 5, 257, 253], ⟨areaIndex (5,1,6), true, (117307/500000)⟩⟩, ⟨.polynomial 10, [2, 245, 251, 54, 274, 0, 25], ⟨areaIndex (0,1,7), true, (204199/1000000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (0,1,7), true, (204199/1000000)⟩, ⟨areaIndex (5,1,6), true, (117307/500000)⟩, ⟨areaIndex (4,1,6), true, (364981/1000000)⟩, ⟨areaIndex (0,4,1), true, (195099/500000)⟩, ⟨areaIndex (0,1,7), true, (102099/500000)⟩, ⟨areaIndex (2,5,6), true, (188933/1000000)⟩, ⟨areaIndex (2,3,7), true, (58749/200000)⟩, ⟨areaIndex (3,4,6), true, (60497/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 13, [275, 0, 252], ⟨areaIndex (0,4,1), true, (390199/1000000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (0,4,1), true, (390199/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def factor0 : Polynomial := [(1,[5]), (-1,[0]), ((-390199/1000000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]
def factor3 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-58749/200000),[])]
def factor5 : Polynomial := [(1,[6, 9]), (-1,[6]), (-1,[4, 9]), (-1,[7, 8]), (1,[4, 7]), (1,[8]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-188933/1000000),[])]
def factor7 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[5]),(-1,[3])]
def factor10 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation11
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation11
def factor11 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state29, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨areaIndex (0,4,1), true, (390199/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((390199/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,1), true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,7), true, (58749/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((58749/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,6,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,6), true, (188933/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((188933/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,6,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := signed_clause hs CoordinateRelation11.terms (by simpa [CoordinateRelation11.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation11.terms) hs (by decide +kernel) hr
    unfold factor11
    norm_num [CoordinateRelation11.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((31/251),(60787/125000)), ((31/251),(470329/1000000)), ((267493/500000),(220/251)), ((267493/500000),(220/251)), ((267493/500000),(220/251)), ((267493/500000),(220/251)), ((22699/62500),(189449/250000)), ((31/251),(19079/40000)), ((14727/31250),(220/251)), ((410421/1000000),(156699/200000)), ((176523/250000),1), ((31/251),(31657/55000)), ((31/251),(31657/55000)), ((176523/250000),1)]

def box0 : Box := [((31/251),(60787/125000)), ((31/251),(470329/1000000)), ((531951/1000000),(220/251)), ((133357/250000),(220/251)), ((531951/1000000),(220/251)), ((531951/1000000),(220/251)), ((90721/250000),(189449/250000)), ((31/251),(479011/1000000)), ((110577/250000),(220/251)), ((397817/1000000),(156699/200000)), ((704007/1000000),1), ((31/251),(31657/55000)), ((31/251),(31657/55000)), ((704007/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(60787/125000)⟩, ⟨1,10,true,(704007/1000000)⟩, ⟨2,3,true,(133357/250000)⟩, ⟨3,13,true,(704007/1000000)⟩, ⟨4,9,true,(78021/200000)⟩, ⟨5,8,true,(110577/250000)⟩, ⟨6,6,true,(90721/250000)⟩, ⟨7,9,true,(397817/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(60787/125000)), ((31/251),(470329/1000000)), ((133357/250000),(220/251)), ((267189/500000),(220/251)), ((133357/250000),(220/251)), ((133357/250000),(220/251)), ((90721/250000),(189449/250000)), ((31/251),(239011/500000)), ((462133/1000000),(220/251)), ((397817/1000000),(156699/200000)), ((176319/250000),1), ((31/251),(31657/55000)), ((31/251),(31657/55000)), ((176319/250000),1)]
def cutGroup1 : List Cut := [⟨8,7,false,(239011/500000)⟩, ⟨9,5,true,(133357/250000)⟩, ⟨10,4,true,(133357/250000)⟩, ⟨11,2,true,(133357/250000)⟩, ⟨1,10,true,(176319/250000)⟩, ⟨2,3,true,(267189/500000)⟩, ⟨3,13,true,(176319/250000)⟩, ⟨5,8,true,(462133/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(60787/125000)), ((31/251),(470329/1000000)), ((267189/500000),(220/251)), ((267493/500000),(220/251)), ((267189/500000),(220/251)), ((267189/500000),(220/251)), ((181533/500000),(189449/250000)), ((31/251),(59673/125000)), ((462133/1000000),(220/251)), ((406383/1000000),(156699/200000)), ((176523/250000),1), ((31/251),(31657/55000)), ((31/251),(31657/55000)), ((176319/250000),1)]
def cutGroup2 : List Cut := [⟨6,6,true,(181533/500000)⟩, ⟨7,9,true,(406383/1000000)⟩, ⟨8,7,false,(59673/125000)⟩, ⟨9,5,true,(267189/500000)⟩, ⟨10,4,true,(267189/500000)⟩, ⟨11,2,true,(267189/500000)⟩, ⟨1,10,true,(176523/250000)⟩, ⟨2,3,true,(267493/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def cutGroup3 : List Cut := [⟨3,13,true,(176523/250000)⟩, ⟨5,8,true,(14727/31250)⟩, ⟨6,6,true,(22699/62500)⟩, ⟨7,9,true,(410421/1000000)⟩, ⟨8,7,false,(19079/40000)⟩, ⟨9,5,true,(267493/500000)⟩, ⟨10,4,true,(267493/500000)⟩, ⟨11,2,true,(267493/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state29, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAEP hAEQ hAPR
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
  exact coordinate_bounds p hbox hs hstate29


end Stage1

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 4)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := Stage0.phaseOne_box p hc hEHP hEHQ hAEP hAEQ hAPR
  exact Stage1.phaseOne_box p hc hbox hEHP hEHQ hAEP hAEQ hAPR

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_EF.BoundsRppmpp
