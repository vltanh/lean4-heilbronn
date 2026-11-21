module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.ABRE
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.TriangleSpread

/-! The scalar contradiction of the AB/RE route rppmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_RE.Rppmpm

open Cover SignTrace IntervalCertificate
open Heilbronn.Ten.SixBoundary.UpperPairSidePair (cost_seed cap_seed equation_clause signed_clause quad_cost_clause)
open Heilbronn.Ten.SixBoundary.UpperPairSidePair.ScalarTrace
open Heilbronn.Ten.SixBoundary.UpperSidePairTop (coords unsigned_le_of_corners)
open Heilbronn.Ten.OneCorner.LowerCentralSidePair (Relation SignedPoly Endpoint areaIndex areaVars signed_areaVars_index polarity
  BaryTest scalarBox scalarBox_sound)
open Nine.SixBoundaryTwoSideUpper (octagonXY)
open TwoLowerSide (vertices physical vertexTest_sound triangleTests_sound)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => octagonXY a h b c e f (X 2) (X 3)
local notation "W" => vertices a h b c e f X

open UpperSigns.AB_RE (base)

def facts : List SFact := [Bracket.fact (1,8,7) true, Bracket.fact (8,0,7) false, Bracket.fact (2,4,7) false, Bracket.fact (7,9,4) false, Bracket.fact (6,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (7,9,3) true, Bracket.fact (7,9,2) true, Bracket.fact (7,9,0) true, Bracket.fact (6,9,2) true, Bracket.fact (6,9,0) true, Bracket.fact (7,2,1) false, Bracket.fact (7,2,5) false, Bracket.fact (6,2,1) false, Bracket.fact (7,0,5) false, Bracket.fact (1,7,4) true, Bracket.fact (7,0,3) true, Bracket.fact (1,6,4) true, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (5,6,8) true, Bracket.fact (6,0,5) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,5,6) true, Bracket.fact (3,5,7) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 3)
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,5,6) true :: Bracket.fact (3,5,7) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) true hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, base_holds p hc⟩⟩⟩⟩⟩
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
  have hf1 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    have hout : ¬ InTriangle (W 8) (W 6) (W 5) (W 0) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hP 3)) (p.vertex_edge_nonneg 3 5) (p.vertex_edge_nonneg 3 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 5 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,8)) (sg := true) ht1 (by decide)) (Bracket.read_sound (b := (0,6,8)) (sg := true) ht1 (by decide))
    apply Bracket.fact_intro (5,6,8) true
    change 0 < sarea (W 5) (W 6) (W 8)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb2 := (Bracket.fact (5,6,8) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (6,0,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 0) (W 6) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 2 (j := 1) (k := 6) (by decide) (by decide)) ((hP 2).le) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 6 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,1,3)) (sg := true) ht2 (by decide)) (Bracket.read_sound (b := (1,0,3)) (sg := true) ht2 (by decide))
    apply Bracket.fact_intro (6,0,3) true
    change 0 < sarea (W 6) (W 0) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb3 := (Bracket.fact (6,0,3) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    have hout : ¬ InTriangle (W 8) (W 6) (W 1) (W 0) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hP 3)) (p.vertex_edge_nonneg 3 7) (p.vertex_edge_nonneg 3 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 1 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (1,0,8)) (sg := true) ht3 (by decide)) (Bracket.read_sound (b := (0,6,8)) (sg := true) ht3 (by decide))
    apply Bracket.fact_intro (1,6,8) true
    change 0 < sarea (W 1) (W 6) (W 8)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb4 := (Bracket.fact (1,6,8) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (1,6,4) true) := by
    have hout : ¬ InTriangle (W 4) (W 6) (W 1) (W 0) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        ((hP 4)) (p.vertex_edge_nonneg 4 7) (p.vertex_edge_nonneg 4 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 1 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (1,0,4)) (sg := true) ht4 (by decide)) (Bracket.read_sound (b := (0,6,4)) (sg := true) ht4 (by decide))
    apply Bracket.fact_intro (1,6,4) true
    change 0 < sarea (W 1) (W 6) (W 4)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb5 := (Bracket.fact (1,6,4) true) :: tb4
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
  have hf6 : SFact.Holds W (Bracket.fact (1,7,4) true) := by
    have hout : ¬ InTriangle (W 4) (W 7) (W 1) (W 0) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        ((hQ 4)) (p.vertex_edge_nonneg 4 7) (p.vertex_edge_nonneg 4 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 1 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (1,0,4)) (sg := true) ht6 (by decide)) (Bracket.read_sound (b := (0,7,4)) (sg := true) ht6 (by decide))
    apply Bracket.fact_intro (1,7,4) true
    change 0 < sarea (W 1) (W 7) (W 4)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb7 := (Bracket.fact (1,7,4) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (7,0,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 7) (W 0) (W 6) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        ((hQ 5)) (p.vertex_edge_nonneg 5 0) ((hP 5).le)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 0 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,6,5)) (sg := true) ht7 (by decide)) (Bracket.read_sound (b := (6,7,5)) (sg := true) ht7 (by decide))
    apply Bracket.fact_intro (7,0,5) false
    exact h
  let tb8 := (Bracket.fact (7,0,5) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (6,2,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 6) (W 2) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hP 7)) (p.vertex_edge_nonneg 7 1) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 2 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,1)) (sg := true) ht8 (by decide)) (Bracket.read_sound (b := (3,6,1)) (sg := true) ht8 (by decide))
    apply Bracket.fact_intro (6,2,1) false
    exact h
  let tb9 := (Bracket.fact (6,2,1) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (7,2,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 7) (W 2) (W 3) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        ((hQ 5)) (p.vertex_edge_nonneg 5 1) (p.vertex_edge_nonneg 5 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 2 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,5)) (sg := true) ht9 (by decide)) (Bracket.read_sound (b := (3,7,5)) (sg := true) ht9 (by decide))
    apply Bracket.fact_intro (7,2,5) false
    exact h
  let tb10 := (Bracket.fact (7,2,5) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (7,2,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 7) (W 2) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hQ 7)) (p.vertex_edge_nonneg 7 1) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 2 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,1)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (3,7,1)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (7,2,1) false
    exact h
  let tb11 := (Bracket.fact (7,2,1) false) :: tb10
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
  have hf15 : SFact.Holds W (Bracket.fact (7,9,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 9) (W 7) (W 5) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 2 (j := 1) (k := 4) (by decide) (by decide)) ((hQ 2).le) (p.vertex_edge_nonneg 2 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 7 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,3)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (5,9,3)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (7,9,3) true
    change 0 < sarea (W 7) (W 9) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb16 := (Bracket.fact (7,9,3) true) :: tb15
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
  have hf19 : SFact.Holds W (Bracket.fact (2,4,7) false) := by
    have hp : InTriangle (W 6) (W 2) (W 4) (W 0) := ⟨Bracket.read_sound (b := (2,4,6)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (4,0,6)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (0,2,6)) (sg := true) ht19 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 2) (W 4) (W 0) := by
      intro hq
      have hc := p.two_triangle_cost (i := 1) (j := 4) (k := 0) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 4 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,0,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (2,4,7) false
    exact h
  let tb20 := (Bracket.fact (2,4,7) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (8,0,7) false) := by
    have hp : InTriangle (W 6) (W 8) (W 0) (W 2) := ⟨Bracket.read_sound (b := (8,0,6)) (sg := true) ht20 (by decide), Bracket.read_sound (b := (0,2,6)) (sg := true) ht20 (by decide), Bracket.read_sound (b := (2,8,6)) (sg := true) ht20 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 8) (W 0) (W 2) := by
      intro hq
      have hc := p.two_triangle_cost (i := 3) (j := 0) (k := 1) (by decide) (by decide) (by decide) hp hq
      have hcap := p.abr_small
      rw [← sarea_cycle (V 3) (V 0) (V 1)] at hc
      exact hcap.not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (2,8,7)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (8,0,7) false
    exact h
  let tb21 := (Bracket.fact (8,0,7) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (1,8,7) true) := by
    have hp : InTriangle (W 6) (W 8) (W 1) (W 3) := ⟨Bracket.read_sound (b := (8,1,6)) (sg := true) ht21 (by decide), Bracket.read_sound (b := (1,3,6)) (sg := true) ht21 (by decide), Bracket.read_sound (b := (3,8,6)) (sg := true) ht21 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 8) (W 1) (W 3) := by
      intro hq
      have hc := p.two_triangle_cost (i := 3) (j := 7) (k := 2) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.1
      rw [sarea_cycle (V 2) (V 3) (V 7)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 1 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (1,3,7)) (sg := true) ht21 (by decide)) (Bracket.read_sound (b := (3,8,7)) (sg := true) ht21 (by decide))
    apply Bracket.fact_intro (1,8,7) true
    change 0 < sarea (W 1) (W 8) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb22 := (Bracket.fact (1,8,7) true) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  exact ht22

def seeds : List Endpoint := [⟨areaIndex (1,8,9), false, (69/100)⟩, ⟨areaIndex (4,1,8), false, (189/251)⟩, ⟨areaIndex (3,1,9), false, (69/100)⟩, ⟨areaIndex (3,1,8), false, (69/100)⟩, ⟨areaIndex (3,5,1), false, (220/251)⟩, ⟨areaIndex (3,4,1), false, (220/251)⟩, ⟨areaIndex (2,1,8), false, (2908323117/3465055000)⟩, ⟨areaIndex (2,4,1), false, (220/251)⟩, ⟨areaIndex (2,4,5), false, (69/100)⟩, ⟨areaIndex (2,3,8), false, (5983173/13805000)⟩, ⟨areaIndex (2,3,1), false, (41580/63001)⟩, ⟨areaIndex (2,3,5), false, (189/251)⟩, ⟨areaIndex (2,3,4), false, (41580/63001)⟩, ⟨areaIndex (0,4,8), false, (189/251)⟩, ⟨areaIndex (0,3,8), false, (31657/55000)⟩, ⟨areaIndex (0,3,4), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,2,8), false, (31657/55000)⟩, ⟨areaIndex (0,2,7), false, (514555822101/759275000000)⟩, ⟨areaIndex (0,2,1), false, (5983173/13805000)⟩, ⟨areaIndex (0,2,4), false, (69/100)⟩, ⟨areaIndex (0,2,3), false, (5983173/13805000)⟩, ⟨areaIndex (1,7,8), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (4,7,9), true, (93/1000)⟩, ⟨areaIndex (4,7,8), true, (93/1000)⟩, ⟨areaIndex (4,6,8), true, (279/1000)⟩, ⟨areaIndex (4,6,7), true, (93/1000)⟩, ⟨areaIndex (4,1,9), true, (93/1000)⟩, ⟨areaIndex (4,1,8), true, (279/1000)⟩, ⟨areaIndex (4,5,9), true, (93/1000)⟩, ⟨areaIndex (4,5,8), true, (93/1000)⟩, ⟨areaIndex (4,5,1), true, (31/251)⟩, ⟨areaIndex (3,7,8), true, (93/1000)⟩, ⟨areaIndex (3,6,7), true, (93/1000)⟩, ⟨areaIndex (3,1,8), true, (279/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,7), true, (93/1000)⟩, ⟨areaIndex (3,5,6), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,9), true, (279/1000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,7), true, (93/1000)⟩, ⟨areaIndex (3,4,6), true, (279/1000)⟩, ⟨areaIndex (3,4,1), true, (347/500)⟩, ⟨areaIndex (3,4,5), true, (279/1000)⟩, ⟨areaIndex (2,6,9), true, (93/1000)⟩, ⟨areaIndex (2,6,7), true, (93/1000)⟩, ⟨areaIndex (2,1,9), true, (93/1000)⟩, ⟨areaIndex (2,1,6), true, (93/1000)⟩, ⟨areaIndex (2,5,6), true, (93/1000)⟩, ⟨areaIndex (2,5,1), true, (190743992899/759275000000)⟩, ⟨areaIndex (2,4,9), true, (279/1000)⟩, ⟨areaIndex (2,4,8), true, (279/1000)⟩, ⟨areaIndex (2,4,7), true, (93/1000)⟩, ⟨areaIndex (2,4,6), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (23343/55000)⟩, ⟨areaIndex (2,4,5), true, (279/1000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,4), true, (279/1000)⟩, ⟨areaIndex (0,8,9), true, (93/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,6,7), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,1,7), true, (93/1000)⟩, ⟨areaIndex (0,5,9), true, (93/1000)⟩, ⟨areaIndex (0,5,1), true, (93/1000)⟩, ⟨areaIndex (0,4,8), true, (279/1000)⟩, ⟨areaIndex (0,4,1), true, (93/1000)⟩, ⟨areaIndex (0,4,5), true, (556731883/3465055000)⟩, ⟨areaIndex (0,3,8), true, (279/1000)⟩, ⟨areaIndex (0,3,7), true, (279/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,5), true, (23343/55000)⟩, ⟨areaIndex (0,3,4), true, (347/500)⟩, ⟨areaIndex (0,2,9), true, (93/1000)⟩, ⟨areaIndex (0,2,7), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,4), true, (279/1000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds (p.upper_in_radial_octagon 0 p.upperP) (p.upper_in_radial_octagon 1 p.upperQ)
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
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
    cap_seed hs (2,1,8) false (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((2908323117/3465055000))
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
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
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
    cap_seed hs (0,2,7) true (514555822101/759275000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 2 7 true
              [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8])] ((514555822101/759275000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((5983173/13805000))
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
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (190743992899/759275000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-190743992899/759275000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,4) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [(rel.index facts true).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,4,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,2,4,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,0,2,3,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨6,0,3,4,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨7,0,2,3,4⟩
def clause : Clause := [(rel.index facts false).getD []]
end C9

namespace C10
def rel : Relation := Relation.six 0 3 2 4 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C10

namespace C11
def rel : Relation := Relation.six 0 3 2 4 6 8
def clause : Clause := [(rel.index facts false).getD []]
end C11

namespace C12
def rel : Relation := Relation.six 0 5 3 4 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C12

namespace C13
def rel : Relation := Relation.six 0 8 2 4 5 6
def clause : Clause := [(rel.index facts true).getD []]
end C13

namespace C14
def rel : Relation := Relation.six 0 8 2 4 6 9
def clause : Clause := [(rel.index facts false).getD []]
end C14

namespace C15
def rel : Relation := Relation.six 0 9 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C15

namespace C16
def rel : Relation := Relation.six 2 1 0 3 4 9
def clause : Clause := [(rel.index facts true).getD []]
end C16

namespace C17
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [(rel.index facts true).getD []]
end C17

namespace C18
def rel : Relation := Relation.six 5 1 0 3 4 9
def clause : Clause := [(rel.index facts true).getD []]
end C18

namespace C19
def rel : Relation := Relation.six 6 7 0 3 4 1
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.six 6 8 0 3 4 1
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def rel : Relation := Relation.six 7 8 0 3 4 1
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [(rel.index facts false).getD []]
end C22

namespace C23
def rel : Relation := Relation.affine (2,3,4,7)
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C25

namespace C26
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [(rel.index facts false).getD []]
end C28

namespace C29
def rel : Relation := Relation.supportPent (8,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C30

namespace C31
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C31

namespace C32
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C32

namespace C33
def terms : SignedPoly := earSupportTerms (3,4,5,9,1) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C33

namespace C34
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [(rel.index facts false).getD []]
end C36

namespace C37
def rel : Relation := Relation.fan (2,3,4) 7
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [(rel.index facts false).getD []]
end C41

namespace C42
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C42

namespace C43
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨3,2,4,1,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨3,2,4,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨4,5,1,8,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [(rel.index facts false).getD []]
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [(rel.index facts false).getD []]
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨1,2,3,4,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C52

namespace C53
def rel : Relation := Relation.six 0 4 3 5 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.six 0 9 2 3 4 1
def clause : Clause := [(rel.index facts false).getD []]
end C54

namespace C55
def rel : Relation := Relation.six 2 4 0 3 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def rel : Relation := Relation.six 2 4 0 3 6 8
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def rel : Relation := Relation.six 2 6 4 5 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def rel : Relation := Relation.six 3 1 2 4 6 8
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def rel : Relation := Relation.six 3 7 4 5 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def rel : Relation := Relation.six 6 8 0 2 4 9
def clause : Clause := [(rel.index facts true).getD []]
end C60

namespace C61
def rel : Relation := Relation.six 6 8 0 2 1 9
def clause : Clause := [(rel.index facts false).getD []]
end C61

namespace C62
def rel : Relation := Relation.six 7 8 2 3 4 1
def clause : Clause := [(rel.index facts true).getD []]
end C62

namespace C63
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [(rel.index facts false).getD []]
end C63

namespace C64
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def rel : Relation := Relation.affine (2,4,7,8)
def clause : Clause := [(rel.index facts true).getD []]
end C65

namespace C66
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C66

namespace C67
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C67

namespace C68
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C68

namespace C69
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨4,2,3,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C70

namespace C71
def rel : Relation := Relation.six 0 8 3 4 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C71

namespace C72
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C72

namespace C73
def rel : Relation := Relation.six 3 1 0 2 6 7
def clause : Clause := [(rel.index facts false).getD []]
end C73

namespace C74
def rel : Relation := Relation.supportPent (1,7,8,6,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C74

namespace C75
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [(rel.index facts false).getD []]
end C75

namespace C76
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨1,0,2,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C77

namespace C78
def rel : Relation := Relation.six 3 4 2 1 7 8
def clause : Clause := [(rel.index facts false).getD []]
end C78

namespace C79
def rel : Relation := Relation.six 6 8 0 2 4 1
def clause : Clause := [(rel.index facts true).getD []]
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨0,2,4,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C80

namespace C81
def rel : Relation := Relation.six 0 8 2 3 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C81

namespace C82
def rel : Relation := Relation.six 0 8 2 3 6 7
def clause : Clause := [(rel.index facts false).getD []]
end C82

namespace C83
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [(rel.index facts false).getD []]
end C83

namespace C84
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C85

namespace C86
def rel : Relation := Relation.affine (0,2,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C86

namespace C87
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C87

namespace C88
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [(rel.index facts true).getD []]
end C88

namespace C89
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [(rel.index facts true).getD []]
end C89

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause]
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
    equation_clause hs C8.rel true (by decide) (by decide +kernel),
    equation_clause hs C9.rel false (by decide) (by decide +kernel),
    equation_clause hs C10.rel true (by decide) (by decide +kernel),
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
    equation_clause hs C22.rel false (by decide) (by decide +kernel),
    equation_clause hs C23.rel true (by decide) (by decide +kernel),
    equation_clause hs C24.rel true (by decide) (by decide +kernel),
    equation_clause hs C25.rel false (by decide) (by decide +kernel),
    equation_clause hs C26.rel true (by decide) (by decide +kernel),
    equation_clause hs C27.rel true (by decide) (by decide +kernel),
    equation_clause hs C28.rel false (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (8,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C30.terms (by simpa [C30.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C31.terms (by
      have h := p.upper_area.1
      norm_num [C31.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C32.terms (by
      have h := p.upper_area.2
      norm_num [C32.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 3 4 5 9 1 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (3,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    equation_clause hs C34.rel true (by decide) (by decide +kernel),
    equation_clause hs C35.rel true (by decide) (by decide +kernel),
    equation_clause hs C36.rel false (by decide) (by decide +kernel),
    equation_clause hs C37.rel true (by decide) (by decide +kernel),
    equation_clause hs C38.rel true (by decide) (by decide +kernel),
    equation_clause hs C39.rel true (by decide) (by decide +kernel),
    equation_clause hs C40.rel true (by decide) (by decide +kernel),
    equation_clause hs C41.rel false (by decide) (by decide +kernel),
    equation_clause hs C42.rel false (by decide) (by decide +kernel),
    equation_clause hs C43.rel true (by decide) (by decide +kernel),
    equation_clause hs C44.rel false (by decide) (by decide +kernel),
    equation_clause hs C45.rel false (by decide) (by decide +kernel),
    equation_clause hs C46.rel false (by decide) (by decide +kernel),
    equation_clause hs C47.rel true (by decide) (by decide +kernel),
    equation_clause hs C48.rel false (by decide) (by decide +kernel),
    equation_clause hs C49.rel false (by decide) (by decide +kernel),
    equation_clause hs C50.rel true (by decide) (by decide +kernel),
    equation_clause hs C51.rel false (by decide) (by decide +kernel),
    equation_clause hs C52.rel false (by decide) (by decide +kernel),
    equation_clause hs C53.rel true (by decide) (by decide +kernel),
    equation_clause hs C54.rel false (by decide) (by decide +kernel),
    equation_clause hs C55.rel true (by decide) (by decide +kernel),
    equation_clause hs C56.rel true (by decide) (by decide +kernel),
    equation_clause hs C57.rel true (by decide) (by decide +kernel),
    equation_clause hs C58.rel true (by decide) (by decide +kernel),
    equation_clause hs C59.rel true (by decide) (by decide +kernel),
    equation_clause hs C60.rel true (by decide) (by decide +kernel),
    equation_clause hs C61.rel false (by decide) (by decide +kernel),
    equation_clause hs C62.rel true (by decide) (by decide +kernel),
    equation_clause hs C63.rel false (by decide) (by decide +kernel),
    equation_clause hs C64.rel true (by decide) (by decide +kernel),
    equation_clause hs C65.rel true (by decide) (by decide +kernel),
    equation_clause hs C66.rel true (by decide) (by decide +kernel),
    equation_clause hs C67.rel false (by decide) (by decide +kernel),
    equation_clause hs C68.rel true (by decide) (by decide +kernel),
    equation_clause hs C69.rel true (by decide) (by decide +kernel),
    equation_clause hs C70.rel false (by decide) (by decide +kernel),
    equation_clause hs C71.rel true (by decide) (by decide +kernel),
    equation_clause hs C72.rel true (by decide) (by decide +kernel),
    equation_clause hs C73.rel false (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (1,7,8,6,0) false (by decide +kernel) (by decide +kernel),
    equation_clause hs C75.rel false (by decide) (by decide +kernel),
    equation_clause hs C76.rel false (by decide) (by decide +kernel),
    equation_clause hs C77.rel false (by decide) (by decide +kernel),
    equation_clause hs C78.rel false (by decide) (by decide +kernel),
    equation_clause hs C79.rel true (by decide) (by decide +kernel),
    equation_clause hs C80.rel false (by decide) (by decide +kernel),
    equation_clause hs C81.rel true (by decide) (by decide +kernel),
    equation_clause hs C82.rel false (by decide) (by decide +kernel),
    equation_clause hs C83.rel false (by decide) (by decide +kernel),
    equation_clause hs C84.rel true (by decide) (by decide +kernel),
    equation_clause hs C85.rel true (by decide) (by decide +kernel),
    equation_clause hs C86.rel false (by decide) (by decide +kernel),
    equation_clause hs C87.rel false (by decide) (by decide +kernel),
    equation_clause hs C88.rel true (by decide) (by decide +kernel),
    equation_clause hs C89.rel true (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [15, 71, 42], ⟨areaIndex (0,4,6), false, (46733/100000)⟩⟩, ⟨.polynomial 1, [16, 71, 42], ⟨areaIndex (0,4,7), false, (46733/100000)⟩⟩, ⟨.polynomial 2, [81, 69, 79, 75, 21], ⟨areaIndex (0,3,1), true, (106073/1000000)⟩⟩, ⟨.polynomial 3, [82, 46, 0, 61, 18], ⟨areaIndex (2,3,1), true, (28039/250000)⟩⟩, ⟨.polynomial 4, [77, 39, 1, 46, 9], ⟨areaIndex (0,3,6), true, (107401/1000000)⟩⟩, ⟨.polynomial 5, [83, 46, 78, 58, 17], ⟨areaIndex (0,4,7), true, (68553/500000)⟩⟩, ⟨.polynomial 6, [61, 47, 59, 49, 18], ⟨areaIndex (4,1,7), true, (157597/1000000)⟩⟩, ⟨.polynomial 7, [4, 34, 69, 50, 9], ⟨areaIndex (0,4,1), true, (21567/200000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (0,4,1), true, (21567/200000)⟩, ⟨areaIndex (4,1,7), true, (157597/1000000)⟩, ⟨areaIndex (0,4,7), true, (68553/500000)⟩, ⟨areaIndex (0,3,6), true, (107401/1000000)⟩, ⟨areaIndex (2,3,1), true, (28039/250000)⟩, ⟨areaIndex (0,3,1), true, (106073/1000000)⟩, ⟨areaIndex (0,4,7), false, (46733/100000)⟩, ⟨areaIndex (0,4,6), false, (46733/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [3, 33, 68, 50, 7], ⟨areaIndex (3,6,8), true, (119641/1000000)⟩⟩, ⟨.polynomial 9, [84, 50, 79, 62, 7], ⟨areaIndex (2,3,7), true, (111043/1000000)⟩⟩, ⟨.polynomial 10, [37, 89, 57, 83, 61, 7, 17], ⟨areaIndex (0,3,9), true, (29317/250000)⟩⟩, ⟨.polynomial 11, [65, 80, 36, 90, 63, 6, 26], ⟨areaIndex (2,6,8), true, (12191/125000)⟩⟩, ⟨.polynomial 12, [40, 84, 46, 80, 52, 77, 17], ⟨areaIndex (0,5,8), true, (196109/1000000)⟩⟩, ⟨.polynomial 13, [69, 73, 62, 79, 67, 0, 29], ⟨areaIndex (4,5,6), true, (24369/200000)⟩⟩, ⟨.polynomial 14, [68, 73, 59, 80, 65, 74, 30], ⟨areaIndex (4,6,9), true, (21037/200000)⟩⟩, ⟨.polynomial 15, [59, 77, 46, 4, 58, 79, 19], ⟨areaIndex (0,4,9), true, (119763/1000000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (0,4,9), true, (119763/1000000)⟩, ⟨areaIndex (4,6,9), true, (21037/200000)⟩, ⟨areaIndex (4,5,6), true, (24369/200000)⟩, ⟨areaIndex (0,5,8), true, (196109/1000000)⟩, ⟨areaIndex (2,6,8), true, (12191/125000)⟩, ⟨areaIndex (0,3,9), true, (29317/250000)⟩, ⟨areaIndex (2,3,7), true, (111043/1000000)⟩, ⟨areaIndex (3,6,8), true, (119641/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [89, 63, 55, 93, 0, 12, 23], ⟨areaIndex (0,3,9), true, (29641/250000)⟩⟩, ⟨.polynomial 17, [42, 14, 77, 60, 83, 52, 20], ⟨areaIndex (0,4,6), true, (174033/1000000)⟩⟩, ⟨.polynomial 18, [91, 40, 57, 83, 1, 49, 22], ⟨areaIndex (0,4,9), true, (59973/500000)⟩⟩, ⟨.polynomial 19, [62, 80, 11, 52, 16, 45, 34], ⟨areaIndex (1,6,7), true, (50299/500000)⟩⟩, ⟨.polynomial 20, [63, 80, 12, 11, 17, 45, 35], ⟨areaIndex (1,6,8), true, (127527/1000000)⟩⟩, ⟨.polynomial 21, [94, 42, 13, 53, 18, 45, 26], ⟨areaIndex (0,7,8), true, (96333/1000000)⟩⟩, ⟨.polynomial 22, [17, 82, 13], ⟨areaIndex (0,3,8), true, (160021/500000)⟩⟩, ⟨.polynomial 23, [13, 76, 64], ⟨areaIndex (2,3,4), true, (297043/1000000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (2,3,4), true, (297043/1000000)⟩, ⟨areaIndex (0,3,8), true, (160021/500000)⟩, ⟨areaIndex (0,7,8), true, (96333/1000000)⟩, ⟨areaIndex (1,6,8), true, (127527/1000000)⟩, ⟨areaIndex (1,6,7), true, (50299/500000)⟩, ⟨areaIndex (0,4,9), true, (59973/500000)⟩, ⟨areaIndex (0,4,6), true, (174033/1000000)⟩, ⟨areaIndex (0,3,9), true, (29641/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [78, 73, 10], ⟨areaIndex (2,4,5), true, (61569/200000)⟩⟩, ⟨.polynomial 25, [79, 70, 10], ⟨areaIndex (2,4,9), true, (58237/200000)⟩⟩, ⟨.polynomial 26, [74, 72, 6], ⟨areaIndex (2,1,7), true, (143299/500000)⟩⟩, ⟨.polynomial 27, [62, 18, 6], ⟨areaIndex (3,1,8), true, (42521/125000)⟩⟩, ⟨.polynomial 28, [21, 52, 49], ⟨areaIndex (4,1,8), true, (343597/1000000)⟩⟩, ⟨.polynomial 29, [0, 29], ⟨areaIndex (4,8,9), true, (22369/200000)⟩⟩, ⟨.polynomial 30, [6], ⟨areaIndex (2,3,1), true, (297043/1000000)⟩⟩, ⟨.polynomial 31, [74], ⟨areaIndex (4,5,1), false, (153/500)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (4,5,1), false, (153/500)⟩, ⟨areaIndex (2,3,1), true, (297043/1000000)⟩, ⟨areaIndex (4,8,9), true, (22369/200000)⟩, ⟨areaIndex (4,1,8), true, (343597/1000000)⟩, ⟨areaIndex (3,1,8), true, (42521/125000)⟩, ⟨areaIndex (2,1,7), true, (143299/500000)⟩, ⟨areaIndex (2,4,9), true, (58237/200000)⟩, ⟨areaIndex (2,4,5), true, (61569/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [76], ⟨areaIndex (3,5,1), false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [50, 79, 94, 109, 10, 90, 65], ⟨areaIndex (3,6,8), true, (124157/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,3, true⟩, [50, 22, 94, 110, 54, 43], ⟨areaIndex (2,3,6), false, (363379/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [51, 23, 95, 111, 103, 10, 65], ⟨areaIndex (4,5,6), true, (139179/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [52, 24, 96, 112, 17, 10, 6], ⟨areaIndex (4,6,9), true, (71097/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [53, 25, 97, 113, 100, 10, 58], ⟨areaIndex (1,6,7), true, (3107/25000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,4, true⟩, [52, 4, 98, 33, 53, 78], ⟨areaIndex (3,4,6), false, (264873/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [53, 5, 99, 34, 31, 82, 10], ⟨areaIndex (4,1,6), true, (246537/1000000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (4,1,6), true, (246537/1000000)⟩, ⟨areaIndex (3,4,6), false, (264873/500000)⟩, ⟨areaIndex (1,6,7), true, (3107/25000)⟩, ⟨areaIndex (4,6,9), true, (71097/500000)⟩, ⟨areaIndex (4,5,6), true, (139179/1000000)⟩, ⟨areaIndex (2,3,6), false, (363379/1000000)⟩, ⟨areaIndex (3,6,8), true, (124157/1000000)⟩, ⟨areaIndex (3,5,1), false, (721/1000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [53, 64, 18, 34, 119, 16, 97], ⟨areaIndex (2,3,7), true, (1861/15625)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,2, true⟩, [53, 82, 94, 0, 61, 60], ⟨areaIndex (0,2,7), false, (111323/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 2,1, false⟩, [54, 83, 95, 1, 52, 49], ⟨areaIndex (2,1,7), false, (722479/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 3,1, false⟩, [55, 84, 96, 2, 12, 48], ⟨areaIndex (3,1,7), false, (293811/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [52, 8, 93, 98, 121, 36, 109], ⟨areaIndex (0,1,6), true, (94999/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [2, 7, 91, 93, 102, 17, 77], ⟨areaIndex (3,6,8), true, (7801/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [51, 6, 81, 88, 15, 101], ⟨areaIndex (2,1,6), true, (128583/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,8, false⟩, [52, 7, 82, 89, 50, 18], ⟨areaIndex (1,6,8), false, (72139/200000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (1,6,8), false, (72139/200000)⟩, ⟨areaIndex (2,1,6), true, (128583/1000000)⟩, ⟨areaIndex (3,6,8), true, (7801/62500)⟩, ⟨areaIndex (0,1,6), true, (94999/1000000)⟩, ⟨areaIndex (3,1,7), false, (293811/500000)⟩, ⟨areaIndex (2,1,7), false, (722479/1000000)⟩, ⟨areaIndex (0,2,7), false, (111323/200000)⟩, ⟨areaIndex (2,3,7), true, (1861/15625)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(3,4,6), 7, 0,4, true⟩, [9, 74, 81, 89, 121, 30], ⟨areaIndex (0,4,7), true, (38097/250000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,1, true⟩, [10, 75, 82, 90, 46, 41, 4], ⟨areaIndex (0,1,7), true, (24799/250000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 4,1, false⟩, [11, 76, 83, 91, 93, 10], ⟨areaIndex (4,1,7), true, (41279/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [7, 13, 84, 86, 130, 128, 126], ⟨areaIndex (0,2,6), true, (122437/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,6, false⟩, [53, 73, 76, 1, 34, 7, 112], ⟨areaIndex (0,6,7), true, (20651/200000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [54, 74, 77, 2, 29, 22, 110], ⟨areaIndex (2,3,7), true, (143401/1000000)⟩⟩, ⟨.polynomial 33, [97, 56], ⟨areaIndex (3,4,9), true, (322933/1000000)⟩⟩, ⟨.polynomial 34, [50, 2, 88], ⟨areaIndex (0,3,7), true, (37957/125000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (0,3,7), true, (37957/125000)⟩, ⟨areaIndex (3,4,9), true, (322933/1000000)⟩, ⟨areaIndex (2,3,7), true, (143401/1000000)⟩, ⟨areaIndex (0,6,7), true, (20651/200000)⟩, ⟨areaIndex (0,2,6), true, (122437/1000000)⟩, ⟨areaIndex (4,1,7), true, (41279/250000)⟩, ⟨areaIndex (0,1,7), true, (24799/250000)⟩, ⟨areaIndex (0,4,7), true, (38097/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 35, [51, 116, 10], ⟨areaIndex (0,3,8), true, (325217/1000000)⟩⟩, ⟨.polynomial 36, [8, 35, 81], ⟨areaIndex (0,4,8), true, (341721/1000000)⟩⟩, ⟨.polynomial 37, [4, 111, 99], ⟨areaIndex (2,3,4), true, (329401/1000000)⟩⟩, ⟨.polynomial 38, [113, 108, 23], ⟨areaIndex (2,4,5), true, (325179/1000000)⟩⟩, ⟨.polynomial 39, [114, 13, 20], ⟨areaIndex (2,4,1), true, (11703/25000)⟩⟩, ⟨.polynomial 40, [115, 106, 24], ⟨areaIndex (2,4,9), true, (164097/500000)⟩⟩, ⟨.polynomial 41, [97, 95, 24], ⟨areaIndex (3,1,7), true, (7757/25000)⟩⟩, ⟨.polynomial 42, [98, 17, 42], ⟨areaIndex (3,1,8), true, (345343/1000000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (3,1,8), true, (345343/1000000)⟩, ⟨areaIndex (3,1,7), true, (7757/25000)⟩, ⟨areaIndex (2,4,9), true, (164097/500000)⟩, ⟨areaIndex (2,4,1), true, (11703/25000)⟩, ⟨areaIndex (2,4,5), true, (325179/1000000)⟩, ⟨areaIndex (2,3,4), true, (329401/1000000)⟩, ⟨areaIndex (0,4,8), true, (341721/1000000)⟩, ⟨areaIndex (0,3,8), true, (325217/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 43, [13, 88, 85], ⟨areaIndex (4,1,8), true, (87779/250000)⟩⟩, ⟨.polynomial 2, [144, 57, 142, 138, 84], ⟨areaIndex (0,3,1), true, (108073/1000000)⟩⟩, ⟨.polynomial 4, [139, 101, 0, 108, 71], ⟨areaIndex (0,3,6), true, (108037/1000000)⟩⟩, ⟨.polynomial 44, [8, 102, 36, 109, 72], ⟨areaIndex (2,3,6), true, (129503/1000000)⟩⟩, ⟨.polynomial 45, [9, 5, 37, 109, 73], ⟨areaIndex (2,3,7), true, (237/1600)⟩⟩, ⟨.polynomial 46, [99, 96, 98, 4, 37], ⟨areaIndex (4,8,9), true, (2109/15625)⟩⟩, ⟨.polynomial 47, [114, 92, 108, 99, 38], ⟨areaIndex (3,5,9), true, (213783/1000000)⟩⟩, ⟨.polynomial 48, [148, 114, 63, 40, 78], ⟨areaIndex (0,3,1), true, (110181/1000000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (0,3,1), true, (110181/1000000)⟩, ⟨areaIndex (3,5,9), true, (213783/1000000)⟩, ⟨areaIndex (4,8,9), true, (2109/15625)⟩, ⟨areaIndex (2,3,7), true, (237/1600)⟩, ⟨areaIndex (2,3,6), true, (129503/1000000)⟩, ⟨areaIndex (0,3,6), true, (108037/1000000)⟩, ⟨areaIndex (0,3,1), true, (108073/1000000)⟩, ⟨areaIndex (4,1,8), true, (87779/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 49, [0, 103, 137, 115, 39], ⟨areaIndex (0,4,1), true, (108391/1000000)⟩⟩, ⟨.polynomial 50, [42, 33, 12, 108, 78], ⟨areaIndex (2,1,6), true, (6661/50000)⟩⟩, ⟨.polynomial 51, [43, 101, 121, 117, 81], ⟨areaIndex (3,1,9), true, (52577/500000)⟩⟩, ⟨.polynomial 52, [118, 97, 0, 106, 42], ⟨areaIndex (4,1,9), true, (10753/100000)⟩⟩, ⟨.polynomial 53, [98, 149, 1, 144, 5, 3, 43], ⟨areaIndex (0,4,9), true, (145089/1000000)⟩⟩, ⟨.polynomial 12, [12, 149, 13, 145, 117, 142, 82], ⟨areaIndex (0,5,8), true, (24319/100000)⟩⟩, ⟨.polynomial 13, [18, 138, 127, 20, 132, 0, 94], ⟨areaIndex (4,5,6), true, (18381/125000)⟩⟩, ⟨.polynomial 54, [20, 141, 122, 153, 48, 2, 86], ⟨areaIndex (0,3,9), true, (78879/500000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (0,3,9), true, (78879/500000)⟩, ⟨areaIndex (4,5,6), true, (18381/125000)⟩, ⟨areaIndex (0,5,8), true, (24319/100000)⟩, ⟨areaIndex (0,4,9), true, (145089/1000000)⟩, ⟨areaIndex (4,1,9), true, (10753/100000)⟩, ⟨areaIndex (3,1,9), true, (52577/500000)⟩, ⟨areaIndex (2,1,6), true, (6661/50000)⟩, ⟨areaIndex (0,4,1), true, (108391/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 15, [124, 142, 111, 0, 123, 144, 47], ⟨areaIndex (0,4,9), true, (9533/62500)⟩⟩, ⟨.polynomial 55, [14, 134, 28, 22, 25, 135, 100], ⟨areaIndex (3,6,7), true, (52391/500000)⟩⟩, ⟨.polynomial 56, [15, 134, 142, 23, 25, 136, 101], ⟨areaIndex (3,6,8), true, (26383/200000)⟩⟩, ⟨.polynomial 16, [156, 130, 28, 160, 2, 52, 90], ⟨areaIndex (0,3,9), true, (19949/125000)⟩⟩, ⟨.polynomial 57, [106, 138, 8, 133, 113, 10, 52], ⟨areaIndex (2,6,9), true, (101433/1000000)⟩⟩, ⟨.polynomial 17, [110, 13, 145, 128, 27, 120, 88], ⟨areaIndex (0,4,6), true, (46037/250000)⟩⟩, ⟨.polynomial 58, [140, 22, 111, 55, 138, 121, 91], ⟨areaIndex (2,6,8), true, (80399/500000)⟩⟩, ⟨.polynomial 59, [109, 128, 11, 123, 116, 24, 55], ⟨areaIndex (3,7,9), true, (77623/500000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (3,7,9), true, (77623/500000)⟩, ⟨areaIndex (2,6,8), true, (80399/500000)⟩, ⟨areaIndex (0,4,6), true, (46037/250000)⟩, ⟨areaIndex (2,6,9), true, (101433/1000000)⟩, ⟨areaIndex (0,3,9), true, (19949/125000)⟩, ⟨areaIndex (3,6,8), true, (26383/200000)⟩, ⟨areaIndex (3,6,7), true, (52391/500000)⟩, ⟨areaIndex (0,4,9), true, (9533/62500)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 18, [161, 110, 33, 153, 4, 119, 55], ⟨areaIndex (0,4,9), true, (158509/1000000)⟩⟩, ⟨.polynomial 60, [27, 149, 0, 2, 163, 114, 108], ⟨areaIndex (6,8,9), true, (59389/500000)⟩⟩, ⟨.polynomial 61, [167, 0, 137, 150, 152, 3, 42], ⟨areaIndex (0,2,9), true, (96063/1000000)⟩⟩, ⟨.polynomial 20, [134, 151, 18, 8, 19, 116, 106], ⟨areaIndex (1,6,8), true, (130557/1000000)⟩⟩, ⟨.polynomial 21, [165, 113, 19, 124, 20, 116, 97], ⟨areaIndex (0,7,8), true, (24207/250000)⟩⟩, ⟨.polynomial 62, [34, 114, 32, 125, 62, 117, 98], ⟨areaIndex (2,7,8), true, (58069/500000)⟩⟩, ⟨.polynomial 63, [42, 154, 7], ⟨areaIndex (0,2,8), true, (75247/200000)⟩⟩, ⟨.polynomial 22, [28, 155, 12], ⟨areaIndex (0,3,8), true, (41619/125000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (0,3,8), true, (41619/125000)⟩, ⟨areaIndex (0,2,8), true, (75247/200000)⟩, ⟨areaIndex (2,7,8), true, (58069/500000)⟩, ⟨areaIndex (0,7,8), true, (24207/250000)⟩, ⟨areaIndex (1,6,8), true, (130557/1000000)⟩, ⟨areaIndex (0,2,9), true, (96063/1000000)⟩, ⟨areaIndex (6,8,9), true, (59389/500000)⟩, ⟨areaIndex (0,4,9), true, (158509/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 23, [27, 149, 137], ⟨areaIndex (2,3,4), true, (2673/8000)⟩⟩, ⟨.polynomial 24, [151, 146, 18], ⟨areaIndex (2,4,5), true, (41631/125000)⟩⟩, ⟨.polynomial 64, [152, 24, 58], ⟨areaIndex (2,4,1), true, (472757/1000000)⟩⟩, ⟨.polynomial 25, [153, 14, 62], ⟨areaIndex (2,4,9), true, (336627/1000000)⟩⟩, ⟨.polynomial 65, [153, 6, 124], ⟨areaIndex (2,4,8), true, (151069/500000)⟩⟩, ⟨.polynomial 26, [27, 147, 63], ⟨areaIndex (2,1,7), true, (701/2000)⟩⟩, ⟨.polynomial 66, [143, 20, 128], ⟨areaIndex (3,4,6), true, (145391/500000)⟩⟩, ⟨.polynomial 67, [144, 15, 126], ⟨areaIndex (3,4,9), true, (170623/500000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (3,4,9), true, (170623/500000)⟩, ⟨areaIndex (3,4,6), true, (145391/500000)⟩, ⟨areaIndex (2,1,7), true, (701/2000)⟩, ⟨areaIndex (2,4,8), true, (151069/500000)⟩, ⟨areaIndex (2,4,9), true, (336627/1000000)⟩, ⟨areaIndex (2,4,1), true, (472757/1000000)⟩, ⟨areaIndex (2,4,5), true, (41631/125000)⟩, ⟨areaIndex (2,3,4), true, (2673/8000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 68, [139, 22, 66], ⟨areaIndex (3,1,7), true, (161031/500000)⟩⟩, ⟨.polynomial 30, [8], ⟨areaIndex (2,3,1), true, (2673/8000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [64, 152, 53, 54, 10, 163, 138], ⟨areaIndex (3,6,8), true, (133091/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [123, 20, 167, 55, 175, 9, 137], ⟨areaIndex (4,5,6), true, (15069/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [124, 21, 168, 56, 19, 8, 38], ⟨areaIndex (4,6,9), true, (43533/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [125, 22, 169, 57, 59, 7, 130], ⟨areaIndex (1,6,7), true, (8521/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,4, true⟩, [124, 3, 170, 43, 125, 150], ⟨areaIndex (3,4,6), false, (132179/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [125, 4, 171, 44, 38, 154, 46], ⟨areaIndex (4,1,6), true, (24857/100000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (4,1,6), true, (24857/100000)⟩, ⟨areaIndex (3,4,6), false, (132179/250000)⟩, ⟨areaIndex (1,6,7), true, (8521/62500)⟩, ⟨areaIndex (4,6,9), true, (43533/250000)⟩, ⟨areaIndex (4,5,6), true, (15069/100000)⟩, ⟨areaIndex (3,6,8), true, (133091/1000000)⟩, ⟨areaIndex (2,3,1), true, (2673/8000)⟩, ⟨areaIndex (3,1,7), true, (161031/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 4,9, false⟩, [124, 153, 165, 43, 12, 8], ⟨areaIndex (4,7,9), true, (95519/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [124, 150, 162, 45, 190, 41, 178], ⟨areaIndex (0,1,6), true, (95121/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,3, false⟩, [119, 2, 149, 11, 187, 42], ⟨areaIndex (0,3,6), true, (110189/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [120, 3, 150, 12, 9, 16], ⟨areaIndex (2,1,6), true, (72459/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [121, 4, 151, 13, 121], ⟨areaIndex (4,1,6), false, (492713/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,8, false⟩, [122, 5, 152, 14, 120, 52], ⟨areaIndex (1,6,8), false, (175311/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,3, false⟩, [123, 67, 13, 159, 21, 12], ⟨areaIndex (2,3,7), true, (9889/62500)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,4, true⟩, [8, 145, 37, 160, 192, 33], ⟨areaIndex (0,4,7), true, (4827/31250)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (0,4,7), true, (4827/31250)⟩, ⟨areaIndex (2,3,7), true, (9889/62500)⟩, ⟨areaIndex (1,6,8), false, (175311/500000)⟩, ⟨areaIndex (4,1,6), false, (492713/1000000)⟩, ⟨areaIndex (2,1,6), true, (72459/500000)⟩, ⟨areaIndex (0,3,6), true, (110189/1000000)⟩, ⟨areaIndex (0,1,6), true, (95121/1000000)⟩, ⟨areaIndex (4,7,9), true, (95519/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(3,4,6), 7, 0,1, true⟩, [9, 146, 38, 161, 48, 47, 6], ⟨areaIndex (0,1,7), true, (100399/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 4,1, false⟩, [10, 147, 39, 162, 164, 9], ⟨areaIndex (4,1,7), true, (41449/250000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 0,2, false⟩, [125, 30, 15, 157, 201, 199, 27], ⟨areaIndex (0,2,6), true, (5247/40000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,6, false⟩, [124, 144, 147, 1, 37, 9, 183], ⟨areaIndex (0,6,7), true, (104519/1000000)⟩⟩, ⟨.polynomial 34, [9, 0, 42], ⟨areaIndex (0,3,7), true, (31949/100000)⟩⟩, ⟨.polynomial 35, [10, 185, 18], ⟨areaIndex (0,3,8), true, (8407/25000)⟩⟩, ⟨.polynomial 36, [6, 33, 150], ⟨areaIndex (0,4,8), true, (86073/250000)⟩⟩, ⟨.polynomial 37, [8, 180, 168], ⟨areaIndex (2,3,4), true, (10757/31250)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (2,3,4), true, (10757/31250)⟩, ⟨areaIndex (0,4,8), true, (86073/250000)⟩, ⟨areaIndex (0,3,8), true, (8407/25000)⟩, ⟨areaIndex (0,3,7), true, (31949/100000)⟩, ⟨areaIndex (0,6,7), true, (104519/1000000)⟩, ⟨areaIndex (0,2,6), true, (5247/40000)⟩, ⟨areaIndex (4,1,7), true, (41449/250000)⟩, ⟨areaIndex (0,1,7), true, (100399/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 38, [182, 177, 20], ⟨areaIndex (2,4,5), true, (33669/100000)⟩⟩, ⟨.polynomial 39, [183, 13, 17], ⟨areaIndex (2,4,1), true, (60811/125000)⟩⟩, ⟨.polynomial 40, [184, 45, 21], ⟨areaIndex (2,4,9), true, (73713/200000)⟩⟩, ⟨.polynomial 69, [172, 43, 18], ⟨areaIndex (3,4,9), true, (68753/200000)⟩⟩, ⟨.polynomial 41, [167, 50, 22], ⟨areaIndex (3,1,7), true, (167059/500000)⟩⟩, ⟨.polynomial 42, [168, 26, 41], ⟨areaIndex (3,1,8), true, (44581/125000)⟩⟩, ⟨.polynomial 43, [12, 158, 155], ⟨areaIndex (4,1,8), true, (87949/250000)⟩⟩, ⟨.polynomial 44, [7, 170, 29, 32, 140], ⟨areaIndex (2,3,6), true, (147371/1000000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (2,3,6), true, (147371/1000000)⟩, ⟨areaIndex (4,1,8), true, (87949/250000)⟩, ⟨areaIndex (3,1,8), true, (44581/125000)⟩, ⟨areaIndex (3,1,7), true, (167059/500000)⟩, ⟨areaIndex (3,4,9), true, (68753/200000)⟩, ⟨areaIndex (2,4,9), true, (73713/200000)⟩, ⟨areaIndex (2,4,1), true, (60811/125000)⟩, ⟨areaIndex (2,4,5), true, (33669/100000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 45, [8, 3, 30, 177, 141], ⟨areaIndex (2,3,7), true, (166669/1000000)⟩⟩, ⟨.polynomial 6, [7, 178, 190, 180, 149], ⟨areaIndex (4,1,7), true, (20793/125000)⟩⟩, ⟨.polynomial 70, [191, 6, 7, 179, 150], ⟨areaIndex (4,7,9), true, (803/8000)⟩⟩, ⟨.polynomial 46, [169, 63, 168, 4, 107], ⟨areaIndex (4,8,9), true, (139599/1000000)⟩⟩, ⟨.polynomial 48, [217, 183, 67, 34, 147], ⟨areaIndex (0,3,1), true, (22991/200000)⟩⟩, ⟨.polynomial 7, [0, 65, 203, 184, 143], ⟨areaIndex (0,4,1), true, (111453/1000000)⟩⟩, ⟨.polynomial 50, [36, 30, 12, 177, 147], ⟨areaIndex (2,1,6), true, (1171/8000)⟩⟩, ⟨.polynomial 51, [37, 67, 190, 186, 150], ⟨areaIndex (3,1,9), true, (114627/1000000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (3,1,9), true, (114627/1000000)⟩, ⟨areaIndex (2,1,6), true, (1171/8000)⟩, ⟨areaIndex (0,4,1), true, (111453/1000000)⟩, ⟨areaIndex (0,3,1), true, (22991/200000)⟩, ⟨areaIndex (4,8,9), true, (139599/1000000)⟩, ⟨areaIndex (4,7,9), true, (803/8000)⟩, ⟨areaIndex (4,1,7), true, (20793/125000)⟩, ⟨areaIndex (2,3,7), true, (166669/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 52, [187, 166, 0, 175, 111], ⟨areaIndex (4,1,9), true, (3411/31250)⟩⟩, ⟨.polynomial 71, [28, 159, 188, 205, 180, 18, 42], ⟨areaIndex (0,1,8), false, (40201/62500)⟩⟩, ⟨.polynomial 54, [18, 208, 189, 55, 40, 57, 153], ⟨areaIndex (0,3,9), true, (17301/100000)⟩⟩, ⟨.polynomial 55, [32, 200, 23, 19, 22, 201, 166], ⟨areaIndex (3,6,7), true, (22011/200000)⟩⟩, ⟨.polynomial 56, [33, 47, 208, 20, 22, 202, 167], ⟨areaIndex (3,6,8), true, (139969/1000000)⟩⟩, ⟨.polynomial 57, [171, 203, 4, 198, 178, 6, 117], ⟨areaIndex (2,6,9), true, (26481/250000)⟩⟩, ⟨.polynomial 17, [175, 9, 210, 193, 23, 185, 153], ⟨areaIndex (0,4,6), true, (7457/40000)⟩⟩, ⟨.polynomial 58, [205, 17, 176, 45, 50, 186, 156], ⟨areaIndex (2,6,8), true, (2754/15625)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (2,6,8), true, (2754/15625)⟩, ⟨areaIndex (0,4,6), true, (7457/40000)⟩, ⟨areaIndex (2,6,9), true, (26481/250000)⟩, ⟨areaIndex (3,6,8), true, (139969/1000000)⟩, ⟨areaIndex (3,6,7), true, (22011/200000)⟩, ⟨areaIndex (0,3,9), true, (17301/100000)⟩, ⟨areaIndex (0,1,8), false, (40201/62500)⟩, ⟨areaIndex (4,1,9), true, (3411/31250)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 59, [174, 193, 7, 188, 181, 19, 120], ⟨areaIndex (3,7,9), true, (20373/125000)⟩⟩, ⟨.polynomial 18, [226, 175, 21, 218, 6, 184, 120], ⟨areaIndex (0,4,9), true, (32699/200000)⟩⟩, ⟨.polynomial 60, [23, 214, 0, 2, 63, 179, 173], ⟨areaIndex (6,8,9), true, (65141/500000)⟩⟩, ⟨.polynomial 61, [232, 0, 202, 215, 217, 3, 37], ⟨areaIndex (0,2,9), true, (52987/500000)⟩⟩, ⟨.polynomial 20, [199, 216, 14, 7, 15, 181, 171], ⟨areaIndex (1,6,8), true, (26739/200000)⟩⟩, ⟨.polynomial 21, [230, 178, 15, 189, 16, 181, 162], ⟨areaIndex (0,7,8), true, (97659/1000000)⟩⟩, ⟨.polynomial 62, [30, 179, 28, 190, 52, 182, 163], ⟨areaIndex (2,7,8), true, (61797/500000)⟩⟩, ⟨.polynomial 63, [36, 219, 7], ⟨areaIndex (0,2,8), true, (400431/1000000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (0,2,8), true, (400431/1000000)⟩, ⟨areaIndex (2,7,8), true, (61797/500000)⟩, ⟨areaIndex (0,7,8), true, (97659/1000000)⟩, ⟨areaIndex (1,6,8), true, (26739/200000)⟩, ⟨areaIndex (0,2,9), true, (52987/500000)⟩, ⟨areaIndex (6,8,9), true, (65141/500000)⟩, ⟨areaIndex (0,4,9), true, (32699/200000)⟩, ⟨areaIndex (3,7,9), true, (20373/125000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 23, [23, 213, 201], ⟨areaIndex (2,3,4), true, (352669/1000000)⟩⟩, ⟨.polynomial 64, [215, 18, 49], ⟨areaIndex (2,4,1), true, (97589/200000)⟩⟩, ⟨.polynomial 25, [216, 12, 53], ⟨areaIndex (2,4,9), true, (5829/15625)⟩⟩, ⟨.polynomial 65, [216, 4, 187], ⟨areaIndex (2,4,8), true, (154797/500000)⟩⟩, ⟨.polynomial 26, [21, 210, 54], ⟨areaIndex (2,1,7), true, (375711/1000000)⟩⟩, ⟨.polynomial 66, [206, 17, 191], ⟨areaIndex (3,4,6), true, (59211/200000)⟩⟩, ⟨.polynomial 67, [207, 13, 27], ⟨areaIndex (3,4,9), true, (356359/1000000)⟩⟩, ⟨.polynomial 68, [202, 19, 57], ⟨areaIndex (3,1,7), true, (339391/1000000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (3,1,7), true, (339391/1000000)⟩, ⟨areaIndex (3,4,9), true, (356359/1000000)⟩, ⟨areaIndex (3,4,6), true, (59211/200000)⟩, ⟨areaIndex (2,1,7), true, (375711/1000000)⟩, ⟨areaIndex (2,4,8), true, (154797/500000)⟩, ⟨areaIndex (2,4,9), true, (5829/15625)⟩, ⟨areaIndex (2,4,1), true, (97589/200000)⟩, ⟨areaIndex (2,3,4), true, (352669/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 27, [203, 19, 11], ⟨areaIndex (3,1,8), true, (45833/125000)⟩⟩, ⟨.polynomial 28, [31, 193, 190], ⟨areaIndex (4,1,8), true, (44043/125000)⟩⟩, ⟨.polynomial 30, [9], ⟨areaIndex (2,3,1), true, (352669/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 0,1, false⟩, [187, 19, 231, 48, 189, 25], ⟨areaIndex (0,1,6), false, (412349/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [188, 20, 232, 49, 240, 43, 202], ⟨areaIndex (4,5,6), true, (19137/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [189, 21, 233, 50, 19, 10, 33], ⟨areaIndex (4,6,9), true, (184637/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [190, 22, 234, 51, 53, 9, 195], ⟨areaIndex (1,6,7), true, (8809/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,4, true⟩, [189, 26, 235, 60, 190, 215], ⟨areaIndex (3,4,6), false, (52523/100000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (3,4,6), false, (52523/100000)⟩, ⟨areaIndex (1,6,7), true, (8809/62500)⟩, ⟨areaIndex (4,6,9), true, (184637/1000000)⟩, ⟨areaIndex (4,5,6), true, (19137/125000)⟩, ⟨areaIndex (0,1,6), false, (412349/1000000)⟩, ⟨areaIndex (2,3,1), true, (352669/1000000)⟩, ⟨areaIndex (4,1,8), true, (44043/125000)⟩, ⟨areaIndex (3,1,8), true, (45833/125000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [190, 27, 236, 61, 34, 219, 6], ⟨areaIndex (4,1,6), true, (125847/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 3,1, false⟩, [189, 218, 230, 40, 6, 182], ⟨areaIndex (3,1,7), false, (72473/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,1, false⟩, [190, 219, 231, 41, 16, 221], ⟨areaIndex (4,1,7), true, (166549/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,9, false⟩, [191, 220, 232, 42, 16, 12], ⟨areaIndex (4,7,9), true, (51391/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [191, 217, 229, 44, 257, 39, 245], ⟨areaIndex (0,1,6), true, (95711/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,3, false⟩, [186, 4, 216, 15, 254, 40], ⟨areaIndex (0,3,6), true, (22493/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [187, 5, 217, 16, 11, 20], ⟨areaIndex (2,1,6), true, (30609/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [188, 6, 218, 17, 188], ⟨areaIndex (4,1,6), false, (6093/12500)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (4,1,6), false, (6093/12500)⟩, ⟨areaIndex (2,1,6), true, (30609/200000)⟩, ⟨areaIndex (0,3,6), true, (22493/200000)⟩, ⟨areaIndex (0,1,6), true, (95711/1000000)⟩, ⟨areaIndex (4,7,9), true, (51391/500000)⟩, ⟨areaIndex (4,1,7), true, (166549/1000000)⟩, ⟨areaIndex (3,1,7), false, (72473/125000)⟩, ⟨areaIndex (4,1,6), true, (125847/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 1,8, false⟩, [189, 7, 219, 18, 187, 14], ⟨areaIndex (1,6,8), false, (17317/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,3, false⟩, [190, 6, 17, 226, 24, 14], ⟨areaIndex (2,3,7), true, (86989/500000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,4, true⟩, [10, 212, 38, 227, 259, 35], ⟨areaIndex (0,4,7), true, (38973/250000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,1, true⟩, [11, 213, 39, 228, 46, 45, 6], ⟨areaIndex (0,1,7), true, (6401/62500)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 4,1, false⟩, [12, 214, 40, 229, 231, 11], ⟨areaIndex (4,1,7), true, (167449/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 1,6, true⟩, [13, 215, 41, 230, 224, 5], ⟨areaIndex (1,6,7), false, (74589/250000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 0,2, false⟩, [193, 33, 41, 225, 269, 267, 30], ⟨areaIndex (0,2,6), true, (33609/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,6, false⟩, [192, 212, 215, 2, 40, 10, 251], ⟨areaIndex (0,6,7), true, (104873/1000000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (0,6,7), true, (104873/1000000)⟩, ⟨areaIndex (0,2,6), true, (33609/250000)⟩, ⟨areaIndex (1,6,7), false, (74589/250000)⟩, ⟨areaIndex (4,1,7), true, (167449/1000000)⟩, ⟨areaIndex (0,1,7), true, (6401/62500)⟩, ⟨areaIndex (0,4,7), true, (38973/250000)⟩, ⟨areaIndex (2,3,7), true, (86989/500000)⟩, ⟨areaIndex (1,6,8), false, (17317/50000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 72, [1, 0, 238], ⟨areaIndex (0,2,7), true, (332309/1000000)⟩⟩, ⟨.polynomial 34, [11, 1, 45], ⟨areaIndex (0,3,7), true, (327393/1000000)⟩⟩, ⟨.polynomial 35, [12, 254, 45], ⟨areaIndex (0,3,8), true, (172717/500000)⟩⟩, ⟨.polynomial 36, [8, 37, 219], ⟨areaIndex (0,4,8), true, (346551/1000000)⟩⟩, ⟨.polynomial 37, [10, 249, 237], ⟨areaIndex (2,3,4), true, (179989/500000)⟩⟩, ⟨.polynomial 38, [251, 246, 24], ⟨areaIndex (2,4,5), true, (42387/125000)⟩⟩, ⟨.polynomial 39, [252, 15, 21], ⟨areaIndex (2,4,1), true, (497739/1000000)⟩⟩, ⟨.polynomial 40, [253, 49, 25], ⟨areaIndex (2,4,9), true, (383561/1000000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (2,4,9), true, (383561/1000000)⟩, ⟨areaIndex (2,4,1), true, (497739/1000000)⟩, ⟨areaIndex (2,4,5), true, (42387/125000)⟩, ⟨areaIndex (2,3,4), true, (179989/500000)⟩, ⟨areaIndex (0,4,8), true, (346551/1000000)⟩, ⟨areaIndex (0,3,8), true, (172717/500000)⟩, ⟨areaIndex (0,3,7), true, (327393/1000000)⟩, ⟨areaIndex (0,2,7), true, (332309/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 69, [241, 47, 20], ⟨areaIndex (3,4,9), true, (179383/500000)⟩⟩, ⟨.polynomial 41, [236, 53, 26], ⟨areaIndex (3,1,7), true, (343999/1000000)⟩⟩, ⟨.polynomial 43, [13, 226, 223], ⟨areaIndex (4,1,8), true, (353449/1000000)⟩⟩, ⟨.polynomial 44, [6, 238, 32, 37, 208], ⟨areaIndex (2,3,6), true, (39329/250000)⟩⟩, ⟨.polynomial 45, [7, 2, 33, 245, 209], ⟨areaIndex (2,3,7), true, (1787/10000)⟩⟩, ⟨.polynomial 6, [6, 246, 258, 248, 217], ⟨areaIndex (4,1,7), true, (167929/1000000)⟩⟩, ⟨.polynomial 70, [259, 5, 6, 247, 218], ⟨areaIndex (4,7,9), true, (52301/500000)⟩⟩, ⟨.polynomial 46, [237, 62, 236, 4, 175], ⟨areaIndex (4,8,9), true, (70297/500000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (4,8,9), true, (70297/500000)⟩, ⟨areaIndex (4,7,9), true, (52301/500000)⟩, ⟨areaIndex (4,1,7), true, (167929/1000000)⟩, ⟨areaIndex (2,3,7), true, (1787/10000)⟩, ⟨areaIndex (2,3,6), true, (39329/250000)⟩, ⟨areaIndex (4,1,8), true, (353449/1000000)⟩, ⟨areaIndex (3,1,7), true, (343999/1000000)⟩, ⟨areaIndex (3,4,9), true, (179383/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 48, [285, 251, 66, 37, 215], ⟨areaIndex (0,3,1), true, (118481/1000000)⟩⟩, ⟨.polynomial 7, [0, 64, 271, 252, 211], ⟨areaIndex (0,4,1), true, (112281/1000000)⟩⟩, ⟨.polynomial 50, [39, 33, 11, 245, 215], ⟨areaIndex (2,1,6), true, (38521/250000)⟩⟩, ⟨.polynomial 51, [40, 66, 258, 254, 218], ⟨areaIndex (3,1,9), true, (23511/200000)⟩⟩, ⟨.polynomial 52, [255, 234, 0, 243, 179], ⟨areaIndex (4,1,9), true, (54827/500000)⟩⟩, ⟨.polynomial 71, [29, 227, 256, 273, 248, 17, 47], ⟨areaIndex (0,1,8), false, (620799/1000000)⟩⟩, ⟨.polynomial 54, [17, 276, 257, 58, 43, 60, 221], ⟨areaIndex (0,3,9), true, (11743/62500)⟩⟩, ⟨.polynomial 55, [33, 268, 23, 18, 21, 269, 234], ⟨areaIndex (3,6,7), true, (56999/500000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (3,6,7), true, (56999/500000)⟩, ⟨areaIndex (0,3,9), true, (11743/62500)⟩, ⟨areaIndex (0,1,8), false, (620799/1000000)⟩, ⟨areaIndex (4,1,9), true, (54827/500000)⟩, ⟨areaIndex (3,1,9), true, (23511/200000)⟩, ⟨areaIndex (2,1,6), true, (38521/250000)⟩, ⟨areaIndex (0,4,1), true, (112281/1000000)⟩, ⟨areaIndex (0,3,1), true, (118481/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 56, [34, 52, 276, 19, 21, 270, 235], ⟨areaIndex (3,6,8), true, (72769/500000)⟩⟩, ⟨.polynomial 57, [239, 271, 4, 266, 246, 6, 185], ⟨areaIndex (2,6,9), true, (5421/50000)⟩⟩, ⟨.polynomial 73, [264, 9, 26, 47, 25, 253, 40], ⟨areaIndex (0,2,6), true, (1361/10000)⟩⟩, ⟨.polynomial 17, [244, 10, 279, 262, 23, 254, 222], ⟨areaIndex (0,4,6), true, (37631/200000)⟩⟩, ⟨.polynomial 58, [274, 51, 245, 49, 56, 255, 225], ⟨areaIndex (2,6,8), true, (184013/1000000)⟩⟩, ⟨.polynomial 59, [243, 262, 8, 257, 250, 19, 189], ⟨areaIndex (3,7,9), true, (166139/1000000)⟩⟩, ⟨.polynomial 18, [295, 244, 21, 287, 7, 253, 189], ⟨areaIndex (0,4,9), true, (83989/500000)⟩⟩, ⟨.polynomial 60, [23, 283, 0, 2, 67, 248, 242], ⟨areaIndex (6,8,9), true, (27869/200000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (6,8,9), true, (27869/200000)⟩, ⟨areaIndex (0,4,9), true, (83989/500000)⟩, ⟨areaIndex (3,7,9), true, (166139/1000000)⟩, ⟨areaIndex (2,6,8), true, (184013/1000000)⟩, ⟨areaIndex (0,4,6), true, (37631/200000)⟩, ⟨areaIndex (0,2,6), true, (1361/10000)⟩, ⟨areaIndex (2,6,9), true, (5421/50000)⟩, ⟨areaIndex (3,6,8), true, (72769/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 61, [301, 0, 271, 284, 286, 3, 39], ⟨areaIndex (0,2,9), true, (111801/1000000)⟩⟩, ⟨.polynomial 20, [268, 285, 15, 8, 16, 250, 240], ⟨areaIndex (1,6,8), true, (543/4000)⟩⟩, ⟨.polynomial 21, [299, 247, 16, 258, 17, 250, 231], ⟨areaIndex (0,7,8), true, (98121/1000000)⟩⟩, ⟨.polynomial 62, [30, 248, 28, 259, 56, 251, 232], ⟨areaIndex (2,7,8), true, (128427/1000000)⟩⟩, ⟨.polynomial 63, [9, 288, 7], ⟨areaIndex (0,2,8), true, (413113/1000000)⟩⟩, ⟨.polynomial 23, [24, 282, 270], ⟨areaIndex (2,3,4), true, (3647/10000)⟩⟩, ⟨.polynomial 64, [284, 19, 53], ⟨areaIndex (2,4,1), true, (249389/500000)⟩⟩, ⟨.polynomial 25, [285, 13, 57], ⟨areaIndex (2,4,9), true, (386057/1000000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (2,4,9), true, (386057/1000000)⟩, ⟨areaIndex (2,4,1), true, (249389/500000)⟩, ⟨areaIndex (2,3,4), true, (3647/10000)⟩, ⟨areaIndex (0,2,8), true, (413113/1000000)⟩, ⟨areaIndex (2,7,8), true, (128427/1000000)⟩, ⟨areaIndex (0,7,8), true, (98121/1000000)⟩, ⟨areaIndex (1,6,8), true, (543/4000)⟩, ⟨areaIndex (0,2,9), true, (111801/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 65, [285, 4, 256], ⟨areaIndex (2,4,8), true, (314427/1000000)⟩⟩, ⟨.polynomial 26, [22, 279, 58], ⟨areaIndex (2,1,7), true, (97007/250000)⟩⟩, ⟨.polynomial 66, [275, 18, 260], ⟨areaIndex (3,4,6), true, (149999/500000)⟩⟩, ⟨.polynomial 67, [276, 13, 28], ⟨areaIndex (3,4,9), true, (363741/1000000)⟩⟩, ⟨.polynomial 68, [271, 20, 61], ⟨areaIndex (3,1,7), true, (173971/500000)⟩⟩, ⟨.polynomial 27, [272, 20, 11], ⟨areaIndex (3,1,8), true, (23393/62500)⟩⟩, ⟨.polynomial 28, [32, 262, 259], ⟨areaIndex (4,1,8), true, (353929/1000000)⟩⟩, ⟨.polynomial 74, [49, 67], ⟨areaIndex (0,1,7), false, (19993/40000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (0,1,7), false, (19993/40000)⟩, ⟨areaIndex (4,1,8), true, (353929/1000000)⟩, ⟨areaIndex (3,1,8), true, (23393/62500)⟩, ⟨areaIndex (3,1,7), true, (173971/500000)⟩, ⟨areaIndex (3,4,9), true, (363741/1000000)⟩, ⟨areaIndex (3,4,6), true, (149999/500000)⟩, ⟨areaIndex (2,1,7), true, (97007/250000)⟩, ⟨areaIndex (2,4,8), true, (314427/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 30, [10], ⟨areaIndex (2,3,1), true, (3647/10000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 0,1, false⟩, [257, 20, 301, 22, 259, 27], ⟨areaIndex (0,1,6), false, (392053/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [258, 21, 302, 23, 310, 44, 272], ⟨areaIndex (4,5,6), true, (154397/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [259, 22, 303, 24, 20, 11, 35], ⟨areaIndex (4,6,9), true, (189009/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [260, 23, 304, 25, 56, 10, 265], ⟨areaIndex (1,6,7), true, (143679/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [260, 10, 25, 63, 307, 33, 32], ⟨areaIndex (1,6,9), true, (1574/15625)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,4, true⟩, [260, 29, 306, 64, 261, 286], ⟨areaIndex (3,4,6), false, (65193/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [261, 30, 307, 65, 37, 290, 8], ⟨areaIndex (4,1,6), true, (253489/1000000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (4,1,6), true, (253489/1000000)⟩, ⟨areaIndex (3,4,6), false, (65193/125000)⟩, ⟨areaIndex (1,6,9), true, (1574/15625)⟩, ⟨areaIndex (1,6,7), true, (143679/1000000)⟩, ⟨areaIndex (4,6,9), true, (189009/1000000)⟩, ⟨areaIndex (4,5,6), true, (154397/1000000)⟩, ⟨areaIndex (0,1,6), false, (392053/1000000)⟩, ⟨areaIndex (2,3,1), true, (3647/10000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 3,1, false⟩, [260, 289, 301, 43, 7, 253], ⟨areaIndex (3,1,7), false, (72261/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,1, false⟩, [261, 290, 302, 44, 18, 292], ⟨areaIndex (4,1,7), true, (6723/40000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,9, false⟩, [262, 291, 303, 45, 18, 14], ⟨areaIndex (4,7,9), true, (21131/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [262, 288, 300, 47, 328, 42, 316], ⟨areaIndex (0,1,6), true, (96147/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,3, false⟩, [257, 4, 287, 17, 325, 43], ⟨areaIndex (0,3,6), true, (114189/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [258, 5, 288, 18, 12, 22], ⟨areaIndex (2,1,6), true, (39599/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [259, 6, 289, 19, 259], ⟨areaIndex (4,1,6), false, (483497/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,8, false⟩, [260, 7, 290, 20, 258, 16], ⟨areaIndex (1,6,8), false, (85767/250000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (1,6,8), false, (85767/250000)⟩, ⟨areaIndex (4,1,6), false, (483497/1000000)⟩, ⟨areaIndex (2,1,6), true, (39599/250000)⟩, ⟨areaIndex (0,3,6), true, (114189/1000000)⟩, ⟨areaIndex (0,1,6), true, (96147/1000000)⟩, ⟨areaIndex (4,7,9), true, (21131/200000)⟩, ⟨areaIndex (4,1,7), true, (6723/40000)⟩, ⟨areaIndex (3,1,7), false, (72261/125000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 2,3, false⟩, [261, 6, 19, 297, 26, 15], ⟨areaIndex (2,3,7), true, (183471/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,4, true⟩, [10, 283, 41, 298, 330, 37], ⟨areaIndex (0,4,7), true, (78651/500000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,1, true⟩, [11, 284, 42, 299, 49, 48, 6], ⟨areaIndex (0,1,7), true, (12957/125000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 4,1, false⟩, [12, 285, 43, 300, 302, 11], ⟨areaIndex (4,1,7), true, (168953/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 1,6, true⟩, [13, 286, 44, 301, 295, 5], ⟨areaIndex (1,6,7), false, (294483/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 1,9, true⟩, [14, 287, 45, 302, 49, 48, 15], ⟨areaIndex (1,7,9), true, (26421/250000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 0,2, false⟩, [265, 36, 45, 297, 341, 339, 33], ⟨areaIndex (0,2,6), true, (27229/200000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,6, false⟩, [264, 284, 287, 3, 43, 11, 323], ⟨areaIndex (0,6,7), true, (105141/1000000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (0,6,7), true, (105141/1000000)⟩, ⟨areaIndex (0,2,6), true, (27229/200000)⟩, ⟨areaIndex (1,7,9), true, (26421/250000)⟩, ⟨areaIndex (1,6,7), false, (294483/1000000)⟩, ⟨areaIndex (4,1,7), true, (168953/1000000)⟩, ⟨areaIndex (0,1,7), true, (12957/125000)⟩, ⟨areaIndex (0,4,7), true, (78651/500000)⟩, ⟨areaIndex (2,3,7), true, (183471/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 72, [1, 0, 310], ⟨areaIndex (0,2,7), true, (167143/500000)⟩⟩, ⟨.polynomial 34, [12, 1, 49], ⟨areaIndex (0,3,7), true, (20833/62500)⟩⟩, ⟨.polynomial 35, [13, 326, 49], ⟨areaIndex (0,3,8), true, (352727/1000000)⟩⟩, ⟨.polynomial 36, [9, 40, 291], ⟨areaIndex (0,4,8), true, (348423/1000000)⟩⟩, ⟨.polynomial 37, [11, 321, 309], ⟨areaIndex (2,3,4), true, (369471/1000000)⟩⟩, ⟨.polynomial 38, [323, 318, 26], ⟨areaIndex (2,4,5), true, (340397/1000000)⟩⟩, ⟨.polynomial 39, [324, 16, 22], ⟨areaIndex (2,4,1), true, (100977/200000)⟩⟩, ⟨.polynomial 40, [325, 53, 27], ⟨areaIndex (2,4,9), true, (390429/1000000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (2,4,9), true, (390429/1000000)⟩, ⟨areaIndex (2,4,1), true, (100977/200000)⟩, ⟨areaIndex (2,4,5), true, (340397/1000000)⟩, ⟨areaIndex (2,3,4), true, (369471/1000000)⟩, ⟨areaIndex (0,4,8), true, (348423/1000000)⟩, ⟨areaIndex (0,3,8), true, (352727/1000000)⟩, ⟨areaIndex (0,3,7), true, (20833/62500)⟩, ⟨areaIndex (0,2,7), true, (167143/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 75, [18, 318, 27], ⟨areaIndex (2,1,7), true, (15803/40000)⟩⟩, ⟨.polynomial 76, [19, 52, 47], ⟨areaIndex (2,1,8), true, (478159/1000000)⟩⟩, ⟨.polynomial 69, [315, 52, 23], ⟨areaIndex (3,4,9), true, (182397/500000)⟩⟩, ⟨.polynomial 41, [310, 59, 30], ⟨areaIndex (3,1,7), true, (350677/1000000)⟩⟩, ⟨.polynomial 43, [16, 300, 297], ⟨areaIndex (4,1,8), true, (354953/1000000)⟩⟩, ⟨.polynomial 44, [8, 312, 36, 42, 282], ⟨areaIndex (2,3,6), true, (41007/250000)⟩⟩, ⟨.polynomial 45, [9, 2, 37, 319, 283], ⟨areaIndex (2,3,7), true, (93259/500000)⟩⟩, ⟨.polynomial 70, [332, 4, 7, 320, 291], ⟨areaIndex (4,7,9), true, (106419/1000000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (4,7,9), true, (106419/1000000)⟩, ⟨areaIndex (2,3,7), true, (93259/500000)⟩, ⟨areaIndex (2,3,6), true, (41007/250000)⟩, ⟨areaIndex (4,1,8), true, (354953/1000000)⟩, ⟨areaIndex (3,1,7), true, (350677/1000000)⟩, ⟨areaIndex (3,4,9), true, (182397/500000)⟩, ⟨areaIndex (2,1,8), true, (478159/1000000)⟩, ⟨areaIndex (2,1,7), true, (15803/40000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 46, [310, 67, 309, 3, 248], ⟨areaIndex (4,8,9), true, (35301/250000)⟩⟩, ⟨.polynomial 48, [358, 324, 71, 40, 288], ⟨areaIndex (0,3,1), true, (24071/200000)⟩⟩, ⟨.polynomial 77, [359, 20, 344, 9, 42], ⟨areaIndex (2,1,9), true, (93173/1000000)⟩⟩, ⟨.polynomial 7, [1, 70, 345, 326, 285], ⟨areaIndex (0,4,1), true, (22533/200000)⟩⟩, ⟨.polynomial 50, [43, 36, 13, 319, 289], ⟨areaIndex (2,1,6), true, (39761/250000)⟩⟩, ⟨.polynomial 51, [44, 72, 2, 328, 292], ⟨areaIndex (3,1,9), true, (119399/1000000)⟩⟩, ⟨.polynomial 52, [329, 308, 0, 317, 253], ⟨areaIndex (4,1,9), true, (10997/100000)⟩⟩, ⟨.polynomial 71, [32, 301, 330, 347, 322, 19, 52], ⟨areaIndex (0,1,8), false, (302247/500000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (0,1,8), false, (302247/500000)⟩, ⟨areaIndex (4,1,9), true, (10997/100000)⟩, ⟨areaIndex (3,1,9), true, (119399/1000000)⟩, ⟨areaIndex (2,1,6), true, (39761/250000)⟩, ⟨areaIndex (0,4,1), true, (22533/200000)⟩, ⟨areaIndex (2,1,9), true, (93173/1000000)⟩, ⟨areaIndex (0,3,1), true, (24071/200000)⟩, ⟨areaIndex (4,8,9), true, (35301/250000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 54, [19, 350, 331, 63, 47, 65, 295], ⟨areaIndex (0,3,9), true, (197619/1000000)⟩⟩, ⟨.polynomial 55, [36, 342, 25, 20, 23, 343, 308], ⟨areaIndex (3,6,7), true, (14577/125000)⟩⟩, ⟨.polynomial 56, [37, 57, 350, 21, 23, 344, 309], ⟨areaIndex (3,6,8), true, (74687/500000)⟩⟩, ⟨.polynomial 57, [313, 345, 4, 340, 320, 6, 259], ⟨areaIndex (2,6,9), true, (110023/1000000)⟩⟩, ⟨.polynomial 78, [19, 332, 313, 23, 18, 333, 297], ⟨areaIndex (2,7,8), true, (8241/62500)⟩⟩, ⟨.polynomial 73, [339, 11, 29, 52, 28, 328, 44], ⟨areaIndex (0,2,6), true, (139471/1000000)⟩⟩, ⟨.polynomial 17, [319, 12, 354, 337, 26, 329, 297], ⟨areaIndex (0,4,6), true, (37833/200000)⟩⟩, ⟨.polynomial 58, [349, 57, 320, 54, 62, 330, 300], ⟨areaIndex (2,6,8), true, (47291/250000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (2,6,8), true, (47291/250000)⟩, ⟨areaIndex (0,4,6), true, (37833/200000)⟩, ⟨areaIndex (0,2,6), true, (139471/1000000)⟩, ⟨areaIndex (2,7,8), true, (8241/62500)⟩, ⟨areaIndex (2,6,9), true, (110023/1000000)⟩, ⟨areaIndex (3,6,8), true, (74687/500000)⟩, ⟨areaIndex (3,6,7), true, (14577/125000)⟩, ⟨areaIndex (0,3,9), true, (197619/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 59, [318, 337, 9, 332, 325, 20, 264], ⟨areaIndex (3,7,9), true, (33653/200000)⟩⟩, ⟨.polynomial 18, [370, 319, 22, 362, 8, 328, 264], ⟨areaIndex (0,4,9), true, (85211/500000)⟩⟩, ⟨.polynomial 60, [26, 358, 0, 2, 73, 323, 317], ⟨areaIndex (6,8,9), true, (2891/20000)⟩⟩, ⟨.polynomial 61, [376, 0, 16, 359, 361, 3, 43], ⟨areaIndex (0,2,9), true, (115721/1000000)⟩⟩, ⟨.polynomial 20, [343, 360, 16, 9, 18, 325, 315], ⟨areaIndex (1,6,8), true, (68477/500000)⟩⟩, ⟨.polynomial 21, [374, 322, 17, 333, 19, 325, 306], ⟨areaIndex (0,7,8), true, (98361/1000000)⟩⟩, ⟨.polynomial 23, [23, 355, 343], ⟨areaIndex (2,3,4), true, (186259/500000)⟩⟩, ⟨.polynomial 64, [357, 18, 55], ⟨areaIndex (2,4,1), true, (505533/1000000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (2,4,1), true, (505533/1000000)⟩, ⟨areaIndex (2,3,4), true, (186259/500000)⟩, ⟨areaIndex (0,7,8), true, (98361/1000000)⟩, ⟨areaIndex (1,6,8), true, (68477/500000)⟩, ⟨areaIndex (0,2,9), true, (115721/1000000)⟩, ⟨areaIndex (6,8,9), true, (2891/20000)⟩, ⟨areaIndex (0,4,9), true, (85211/500000)⟩, ⟨areaIndex (3,7,9), true, (33653/200000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 25, [358, 12, 60], ⟨areaIndex (2,4,9), true, (12251/31250)⟩⟩, ⟨.polynomial 65, [358, 12, 329], ⟨areaIndex (2,4,8), true, (9933/31250)⟩⟩, ⟨.polynomial 26, [21, 352, 61], ⟨areaIndex (2,1,7), true, (395723/1000000)⟩⟩, ⟨.polynomial 66, [348, 17, 333], ⟨areaIndex (3,4,6), true, (37827/125000)⟩⟩, ⟨.polynomial 67, [349, 11, 28], ⟨areaIndex (3,4,9), true, (91921/250000)⟩⟩, ⟨.polynomial 68, [344, 19, 64], ⟨areaIndex (3,1,7), true, (70659/200000)⟩⟩, ⟨.polynomial 27, [345, 19, 9], ⟨areaIndex (3,1,8), true, (5927/15625)⟩⟩, ⟨.polynomial 74, [50, 69], ⟨areaIndex (0,1,7), false, (477467/1000000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (0,1,7), false, (477467/1000000)⟩, ⟨areaIndex (3,1,8), true, (5927/15625)⟩, ⟨areaIndex (3,1,7), true, (70659/200000)⟩, ⟨areaIndex (3,4,9), true, (91921/250000)⟩, ⟨areaIndex (3,4,6), true, (37827/125000)⟩, ⟨areaIndex (2,1,7), true, (395723/1000000)⟩, ⟨areaIndex (2,4,8), true, (9933/31250)⟩, ⟨areaIndex (2,4,9), true, (12251/31250)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 30, [9], ⟨areaIndex (2,3,1), true, (186259/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 0,1, false⟩, [329, 17, 373, 19, 331, 25], ⟨areaIndex (0,1,6), false, (75637/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [330, 18, 374, 20, 382, 44, 344], ⟨areaIndex (4,5,6), true, (155213/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [331, 19, 375, 21, 17, 10, 34], ⟨areaIndex (4,6,9), true, (95667/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [332, 20, 376, 22, 57, 9, 337], ⟨areaIndex (1,6,7), true, (72707/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [332, 9, 22, 64, 379, 31, 30], ⟨areaIndex (1,6,9), true, (50629/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,4, true⟩, [332, 27, 378, 65, 333, 358], ⟨areaIndex (3,4,6), false, (518751/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [333, 28, 379, 66, 35, 362, 42], ⟨areaIndex (4,1,6), true, (254661/1000000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (4,1,6), true, (254661/1000000)⟩, ⟨areaIndex (3,4,6), false, (518751/1000000)⟩, ⟨areaIndex (1,6,9), true, (50629/500000)⟩, ⟨areaIndex (1,6,7), true, (72707/500000)⟩, ⟨areaIndex (4,6,9), true, (95667/500000)⟩, ⟨areaIndex (4,5,6), true, (155213/1000000)⟩, ⟨areaIndex (0,1,6), false, (75637/200000)⟩, ⟨areaIndex (2,3,1), true, (186259/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 3,1, false⟩, [332, 361, 373, 41, 7, 325], ⟨areaIndex (3,1,7), false, (576987/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,1, false⟩, [333, 362, 374, 42, 17, 364], ⟨areaIndex (4,1,7), true, (169027/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,9, false⟩, [334, 363, 375, 43, 17, 13], ⟨areaIndex (4,7,9), true, (26763/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [334, 360, 372, 45, 400, 41, 388], ⟨areaIndex (0,1,6), true, (48189/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,3, false⟩, [329, 4, 359, 16, 397, 42], ⟨areaIndex (0,3,6), true, (11519/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [330, 5, 360, 17, 12, 21], ⟨areaIndex (2,1,6), true, (10117/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [331, 6, 361, 18, 331], ⟨areaIndex (4,1,6), false, (480879/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,8, false⟩, [332, 7, 362, 19, 330, 50], ⟨areaIndex (1,6,8), false, (340899/1000000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (1,6,8), false, (340899/1000000)⟩, ⟨areaIndex (4,1,6), false, (480879/1000000)⟩, ⟨areaIndex (2,1,6), true, (10117/62500)⟩, ⟨areaIndex (0,3,6), true, (11519/100000)⟩, ⟨areaIndex (0,1,6), true, (48189/500000)⟩, ⟨areaIndex (4,7,9), true, (26763/250000)⟩, ⟨areaIndex (4,1,7), true, (169027/1000000)⟩, ⟨areaIndex (3,1,7), false, (576987/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 2,3, false⟩, [333, 6, 18, 369, 25, 15], ⟨areaIndex (2,3,7), true, (189679/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,4, true⟩, [10, 355, 39, 370, 402, 34], ⟨areaIndex (0,4,7), true, (15833/100000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,1, true⟩, [11, 356, 40, 371, 48, 46, 6], ⟨areaIndex (0,1,7), true, (104337/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 4,1, false⟩, [12, 357, 41, 372, 374, 11], ⟨areaIndex (4,1,7), true, (21259/125000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 1,6, true⟩, [13, 358, 42, 373, 367, 5], ⟨areaIndex (1,6,7), false, (145893/500000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 1,9, true⟩, [14, 359, 43, 374, 47, 46, 15], ⟨areaIndex (1,7,9), true, (26617/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,6, false⟩, [335, 355, 358, 2, 39, 10, 394], ⟨areaIndex (0,6,7), true, (52647/500000)⟩⟩, ⟨.polynomial 72, [41, 0, 381], ⟨areaIndex (0,2,7), true, (67553/200000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (0,2,7), true, (67553/200000)⟩, ⟨areaIndex (0,6,7), true, (52647/500000)⟩, ⟨areaIndex (1,7,9), true, (26617/250000)⟩, ⟨areaIndex (1,6,7), false, (145893/500000)⟩, ⟨areaIndex (4,1,7), true, (21259/125000)⟩, ⟨areaIndex (0,1,7), true, (104337/1000000)⟩, ⟨areaIndex (0,4,7), true, (15833/100000)⟩, ⟨areaIndex (2,3,7), true, (189679/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 34, [11, 1, 46], ⟨areaIndex (0,3,7), true, (3371/10000)⟩⟩, ⟨.polynomial 35, [12, 397, 46], ⟨areaIndex (0,3,8), true, (89391/250000)⟩⟩, ⟨.polynomial 36, [8, 36, 362], ⟨areaIndex (0,4,8), true, (349691/1000000)⟩⟩, ⟨.polynomial 37, [10, 392, 380], ⟨areaIndex (2,3,4), true, (375679/1000000)⟩⟩, ⟨.polynomial 38, [394, 389, 25], ⟨areaIndex (2,4,5), true, (341213/1000000)⟩⟩, ⟨.polynomial 39, [395, 15, 21], ⟨areaIndex (2,4,1), true, (509533/1000000)⟩⟩, ⟨.polynomial 40, [396, 50, 26], ⟨areaIndex (2,4,9), true, (394357/1000000)⟩⟩, ⟨.polynomial 75, [17, 389, 26], ⟨areaIndex (2,1,7), true, (200143/500000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (2,1,7), true, (200143/500000)⟩, ⟨areaIndex (2,4,9), true, (394357/1000000)⟩, ⟨areaIndex (2,4,1), true, (509533/1000000)⟩, ⟨areaIndex (2,4,5), true, (341213/1000000)⟩, ⟨areaIndex (2,3,4), true, (375679/1000000)⟩, ⟨areaIndex (0,4,8), true, (349691/1000000)⟩, ⟨areaIndex (0,3,8), true, (89391/250000)⟩, ⟨areaIndex (0,3,7), true, (3371/10000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 76, [18, 48, 43], ⟨areaIndex (2,1,8), true, (48799/100000)⟩⟩, ⟨.polynomial 69, [386, 48, 22], ⟨areaIndex (3,4,9), true, (368317/1000000)⟩⟩, ⟨.polynomial 41, [381, 56, 29], ⟨areaIndex (3,1,7), true, (35503/100000)⟩⟩, ⟨.polynomial 43, [15, 371, 368], ⟨areaIndex (4,1,8), true, (44509/125000)⟩⟩, ⟨.polynomial 44, [8, 383, 35, 40, 353], ⟨areaIndex (2,3,6), true, (6739/40000)⟩⟩, ⟨.polynomial 45, [9, 2, 36, 390, 354], ⟨areaIndex (2,3,7), true, (191697/1000000)⟩⟩, ⟨.polynomial 70, [403, 4, 7, 391, 362], ⟨areaIndex (4,7,9), true, (107469/1000000)⟩⟩, ⟨.polynomial 46, [381, 64, 380, 3, 319], ⟨areaIndex (4,8,9), true, (3541/25000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (4,8,9), true, (3541/25000)⟩, ⟨areaIndex (4,7,9), true, (107469/1000000)⟩, ⟨areaIndex (2,3,7), true, (191697/1000000)⟩, ⟨areaIndex (2,3,6), true, (6739/40000)⟩, ⟨areaIndex (4,1,8), true, (44509/125000)⟩, ⟨areaIndex (3,1,7), true, (35503/100000)⟩, ⟨areaIndex (3,4,9), true, (368317/1000000)⟩, ⟨areaIndex (2,1,8), true, (48799/100000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 48, [429, 395, 68, 39, 359], ⟨areaIndex (0,3,1), true, (1519/12500)⟩⟩, ⟨.polynomial 77, [430, 19, 415, 9, 41], ⟨areaIndex (2,1,9), true, (6169/62500)⟩⟩, ⟨.polynomial 7, [1, 67, 416, 397, 356], ⟨areaIndex (0,4,1), true, (56453/500000)⟩⟩, ⟨.polynomial 50, [42, 35, 13, 390, 360], ⟨areaIndex (2,1,6), true, (162297/1000000)⟩⟩, ⟨.polynomial 51, [43, 69, 2, 399, 363], ⟨areaIndex (3,1,9), true, (124891/1000000)⟩⟩, ⟨.polynomial 52, [400, 379, 0, 388, 324], ⟨areaIndex (4,1,9), true, (11091/100000)⟩⟩, ⟨.polynomial 71, [31, 372, 401, 418, 393, 19, 50], ⟨areaIndex (0,1,8), false, (118779/200000)⟩⟩, ⟨.polynomial 54, [19, 421, 402, 59, 46, 61, 366], ⟨areaIndex (0,3,9), true, (101959/500000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (0,3,9), true, (101959/500000)⟩, ⟨areaIndex (0,1,8), false, (118779/200000)⟩, ⟨areaIndex (4,1,9), true, (11091/100000)⟩, ⟨areaIndex (3,1,9), true, (124891/1000000)⟩, ⟨areaIndex (2,1,6), true, (162297/1000000)⟩, ⟨areaIndex (0,4,1), true, (56453/500000)⟩, ⟨areaIndex (2,1,9), true, (6169/62500)⟩, ⟨areaIndex (0,3,1), true, (1519/12500)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 55, [35, 413, 25, 20, 23, 414, 379], ⟨areaIndex (3,6,7), true, (118289/1000000)⟩⟩, ⟨.polynomial 56, [36, 55, 421, 21, 23, 415, 380], ⟨areaIndex (3,6,8), true, (151891/1000000)⟩⟩, ⟨.polynomial 57, [384, 416, 4, 411, 391, 6, 330], ⟨areaIndex (2,6,9), true, (55649/500000)⟩⟩, ⟨.polynomial 78, [19, 403, 384, 23, 18, 404, 368], ⟨areaIndex (2,7,8), true, (134111/1000000)⟩⟩, ⟨.polynomial 73, [410, 11, 29, 51, 28, 399, 43], ⟨areaIndex (0,2,6), true, (142009/1000000)⟩⟩, ⟨.polynomial 17, [390, 12, 425, 408, 26, 400, 368], ⟨areaIndex (0,4,6), true, (189807/1000000)⟩⟩, ⟨.polynomial 58, [420, 55, 391, 53, 60, 401, 371], ⟨areaIndex (2,6,8), true, (192551/1000000)⟩⟩, ⟨.polynomial 59, [389, 408, 9, 403, 396, 20, 335], ⟨areaIndex (3,7,9), true, (169873/1000000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (3,7,9), true, (169873/1000000)⟩, ⟨areaIndex (2,6,8), true, (192551/1000000)⟩, ⟨areaIndex (0,4,6), true, (189807/1000000)⟩, ⟨areaIndex (0,2,6), true, (142009/1000000)⟩, ⟨areaIndex (2,7,8), true, (134111/1000000)⟩, ⟨areaIndex (2,6,9), true, (55649/500000)⟩, ⟨areaIndex (3,6,8), true, (151891/1000000)⟩, ⟨areaIndex (3,6,7), true, (118289/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 18, [441, 390, 22, 433, 8, 399, 335], ⟨areaIndex (0,4,9), true, (42989/250000)⟩⟩, ⟨.polynomial 79, [27, 429, 14, 2, 446, 394, 388], ⟨areaIndex (1,6,8), true, (34447/250000)⟩⟩, ⟨.polynomial 60, [27, 430, 1, 3, 70, 395, 389], ⟨areaIndex (6,8,9), true, (147929/1000000)⟩⟩, ⟨.polynomial 61, [448, 0, 17, 431, 433, 4, 43], ⟨areaIndex (0,2,9), true, (29953/250000)⟩⟩, ⟨.polynomial 21, [445, 393, 17, 404, 19, 396, 377], ⟨areaIndex (0,7,8), true, (9851/100000)⟩⟩, ⟨.polynomial 63, [8, 433, 6], ⟨areaIndex (0,2,8), true, (10689/25000)⟩⟩, ⟨.polynomial 23, [24, 427, 415], ⟨areaIndex (2,3,4), true, (377697/1000000)⟩⟩, ⟨.polynomial 64, [429, 19, 55], ⟨areaIndex (2,4,1), true, (254979/500000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (2,4,1), true, (254979/500000)⟩, ⟨areaIndex (2,3,4), true, (377697/1000000)⟩, ⟨areaIndex (0,2,8), true, (10689/25000)⟩, ⟨areaIndex (0,7,8), true, (9851/100000)⟩, ⟨areaIndex (0,2,9), true, (29953/250000)⟩, ⟨areaIndex (6,8,9), true, (147929/1000000)⟩, ⟨areaIndex (1,6,8), true, (34447/250000)⟩, ⟨areaIndex (0,4,9), true, (42989/250000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 25, [430, 13, 60], ⟨areaIndex (2,4,9), true, (24727/62500)⟩⟩, ⟨.polynomial 65, [430, 13, 401], ⟨areaIndex (2,4,8), true, (320111/1000000)⟩⟩, ⟨.polynomial 26, [22, 424, 61], ⟨areaIndex (2,1,7), true, (400711/1000000)⟩⟩, ⟨.polynomial 66, [420, 18, 405], ⟨areaIndex (3,4,6), true, (304289/1000000)⟩⟩, ⟨.polynomial 67, [421, 12, 29], ⟨areaIndex (3,4,9), true, (185171/500000)⟩⟩, ⟨.polynomial 68, [416, 20, 64], ⟨areaIndex (3,1,7), true, (356703/1000000)⟩⟩, ⟨.polynomial 27, [417, 20, 12], ⟨areaIndex (3,1,8), true, (382679/1000000)⟩⟩, ⟨.polynomial 74, [50, 69], ⟨areaIndex (0,1,7), false, (462919/1000000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (0,1,7), false, (462919/1000000)⟩, ⟨areaIndex (3,1,8), true, (382679/1000000)⟩, ⟨areaIndex (3,1,7), true, (356703/1000000)⟩, ⟨areaIndex (3,4,9), true, (185171/500000)⟩, ⟨areaIndex (3,4,6), true, (304289/1000000)⟩, ⟨areaIndex (2,1,7), true, (400711/1000000)⟩, ⟨areaIndex (2,4,8), true, (320111/1000000)⟩, ⟨areaIndex (2,4,9), true, (24727/62500)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 30, [9], ⟨areaIndex (2,3,1), true, (377697/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 0,1, false⟩, [401, 18, 445, 20, 403, 26], ⟨areaIndex (0,1,6), false, (369287/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [402, 19, 446, 21, 454, 45, 416], ⟨areaIndex (4,5,6), true, (155743/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [403, 20, 447, 22, 18, 10, 35], ⟨areaIndex (4,6,9), true, (9641/50000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [404, 21, 448, 23, 57, 9, 409], ⟨areaIndex (1,6,7), true, (146511/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [404, 9, 23, 64, 451, 32, 31], ⟨areaIndex (1,6,9), true, (102669/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,4, true⟩, [404, 28, 450, 65, 405, 430], ⟨areaIndex (3,4,6), false, (51713/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [405, 29, 451, 66, 36, 434, 43], ⟨areaIndex (4,1,6), true, (12773/50000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (4,1,6), true, (12773/50000)⟩, ⟨areaIndex (3,4,6), false, (51713/100000)⟩, ⟨areaIndex (1,6,9), true, (102669/1000000)⟩, ⟨areaIndex (1,6,7), true, (146511/1000000)⟩, ⟨areaIndex (4,6,9), true, (9641/50000)⟩, ⟨areaIndex (4,5,6), true, (155743/1000000)⟩, ⟨areaIndex (0,1,6), false, (369287/1000000)⟩, ⟨areaIndex (2,3,1), true, (377697/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 3,1, false⟩, [404, 433, 445, 42, 7, 397], ⟨areaIndex (3,1,7), false, (576257/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,9, false⟩, [405, 434, 446, 43, 16, 12], ⟨areaIndex (4,7,9), true, (53967/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [405, 431, 443, 45, 471, 41, 459], ⟨areaIndex (0,1,6), true, (48261/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,3, false⟩, [400, 3, 430, 15, 468, 42], ⟨areaIndex (0,3,6), true, (7239/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [401, 4, 431, 16, 11, 20], ⟨areaIndex (2,1,6), true, (164191/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [402, 5, 432, 17, 402], ⟨areaIndex (4,1,6), false, (239603/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,8, false⟩, [403, 6, 433, 18, 401, 50], ⟨areaIndex (1,6,8), false, (339463/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,3, false⟩, [404, 67, 17, 440, 24, 14], ⟨areaIndex (2,3,7), true, (38757/200000)⟩⟩]
def state49 : List Endpoint := [⟨areaIndex (2,3,7), true, (38757/200000)⟩, ⟨areaIndex (1,6,8), false, (339463/1000000)⟩, ⟨areaIndex (4,1,6), false, (239603/500000)⟩, ⟨areaIndex (2,1,6), true, (164191/1000000)⟩, ⟨areaIndex (0,3,6), true, (7239/62500)⟩, ⟨areaIndex (0,1,6), true, (48261/500000)⟩, ⟨areaIndex (4,7,9), true, (53967/500000)⟩, ⟨areaIndex (3,1,7), false, (576257/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(3,4,6), 7, 0,4, true⟩, [9, 426, 39, 441, 473, 34], ⟨areaIndex (0,4,7), true, (79471/500000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,1, true⟩, [10, 427, 40, 442, 48, 46, 6], ⟨areaIndex (0,1,7), true, (20953/200000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 4,1, false⟩, [11, 428, 41, 443, 445, 10], ⟨areaIndex (4,1,7), true, (170749/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 1,6, true⟩, [12, 429, 42, 444, 438, 5], ⟨areaIndex (1,6,7), false, (145061/500000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 1,9, true⟩, [13, 430, 43, 445, 47, 46, 14], ⟨areaIndex (1,7,9), true, (2171/20000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,6, false⟩, [406, 426, 429, 2, 39, 10, 465], ⟨areaIndex (0,6,7), true, (105391/1000000)⟩⟩, ⟨.polynomial 72, [41, 0, 452], ⟨areaIndex (0,2,7), true, (851/2500)⟩⟩, ⟨.polynomial 34, [11, 1, 46], ⟨areaIndex (0,3,7), true, (21219/62500)⟩⟩]
def state50 : List Endpoint := [⟨areaIndex (0,3,7), true, (21219/62500)⟩, ⟨areaIndex (0,2,7), true, (851/2500)⟩, ⟨areaIndex (0,6,7), true, (105391/1000000)⟩, ⟨areaIndex (1,7,9), true, (2171/20000)⟩, ⟨areaIndex (1,6,7), false, (145061/500000)⟩, ⟨areaIndex (4,1,7), true, (170749/1000000)⟩, ⟨areaIndex (0,1,7), true, (20953/200000)⟩, ⟨areaIndex (0,4,7), true, (79471/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 35, [12, 468, 46], ⟨areaIndex (0,3,8), true, (72143/200000)⟩⟩, ⟨.polynomial 36, [8, 36, 433], ⟨areaIndex (0,4,8), true, (87613/250000)⟩⟩, ⟨.polynomial 37, [10, 463, 451], ⟨areaIndex (2,3,4), true, (75957/200000)⟩⟩, ⟨.polynomial 38, [465, 460, 24], ⟨areaIndex (2,4,5), true, (341743/1000000)⟩⟩, ⟨.polynomial 39, [466, 15, 20], ⟨areaIndex (2,4,1), true, (512651/1000000)⟩⟩, ⟨.polynomial 40, [467, 50, 25], ⟨areaIndex (2,4,9), true, (198559/500000)⟩⟩, ⟨.polynomial 75, [17, 460, 25], ⟨areaIndex (2,1,7), true, (201851/500000)⟩⟩, ⟨.polynomial 76, [18, 48, 45], ⟨areaIndex (2,1,8), true, (49453/100000)⟩⟩]
def state51 : List Endpoint := [⟨areaIndex (2,1,8), true, (49453/100000)⟩, ⟨areaIndex (2,1,7), true, (201851/500000)⟩, ⟨areaIndex (2,4,9), true, (198559/500000)⟩, ⟨areaIndex (2,4,1), true, (512651/1000000)⟩, ⟨areaIndex (2,4,5), true, (341743/1000000)⟩, ⟨areaIndex (2,3,4), true, (75957/200000)⟩, ⟨areaIndex (0,4,8), true, (87613/250000)⟩, ⟨areaIndex (0,3,8), true, (72143/200000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 69, [457, 48, 22], ⟨areaIndex (3,4,9), true, (370807/1000000)⟩⟩, ⟨.polynomial 41, [452, 56, 28], ⟨areaIndex (3,1,7), true, (1789/5000)⟩⟩, ⟨.polynomial 43, [15, 442, 439], ⟨areaIndex (4,1,8), true, (356749/1000000)⟩⟩, ⟨.polynomial 80, [496, 9, 45, 64, 438], ⟨areaIndex (0,1,8), true, (117197/1000000)⟩⟩, ⟨.polynomial 44, [9, 455, 35, 40, 425], ⟨areaIndex (2,3,6), true, (8571/50000)⟩⟩, ⟨.polynomial 45, [10, 3, 36, 462, 426], ⟨areaIndex (2,3,7), true, (19511/100000)⟩⟩, ⟨.polynomial 70, [475, 5, 8, 463, 434], ⟨areaIndex (4,7,9), true, (108209/1000000)⟩⟩, ⟨.polynomial 46, [453, 65, 452, 4, 391], ⟨areaIndex (4,8,9), true, (142131/1000000)⟩⟩]
def state52 : List Endpoint := [⟨areaIndex (4,8,9), true, (142131/1000000)⟩, ⟨areaIndex (4,7,9), true, (108209/1000000)⟩, ⟨areaIndex (2,3,7), true, (19511/100000)⟩, ⟨areaIndex (2,3,6), true, (8571/50000)⟩, ⟨areaIndex (0,1,8), true, (117197/1000000)⟩, ⟨areaIndex (4,1,8), true, (356749/1000000)⟩, ⟨areaIndex (3,1,7), true, (1789/5000)⟩, ⟨areaIndex (3,4,9), true, (370807/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 48, [501, 467, 69, 39, 431], ⟨areaIndex (0,3,1), true, (122289/1000000)⟩⟩, ⟨.polynomial 77, [502, 20, 487, 10, 41], ⟨areaIndex (2,1,9), true, (10291/100000)⟩⟩, ⟨.polynomial 7, [1, 68, 488, 469, 428], ⟨areaIndex (0,4,1), true, (22639/200000)⟩⟩, ⟨.polynomial 51, [42, 69, 1, 470, 434], ⟨areaIndex (3,1,9), true, (32319/250000)⟩⟩, ⟨.polynomial 52, [471, 450, 0, 459, 395], ⟨areaIndex (4,1,9), true, (55831/500000)⟩⟩, ⟨.polynomial 81, [44, 489, 464, 55, 8, 9, 443], ⟨areaIndex (2,1,6), true, (165013/1000000)⟩⟩, ⟨.polynomial 71, [32, 444, 473, 490, 465, 20, 50], ⟨areaIndex (0,1,8), false, (18351/31250)⟩⟩, ⟨.polynomial 54, [20, 493, 474, 59, 46, 62, 438], ⟨areaIndex (0,3,9), true, (209261/1000000)⟩⟩]
def state53 : List Endpoint := [⟨areaIndex (0,3,9), true, (209261/1000000)⟩, ⟨areaIndex (0,1,8), false, (18351/31250)⟩, ⟨areaIndex (2,1,6), true, (165013/1000000)⟩, ⟨areaIndex (4,1,9), true, (55831/500000)⟩, ⟨areaIndex (3,1,9), true, (32319/250000)⟩, ⟨areaIndex (0,4,1), true, (22639/200000)⟩, ⟨areaIndex (2,1,9), true, (10291/100000)⟩, ⟨areaIndex (0,3,1), true, (122289/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 55, [36, 485, 26, 21, 24, 486, 451], ⟨areaIndex (3,6,7), true, (59689/500000)⟩⟩, ⟨.polynomial 56, [37, 55, 493, 22, 24, 487, 452], ⟨areaIndex (3,6,8), true, (7677/50000)⟩⟩, ⟨.polynomial 57, [456, 488, 5, 483, 463, 4, 402], ⟨areaIndex (2,6,9), true, (3511/31250)⟩⟩, ⟨.polynomial 78, [20, 475, 456, 24, 19, 476, 440], ⟨areaIndex (2,7,8), true, (135603/1000000)⟩⟩, ⟨.polynomial 73, [482, 11, 30, 51, 29, 471, 43], ⟨areaIndex (0,2,6), true, (35937/250000)⟩⟩, ⟨.polynomial 17, [462, 12, 497, 480, 27, 472, 440], ⟨areaIndex (0,4,6), true, (190221/1000000)⟩⟩, ⟨.polynomial 58, [492, 55, 463, 53, 60, 473, 443], ⟨areaIndex (2,6,8), true, (38959/200000)⟩⟩, ⟨.polynomial 59, [461, 480, 10, 475, 468, 21, 407], ⟨areaIndex (3,7,9), true, (2671/15625)⟩⟩]
def state54 : List Endpoint := [⟨areaIndex (3,7,9), true, (2671/15625)⟩, ⟨areaIndex (2,6,8), true, (38959/200000)⟩, ⟨areaIndex (0,4,6), true, (190221/1000000)⟩, ⟨areaIndex (0,2,6), true, (35937/250000)⟩, ⟨areaIndex (2,7,8), true, (135603/1000000)⟩, ⟨areaIndex (2,6,9), true, (3511/31250)⟩, ⟨areaIndex (3,6,8), true, (7677/50000)⟩, ⟨areaIndex (3,6,7), true, (59689/500000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 18, [513, 462, 23, 505, 8, 471, 407], ⟨areaIndex (0,4,9), true, (21649/125000)⟩⟩, ⟨.polynomial 79, [28, 501, 14, 2, 518, 466, 460], ⟨areaIndex (1,6,8), true, (138657/1000000)⟩⟩, ⟨.polynomial 60, [28, 502, 1, 3, 70, 467, 461], ⟨areaIndex (6,8,9), true, (9429/62500)⟩⟩, ⟨.polynomial 61, [520, 0, 17, 503, 505, 4, 44], ⟨areaIndex (0,2,9), true, (12289/100000)⟩⟩, ⟨.polynomial 21, [517, 465, 17, 476, 19, 468, 449], ⟨areaIndex (0,7,8), true, (49311/500000)⟩⟩, ⟨.polynomial 63, [8, 505, 6], ⟨areaIndex (0,2,8), true, (431543/1000000)⟩⟩, ⟨.polynomial 23, [24, 499, 487], ⟨areaIndex (2,3,4), true, (38111/100000)⟩⟩, ⟨.polynomial 64, [501, 17, 55], ⟨areaIndex (2,4,1), true, (513473/1000000)⟩⟩]
def state55 : List Endpoint := [⟨areaIndex (2,4,1), true, (513473/1000000)⟩, ⟨areaIndex (2,3,4), true, (38111/100000)⟩, ⟨areaIndex (0,2,8), true, (431543/1000000)⟩, ⟨areaIndex (0,7,8), true, (49311/500000)⟩, ⟨areaIndex (0,2,9), true, (12289/100000)⟩, ⟨areaIndex (6,8,9), true, (9429/62500)⟩, ⟨areaIndex (1,6,8), true, (138657/1000000)⟩, ⟨areaIndex (0,4,9), true, (21649/125000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 25, [502, 13, 60], ⟨areaIndex (2,4,9), true, (99543/250000)⟩⟩, ⟨.polynomial 65, [502, 13, 473], ⟨areaIndex (2,4,8), true, (321603/1000000)⟩⟩, ⟨.polynomial 26, [20, 496, 61], ⟨areaIndex (2,1,7), true, (101131/250000)⟩⟩, ⟨.polynomial 66, [492, 18, 477], ⟨areaIndex (3,4,6), true, (152689/500000)⟩⟩, ⟨.polynomial 67, [493, 12, 29], ⟨areaIndex (3,4,9), true, (372153/1000000)⟩⟩, ⟨.polynomial 68, [488, 20, 64], ⟨areaIndex (3,1,7), true, (358889/1000000)⟩⟩, ⟨.polynomial 27, [489, 20, 12], ⟨areaIndex (3,1,8), true, (385197/1000000)⟩⟩, ⟨.polynomial 74, [51, 69], ⟨areaIndex (0,1,7), false, (227007/500000)⟩⟩]
def state56 : List Endpoint := [⟨areaIndex (0,1,7), false, (227007/500000)⟩, ⟨areaIndex (3,1,8), true, (385197/1000000)⟩, ⟨areaIndex (3,1,7), true, (358889/1000000)⟩, ⟨areaIndex (3,4,9), true, (372153/1000000)⟩, ⟨areaIndex (3,4,6), true, (152689/500000)⟩, ⟨areaIndex (2,1,7), true, (101131/250000)⟩, ⟨areaIndex (2,4,8), true, (321603/1000000)⟩, ⟨areaIndex (2,4,9), true, (99543/250000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 30, [9], ⟨areaIndex (2,3,1), true, (38111/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 0,1, false⟩, [473, 18, 517, 20, 475, 26], ⟨areaIndex (0,1,6), false, (9091/25000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,1, false⟩, [474, 19, 518, 21, 535, 464], ⟨areaIndex (2,1,6), false, (77637/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [475, 20, 519, 22, 527, 47, 489], ⟨areaIndex (4,5,6), true, (39023/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [476, 21, 520, 23, 19, 11, 36], ⟨areaIndex (4,6,9), true, (194013/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [477, 22, 521, 24, 59, 10, 482], ⟨areaIndex (1,6,7), true, (36829/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [477, 10, 24, 66, 524, 34, 33], ⟨areaIndex (1,6,9), true, (25949/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,4, true⟩, [477, 29, 523, 67, 478, 503], ⟨areaIndex (3,4,6), false, (516103/1000000)⟩⟩]
def state57 : List Endpoint := [⟨areaIndex (3,4,6), false, (516103/1000000)⟩, ⟨areaIndex (1,6,9), true, (25949/250000)⟩, ⟨areaIndex (1,6,7), true, (36829/250000)⟩, ⟨areaIndex (4,6,9), true, (194013/1000000)⟩, ⟨areaIndex (4,5,6), true, (39023/250000)⟩, ⟨areaIndex (2,1,6), false, (77637/200000)⟩, ⟨areaIndex (0,1,6), false, (9091/25000)⟩, ⟨areaIndex (2,3,1), true, (38111/100000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [478, 30, 524, 68, 37, 507, 45], ⟨areaIndex (4,1,6), true, (256049/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 3,1, false⟩, [477, 506, 518, 43, 8, 470], ⟨areaIndex (3,1,7), false, (17993/31250)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,9, false⟩, [478, 507, 519, 44, 17, 13], ⟨areaIndex (4,7,9), true, (108547/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [478, 504, 516, 46, 544, 42, 532], ⟨areaIndex (0,1,6), true, (96617/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,3, false⟩, [473, 3, 503, 16, 541, 43], ⟨areaIndex (0,3,6), true, (116243/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [474, 4, 504, 17, 12, 21], ⟨areaIndex (2,1,6), true, (82907/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [475, 5, 505, 18, 475], ⟨areaIndex (4,1,6), false, (478117/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,8, false⟩, [476, 6, 506, 19, 474, 52], ⟨areaIndex (1,6,8), false, (169267/500000)⟩⟩]
def state58 : List Endpoint := [⟨areaIndex (1,6,8), false, (169267/500000)⟩, ⟨areaIndex (4,1,6), false, (478117/1000000)⟩, ⟨areaIndex (2,1,6), true, (82907/500000)⟩, ⟨areaIndex (0,3,6), true, (116243/1000000)⟩, ⟨areaIndex (0,1,6), true, (96617/1000000)⟩, ⟨areaIndex (4,7,9), true, (108547/1000000)⟩, ⟨areaIndex (3,1,7), false, (17993/31250)⟩, ⟨areaIndex (4,1,6), true, (256049/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 2,3, false⟩, [477, 69, 18, 513, 25, 15], ⟨areaIndex (2,3,7), true, (98243/500000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,4, true⟩, [9, 499, 40, 514, 546, 35], ⟨areaIndex (0,4,7), true, (159333/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,1, true⟩, [10, 500, 41, 515, 49, 47, 6], ⟨areaIndex (0,1,7), true, (105077/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 4,1, false⟩, [11, 501, 42, 516, 518, 10], ⟨areaIndex (4,1,7), true, (34239/200000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 1,6, true⟩, [12, 502, 43, 517, 511, 5], ⟨areaIndex (1,6,7), false, (289049/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 1,9, true⟩, [13, 503, 44, 518, 49, 48, 14], ⟨areaIndex (1,7,9), true, (55103/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,6, false⟩, [479, 499, 502, 2, 40, 10, 538], ⟨areaIndex (0,6,7), true, (52727/500000)⟩⟩, ⟨.polynomial 72, [42, 0, 525], ⟨areaIndex (0,2,7), true, (171101/500000)⟩⟩]
def state59 : List Endpoint := [⟨areaIndex (0,2,7), true, (171101/500000)⟩, ⟨areaIndex (0,6,7), true, (52727/500000)⟩, ⟨areaIndex (1,7,9), true, (55103/500000)⟩, ⟨areaIndex (1,6,7), false, (289049/1000000)⟩, ⟨areaIndex (4,1,7), true, (34239/200000)⟩, ⟨areaIndex (0,1,7), true, (105077/1000000)⟩, ⟨areaIndex (0,4,7), true, (159333/1000000)⟩, ⟨areaIndex (2,3,7), true, (98243/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 35, [11, 540, 46], ⟨areaIndex (0,3,8), true, (362783/1000000)⟩⟩, ⟨.polynomial 36, [7, 36, 505], ⟨areaIndex (0,4,8), true, (70191/200000)⟩⟩, ⟨.polynomial 37, [9, 535, 523], ⟨areaIndex (2,3,4), true, (191243/500000)⟩⟩, ⟨.polynomial 38, [537, 532, 23], ⟨areaIndex (2,4,5), true, (85523/250000)⟩⟩, ⟨.polynomial 39, [538, 14, 19], ⟨areaIndex (2,4,1), true, (514863/1000000)⟩⟩, ⟨.polynomial 40, [539, 50, 24], ⟨areaIndex (2,4,9), true, (79873/200000)⟩⟩, ⟨.polynomial 75, [16, 532, 24], ⟨areaIndex (2,1,7), true, (40613/100000)⟩⟩, ⟨.polynomial 76, [17, 48, 45], ⟨areaIndex (2,1,8), true, (249633/500000)⟩⟩]
def state60 : List Endpoint := [⟨areaIndex (2,1,8), true, (249633/500000)⟩, ⟨areaIndex (2,1,7), true, (40613/100000)⟩, ⟨areaIndex (2,4,9), true, (79873/200000)⟩, ⟨areaIndex (2,4,1), true, (514863/1000000)⟩, ⟨areaIndex (2,4,5), true, (85523/250000)⟩, ⟨areaIndex (2,3,4), true, (191243/500000)⟩, ⟨areaIndex (0,4,8), true, (70191/200000)⟩, ⟨areaIndex (0,3,8), true, (362783/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 69, [529, 48, 21], ⟨areaIndex (3,4,9), true, (372491/1000000)⟩⟩, ⟨.polynomial 41, [524, 56, 27], ⟨areaIndex (3,1,7), true, (179847/500000)⟩⟩, ⟨.polynomial 43, [14, 514, 511], ⟨areaIndex (4,1,8), true, (71439/200000)⟩⟩, ⟨.polynomial 80, [568, 9, 45, 64, 510], ⟨areaIndex (0,1,8), true, (118097/1000000)⟩⟩, ⟨.polynomial 44, [9, 527, 35, 40, 497], ⟨areaIndex (2,3,6), true, (34673/200000)⟩⟩, ⟨.polynomial 45, [10, 3, 36, 534, 498], ⟨areaIndex (2,3,7), true, (197401/1000000)⟩⟩, ⟨.polynomial 70, [547, 5, 8, 535, 506], ⟨areaIndex (4,7,9), true, (108763/1000000)⟩⟩, ⟨.polynomial 46, [525, 66, 524, 4, 463], ⟨areaIndex (4,8,9), true, (28499/200000)⟩⟩]
def state61 : List Endpoint := [⟨areaIndex (4,8,9), true, (28499/200000)⟩, ⟨areaIndex (4,7,9), true, (108763/1000000)⟩, ⟨areaIndex (2,3,7), true, (197401/1000000)⟩, ⟨areaIndex (2,3,6), true, (34673/200000)⟩, ⟨areaIndex (0,1,8), true, (118097/1000000)⟩, ⟨areaIndex (4,1,8), true, (71439/200000)⟩, ⟨areaIndex (3,1,7), true, (179847/500000)⟩, ⟨areaIndex (3,4,9), true, (372491/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 48, [573, 539, 69, 39, 503], ⟨areaIndex (0,3,1), true, (24571/200000)⟩⟩, ⟨.polynomial 77, [574, 19, 559, 10, 41], ⟨areaIndex (2,1,9), true, (52883/500000)⟩⟩, ⟨.polynomial 7, [1, 69, 560, 541, 500], ⟨areaIndex (0,4,1), true, (5671/50000)⟩⟩, ⟨.polynomial 51, [42, 70, 1, 542, 506], ⟨areaIndex (3,1,9), true, (16537/125000)⟩⟩, ⟨.polynomial 52, [543, 522, 0, 531, 467], ⟨areaIndex (4,1,9), true, (112179/1000000)⟩⟩, ⟨.polynomial 81, [44, 561, 536, 55, 8, 9, 515], ⟨areaIndex (2,1,6), true, (267/1600)⟩⟩, ⟨.polynomial 82, [9, 57, 548, 21, 8, 562, 518], ⟨areaIndex (3,6,7), true, (15027/125000)⟩⟩, ⟨.polynomial 71, [32, 517, 546, 563, 538, 21, 51], ⟨areaIndex (0,1,8), false, (582933/1000000)⟩⟩]
def state62 : List Endpoint := [⟨areaIndex (0,1,8), false, (582933/1000000)⟩, ⟨areaIndex (3,6,7), true, (15027/125000)⟩, ⟨areaIndex (2,1,6), true, (267/1600)⟩, ⟨areaIndex (4,1,9), true, (112179/1000000)⟩, ⟨areaIndex (3,1,9), true, (16537/125000)⟩, ⟨areaIndex (0,4,1), true, (5671/50000)⟩, ⟨areaIndex (2,1,9), true, (52883/500000)⟩, ⟨areaIndex (0,3,1), true, (24571/200000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 54, [21, 566, 547, 60, 47, 63, 511], ⟨areaIndex (0,3,9), true, (26649/125000)⟩⟩, ⟨.polynomial 56, [36, 55, 565, 22, 24, 559, 524], ⟨areaIndex (3,6,8), true, (154629/1000000)⟩⟩, ⟨.polynomial 57, [528, 560, 5, 555, 535, 4, 474], ⟨areaIndex (2,6,9), true, (4523/40000)⟩⟩, ⟨.polynomial 78, [20, 547, 528, 24, 19, 548, 512], ⟨areaIndex (2,7,8), true, (2733/20000)⟩⟩, ⟨.polynomial 73, [554, 11, 29, 51, 28, 543, 42], ⟨areaIndex (0,2,6), true, (144917/1000000)⟩⟩, ⟨.polynomial 17, [534, 12, 569, 552, 27, 544, 512], ⟨areaIndex (0,4,6), true, (190517/1000000)⟩⟩, ⟨.polynomial 58, [564, 55, 535, 53, 60, 545, 515], ⟨areaIndex (2,6,8), true, (196307/1000000)⟩⟩, ⟨.polynomial 59, [533, 552, 10, 547, 540, 21, 479], ⟨areaIndex (3,7,9), true, (171677/1000000)⟩⟩]
def state63 : List Endpoint := [⟨areaIndex (3,7,9), true, (171677/1000000)⟩, ⟨areaIndex (2,6,8), true, (196307/1000000)⟩, ⟨areaIndex (0,4,6), true, (190517/1000000)⟩, ⟨areaIndex (0,2,6), true, (144917/1000000)⟩, ⟨areaIndex (2,7,8), true, (2733/20000)⟩, ⟨areaIndex (2,6,9), true, (4523/40000)⟩, ⟨areaIndex (3,6,8), true, (154629/1000000)⟩, ⟨areaIndex (0,3,9), true, (26649/125000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 18, [585, 534, 23, 577, 7, 543, 479], ⟨areaIndex (0,4,9), true, (174083/1000000)⟩⟩, ⟨.polynomial 79, [28, 573, 14, 2, 590, 538, 532], ⟨areaIndex (1,6,8), true, (139267/1000000)⟩⟩, ⟨.polynomial 60, [28, 574, 1, 3, 70, 539, 533], ⟨areaIndex (6,8,9), true, (38261/250000)⟩⟩, ⟨.polynomial 61, [592, 0, 17, 575, 577, 4, 43], ⟨areaIndex (0,2,9), true, (62513/500000)⟩⟩, ⟨.polynomial 21, [589, 537, 17, 548, 19, 540, 521], ⟨areaIndex (0,7,8), true, (49353/500000)⟩⟩, ⟨.polynomial 63, [8, 577, 6], ⟨areaIndex (0,2,8), true, (27139/62500)⟩⟩, ⟨.polynomial 23, [24, 571, 559], ⟨areaIndex (2,3,4), true, (383401/1000000)⟩⟩, ⟨.polynomial 83, [484, 60, 554], ⟨areaIndex (2,3,1), false, (164641/250000)⟩⟩]
def state64 : List Endpoint := [⟨areaIndex (2,3,1), false, (164641/250000)⟩, ⟨areaIndex (2,3,4), true, (383401/1000000)⟩, ⟨areaIndex (0,2,8), true, (27139/62500)⟩, ⟨areaIndex (0,7,8), true, (49353/500000)⟩, ⟨areaIndex (0,2,9), true, (62513/500000)⟩, ⟨areaIndex (6,8,9), true, (38261/250000)⟩, ⟨areaIndex (1,6,8), true, (139267/1000000)⟩, ⟨areaIndex (0,4,9), true, (174083/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 64, [574, 18, 55], ⟨areaIndex (2,4,1), true, (128981/250000)⟩⟩, ⟨.polynomial 25, [575, 14, 60], ⟨areaIndex (2,4,9), true, (50011/125000)⟩⟩, ⟨.polynomial 65, [575, 14, 546], ⟨areaIndex (2,4,8), true, (6453/20000)⟩⟩, ⟨.polynomial 26, [21, 569, 61], ⟨areaIndex (2,1,7), true, (407191/1000000)⟩⟩, ⟨.polynomial 66, [565, 21, 550], ⟨areaIndex (3,4,6), true, (38277/125000)⟩⟩, ⟨.polynomial 67, [566, 13, 30], ⟨areaIndex (3,4,9), true, (1167/3125)⟩⟩, ⟨.polynomial 68, [561, 23, 64], ⟨areaIndex (3,1,7), true, (90133/250000)⟩⟩, ⟨.polynomial 27, [562, 21, 13], ⟨areaIndex (3,1,8), true, (24181/62500)⟩⟩]
def state65 : List Endpoint := [⟨areaIndex (3,1,8), true, (24181/62500)⟩, ⟨areaIndex (3,1,7), true, (90133/250000)⟩, ⟨areaIndex (3,4,9), true, (1167/3125)⟩, ⟨areaIndex (3,4,6), true, (38277/125000)⟩, ⟨areaIndex (2,1,7), true, (407191/1000000)⟩, ⟨areaIndex (2,4,8), true, (6453/20000)⟩, ⟨areaIndex (2,4,9), true, (50011/125000)⟩, ⟨areaIndex (2,4,1), true, (128981/250000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 74, [51, 70], ⟨areaIndex (0,1,7), false, (448461/1000000)⟩⟩, ⟨.polynomial 30, [10], ⟨areaIndex (2,3,1), true, (383401/1000000)⟩⟩, ⟨.polynomial 30, [10], ⟨areaIndex (2,3,4), false, (164641/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 0,1, false⟩, [547, 20, 591, 22, 549, 27], ⟨areaIndex (0,1,6), false, (359959/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,1, false⟩, [548, 21, 592, 23, 609, 538], ⟨areaIndex (2,1,6), false, (48217/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [549, 22, 593, 24, 601, 49, 563], ⟨areaIndex (4,5,6), true, (78163/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [550, 23, 594, 25, 21, 12, 38], ⟨areaIndex (4,6,9), true, (194889/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [551, 24, 595, 26, 60, 11, 556], ⟨areaIndex (1,6,7), true, (36971/250000)⟩⟩]
def state66 : List Endpoint := [⟨areaIndex (1,6,7), true, (36971/250000)⟩, ⟨areaIndex (4,6,9), true, (194889/1000000)⟩, ⟨areaIndex (4,5,6), true, (78163/500000)⟩, ⟨areaIndex (2,1,6), false, (48217/125000)⟩, ⟨areaIndex (0,1,6), false, (359959/1000000)⟩, ⟨areaIndex (2,3,4), false, (164641/250000)⟩, ⟨areaIndex (2,3,1), true, (383401/1000000)⟩, ⟨areaIndex (0,1,7), false, (448461/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 3,4, true⟩, [550, 30, 596, 67, 551, 576], ⟨areaIndex (3,4,6), false, (16107/31250)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [551, 31, 597, 68, 38, 580, 46], ⟨areaIndex (4,1,6), true, (256459/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 3,1, false⟩, [7, 579, 591, 44, 8, 543], ⟨areaIndex (3,1,7), false, (574801/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,9, false⟩, [8, 580, 592, 45, 17, 13], ⟨areaIndex (4,7,9), true, (54617/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 1,9, true⟩, [9, 581, 593, 46, 42, 40, 39], ⟨areaIndex (1,7,9), true, (55717/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [552, 578, 590, 48, 618, 44, 606], ⟨areaIndex (0,1,6), true, (96687/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,3, false⟩, [547, 4, 577, 17, 615, 45], ⟨areaIndex (0,3,6), true, (116557/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [548, 5, 578, 18, 13, 22], ⟨areaIndex (2,1,6), true, (166923/1000000)⟩⟩]
def state67 : List Endpoint := [⟨areaIndex (2,1,6), true, (166923/1000000)⟩, ⟨areaIndex (0,3,6), true, (116557/1000000)⟩, ⟨areaIndex (0,1,6), true, (96687/1000000)⟩, ⟨areaIndex (1,7,9), true, (55717/500000)⟩, ⟨areaIndex (4,7,9), true, (54617/500000)⟩, ⟨areaIndex (3,1,7), false, (574801/1000000)⟩, ⟨areaIndex (4,1,6), true, (256459/1000000)⟩, ⟨areaIndex (3,4,6), false, (16107/31250)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [549, 6, 579, 19, 549], ⟨areaIndex (4,1,6), false, (477279/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,8, false⟩, [550, 7, 580, 20, 548, 54], ⟨areaIndex (1,6,8), false, (337827/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,3, false⟩, [551, 70, 19, 587, 27, 16], ⟨areaIndex (2,3,7), true, (99193/500000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,4, true⟩, [10, 573, 44, 588, 620, 37], ⟨areaIndex (0,4,7), true, (39899/250000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,1, true⟩, [11, 574, 45, 589, 51, 49, 6], ⟨areaIndex (0,1,7), true, (105311/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 4,1, false⟩, [12, 575, 46, 590, 592, 11], ⟨areaIndex (4,1,7), true, (34299/200000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 1,6, true⟩, [13, 576, 47, 591, 585, 5], ⟨areaIndex (1,6,7), false, (36033/125000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,6, false⟩, [552, 572, 575, 1, 41, 9, 611], ⟨areaIndex (0,6,7), true, (105499/1000000)⟩⟩]
def state68 : List Endpoint := [⟨areaIndex (0,6,7), true, (105499/1000000)⟩, ⟨areaIndex (1,6,7), false, (36033/125000)⟩, ⟨areaIndex (4,1,7), true, (34299/200000)⟩, ⟨areaIndex (0,1,7), true, (105311/1000000)⟩, ⟨areaIndex (0,4,7), true, (39899/250000)⟩, ⟨areaIndex (2,3,7), true, (99193/500000)⟩, ⟨areaIndex (1,6,8), false, (337827/1000000)⟩, ⟨areaIndex (4,1,6), false, (477279/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 72, [43, 0, 598], ⟨areaIndex (0,2,7), true, (42927/125000)⟩⟩, ⟨.polynomial 35, [10, 613, 47], ⟨areaIndex (0,3,8), true, (182093/500000)⟩⟩, ⟨.polynomial 36, [6, 37, 578], ⟨areaIndex (0,4,8), true, (175651/500000)⟩⟩, ⟨.polynomial 37, [8, 608, 596], ⟨areaIndex (2,3,4), true, (192193/500000)⟩⟩, ⟨.polynomial 38, [610, 605, 22], ⟨areaIndex (2,4,5), true, (171163/500000)⟩⟩, ⟨.polynomial 39, [611, 13, 19], ⟨areaIndex (2,4,1), true, (258191/500000)⟩⟩, ⟨.polynomial 40, [612, 51, 23], ⟨areaIndex (2,4,9), true, (100241/250000)⟩⟩, ⟨.polynomial 75, [15, 605, 23], ⟨areaIndex (2,1,7), true, (407807/1000000)⟩⟩]
def state69 : List Endpoint := [⟨areaIndex (2,1,7), true, (407807/1000000)⟩, ⟨areaIndex (2,4,9), true, (100241/250000)⟩, ⟨areaIndex (2,4,1), true, (258191/500000)⟩, ⟨areaIndex (2,4,5), true, (171163/500000)⟩, ⟨areaIndex (2,3,4), true, (192193/500000)⟩, ⟨areaIndex (0,4,8), true, (175651/500000)⟩, ⟨areaIndex (0,3,8), true, (182093/500000)⟩, ⟨areaIndex (0,2,7), true, (42927/125000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 76, [16, 49, 46], ⟨areaIndex (2,1,8), true, (502497/1000000)⟩⟩, ⟨.polynomial 69, [602, 49, 21], ⟨areaIndex (3,4,9), true, (373911/1000000)⟩⟩, ⟨.polynomial 41, [597, 59, 26], ⟨areaIndex (3,1,7), true, (3611/10000)⟩⟩, ⟨.polynomial 43, [13, 587, 584], ⟨areaIndex (4,1,8), true, (71499/200000)⟩⟩, ⟨.polynomial 80, [641, 9, 46, 65, 583], ⟨areaIndex (0,1,8), true, (4749/40000)⟩⟩, ⟨.polynomial 44, [9, 600, 35, 40, 570], ⟨areaIndex (2,3,6), true, (174731/1000000)⟩⟩, ⟨.polynomial 45, [10, 3, 36, 607, 571], ⟨areaIndex (2,3,7), true, (622/3125)⟩⟩, ⟨.polynomial 70, [620, 5, 8, 608, 36], ⟨areaIndex (4,7,9), true, (4377/40000)⟩⟩]
def state70 : List Endpoint := [⟨areaIndex (4,7,9), true, (4377/40000)⟩, ⟨areaIndex (2,3,7), true, (622/3125)⟩, ⟨areaIndex (2,3,6), true, (174731/1000000)⟩, ⟨areaIndex (0,1,8), true, (4749/40000)⟩, ⟨areaIndex (4,1,8), true, (71499/200000)⟩, ⟨areaIndex (3,1,7), true, (3611/10000)⟩, ⟨areaIndex (3,4,9), true, (373911/1000000)⟩, ⟨areaIndex (2,1,8), true, (502497/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 46, [598, 67, 597, 4, 536], ⟨areaIndex (4,8,9), true, (17843/125000)⟩⟩, ⟨.polynomial 48, [646, 612, 70, 39, 576], ⟨areaIndex (0,3,1), true, (123249/1000000)⟩⟩, ⟨.polynomial 77, [647, 29, 632, 10, 41], ⟨areaIndex (2,1,9), true, (53839/500000)⟩⟩, ⟨.polynomial 7, [1, 70, 633, 614, 573], ⟨areaIndex (0,4,1), true, (14197/125000)⟩⟩, ⟨.polynomial 51, [42, 71, 1, 615, 579], ⟨areaIndex (3,1,9), true, (16791/125000)⟩⟩, ⟨.polynomial 52, [616, 595, 0, 604, 540], ⟨areaIndex (4,1,9), true, (112527/1000000)⟩⟩, ⟨.polynomial 81, [44, 634, 609, 56, 8, 9, 588], ⟨areaIndex (2,1,6), true, (168149/1000000)⟩⟩, ⟨.polynomial 82, [9, 58, 621, 21, 8, 635, 591], ⟨areaIndex (3,6,7), true, (15121/125000)⟩⟩]
def state71 : List Endpoint := [⟨areaIndex (3,6,7), true, (15121/125000)⟩, ⟨areaIndex (2,1,6), true, (168149/1000000)⟩, ⟨areaIndex (4,1,9), true, (112527/1000000)⟩, ⟨areaIndex (3,1,9), true, (16791/125000)⟩, ⟨areaIndex (0,4,1), true, (14197/125000)⟩, ⟨areaIndex (2,1,9), true, (53839/500000)⟩, ⟨areaIndex (0,3,1), true, (123249/1000000)⟩, ⟨areaIndex (4,8,9), true, (17843/125000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 54, [20, 638, 619, 60, 46, 63, 583], ⟨areaIndex (0,3,9), true, (215927/1000000)⟩⟩, ⟨.polynomial 56, [34, 54, 637, 21, 23, 631, 596], ⟨areaIndex (3,6,8), true, (155397/1000000)⟩⟩, ⟨.polynomial 57, [600, 632, 4, 627, 607, 3, 546], ⟨areaIndex (2,6,9), true, (3549/31250)⟩⟩, ⟨.polynomial 78, [19, 619, 600, 23, 18, 620, 584], ⟨areaIndex (2,7,8), true, (34343/250000)⟩⟩, ⟨.polynomial 73, [626, 10, 28, 50, 27, 615, 41], ⟨areaIndex (0,2,6), true, (145873/1000000)⟩⟩, ⟨.polynomial 17, [606, 11, 641, 624, 26, 616, 584], ⟨areaIndex (0,4,6), true, (190723/1000000)⟩⟩, ⟨.polynomial 58, [636, 54, 607, 52, 59, 617, 587], ⟨areaIndex (2,6,8), true, (197327/1000000)⟩⟩, ⟨.polynomial 59, [605, 624, 9, 619, 612, 20, 551], ⟨areaIndex (3,7,9), true, (17221/100000)⟩⟩]
def state72 : List Endpoint := [⟨areaIndex (3,7,9), true, (17221/100000)⟩, ⟨areaIndex (2,6,8), true, (197327/1000000)⟩, ⟨areaIndex (0,4,6), true, (190723/1000000)⟩, ⟨areaIndex (0,2,6), true, (145873/1000000)⟩, ⟨areaIndex (2,7,8), true, (34343/250000)⟩, ⟨areaIndex (2,6,9), true, (3549/31250)⟩, ⟨areaIndex (3,6,8), true, (155397/1000000)⟩, ⟨areaIndex (0,3,9), true, (215927/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 18, [657, 606, 22, 649, 7, 615, 551], ⟨areaIndex (0,4,9), true, (34947/200000)⟩⟩, ⟨.polynomial 79, [27, 645, 13, 2, 662, 610, 604], ⟨areaIndex (1,6,8), true, (34921/250000)⟩⟩, ⟨.polynomial 60, [27, 646, 1, 3, 70, 611, 605], ⟨areaIndex (6,8,9), true, (154567/1000000)⟩⟩, ⟨.polynomial 61, [664, 0, 16, 647, 649, 4, 41], ⟨areaIndex (0,2,9), true, (25303/200000)⟩⟩, ⟨.polynomial 21, [661, 609, 16, 620, 18, 612, 593], ⟨areaIndex (0,7,8), true, (24691/250000)⟩⟩, ⟨.polynomial 63, [8, 649, 6], ⟨areaIndex (0,2,8), true, (2181/5000)⟩⟩, ⟨.polynomial 23, [23, 643, 631], ⟨areaIndex (2,3,4), true, (4813/12500)⟩⟩, ⟨.polynomial 83, [556, 58, 626], ⟨areaIndex (2,3,1), false, (131223/200000)⟩⟩]
def state73 : List Endpoint := [⟨areaIndex (2,3,1), false, (131223/200000)⟩, ⟨areaIndex (2,3,4), true, (4813/12500)⟩, ⟨areaIndex (0,2,8), true, (2181/5000)⟩, ⟨areaIndex (0,7,8), true, (24691/250000)⟩, ⟨areaIndex (0,2,9), true, (25303/200000)⟩, ⟨areaIndex (6,8,9), true, (154567/1000000)⟩, ⟨areaIndex (1,6,8), true, (34921/250000)⟩, ⟨areaIndex (0,4,9), true, (34947/200000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 64, [646, 17, 54], ⟨areaIndex (2,4,1), true, (64701/125000)⟩⟩, ⟨.polynomial 25, [647, 14, 58], ⟨areaIndex (2,4,9), true, (401457/1000000)⟩⟩, ⟨.polynomial 65, [647, 14, 618], ⟨areaIndex (2,4,8), true, (80843/250000)⟩⟩, ⟨.polynomial 26, [20, 641, 59], ⟨areaIndex (2,1,7), true, (409033/1000000)⟩⟩, ⟨.polynomial 84, [21, 13, 10], ⟨areaIndex (2,1,8), true, (12629/25000)⟩⟩, ⟨.polynomial 66, [638, 21, 623], ⟨areaIndex (3,4,6), true, (38371/125000)⟩⟩, ⟨.polynomial 67, [639, 14, 30], ⟨areaIndex (3,4,9), true, (74927/200000)⟩⟩, ⟨.polynomial 68, [634, 23, 63], ⟨areaIndex (3,1,7), true, (90463/250000)⟩⟩]
def state74 : List Endpoint := [⟨areaIndex (3,1,7), true, (90463/250000)⟩, ⟨areaIndex (3,4,9), true, (74927/200000)⟩, ⟨areaIndex (3,4,6), true, (38371/125000)⟩, ⟨areaIndex (2,1,8), true, (12629/25000)⟩, ⟨areaIndex (2,1,7), true, (409033/1000000)⟩, ⟨areaIndex (2,4,8), true, (80843/250000)⟩, ⟨areaIndex (2,4,9), true, (401457/1000000)⟩, ⟨areaIndex (2,4,1), true, (64701/125000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 27, [635, 22, 14], ⟨areaIndex (3,1,8), true, (388081/1000000)⟩⟩, ⟨.polynomial 74, [50, 69], ⟨areaIndex (0,1,7), false, (11119/25000)⟩⟩, ⟨.polynomial 30, [11], ⟨areaIndex (2,3,1), true, (4813/12500)⟩⟩, ⟨.polynomial 30, [11], ⟨areaIndex (2,3,4), false, (131223/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,1, false⟩, [620, 21, 664, 23, 681, 610], ⟨areaIndex (2,1,6), false, (96021/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [621, 22, 665, 24, 673, 48, 635], ⟨areaIndex (4,5,6), true, (39121/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [622, 23, 666, 25, 21, 12, 37], ⟨areaIndex (4,6,9), true, (195513/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [623, 24, 667, 26, 58, 11, 628], ⟨areaIndex (1,6,7), true, (148283/1000000)⟩⟩]
def state75 : List Endpoint := [⟨areaIndex (1,6,7), true, (148283/1000000)⟩, ⟨areaIndex (4,6,9), true, (195513/1000000)⟩, ⟨areaIndex (4,5,6), true, (39121/250000)⟩, ⟨areaIndex (2,1,6), false, (96021/250000)⟩, ⟨areaIndex (2,3,4), false, (131223/200000)⟩, ⟨areaIndex (2,3,1), true, (4813/12500)⟩, ⟨areaIndex (0,1,7), false, (11119/25000)⟩, ⟨areaIndex (3,1,8), true, (388081/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 3,4, true⟩, [622, 30, 668, 65, 623, 648], ⟨areaIndex (3,4,6), false, (102983/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [623, 31, 669, 66, 37, 652, 45], ⟨areaIndex (4,1,6), true, (16047/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 3,1, false⟩, [6, 651, 663, 43, 7, 615], ⟨areaIndex (3,1,7), false, (573443/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,1, false⟩, [7, 652, 664, 44, 18, 654], ⟨areaIndex (4,1,7), true, (171737/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,9, false⟩, [8, 653, 665, 45, 18, 13], ⟨areaIndex (4,7,9), true, (22001/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 1,9, true⟩, [9, 654, 666, 46, 42, 40, 39], ⟨areaIndex (1,7,9), true, (56463/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [625, 651, 663, 48, 691, 44, 679], ⟨areaIndex (0,1,6), true, (19347/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,3, false⟩, [620, 5, 650, 17, 688, 45], ⟨areaIndex (0,3,6), true, (116801/1000000)⟩⟩]
def state76 : List Endpoint := [⟨areaIndex (0,3,6), true, (116801/1000000)⟩, ⟨areaIndex (0,1,6), true, (19347/200000)⟩, ⟨areaIndex (1,7,9), true, (56463/500000)⟩, ⟨areaIndex (4,7,9), true, (22001/200000)⟩, ⟨areaIndex (4,1,7), true, (171737/1000000)⟩, ⟨areaIndex (3,1,7), false, (573443/1000000)⟩, ⟨areaIndex (4,1,6), true, (16047/62500)⟩, ⟨areaIndex (3,4,6), false, (102983/200000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 2,3, false⟩, [621, 4, 16, 657, 25, 13], ⟨areaIndex (2,3,7), true, (99907/500000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,4, true⟩, [8, 643, 41, 658, 690, 35], ⟨areaIndex (0,4,7), true, (159791/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,1, true⟩, [9, 644, 42, 659, 48, 46, 3], ⟨areaIndex (0,1,7), true, (2637/25000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,6, false⟩, [620, 640, 643, 7, 37, 4, 679], ⟨areaIndex (0,6,7), true, (10553/100000)⟩⟩, ⟨.polynomial 72, [39, 0, 666], ⟨areaIndex (0,2,7), true, (344403/1000000)⟩⟩, ⟨.polynomial 35, [5, 681, 43], ⟨areaIndex (0,3,8), true, (182599/500000)⟩⟩, ⟨.polynomial 36, [4, 33, 646], ⟨areaIndex (0,4,8), true, (70311/200000)⟩⟩, ⟨.polynomial 37, [6, 676, 664], ⟨areaIndex (2,3,4), true, (192907/500000)⟩⟩]
def state77 : List Endpoint := [⟨areaIndex (2,3,4), true, (192907/500000)⟩, ⟨areaIndex (0,4,8), true, (70311/200000)⟩, ⟨areaIndex (0,3,8), true, (182599/500000)⟩, ⟨areaIndex (0,2,7), true, (344403/1000000)⟩, ⟨areaIndex (0,6,7), true, (10553/100000)⟩, ⟨areaIndex (0,1,7), true, (2637/25000)⟩, ⟨areaIndex (0,4,7), true, (159791/1000000)⟩, ⟨areaIndex (2,3,7), true, (99907/500000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 38, [678, 673, 18], ⟨areaIndex (2,4,5), true, (85621/250000)⟩⟩, ⟨.polynomial 39, [679, 50, 15], ⟨areaIndex (2,4,1), true, (517901/1000000)⟩⟩, ⟨.polynomial 40, [680, 47, 19], ⟨areaIndex (2,4,9), true, (402081/1000000)⟩⟩, ⟨.polynomial 75, [52, 673, 19], ⟨areaIndex (2,1,7), true, (51179/125000)⟩⟩, ⟨.polynomial 69, [669, 44, 15], ⟨areaIndex (3,4,9), true, (75043/200000)⟩⟩, ⟨.polynomial 41, [664, 53, 21], ⟨areaIndex (3,1,7), true, (362251/1000000)⟩⟩, ⟨.polynomial 80, [707, 7, 40, 58, 649], ⟨areaIndex (0,1,8), true, (119183/1000000)⟩⟩, ⟨.polynomial 44, [7, 666, 28, 33, 636], ⟨areaIndex (2,3,6), true, (87893/500000)⟩⟩]
def state78 : List Endpoint := [⟨areaIndex (2,3,6), true, (87893/500000)⟩, ⟨areaIndex (0,1,8), true, (119183/1000000)⟩, ⟨areaIndex (3,1,7), true, (362251/1000000)⟩, ⟨areaIndex (3,4,9), true, (75043/200000)⟩, ⟨areaIndex (2,1,7), true, (51179/125000)⟩, ⟨areaIndex (2,4,9), true, (402081/1000000)⟩, ⟨areaIndex (2,4,1), true, (517901/1000000)⟩, ⟨areaIndex (2,4,5), true, (85621/250000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 45, [8, 2, 29, 673, 637], ⟨areaIndex (2,3,7), true, (200309/1000000)⟩⟩, ⟨.polynomial 6, [7, 674, 686, 676, 29], ⟨areaIndex (4,1,7), true, (171779/1000000)⟩⟩, ⟨.polynomial 85, [9, 656, 684, 663, 602], ⟨areaIndex (2,5,9), true, (180439/1000000)⟩⟩, ⟨.polynomial 48, [712, 678, 63, 32, 642], ⟨areaIndex (0,3,1), true, (123529/1000000)⟩⟩, ⟨.polynomial 77, [713, 22, 698, 8, 34], ⟨areaIndex (2,1,9), true, (4369/40000)⟩⟩, ⟨.polynomial 7, [1, 63, 699, 680, 639], ⟨areaIndex (0,4,1), true, (28421/250000)⟩⟩, ⟨.polynomial 51, [35, 64, 1, 681, 645], ⟨areaIndex (3,1,9), true, (27183/200000)⟩⟩, ⟨.polynomial 52, [682, 661, 0, 670, 606], ⟨areaIndex (4,1,9), true, (112799/1000000)⟩⟩]
def state79 : List Endpoint := [⟨areaIndex (4,1,9), true, (112799/1000000)⟩, ⟨areaIndex (3,1,9), true, (27183/200000)⟩, ⟨areaIndex (0,4,1), true, (28421/250000)⟩, ⟨areaIndex (2,1,9), true, (4369/40000)⟩, ⟨areaIndex (0,3,1), true, (123529/1000000)⟩, ⟨areaIndex (2,5,9), true, (180439/1000000)⟩, ⟨areaIndex (4,1,7), true, (171779/1000000)⟩, ⟨areaIndex (2,3,7), true, (200309/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 81, [37, 700, 675, 50, 8, 9, 654], ⟨areaIndex (2,1,6), true, (169091/1000000)⟩⟩, ⟨.polynomial 82, [9, 52, 687, 19, 8, 701, 657], ⟨areaIndex (3,6,7), true, (24307/200000)⟩⟩, ⟨.polynomial 54, [18, 704, 685, 54, 39, 57, 649], ⟨areaIndex (0,3,9), true, (21787/100000)⟩⟩, ⟨.polynomial 56, [27, 48, 703, 19, 21, 697, 662], ⟨areaIndex (3,6,8), true, (77981/500000)⟩⟩, ⟨.polynomial 57, [666, 698, 4, 693, 673, 3, 612], ⟨areaIndex (2,6,9), true, (113937/1000000)⟩⟩, ⟨.polynomial 78, [17, 685, 666, 21, 48, 686, 650], ⟨areaIndex (2,7,8), true, (68989/500000)⟩⟩, ⟨.polynomial 73, [692, 10, 26, 43, 25, 681, 35], ⟨areaIndex (0,2,6), true, (73373/500000)⟩⟩, ⟨.polynomial 17, [672, 11, 707, 690, 24, 682, 650], ⟨areaIndex (0,4,6), true, (190871/1000000)⟩⟩]
def state80 : List Endpoint := [⟨areaIndex (0,4,6), true, (190871/1000000)⟩, ⟨areaIndex (0,2,6), true, (73373/500000)⟩, ⟨areaIndex (2,7,8), true, (68989/500000)⟩, ⟨areaIndex (2,6,9), true, (113937/1000000)⟩, ⟨areaIndex (3,6,8), true, (77981/500000)⟩, ⟨areaIndex (0,3,9), true, (21787/100000)⟩, ⟨areaIndex (3,6,7), true, (24307/200000)⟩, ⟨areaIndex (2,1,6), true, (169091/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 58, [702, 47, 673, 45, 53, 683, 653], ⟨areaIndex (2,6,8), true, (198051/1000000)⟩⟩, ⟨.polynomial 18, [722, 671, 20, 714, 6, 680, 616], ⟨areaIndex (0,4,9), true, (43809/250000)⟩⟩, ⟨.polynomial 60, [23, 710, 0, 1, 62, 675, 669], ⟨areaIndex (6,8,9), true, (155647/1000000)⟩⟩, ⟨.polynomial 21, [724, 672, 13, 683, 15, 675, 656], ⟨areaIndex (0,7,8), true, (19761/200000)⟩⟩, ⟨.polynomial 86, [5, 32, 698], ⟨areaIndex (0,2,7), true, (86319/250000)⟩⟩, ⟨.polynomial 63, [6, 713, 4], ⟨areaIndex (0,2,8), true, (437797/1000000)⟩⟩, ⟨.polynomial 87, [38, 34, 12], ⟨areaIndex (0,3,7), true, (171933/500000)⟩⟩, ⟨.polynomial 22, [39, 715, 11], ⟨areaIndex (0,3,8), true, (365763/1000000)⟩⟩]
def state81 : List Endpoint := [⟨areaIndex (0,3,8), true, (365763/1000000)⟩, ⟨areaIndex (0,3,7), true, (171933/500000)⟩, ⟨areaIndex (0,2,8), true, (437797/1000000)⟩, ⟨areaIndex (0,2,7), true, (86319/250000)⟩, ⟨areaIndex (0,7,8), true, (19761/200000)⟩, ⟨areaIndex (6,8,9), true, (155647/1000000)⟩, ⟨areaIndex (0,4,9), true, (43809/250000)⟩, ⟨areaIndex (2,6,8), true, (198051/1000000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 88, [38, 4, 680], ⟨areaIndex (0,4,8), true, (87899/250000)⟩⟩, ⟨.polynomial 23, [24, 710, 698], ⟨areaIndex (2,3,4), true, (386309/1000000)⟩⟩, ⟨.polynomial 83, [623, 53, 693], ⟨areaIndex (2,3,1), false, (654463/1000000)⟩⟩, ⟨.polynomial 64, [713, 18, 49], ⟨areaIndex (2,4,1), true, (518843/1000000)⟩⟩, ⟨.polynomial 65, [713, 14, 684], ⟨areaIndex (2,4,8), true, (161989/500000)⟩⟩, ⟨.polynomial 26, [20, 707, 53], ⟨areaIndex (2,1,7), true, (205187/500000)⟩⟩, ⟨.polynomial 89, [13, 17, 11], ⟨areaIndex (2,8,9), true, (93527/200000)⟩⟩, ⟨.polynomial 66, [704, 21, 689], ⟨areaIndex (3,4,6), true, (61507/200000)⟩⟩]
def state82 : List Endpoint := [⟨areaIndex (3,4,6), true, (61507/200000)⟩, ⟨areaIndex (2,8,9), true, (93527/200000)⟩, ⟨areaIndex (2,1,7), true, (205187/500000)⟩, ⟨areaIndex (2,4,8), true, (161989/500000)⟩, ⟨areaIndex (2,4,1), true, (518843/1000000)⟩, ⟨areaIndex (2,3,1), false, (654463/1000000)⟩, ⟨areaIndex (2,3,4), true, (386309/1000000)⟩, ⟨areaIndex (0,4,8), true, (87899/250000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 68, [699, 22, 56], ⟨areaIndex (3,1,7), true, (181409/500000)⟩⟩, ⟨.polynomial 28, [31, 689, 686], ⟨areaIndex (4,1,8), true, (357779/1000000)⟩⟩, ⟨.polynomial 30, [8], ⟨areaIndex (2,3,1), true, (386309/1000000)⟩⟩, ⟨.polynomial 30, [8], ⟨areaIndex (2,3,4), false, (654463/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [684, 19, 728, 21, 49, 6, 689], ⟨areaIndex (1,6,7), true, (74287/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,4, true⟩, [683, 25, 729, 53, 684, 709], ⟨areaIndex (3,4,6), false, (12863/25000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [684, 26, 730, 54, 32, 713, 4], ⟨areaIndex (4,1,6), true, (128491/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 3,1, false⟩, [3, 712, 724, 38, 4, 676], ⟨areaIndex (3,1,7), false, (286249/500000)⟩⟩]
def state83 : List Endpoint := [⟨areaIndex (3,1,7), false, (286249/500000)⟩, ⟨areaIndex (4,1,6), true, (128491/500000)⟩, ⟨areaIndex (3,4,6), false, (12863/25000)⟩, ⟨areaIndex (1,6,7), true, (74287/500000)⟩, ⟨areaIndex (2,3,4), false, (654463/1000000)⟩, ⟨areaIndex (2,3,1), true, (386309/1000000)⟩, ⟨areaIndex (4,1,8), true, (357779/1000000)⟩, ⟨areaIndex (3,1,7), true, (181409/500000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 4,1, false⟩, [4, 713, 725, 39, 12, 715], ⟨areaIndex (4,1,7), true, (86173/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [5, 714, 726, 40, 38, 602, 702], ⟨areaIndex (5,7,9), true, (30647/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [685, 711, 723, 42, 751, 38, 739], ⟨areaIndex (0,1,6), true, (9677/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [680, 4, 710, 11, 17, 8], ⟨areaIndex (2,3,6), true, (176533/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,3, false⟩, [681, 3, 11, 717, 18, 9], ⟨areaIndex (2,3,7), true, (100449/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,1, true⟩, [682, 4, 12, 718, 682], ⟨areaIndex (4,1,7), false, (420677/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,4, true⟩, [8, 704, 36, 719, 751, 30], ⟨areaIndex (0,4,7), true, (159941/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 3,4, true⟩, [9, 705, 37, 720, 9], ⟨areaIndex (3,4,7), false, (59997/200000)⟩⟩]
def state84 : List Endpoint := [⟨areaIndex (3,4,7), false, (59997/200000)⟩, ⟨areaIndex (0,4,7), true, (159941/1000000)⟩, ⟨areaIndex (4,1,7), false, (420677/1000000)⟩, ⟨areaIndex (2,3,7), true, (100449/500000)⟩, ⟨areaIndex (2,3,6), true, (176533/1000000)⟩, ⟨areaIndex (0,1,6), true, (9677/100000)⟩, ⟨areaIndex (5,7,9), true, (30647/250000)⟩, ⟨areaIndex (4,1,7), true, (86173/500000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 5,9, false⟩, [8, 11, 38, 715, 609, 702, 6], ⟨areaIndex (5,6,9), true, (129151/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,6, false⟩, [682, 702, 705, 8, 33, 6, 741], ⟨areaIndex (0,6,7), true, (105553/1000000)⟩⟩]
def state85 : List Endpoint := [⟨areaIndex (0,6,7), true, (105553/1000000)⟩, ⟨areaIndex (5,6,9), true, (129151/1000000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-437797/1000000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[2, 3]), (-1,[0, 2]), (1,[0]), ((-347/500),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-87899/250000),[])]
def factor4 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-386309/1000000),[])]
def factor7 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-386309/1000000),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-161989/500000),[])]
def factor9 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-93527/200000),[])]
def factor10 : Polynomial := [((164379/250000),[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])]
def factor11 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor12 : Polynomial := [((721/1000),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor13 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-112799/1000000),[])]
def factor14 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-176533/1000000),[])]
def factor16 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-279/1000),[])]
def factor17 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-129151/1000000),[])]
def factor18 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-9677/100000),[])]
def factor19 : Polynomial := [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8]), ((-86319/250000),[])]
def factor20 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-100449/500000),[])]
def factor21 : Polynomial := [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3]), ((59997/200000),[])]
def factor22 : Polynomial := [(1,[6, 9]), (-1,[3, 6]), (-1,[9]), (-1,[7, 8]), (1,[7]), (1,[3, 8]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[6, 9]), (-1,[5, 6]), (-1,[7, 8]), (1,[5, 8]), ((-74287/500000),[])]
def factor24 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-190871/1000000),[])]
def factor25 : Polynomial := [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8]), ((-159941/1000000),[])]
def factor26 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor27 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]
def factor28 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8]), ((-171933/500000),[])]
def factor30 : Polynomial := [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[5]),(-1,[3])]
def factor32 : Polynomial := [(1,[4]),(-1,[3])]
def factor33 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
namespace CoordinateRelation34
def rel : Relation := Relation.quad (0,3,8,7) [6] false
end CoordinateRelation34
def factor34 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), ((-449/1000),[])]
namespace CoordinateRelation35
def rel : Relation := Relation.quad (2,3,4,5) [6, 7] false
end CoordinateRelation35
def factor35 : Polynomial := [(1,[2, 3]), ((32/125),[]), (-1,[1]), (-1,[3, 4])]
namespace CoordinateRelation36
def rel : Relation := Relation.quad (2,7,4,5) [6] false
end CoordinateRelation36
def factor36 : Polynomial := [((551/1000),[]), (-1,[1]), (-1,[3, 4]), (-1,[9]), (1,[1, 9]), (1,[3, 8])]
namespace CoordinateRelation37
def rel : Relation := Relation.quad (2,8,4,5) [6, 7] false
end CoordinateRelation37
def factor37 : Polynomial := [((32/125),[]), (-1,[1]), (-1,[3, 4]), (-1,[11]), (1,[1, 11]), (1,[3, 10])]
namespace CoordinateRelation38
def rel : Relation := Relation.quad (3,8,4,5) [7] false
end CoordinateRelation38
def factor38 : Polynomial := [((551/1000),[]), (-1,[2]), (-1,[3, 4]), (-1,[11]), (1,[2, 11]), (1,[3, 10])]
namespace CoordinateRelation39
def rel : Relation := Relation.quad (3,8,4,6) [7] false
end CoordinateRelation39
def factor39 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (-1,[11]), (1,[2, 11]), (1,[3, 10]), ((-449/1000),[])]
namespace CoordinateRelation40
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation40
def factor40 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
namespace CoordinateRelation41
def terms : SignedPoly := earSupportTerms (1,0,2,7,4) true (35844169/25000000)
end CoordinateRelation41
def factor41 : Polynomial := [((-6331811/6250000),[5]), ((6331811/6250000),[0]), ((35844169/25000000),[5, 8]), ((-35844169/25000000),[0, 8])]
namespace CoordinateRelation42
def terms : SignedPoly := earSupportTerms (2,4,5,9,1) true (57121/40000)
end CoordinateRelation42
def factor42 : Polynomial := [((-5537371/10040000),[1, 13]), ((220/251),[5, 12]), ((5537371/10040000),[1, 5]), ((-57121/40000),[5]), ((57121/40000),[13]), ((-57121/40000),[3, 12])]
namespace CoordinateRelation43
def terms : SignedPoly := earSupportTerms (3,4,5,9,1) true (323761/250000)
end CoordinateRelation43
def factor43 : Polynomial := [((-26264011/62750000),[2, 13]), ((220/251),[5, 12]), ((26264011/62750000),[2, 5]), ((-323761/250000),[5]), ((323761/250000),[13]), ((-323761/250000),[3, 12])]
def factor44 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-365763/1000000),[])]
def factor45 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-93/1000),[])]
def factor46 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-180439/1000000),[])]
def factor47 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-213783/1000000),[])]
def factor48 : Polynomial := [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5]), ((-93/1000),[])]
def factor49 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-93/1000),[])]
def factor50 : Polynomial := [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5]), ((-181409/500000),[])]
def factor51 : Polynomial := [(1,[6, 9]), (-1,[0, 6]), (-1,[7, 8]), (1,[0, 8]), ((-105553/1000000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44, factor45, factor46, factor47, factor48, factor49, factor50, factor51]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state85, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨areaIndex (0,2,8), true, (437797/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((437797/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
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
  · have he := hb (⟨areaIndex (0,3,4), true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,4)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,8), true, (87899/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((87899/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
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
  · have he := hb (⟨areaIndex (2,3,4), true, (386309/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((386309/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,1), true, (386309/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((386309/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,4,8), true, (161989/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((161989/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,8,9), true, (93527/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)
    change (((93527/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,8,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,4,5), true, (85621/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)
    change (((85621/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,5)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,5), true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,9), true, (112799/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((112799/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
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
  · have he := hb (⟨areaIndex (2,3,6), true, (176533/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((176533/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,6,8), true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,6,9), true, (129151/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((129151/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,6), true, (9677/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((9677/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,2,7), true, (86319/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)
    change (((86319/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,7), true, (100449/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((100449/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,7), false, (59997/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,7)) ≤ (((59997/200000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,6,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (1,6,7), true, (74287/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,7) true hs (by decide) (by decide +kernel)
    change (((74287/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,7)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,6), true, (190871/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((190871/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,7), true, (159941/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)
    change (((159941/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,6,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,5,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,3,7), true, (171933/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)
    change (((171933/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,7)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,4,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,3,8,7) [6] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (2,3,4,5) [6, 7] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (2,7,4,5) [6] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (2,8,4,5) [6, 7] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (3,8,4,5) [7] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (3,8,4,6) [7] false (by decide +kernel)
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
  · have hr := signed_clause hs CoordinateRelation40.terms (by simpa [CoordinateRelation40.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation40.terms) hs (by decide +kernel) hr
    unfold factor40
    norm_num [CoordinateRelation40.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := ear_support_clause hs 1 0 2 7 4 true (3049/10000) (1469/2500) (3049/10000) (35844169/25000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (1,0,2) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (1,0,2), true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (0,2,7) true (1469/2500) (86319/250000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (0,2,7), true, (86319/250000)⟩) (by decide +kernel)))
      (square_floor hs (2,7,4) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (2,7,4), true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation41.terms) hs (by decide +kernel) hr
    have hU := hb (⟨areaIndex (4,1,7), false, (420677/1000000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,1,7)) ≤ (((420677/1000000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (0,4,1)) :=
      Bracket.read_sound (b := (0,4,1)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (0,4,1)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor41
    norm_num [CoordinateRelation41.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have hr := ear_support_clause hs 2 4 5 9 1 true (1463/2500) (3049/10000) (3049/10000) (57121/40000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (2,4,5) true (1463/2500) (85621/250000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (2,4,5), true, (85621/250000)⟩) (by decide +kernel)))
      (square_floor hs (4,5,9) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (4,5,9), true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (5,9,1) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (5,9,1), true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation42.terms) hs (by decide +kernel) hr
    have hU := hb (⟨areaIndex (2,4,1), false, (220/251)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (2,4,1)) ≤ (((220/251):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds false (Bracket.eval W (2,1,9)) :=
      Bracket.read_sound (b := (2,1,9)) (sg := false) hs (by decide +kernel)
    have hy : 0 ≤ sgArea false (Bracket.eval W (2,1,9)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor42
    norm_num [CoordinateRelation42.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have hr := ear_support_clause hs 3 4 5 9 1 true (2641/5000) (3049/10000) (3049/10000) (323761/250000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (3,4,5) true (2641/5000) (279/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (3,4,5), true, (279/1000)⟩) (by decide +kernel)))
      (square_floor hs (4,5,9) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (4,5,9), true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (5,9,1) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (5,9,1), true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation43.terms) hs (by decide +kernel) hr
    have hU := hb (⟨areaIndex (3,4,1), false, (220/251)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((220/251):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds false (Bracket.eval W (3,1,9)) :=
      Bracket.read_sound (b := (3,1,9)) (sg := false) hs (by decide +kernel)
    have hy : 0 ≤ sgArea false (Bracket.eval W (3,1,9)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor43
    norm_num [CoordinateRelation43.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := hb (⟨areaIndex (0,3,8), true, (365763/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((365763/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor44
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,5,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor45
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,9), true, (180439/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((180439/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor46
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,5,9), true, (213783/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((213783/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor47
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,1,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor48
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,7,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor49
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,1,7), true, (181409/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,7) false hs (by decide) (by decide +kernel)
    change (((181409/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,7)) at he
    rw [← hsg] at he
    unfold factor50
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,6,7), true, (105553/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,7) true hs (by decide) (by decide +kernel)
    change (((105553/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,7)) at he
    rw [← hsg] at he
    unfold factor51
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((92421/200000),(259867/500000)), ((28693/125000),(15213/62500)), ((728283/1000000),(742147/1000000)), ((754547/1000000),(77457/100000)), ((355343/500000),(718881/1000000)), ((376811/500000),(194601/250000)), ((397733/1000000),(408257/1000000)), ((229429/500000),(117437/250000)), ((706593/1000000),(802753/1000000)), ((418587/1000000),(12469/20000)), ((954669/1000000),1), ((151541/500000),(354069/1000000)), ((59721/250000),(341413/1000000)), ((964861/1000000),1)]

def box0 : Box := [((250937/1000000),(31657/55000)), ((148667/1000000),(435751/1000000)), ((23343/55000),(220/251)), ((355343/500000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((95077/125000),1), ((127777/1000000),(524899/1000000)), ((148667/1000000),(31657/55000)), ((23343/44000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(250937/1000000)⟩, ⟨0,10,true,(95077/125000)⟩, ⟨1,1,true,(148667/1000000)⟩, ⟨2,3,true,(355343/500000)⟩, ⟨3,11,false,(524899/1000000)⟩, ⟨4,12,true,(148667/1000000)⟩, ⟨5,11,true,(127777/1000000)⟩, ⟨6,1,false,(435751/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((250937/1000000),(31657/55000)), ((148667/1000000),(435751/1000000)), ((58941/100000),(218947/250000)), ((355343/500000),(220/251)), ((23343/55000),(77457/100000)), ((53077/100000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((95077/125000),1), ((127777/1000000),(495941/1000000)), ((148667/1000000),(31657/55000)), ((167579/250000),1)]
def cutGroup1 : List Cut := [⟨6,2,true,(58941/100000)⟩, ⟨7,5,true,(53077/100000)⟩, ⟨8,11,false,(495941/1000000)⟩, ⟨9,13,true,(549297/1000000)⟩, ⟨10,4,false,(108083/125000)⟩, ⟨11,2,false,(218947/250000)⟩, ⟨12,4,false,(77457/100000)⟩, ⟨13,13,true,(167579/250000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((250937/1000000),(31657/55000)), ((148667/1000000),(435751/1000000)), ((58941/100000),(218947/250000)), ((355343/500000),(220/251)), ((23343/55000),(77457/100000)), ((53077/100000),(170283/200000)), ((80577/500000),(627363/1000000)), ((242783/1000000),(793657/1000000)), ((289669/1000000),(220/251)), ((69073/250000),(220/251)), ((95077/125000),1), ((127777/1000000),(495941/1000000)), ((148667/1000000),(31657/55000)), ((370449/500000),1)]
def cutGroup2 : List Cut := [⟨14,5,false,(170283/200000)⟩, ⟨14,13,true,(370449/500000)⟩, ⟨15,7,true,(242783/1000000)⟩, ⟨16,6,false,(627363/1000000)⟩, ⟨17,7,false,(793657/1000000)⟩, ⟨18,6,true,(80577/500000)⟩, ⟨19,8,true,(289669/1000000)⟩, ⟨20,9,true,(69073/250000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((250937/1000000),(31657/55000)), ((148667/1000000),(435751/1000000)), ((58941/100000),(218947/250000)), ((355343/500000),(220/251)), ((23343/55000),(77457/100000)), ((53077/100000),(170283/200000)), ((154307/500000),(627363/1000000)), ((242783/1000000),(117437/250000)), ((142579/250000),(220/251)), ((69073/250000),(679389/1000000)), ((95077/125000),1), ((127777/1000000),(495941/1000000)), ((148667/1000000),(31657/55000)), ((370449/500000),1)]
def cutGroup3 : List Cut := [⟨21,8,true,(20433/62500)⟩, ⟨22,9,false,(94179/125000)⟩, ⟨23,7,false,(663891/1000000)⟩, ⟨24,7,false,(573493/1000000)⟩, ⟨25,9,false,(679389/1000000)⟩, ⟨26,7,false,(117437/250000)⟩, ⟨27,6,true,(154307/500000)⟩, ⟨28,8,true,(142579/250000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((250937/1000000),(259867/500000)), ((148667/1000000),(435751/1000000)), ((58941/100000),(218947/250000)), ((355343/500000),(77457/100000)), ((355343/500000),(77457/100000)), ((355343/500000),(170283/200000)), ((154307/500000),(627363/1000000)), ((242783/1000000),(117437/250000)), ((142579/250000),(220/251)), ((13459/40000),(320049/500000)), ((95077/125000),1), ((127777/1000000),(495941/1000000)), ((148667/1000000),(31657/55000)), ((370449/500000),1)]
def cutGroup4 : List Cut := [⟨29,9,true,(151529/500000)⟩, ⟨30,9,false,(320049/500000)⟩, ⟨31,3,false,(170283/200000)⟩, ⟨31,5,true,(355343/500000)⟩, ⟨32,3,false,(77457/100000)⟩, ⟨32,4,true,(355343/500000)⟩, ⟨33,0,false,(259867/500000)⟩, ⟨34,9,true,(13459/40000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((250937/1000000),(259867/500000)), ((148667/1000000),(95971/250000)), ((355343/500000),(742147/1000000)), ((355343/500000),(77457/100000)), ((355343/500000),(742147/1000000)), ((355343/500000),(170283/200000)), ((154307/500000),(601599/1000000)), ((242783/1000000),(117437/250000)), ((142579/250000),(220/251)), ((13459/40000),(12469/20000)), ((828007/1000000),1), ((127777/1000000),(48663/125000)), ((148667/1000000),(31657/55000)), ((370449/500000),1)]
def cutGroup5 : List Cut := [⟨35,1,false,(95971/250000)⟩, ⟨36,9,false,(12469/20000)⟩, ⟨37,11,false,(48663/125000)⟩, ⟨38,2,false,(742147/1000000)⟩, ⟨38,10,true,(828007/1000000)⟩, ⟨39,6,false,(601599/1000000)⟩, ⟨40,2,true,(355343/500000)⟩, ⟨40,4,false,(742147/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((89253/200000),(259867/500000)), ((28693/125000),(95971/250000)), ((355343/500000),(742147/1000000)), ((355343/500000),(77457/100000)), ((355343/500000),(742147/1000000)), ((355343/500000),(170283/200000)), ((154307/500000),(601599/1000000)), ((242783/1000000),(117437/250000)), ((706593/1000000),(220/251)), ((13459/40000),(12469/20000)), ((8821/10000),1), ((151541/500000),(48663/125000)), ((148667/1000000),(31657/55000)), ((151003/200000),1)]
def cutGroup6 : List Cut := [⟨41,8,true,(706593/1000000)⟩, ⟨42,13,true,(753977/1000000)⟩, ⟨43,13,true,(151003/200000)⟩, ⟨0,0,true,(89253/200000)⟩, ⟨0,10,true,(109957/125000)⟩, ⟨1,1,true,(28693/125000)⟩, ⟨44,10,true,(8821/10000)⟩, ⟨44,11,true,(151541/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((92421/200000),(259867/500000)), ((28693/125000),(15213/62500)), ((728283/1000000),(742147/1000000)), ((754547/1000000),(77457/100000)), ((355343/500000),(742147/1000000)), ((376811/500000),(170283/200000)), ((154307/500000),(601599/1000000)), ((242783/1000000),(117437/250000)), ((706593/1000000),(220/251)), ((13459/40000),(12469/20000)), ((237321/250000),1), ((151541/500000),(48663/125000)), ((59721/250000),(569251/1000000)), ((151003/200000),1)]
def cutGroup7 : List Cut := [⟨2,0,true,(92421/200000)⟩, ⟨2,3,true,(754547/1000000)⟩, ⟨45,12,false,(569251/1000000)⟩, ⟨4,12,true,(59721/250000)⟩, ⟨6,1,false,(15213/62500)⟩, ⟨6,2,true,(728283/1000000)⟩, ⟨7,5,true,(376811/500000)⟩, ⟨8,10,true,(237321/250000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((92421/200000),(259867/500000)), ((28693/125000),(15213/62500)), ((728283/1000000),(742147/1000000)), ((754547/1000000),(77457/100000)), ((355343/500000),(718881/1000000)), ((376811/500000),(806249/1000000)), ((154307/500000),(601599/1000000)), ((242783/1000000),(117437/250000)), ((706593/1000000),(220/251)), ((13459/40000),(12469/20000)), ((954669/1000000),1), ((151541/500000),(354069/1000000)), ((59721/250000),(341413/1000000)), ((866641/1000000),1)]
def cutGroup8 : List Cut := [⟨8,11,false,(354069/1000000)⟩, ⟨46,12,false,(140427/250000)⟩, ⟨11,10,true,(954669/1000000)⟩, ⟨12,4,false,(718881/1000000)⟩, ⟨47,12,false,(255399/500000)⟩, ⟨13,13,true,(866641/1000000)⟩, ⟨14,5,false,(806249/1000000)⟩, ⟨14,12,false,(341413/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((92421/200000),(259867/500000)), ((28693/125000),(15213/62500)), ((728283/1000000),(742147/1000000)), ((754547/1000000),(77457/100000)), ((355343/500000),(718881/1000000)), ((376811/500000),(194601/250000)), ((397733/1000000),(408257/1000000)), ((229429/500000),(117437/250000)), ((706593/1000000),(802753/1000000)), ((391917/1000000),(12469/20000)), ((954669/1000000),1), ((151541/500000),(354069/1000000)), ((59721/250000),(341413/1000000)), ((964861/1000000),1)]
def cutGroup9 : List Cut := [⟨14,13,true,(964861/1000000)⟩, ⟨15,7,true,(68877/200000)⟩, ⟨16,6,false,(408257/1000000)⟩, ⟨48,5,false,(194601/250000)⟩, ⟨48,6,true,(397733/1000000)⟩, ⟨48,7,true,(229429/500000)⟩, ⟨20,9,true,(391917/1000000)⟩, ⟨49,8,false,(802753/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def cutGroup10 : List Cut := [⟨50,9,true,(418587/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state85, e.Holds (areaVars W)) :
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
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state85, e.Holds (areaVars W)) : False := by
  have hbox := coordinate_bounds p hs hb
  have hf := coordinateFactors_hold p hs hb
  exact factor51.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor51 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 3)
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7))) : False := by
  have hs := signs_hold p hc hAPR hBEP hBFP hCFP hCFQ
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
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  exact coordinate_false p hs hstate85

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_RE.Rppmpm
