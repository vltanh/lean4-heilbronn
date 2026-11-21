module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.ABRE
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.TriangleSpread

/-! The scalar contradiction of the AB/RE route rmpmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_RE.Rmpmpm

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

def facts : List SFact := [Bracket.fact (0,7,8) false, Bracket.fact (2,4,7) false, Bracket.fact (7,9,4) false, Bracket.fact (6,9,4) false, Bracket.fact (7,9,3) true, Bracket.fact (7,9,2) true, Bracket.fact (7,9,0) true, Bracket.fact (6,9,2) true, Bracket.fact (6,9,0) true, Bracket.fact (6,8,5) true, Bracket.fact (7,2,1) false, Bracket.fact (7,2,5) false, Bracket.fact (6,2,1) false, Bracket.fact (7,0,5) false, Bracket.fact (1,7,4) true, Bracket.fact (7,0,3) true, Bracket.fact (1,6,4) true, Bracket.fact (6,0,3) true, Bracket.fact (6,0,5) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,5,6) true, Bracket.fact (3,5,7) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 3)
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,5,6) true :: Bracket.fact (3,5,7) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) true hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, base_holds p hc⟩⟩⟩⟩⟩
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
  have hf1 : SFact.Holds W (Bracket.fact (6,0,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 0) (W 6) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 2 (j := 1) (k := 6) (by decide) (by decide)) ((hP 2).le) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 6 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,1,3)) (sg := true) ht1 (by decide)) (Bracket.read_sound (b := (1,0,3)) (sg := true) ht1 (by decide))
    apply Bracket.fact_intro (6,0,3) true
    change 0 < sarea (W 6) (W 0) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb2 := (Bracket.fact (6,0,3) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (1,6,4) true) := by
    have hout : ¬ InTriangle (W 4) (W 6) (W 1) (W 0) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        ((hP 4)) (p.vertex_edge_nonneg 4 7) (p.vertex_edge_nonneg 4 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 1 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (1,0,4)) (sg := true) ht2 (by decide)) (Bracket.read_sound (b := (0,6,4)) (sg := true) ht2 (by decide))
    apply Bracket.fact_intro (1,6,4) true
    change 0 < sarea (W 1) (W 6) (W 4)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb3 := (Bracket.fact (1,6,4) true) :: tb2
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
  have hf4 : SFact.Holds W (Bracket.fact (1,7,4) true) := by
    have hout : ¬ InTriangle (W 4) (W 7) (W 1) (W 0) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        ((hQ 4)) (p.vertex_edge_nonneg 4 7) (p.vertex_edge_nonneg 4 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 1 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (1,0,4)) (sg := true) ht4 (by decide)) (Bracket.read_sound (b := (0,7,4)) (sg := true) ht4 (by decide))
    apply Bracket.fact_intro (1,7,4) true
    change 0 < sarea (W 1) (W 7) (W 4)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb5 := (Bracket.fact (1,7,4) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (7,0,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 7) (W 0) (W 6) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        ((hQ 5)) (p.vertex_edge_nonneg 5 0) ((hP 5).le)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 0 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,6,5)) (sg := true) ht5 (by decide)) (Bracket.read_sound (b := (6,7,5)) (sg := true) ht5 (by decide))
    apply Bracket.fact_intro (7,0,5) false
    exact h
  let tb6 := (Bracket.fact (7,0,5) false) :: tb5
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
  have hf7 : SFact.Holds W (Bracket.fact (7,2,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 7) (W 2) (W 3) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        ((hQ 5)) (p.vertex_edge_nonneg 5 1) (p.vertex_edge_nonneg 5 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 2 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,5)) (sg := true) ht7 (by decide)) (Bracket.read_sound (b := (3,7,5)) (sg := true) ht7 (by decide))
    apply Bracket.fact_intro (7,2,5) false
    exact h
  let tb8 := (Bracket.fact (7,2,5) false) :: tb7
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
  have hf15 : SFact.Holds W (Bracket.fact (6,9,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 6) (W 9) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        ((hP 4)) (p.vertex_edge_nonneg 4 6) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,4)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (1,6,4)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (6,9,4) false
    exact h
  let tb16 := (Bracket.fact (6,9,4) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (7,9,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 7) (W 9) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        ((hQ 4)) (p.vertex_edge_nonneg 4 6) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 9 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,4)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (1,7,4)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (7,9,4) false
    exact h
  let tb17 := (Bracket.fact (7,9,4) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (2,4,7) false) := by
    have hp : InTriangle (W 6) (W 2) (W 4) (W 0) := ⟨Bracket.read_sound (b := (2,4,6)) (sg := true) ht17 (by decide), Bracket.read_sound (b := (4,0,6)) (sg := true) ht17 (by decide), Bracket.read_sound (b := (0,2,6)) (sg := true) ht17 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 2) (W 4) (W 0) := by
      intro hq
      have hc := p.two_triangle_cost (i := 1) (j := 4) (k := 0) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 4 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,0,7)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (2,4,7) false
    exact h
  let tb18 := (Bracket.fact (2,4,7) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (0,7,8) false) :=
    Plucker.infer_sound (p := ⟨0,2,6,7,8⟩) ht18
      (by decide : Plucker.infer ⟨0,2,6,7,8⟩ tb18 = some (Bracket.fact (0,7,8) false))
  let tb19 := (Bracket.fact (0,7,8) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨areaIndex (3,1,9), false, (69/100)⟩, ⟨areaIndex (3,4,1), false, (220/251)⟩, ⟨areaIndex (2,4,8), false, (41580/63001)⟩, ⟨areaIndex (2,4,1), false, (220/251)⟩, ⟨areaIndex (2,3,5), false, (189/251)⟩, ⟨areaIndex (2,3,4), false, (41580/63001)⟩, ⟨areaIndex (0,4,8), false, (189/251)⟩, ⟨areaIndex (0,3,4), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,2,4), false, (69/100)⟩, ⟨areaIndex (0,2,3), false, (5983173/13805000)⟩, ⟨areaIndex (6,7,8), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (4,7,8), true, (93/1000)⟩, ⟨areaIndex (4,6,8), true, (279/1000)⟩, ⟨areaIndex (4,6,7), true, (93/1000)⟩, ⟨areaIndex (4,1,9), true, (93/1000)⟩, ⟨areaIndex (4,5,9), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,1), true, (31/251)⟩, ⟨areaIndex (3,7,8), true, (93/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,7), true, (93/1000)⟩, ⟨areaIndex (3,5,6), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,7), true, (93/1000)⟩, ⟨areaIndex (3,4,6), true, (279/1000)⟩, ⟨areaIndex (3,4,1), true, (347/500)⟩, ⟨areaIndex (3,4,5), true, (279/1000)⟩, ⟨areaIndex (2,6,7), true, (93/1000)⟩, ⟨areaIndex (2,1,9), true, (93/1000)⟩, ⟨areaIndex (2,5,6), true, (93/1000)⟩, ⟨areaIndex (2,4,7), true, (93/1000)⟩, ⟨areaIndex (2,4,6), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (23343/55000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (0,7,8), true, (279/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,6,7), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,5,1), true, (93/1000)⟩, ⟨areaIndex (0,4,8), true, (347/500)⟩, ⟨areaIndex (0,4,1), true, (93/1000)⟩, ⟨areaIndex (0,4,5), true, (556731883/3465055000)⟩, ⟨areaIndex (0,3,8), true, (93/1000)⟩, ⟨areaIndex (0,3,7), true, (279/1000)⟩, ⟨areaIndex (0,3,4), true, (347/500)⟩, ⟨areaIndex (0,2,7), true, (279/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,4), true, (279/1000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds (p.upper_in_radial_octagon 0 p.upperP) (p.upper_in_radial_octagon 1 p.upperQ)
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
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
    cap_seed hs (0,3,4) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((2908323117/3465055000))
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
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,4) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [(rel.index facts false).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,4,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,4,8⟩
def clause : Clause := [(rel.index facts true).getD []]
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
def rel : Relation := Relation.plucker ⟨6,0,3,4,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨7,0,2,3,4⟩
def clause : Clause := [(rel.index facts false).getD []]
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨8,0,2,3,4⟩
def clause : Clause := [(rel.index facts true).getD []]
end C10

namespace C11
def rel : Relation := Relation.six 6 7 0 3 4 1
def clause : Clause := [(rel.index facts true).getD []]
end C11

namespace C12
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [(rel.index facts true).getD []]
end C12

namespace C13
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [(rel.index facts true).getD []]
end C13

namespace C14
def rel : Relation := Relation.affine (2,3,4,7)
def clause : Clause := [(rel.index facts true).getD []]
end C14

namespace C15
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C15

namespace C16
def rel : Relation := Relation.supportPent (0,2,3,8,7) true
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
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C19

namespace C20
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def rel : Relation := Relation.fan (2,3,4) 7
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨0,2,4,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C25

namespace C26
def rel : Relation := Relation.plucker ⟨0,4,6,7,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def rel : Relation := Relation.plucker ⟨3,2,4,1,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C27

namespace C28
def rel : Relation := Relation.plucker ⟨4,0,2,3,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C28

namespace C29
def rel : Relation := Relation.plucker ⟨4,0,3,7,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def rel : Relation := Relation.plucker ⟨4,0,6,7,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C30

namespace C31
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [(rel.index facts false).getD []]
end C32

namespace C33
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [(rel.index facts false).getD []]
end C33

namespace C34
def rel : Relation := Relation.plucker ⟨1,2,3,4,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C34

namespace C35
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C35

namespace C36
def rel : Relation := Relation.six 2 4 0 3 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.six 2 4 0 6 7 8
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.six 7 8 0 2 3 4
def clause : Clause := [(rel.index facts false).getD []]
end C38

namespace C39
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C39

namespace C40
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [(rel.index facts false).getD []]
end C41

namespace C42
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.fan (2,4,8) 7
def clause : Clause := [(rel.index facts false).getD []]
end C44

namespace C45
def rel : Relation := Relation.six 0 7 2 3 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C45

namespace C46
def rel : Relation := Relation.six 3 1 0 2 6 7
def clause : Clause := [(rel.index facts false).getD []]
end C46

namespace C47
def rel : Relation := Relation.affine (0,2,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C47

namespace C48
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.six 3 4 0 2 7 8
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.affine (4,6,7,8)
def clause : Clause := [(rel.index facts false).getD []]
end C51

namespace C52
def rel : Relation := Relation.affine (2,4,7,8)
def clause : Clause := [(rel.index facts true).getD []]
end C52

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel false (by decide) (by decide +kernel),
    equation_clause hs C1.rel false (by decide) (by decide +kernel),
    equation_clause hs C2.rel false (by decide) (by decide +kernel),
    equation_clause hs C3.rel true (by decide) (by decide +kernel),
    equation_clause hs C4.rel false (by decide) (by decide +kernel),
    equation_clause hs C5.rel true (by decide) (by decide +kernel),
    equation_clause hs C6.rel true (by decide) (by decide +kernel),
    equation_clause hs C7.rel false (by decide) (by decide +kernel),
    equation_clause hs C8.rel true (by decide) (by decide +kernel),
    equation_clause hs C9.rel false (by decide) (by decide +kernel),
    equation_clause hs C10.rel true (by decide) (by decide +kernel),
    equation_clause hs C11.rel true (by decide) (by decide +kernel),
    equation_clause hs C12.rel true (by decide) (by decide +kernel),
    equation_clause hs C13.rel true (by decide) (by decide +kernel),
    equation_clause hs C14.rel true (by decide) (by decide +kernel),
    equation_clause hs C15.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (0,2,3,8,7) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C17.terms (by simpa [C17.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C18.terms (by
      have h := p.upper_area.1
      norm_num [C18.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C19.terms (by
      have h := p.upper_area.2
      norm_num [C19.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    equation_clause hs C20.rel true (by decide) (by decide +kernel),
    equation_clause hs C21.rel true (by decide) (by decide +kernel),
    equation_clause hs C22.rel true (by decide) (by decide +kernel),
    equation_clause hs C23.rel true (by decide) (by decide +kernel),
    equation_clause hs C24.rel true (by decide) (by decide +kernel),
    equation_clause hs C25.rel false (by decide) (by decide +kernel),
    equation_clause hs C26.rel true (by decide) (by decide +kernel),
    equation_clause hs C27.rel false (by decide) (by decide +kernel),
    equation_clause hs C28.rel false (by decide) (by decide +kernel),
    equation_clause hs C29.rel true (by decide) (by decide +kernel),
    equation_clause hs C30.rel false (by decide) (by decide +kernel),
    equation_clause hs C31.rel true (by decide) (by decide +kernel),
    equation_clause hs C32.rel false (by decide) (by decide +kernel),
    equation_clause hs C33.rel false (by decide) (by decide +kernel),
    equation_clause hs C34.rel false (by decide) (by decide +kernel),
    equation_clause hs C35.rel false (by decide) (by decide +kernel),
    equation_clause hs C36.rel true (by decide) (by decide +kernel),
    equation_clause hs C37.rel true (by decide) (by decide +kernel),
    equation_clause hs C38.rel false (by decide) (by decide +kernel),
    equation_clause hs C39.rel false (by decide) (by decide +kernel),
    equation_clause hs C40.rel true (by decide) (by decide +kernel),
    equation_clause hs C41.rel false (by decide) (by decide +kernel),
    equation_clause hs C42.rel true (by decide) (by decide +kernel),
    equation_clause hs C43.rel true (by decide) (by decide +kernel),
    equation_clause hs C44.rel false (by decide) (by decide +kernel),
    equation_clause hs C45.rel true (by decide) (by decide +kernel),
    equation_clause hs C46.rel false (by decide) (by decide +kernel),
    equation_clause hs C47.rel false (by decide) (by decide +kernel),
    equation_clause hs C48.rel true (by decide) (by decide +kernel),
    equation_clause hs C49.rel true (by decide) (by decide +kernel),
    equation_clause hs C50.rel true (by decide) (by decide +kernel),
    equation_clause hs C51.rel false (by decide) (by decide +kernel),
    equation_clause hs C52.rel true (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [6, 37, 13], ⟨areaIndex (0,4,6), false, (380989/1000000)⟩⟩, ⟨.polynomial 1, [7, 37, 13], ⟨areaIndex (0,4,7), false, (380989/1000000)⟩⟩, ⟨.polynomial 2, [52, 44, 50, 48, 10], ⟨areaIndex (0,3,1), true, (106073/1000000)⟩⟩, ⟨.polynomial 3, [53, 44, 52, 47, 10], ⟨areaIndex (0,2,8), true, (107811/1000000)⟩⟩, ⟨.polynomial 4, [50, 24, 1, 30, 5], ⟨areaIndex (0,3,6), true, (107401/1000000)⟩⟩, ⟨.polynomial 5, [54, 30, 51, 37, 10], ⟨areaIndex (0,4,7), true, (68553/500000)⟩⟩, ⟨.polynomial 6, [40, 31, 38, 33, 11], ⟨areaIndex (4,1,7), true, (157597/1000000)⟩⟩, ⟨.polynomial 7, [4, 22, 46, 34, 7], ⟨areaIndex (0,4,1), true, (21567/200000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (0,4,1), true, (21567/200000)⟩, ⟨areaIndex (4,1,7), true, (157597/1000000)⟩, ⟨areaIndex (0,4,7), true, (68553/500000)⟩, ⟨areaIndex (0,3,6), true, (107401/1000000)⟩, ⟨areaIndex (0,2,8), true, (107811/1000000)⟩, ⟨areaIndex (0,3,1), true, (106073/1000000)⟩, ⟨areaIndex (0,4,7), false, (380989/1000000)⟩, ⟨areaIndex (0,4,6), false, (380989/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [3, 22, 46, 34, 7], ⟨areaIndex (3,6,7), true, (94321/1000000)⟩⟩, ⟨.polynomial 9, [56, 34, 54, 41, 7], ⟨areaIndex (2,3,7), true, (8513/62500)⟩⟩, ⟨.polynomial 10, [6, 34, 51, 45, 12], ⟨areaIndex (0,3,8), true, (14123/125000)⟩⟩, ⟨.polynomial 11, [38, 49, 3, 2, 8, 25, 18], ⟨areaIndex (1,6,7), true, (3149/31250)⟩⟩, ⟨.polynomial 12, [19, 6, 37], ⟨areaIndex (0,3,7), false, (76153/125000)⟩⟩, ⟨.polynomial 13, [7, 19, 25], ⟨areaIndex (0,7,8), false, (522883/1000000)⟩⟩, ⟨.polynomial 14, [4, 46, 39], ⟨areaIndex (2,3,4), true, (10069/31250)⟩⟩, ⟨.polynomial 15, [40, 6, 29], ⟨areaIndex (3,4,6), true, (280321/1000000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (3,4,6), true, (280321/1000000)⟩, ⟨areaIndex (2,3,4), true, (10069/31250)⟩, ⟨areaIndex (0,7,8), false, (522883/1000000)⟩, ⟨areaIndex (0,3,7), false, (76153/125000)⟩, ⟨areaIndex (1,6,7), true, (3149/31250)⟩, ⟨areaIndex (0,3,8), true, (14123/125000)⟩, ⟨areaIndex (2,3,7), true, (8513/62500)⟩, ⟨areaIndex (3,6,7), true, (94321/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [63, 2], ⟨areaIndex (0,2,8), true, (27279/200000)⟩⟩, ⟨.polynomial 17, [2], ⟨areaIndex (2,3,1), true, (10069/31250)⟩⟩, ⟨.polynomial 18, [45], ⟨areaIndex (4,5,1), false, (153/500)⟩⟩, ⟨.polynomial 19, [47], ⟨areaIndex (3,5,1), false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,4, true⟩, [7, 11, 58, 15, 66, 14], ⟨areaIndex (0,4,6), true, (130111/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [8, 12, 59, 16, 64, 49, 38], ⟨areaIndex (4,5,6), true, (13187/100000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,1, false⟩, [9, 13, 60, 17, 14, 49, 15], ⟨areaIndex (4,1,6), true, (206087/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,8, false⟩, [29, 36, 60, 2, 29], ⟨areaIndex (4,6,8), false, (264939/500000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (4,6,8), false, (264939/500000)⟩, ⟨areaIndex (4,1,6), true, (206087/1000000)⟩, ⟨areaIndex (4,5,6), true, (13187/100000)⟩, ⟨areaIndex (0,4,6), true, (130111/1000000)⟩, ⟨areaIndex (3,5,1), false, (721/1000)⟩, ⟨areaIndex (4,5,1), false, (153/500)⟩, ⟨areaIndex (2,3,1), true, (10069/31250)⟩, ⟨areaIndex (0,2,8), true, (27279/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [30, 36, 60, 18, 74, 9, 59], ⟨areaIndex (2,3,7), true, (177927/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,4, true⟩, [11, 35, 62, 63, 19, 66], ⟨areaIndex (0,4,6), true, (7391/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,2, true⟩, [31, 51, 58, 1, 35, 34], ⟨areaIndex (0,2,7), false, (111323/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,3, true⟩, [32, 52, 59, 2, 77, 34], ⟨areaIndex (0,3,7), false, (589683/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,8, true⟩, [33, 53, 60, 3, 11, 17, 34], ⟨areaIndex (0,7,8), false, (505639/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 3,1, false⟩, [34, 54, 61, 4, 11, 30], ⟨areaIndex (3,1,7), false, (146019/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,3, false⟩, [31, 7, 50, 14, 76, 27], ⟨areaIndex (0,3,6), true, (2689/25000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [1, 19, 22, 51, 81, 79, 78], ⟨areaIndex (0,2,6), true, (15327/125000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (0,2,6), true, (15327/125000)⟩, ⟨areaIndex (0,3,6), true, (2689/25000)⟩, ⟨areaIndex (3,1,7), false, (146019/250000)⟩, ⟨areaIndex (0,7,8), false, (505639/1000000)⟩, ⟨areaIndex (0,3,7), false, (589683/1000000)⟩, ⟨areaIndex (0,2,7), false, (111323/200000)⟩, ⟨areaIndex (0,4,6), true, (7391/50000)⟩, ⟨areaIndex (2,3,7), true, (177927/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(4,6,8), 7, 0,4, true⟩, [8, 42, 44, 46, 6, 73], ⟨areaIndex (0,4,7), true, (147749/1000000)⟩⟩, ⟨.polynomial 20, [1, 7, 66], ⟨areaIndex (0,2,4), true, (90859/250000)⟩⟩, ⟨.polynomial 21, [2, 72, 63], ⟨areaIndex (0,2,7), true, (38577/125000)⟩⟩, ⟨.polynomial 22, [4, 73, 26], ⟨areaIndex (0,3,7), true, (294881/1000000)⟩⟩, ⟨.polynomial 0, [42, 10, 73], ⟨areaIndex (4,6,8), false, (512169/1000000)⟩⟩, ⟨.polynomial 23, [12, 69, 62], ⟨areaIndex (2,3,4), true, (363927/1000000)⟩⟩, ⟨.polynomial 24, [71, 69, 16], ⟨areaIndex (2,4,5), true, (31787/100000)⟩⟩, ⟨.polynomial 2, [89, 31, 87, 85, 47], ⟨areaIndex (0,3,1), true, (108073/1000000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (0,3,1), true, (108073/1000000)⟩, ⟨areaIndex (2,4,5), true, (31787/100000)⟩, ⟨areaIndex (2,3,4), true, (363927/1000000)⟩, ⟨areaIndex (4,6,8), false, (512169/1000000)⟩, ⟨areaIndex (0,3,7), true, (294881/1000000)⟩, ⟨areaIndex (0,2,7), true, (38577/125000)⟩, ⟨areaIndex (0,2,4), true, (90859/250000)⟩, ⟨areaIndex (0,4,7), true, (147749/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 25, [88, 81, 23, 32, 48], ⟨areaIndex (0,1,8), true, (22971/200000)⟩⟩, ⟨.polynomial 26, [8, 78, 82, 79, 12], ⟨areaIndex (0,4,6), true, (154819/1000000)⟩⟩, ⟨.polynomial 4, [88, 62, 2, 26, 43], ⟨areaIndex (0,3,6), true, (541/5000)⟩⟩, ⟨.polynomial 27, [5, 63, 25, 27, 44], ⟨areaIndex (2,3,6), true, (141663/1000000)⟩⟩, ⟨.polynomial 5, [10, 69, 90, 76, 49], ⟨areaIndex (0,4,7), true, (37251/250000)⟩⟩, ⟨.polynomial 28, [11, 69, 86, 7, 52], ⟨areaIndex (2,4,8), true, (170591/500000)⟩⟩, ⟨.polynomial 29, [1, 70, 87, 71, 53], ⟨areaIndex (4,7,8), true, (93407/1000000)⟩⟩, ⟨.polynomial 30, [5, 0, 88, 61, 10], ⟨areaIndex (0,4,7), true, (38563/250000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (0,4,7), true, (38563/250000)⟩, ⟨areaIndex (4,7,8), true, (93407/1000000)⟩, ⟨areaIndex (2,4,8), true, (170591/500000)⟩, ⟨areaIndex (0,4,7), true, (37251/250000)⟩, ⟨areaIndex (2,3,6), true, (141663/1000000)⟩, ⟨areaIndex (0,3,6), true, (541/5000)⟩, ⟨areaIndex (0,4,6), true, (154819/1000000)⟩, ⟨areaIndex (0,1,8), true, (22971/200000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 31, [76, 59, 71, 64, 29], ⟨areaIndex (3,5,9), true, (213783/1000000)⟩⟩, ⟨.polynomial 32, [97, 76, 41, 31, 52], ⟨areaIndex (0,3,1), true, (113277/1000000)⟩⟩, ⟨.polynomial 33, [0, 68, 90, 77, 30], ⟨areaIndex (0,4,1), true, (108921/1000000)⟩⟩, ⟨.polynomial 34, [33, 66, 81, 78, 54], ⟨areaIndex (3,1,9), true, (6739/62500)⟩⟩, ⟨.polynomial 35, [79, 63, 0, 70, 32], ⟨areaIndex (4,1,9), true, (107987/1000000)⟩⟩, ⟨.polynomial 36, [10, 85, 91, 15, 17, 86, 61], ⟨areaIndex (3,6,7), true, (103379/1000000)⟩⟩, ⟨.polynomial 37, [92, 8, 90, 87, 91, 86, 62], ⟨areaIndex (6,7,8), true, (24031/250000)⟩⟩, ⟨.polynomial 11, [82, 93, 4, 1, 5, 69, 62], ⟨areaIndex (1,6,7), true, (6429/62500)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (1,6,7), true, (6429/62500)⟩, ⟨areaIndex (6,7,8), true, (24031/250000)⟩, ⟨areaIndex (3,6,7), true, (103379/1000000)⟩, ⟨areaIndex (4,1,9), true, (107987/1000000)⟩, ⟨areaIndex (3,1,9), true, (6739/62500)⟩, ⟨areaIndex (0,4,1), true, (108921/1000000)⟩, ⟨areaIndex (0,3,1), true, (113277/1000000)⟩, ⟨areaIndex (3,5,9), true, (213783/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 38, [106, 9, 18, 92, 22, 75, 63], ⟨areaIndex (2,7,8), true, (171591/1000000)⟩⟩, ⟨.polynomial 39, [14, 95, 3], ⟨areaIndex (0,3,7), true, (304579/1000000)⟩⟩, ⟨.polynomial 40, [16, 64, 95], ⟨areaIndex (4,6,8), false, (50517/100000)⟩⟩, ⟨.polynomial 41, [97, 96, 4], ⟨areaIndex (0,7,8), true, (70531/250000)⟩⟩, ⟨.polynomial 15, [85, 6, 74], ⟨areaIndex (3,4,6), true, (289379/1000000)⟩⟩, ⟨.polynomial 17, [23], ⟨areaIndex (2,3,1), true, (363927/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,5, false⟩, [35, 91, 100, 30, 105, 23, 79], ⟨areaIndex (4,5,6), true, (70939/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 4,8, true⟩, [70, 88, 15, 5, 104, 87], ⟨areaIndex (4,7,8), true, (23497/250000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (4,7,8), true, (23497/250000)⟩, ⟨areaIndex (4,5,6), true, (70939/500000)⟩, ⟨areaIndex (2,3,1), true, (363927/1000000)⟩, ⟨areaIndex (3,4,6), true, (289379/1000000)⟩, ⟨areaIndex (0,7,8), true, (70531/250000)⟩, ⟨areaIndex (4,6,8), false, (50517/100000)⟩, ⟨areaIndex (0,3,7), true, (304579/1000000)⟩, ⟨areaIndex (2,7,8), true, (171591/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 4,1, false⟩, [36, 10, 102, 21, 13, 91, 57], ⟨areaIndex (4,1,6), true, (105063/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 0,8, true⟩, [71, 1, 5, 17, 71], ⟨areaIndex (0,7,8), false, (504749/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [72, 2, 6, 18, 116, 28, 101], ⟨areaIndex (2,3,7), true, (48627/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,4, true⟩, [1, 12, 104, 105, 19, 108], ⟨areaIndex (0,4,6), true, (15629/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 3,1, false⟩, [73, 93, 100, 1, 6, 69], ⟨areaIndex (3,1,7), false, (578197/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [73, 91, 100, 25, 117, 19, 109], ⟨areaIndex (0,1,6), true, (5969/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,3, false⟩, [71, 5, 90, 9, 116, 20], ⟨areaIndex (0,3,6), true, (22207/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [72, 6, 91, 10, 9, 105], ⟨areaIndex (2,1,6), true, (66139/500000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (2,1,6), true, (66139/500000)⟩, ⟨areaIndex (0,3,6), true, (22207/200000)⟩, ⟨areaIndex (0,1,6), true, (5969/62500)⟩, ⟨areaIndex (3,1,7), false, (578197/1000000)⟩, ⟨areaIndex (0,4,6), true, (15629/100000)⟩, ⟨areaIndex (2,3,7), true, (48627/250000)⟩, ⟨areaIndex (0,7,8), false, (504749/1000000)⟩, ⟨areaIndex (4,1,6), true, (105063/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [3, 16, 18, 92, 122, 120, 37], ⟨areaIndex (0,2,6), true, (399/3125)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,4, true⟩, [14, 18, 9, 87, 5, 114], ⟨areaIndex (0,4,7), true, (156841/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,1, true⟩, [15, 19, 10, 88, 23, 4, 33], ⟨areaIndex (0,1,7), true, (101619/1000000)⟩⟩, ⟨.polynomial 20, [2, 7, 108], ⟨areaIndex (0,2,4), true, (37697/100000)⟩⟩, ⟨.polynomial 21, [3, 114, 105], ⟨areaIndex (0,2,7), true, (3921/12500)⟩⟩, ⟨.polynomial 42, [84, 3, 102], ⟨areaIndex (0,3,7), false, (589489/1000000)⟩⟩, ⟨.polynomial 22, [7, 116, 24], ⟨areaIndex (0,3,7), true, (153707/500000)⟩⟩, ⟨.polynomial 0, [85, 11, 116], ⟨areaIndex (4,6,8), false, (503699/1000000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (4,6,8), false, (503699/1000000)⟩, ⟨areaIndex (0,3,7), true, (153707/500000)⟩, ⟨areaIndex (0,3,7), false, (589489/1000000)⟩, ⟨areaIndex (0,2,7), true, (3921/12500)⟩, ⟨areaIndex (0,2,4), true, (37697/100000)⟩, ⟨areaIndex (0,1,7), true, (101619/1000000)⟩, ⟨areaIndex (0,4,7), true, (156841/1000000)⟩, ⟨areaIndex (0,2,6), true, (399/3125)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 1, [86, 6, 16], ⟨areaIndex (0,7,8), false, (6277/12500)⟩⟩, ⟨.polynomial 23, [14, 113, 106], ⟨areaIndex (2,3,4), true, (95127/250000)⟩⟩, ⟨.polynomial 24, [115, 113, 19], ⟨areaIndex (2,4,5), true, (163939/500000)⟩⟩, ⟨.polynomial 43, [116, 11, 18], ⟨areaIndex (2,4,1), true, (108851/250000)⟩⟩, ⟨.polynomial 44, [116, 27, 20], ⟨areaIndex (2,4,8), true, (358579/1000000)⟩⟩, ⟨.polynomial 26, [11, 122, 126, 123, 4], ⟨areaIndex (0,4,6), true, (6303/40000)⟩⟩, ⟨.polynomial 27, [4, 106, 24, 25, 87], ⟨areaIndex (2,3,6), true, (6421/40000)⟩⟩, ⟨.polynomial 29, [13, 111, 128, 112, 94], ⟨areaIndex (4,7,8), true, (3771/40000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (4,7,8), true, (3771/40000)⟩, ⟨areaIndex (2,3,6), true, (6421/40000)⟩, ⟨areaIndex (0,4,6), true, (6303/40000)⟩, ⟨areaIndex (2,4,8), true, (358579/1000000)⟩, ⟨areaIndex (2,4,1), true, (108851/250000)⟩, ⟨areaIndex (2,4,5), true, (163939/500000)⟩, ⟨areaIndex (2,3,4), true, (95127/250000)⟩, ⟨areaIndex (0,7,8), false, (6277/12500)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 30, [2, 0, 129, 102, 8], ⟨areaIndex (0,4,7), true, (39407/250000)⟩⟩, ⟨.polynomial 6, [5, 114, 121, 116, 94], ⟨areaIndex (4,1,7), true, (31829/200000)⟩⟩, ⟨.polynomial 32, [138, 117, 39, 28, 93], ⟨areaIndex (0,3,1), true, (118861/1000000)⟩⟩, ⟨.polynomial 7, [0, 38, 130, 118, 91], ⟨areaIndex (0,4,1), true, (112141/1000000)⟩⟩, ⟨.polynomial 34, [30, 39, 122, 119, 95], ⟨areaIndex (3,1,9), true, (118473/1000000)⟩⟩, ⟨.polynomial 35, [120, 104, 0, 111, 73], ⟨areaIndex (4,1,9), true, (109811/1000000)⟩⟩, ⟨.polynomial 45, [32, 132, 114, 17, 7, 19, 16], ⟨areaIndex (2,1,6), true, (134573/1000000)⟩⟩, ⟨.polynomial 36, [24, 127, 133, 13, 16, 128, 103], ⟨areaIndex (3,6,7), true, (21537/200000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (3,6,7), true, (21537/200000)⟩, ⟨areaIndex (2,1,6), true, (134573/1000000)⟩, ⟨areaIndex (4,1,9), true, (109811/1000000)⟩, ⟨areaIndex (3,1,9), true, (118473/1000000)⟩, ⟨areaIndex (0,4,1), true, (112141/1000000)⟩, ⟨areaIndex (0,3,1), true, (118861/1000000)⟩, ⟨areaIndex (4,1,7), true, (31829/200000)⟩, ⟨areaIndex (0,4,7), true, (39407/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 37, [134, 11, 36, 129, 133, 128, 104], ⟨areaIndex (6,7,8), true, (9889/100000)⟩⟩, ⟨.polynomial 46, [126, 6, 135, 35, 20, 117, 28], ⟨areaIndex (0,2,6), true, (128107/1000000)⟩⟩, ⟨.polynomial 11, [125, 136, 6, 2, 7, 112, 105], ⟨areaIndex (1,6,7), true, (52227/500000)⟩⟩, ⟨.polynomial 38, [149, 11, 17, 39, 23, 118, 106], ⟨areaIndex (2,7,8), true, (36023/200000)⟩⟩, ⟨.polynomial 47, [2, 138, 129], ⟨areaIndex (0,2,7), true, (314107/1000000)⟩⟩, ⟨.polynomial 12, [108, 12, 126], ⟨areaIndex (0,3,7), false, (294351/500000)⟩⟩, ⟨.polynomial 39, [31, 140, 6], ⟨areaIndex (0,3,7), true, (7793/25000)⟩⟩, ⟨.polynomial 40, [17, 109, 140], ⟨areaIndex (4,6,8), false, (251207/500000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (4,6,8), false, (251207/500000)⟩, ⟨areaIndex (0,3,7), true, (7793/25000)⟩, ⟨areaIndex (0,3,7), false, (294351/500000)⟩, ⟨areaIndex (0,2,7), true, (314107/1000000)⟩, ⟨areaIndex (2,7,8), true, (36023/200000)⟩, ⟨areaIndex (1,6,7), true, (52227/500000)⟩, ⟨areaIndex (0,2,6), true, (128107/1000000)⟩, ⟨areaIndex (6,7,8), true, (9889/100000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 13, [15, 110, 16], ⟨areaIndex (0,7,8), false, (250543/500000)⟩⟩, ⟨.polynomial 41, [143, 142, 8], ⟨areaIndex (0,7,8), true, (28489/100000)⟩⟩, ⟨.polynomial 48, [139, 11, 41], ⟨areaIndex (2,4,1), true, (437699/1000000)⟩⟩, ⟨.polynomial 15, [132, 11, 121], ⟨areaIndex (3,4,6), true, (58737/200000)⟩⟩, ⟨.polynomial 16, [7, 3], ⟨areaIndex (0,2,8), true, (160251/1000000)⟩⟩, ⟨.polynomial 17, [27], ⟨areaIndex (2,3,1), true, (95127/250000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,5, false⟩, [83, 139, 148, 12, 153, 27, 127], ⟨areaIndex (4,5,6), true, (2871/20000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 4,8, true⟩, [118, 136, 22, 8, 152, 135], ⟨areaIndex (4,7,8), true, (47181/500000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (4,7,8), true, (47181/500000)⟩, ⟨areaIndex (4,5,6), true, (2871/20000)⟩, ⟨areaIndex (2,3,1), true, (95127/250000)⟩, ⟨areaIndex (0,2,8), true, (160251/1000000)⟩, ⟨areaIndex (3,4,6), true, (58737/200000)⟩, ⟨areaIndex (2,4,1), true, (437699/1000000)⟩, ⟨areaIndex (0,7,8), true, (28489/100000)⟩, ⟨areaIndex (0,7,8), false, (250543/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 4,1, false⟩, [10, 16, 150, 41, 20, 139, 22], ⟨areaIndex (4,1,6), true, (8517/40000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 0,8, true⟩, [119, 1, 7, 24, 119], ⟨areaIndex (0,7,8), false, (500999/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [120, 2, 8, 25, 164, 32, 149], ⟨areaIndex (2,3,7), true, (201777/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,4, true⟩, [1, 18, 152, 153, 26, 156], ⟨areaIndex (0,4,6), true, (79043/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 3,1, false⟩, [121, 141, 148, 1, 6, 117], ⟨areaIndex (3,1,7), false, (575861/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,3, false⟩, [118, 4, 137, 9, 163, 26], ⟨areaIndex (0,3,6), true, (113463/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [119, 5, 138, 10, 8, 11], ⟨areaIndex (2,1,6), true, (138877/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,2, false⟩, [2, 20, 23, 139, 169, 167, 18], ⟨areaIndex (0,2,6), true, (32177/250000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (0,2,6), true, (32177/250000)⟩, ⟨areaIndex (2,1,6), true, (138877/1000000)⟩, ⟨areaIndex (0,3,6), true, (113463/1000000)⟩, ⟨areaIndex (3,1,7), false, (575861/1000000)⟩, ⟨areaIndex (0,4,6), true, (79043/500000)⟩, ⟨areaIndex (2,3,7), true, (201777/1000000)⟩, ⟨areaIndex (0,7,8), false, (500999/1000000)⟩, ⟨areaIndex (4,1,6), true, (8517/40000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(4,6,8), 7, 0,4, true⟩, [16, 23, 8, 134, 4, 161], ⟨areaIndex (0,4,7), true, (31631/200000)⟩⟩, ⟨.polynomial 21, [1, 159, 150], ⟨areaIndex (0,2,7), true, (78677/250000)⟩⟩, ⟨.polynomial 22, [4, 160, 26], ⟨areaIndex (0,3,7), true, (78537/250000)⟩⟩, ⟨.polynomial 0, [129, 7, 160], ⟨areaIndex (4,6,8), false, (501903/1000000)⟩⟩, ⟨.polynomial 1, [130, 3, 12], ⟨areaIndex (0,7,8), false, (62559/125000)⟩⟩, ⟨.polynomial 23, [10, 157, 150], ⟨areaIndex (2,3,4), true, (387777/1000000)⟩⟩, ⟨.polynomial 24, [159, 157, 15], ⟨areaIndex (2,4,5), true, (6591/20000)⟩⟩, ⟨.polynomial 43, [160, 8, 14], ⟨areaIndex (2,4,1), true, (222401/500000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (2,4,1), true, (222401/500000)⟩, ⟨areaIndex (2,4,5), true, (6591/20000)⟩, ⟨areaIndex (2,3,4), true, (387777/1000000)⟩, ⟨areaIndex (0,7,8), false, (62559/125000)⟩, ⟨areaIndex (4,6,8), false, (501903/1000000)⟩, ⟨areaIndex (0,3,7), true, (78537/250000)⟩, ⟨areaIndex (0,2,7), true, (78677/250000)⟩, ⟨areaIndex (0,4,7), true, (31631/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 44, [160, 28, 16], ⟨areaIndex (2,4,8), true, (367477/1000000)⟩⟩, ⟨.polynomial 26, [8, 166, 170, 167, 4], ⟨areaIndex (0,4,6), true, (158351/1000000)⟩⟩, ⟨.polynomial 29, [9, 154, 171, 155, 137], ⟨areaIndex (4,7,8), true, (94421/1000000)⟩⟩, ⟨.polynomial 30, [1, 0, 172, 145, 7], ⟨areaIndex (0,4,7), true, (9899/62500)⟩⟩, ⟨.polynomial 6, [4, 157, 164, 159, 137], ⟨areaIndex (4,1,7), true, (16047/100000)⟩⟩, ⟨.polynomial 32, [181, 160, 41, 23, 136], ⟨areaIndex (0,3,1), true, (122319/1000000)⟩⟩, ⟨.polynomial 7, [0, 40, 173, 161, 134], ⟨areaIndex (0,4,1), true, (22601/200000)⟩⟩, ⟨.polynomial 49, [25, 22, 7, 155, 136], ⟨areaIndex (2,1,6), true, (139631/1000000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (2,1,6), true, (139631/1000000)⟩, ⟨areaIndex (0,4,1), true, (22601/200000)⟩, ⟨areaIndex (0,3,1), true, (122319/1000000)⟩, ⟨areaIndex (4,1,7), true, (16047/100000)⟩, ⟨areaIndex (0,4,7), true, (9899/62500)⟩, ⟨areaIndex (4,7,8), true, (94421/1000000)⟩, ⟨areaIndex (0,4,6), true, (158351/1000000)⟩, ⟨areaIndex (2,4,8), true, (367477/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 34, [26, 42, 166, 163, 139], ⟨areaIndex (3,1,9), true, (30327/250000)⟩⟩, ⟨.polynomial 35, [164, 148, 0, 155, 117], ⟨areaIndex (4,1,9), true, (110297/1000000)⟩⟩, ⟨.polynomial 36, [20, 170, 176, 12, 15, 171, 146], ⟨areaIndex (3,6,7), true, (1099/10000)⟩⟩, ⟨.polynomial 37, [177, 10, 33, 172, 176, 171, 147], ⟨areaIndex (6,7,8), true, (50231/500000)⟩⟩, ⟨.polynomial 50, [18, 164, 34, 14, 31, 165, 147], ⟨areaIndex (2,7,8), true, (23031/125000)⟩⟩, ⟨.polynomial 46, [170, 7, 179, 31, 19, 161, 24], ⟨areaIndex (0,2,6), true, (132029/1000000)⟩⟩, ⟨.polynomial 47, [0, 180, 171], ⟨areaIndex (0,2,7), true, (318029/1000000)⟩⟩, ⟨.polynomial 12, [150, 11, 168], ⟨areaIndex (0,3,7), false, (293973/500000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (0,3,7), false, (293973/500000)⟩, ⟨areaIndex (0,2,7), true, (318029/1000000)⟩, ⟨areaIndex (0,2,6), true, (132029/1000000)⟩, ⟨areaIndex (2,7,8), true, (23031/125000)⟩, ⟨areaIndex (6,7,8), true, (50231/500000)⟩, ⟨areaIndex (3,6,7), true, (1099/10000)⟩, ⟨areaIndex (4,1,9), true, (110297/1000000)⟩, ⟨areaIndex (3,1,9), true, (30327/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 39, [26, 182, 5], ⟨areaIndex (0,3,7), true, (316363/1000000)⟩⟩, ⟨.polynomial 40, [15, 151, 182], ⟨areaIndex (4,6,8), false, (250819/500000)⟩⟩, ⟨.polynomial 13, [14, 152, 15], ⟨areaIndex (0,7,8), false, (62523/125000)⟩⟩, ⟨.polynomial 41, [185, 184, 7], ⟨areaIndex (0,7,8), true, (143231/500000)⟩⟩, ⟨.polynomial 48, [181, 12, 35], ⟨areaIndex (2,4,1), true, (111389/250000)⟩⟩, ⟨.polynomial 15, [174, 10, 163], ⟨areaIndex (3,4,6), true, (2959/10000)⟩⟩, ⟨.polynomial 16, [7, 3], ⟨areaIndex (0,2,8), true, (40633/250000)⟩⟩, ⟨.polynomial 17, [25], ⟨areaIndex (2,3,1), true, (387777/1000000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (2,3,1), true, (387777/1000000)⟩, ⟨areaIndex (0,2,8), true, (40633/250000)⟩, ⟨areaIndex (3,4,6), true, (2959/10000)⟩, ⟨areaIndex (2,4,1), true, (111389/250000)⟩, ⟨areaIndex (0,7,8), true, (143231/500000)⟩, ⟨areaIndex (0,7,8), false, (62523/125000)⟩, ⟨areaIndex (4,6,8), false, (250819/500000)⟩, ⟨areaIndex (0,3,7), true, (316363/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,2,7), 6, 4,5, false⟩, [125, 181, 190, 10, 195, 25, 169], ⟨areaIndex (4,5,6), true, (143829/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 4,8, true⟩, [160, 178, 21, 8, 194, 177], ⟨areaIndex (4,7,8), true, (47223/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,1, false⟩, [10, 15, 192, 36, 19, 181, 21], ⟨areaIndex (4,1,6), true, (42813/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 0,8, true⟩, [161, 1, 7, 23, 161], ⟨areaIndex (0,7,8), false, (500159/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [162, 2, 8, 24, 206, 30, 191], ⟨areaIndex (2,3,7), true, (205143/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,4, true⟩, [1, 17, 194, 195, 25, 198], ⟨areaIndex (0,4,6), true, (158493/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 3,1, false⟩, [163, 183, 190, 1, 6, 159], ⟨areaIndex (3,1,7), false, (143709/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,3, false⟩, [160, 4, 179, 9, 205, 25], ⟨areaIndex (0,3,6), true, (11493/100000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (0,3,6), true, (11493/100000)⟩, ⟨areaIndex (3,1,7), false, (143709/250000)⟩, ⟨areaIndex (0,4,6), true, (158493/1000000)⟩, ⟨areaIndex (2,3,7), true, (205143/1000000)⟩, ⟨areaIndex (0,7,8), false, (500159/1000000)⟩, ⟨areaIndex (4,1,6), true, (42813/200000)⟩, ⟨areaIndex (4,7,8), true, (47223/500000)⟩, ⟨areaIndex (4,5,6), true, (143829/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [161, 5, 180, 10, 8, 11], ⟨areaIndex (2,1,6), true, (141981/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,4, true⟩, [15, 21, 7, 175, 3, 202], ⟨areaIndex (0,4,7), true, (79251/500000)⟩⟩, ⟨.polynomial 22, [2, 200, 23], ⟨areaIndex (0,3,7), true, (31783/100000)⟩⟩, ⟨.polynomial 0, [169, 5, 200], ⟨areaIndex (4,6,8), false, (62687/125000)⟩⟩, ⟨.polynomial 1, [170, 2, 10], ⟨areaIndex (0,7,8), false, (500041/1000000)⟩⟩, ⟨.polynomial 23, [8, 197, 190], ⟨areaIndex (2,3,4), true, (391143/1000000)⟩⟩, ⟨.polynomial 24, [199, 197, 13], ⟨areaIndex (2,4,5), true, (329829/1000000)⟩⟩, ⟨.polynomial 43, [200, 6, 12], ⟨areaIndex (2,4,1), true, (224523/500000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (2,4,1), true, (224523/500000)⟩, ⟨areaIndex (2,4,5), true, (329829/1000000)⟩, ⟨areaIndex (2,3,4), true, (391143/1000000)⟩, ⟨areaIndex (0,7,8), false, (500041/1000000)⟩, ⟨areaIndex (4,6,8), false, (62687/125000)⟩, ⟨areaIndex (0,3,7), true, (31783/100000)⟩, ⟨areaIndex (0,4,7), true, (79251/500000)⟩, ⟨areaIndex (2,1,6), true, (141981/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 44, [200, 27, 14], ⟨areaIndex (2,4,8), true, (185847/500000)⟩⟩, ⟨.polynomial 26, [7, 206, 210, 207, 4], ⟨areaIndex (0,4,6), true, (19819/125000)⟩⟩, ⟨.polynomial 27, [4, 190, 18, 20, 171], ⟨areaIndex (2,3,6), true, (172413/1000000)⟩⟩, ⟨.polynomial 29, [9, 195, 212, 196, 178], ⟨areaIndex (4,7,8), true, (94459/1000000)⟩⟩, ⟨.polynomial 30, [2, 0, 213, 186, 8], ⟨areaIndex (0,4,7), true, (79281/500000)⟩⟩, ⟨.polynomial 6, [5, 198, 205, 200, 178], ⟨areaIndex (4,1,7), true, (40267/250000)⟩⟩, ⟨.polynomial 32, [222, 201, 39, 22, 177], ⟨areaIndex (0,3,1), true, (7727/62500)⟩⟩, ⟨.polynomial 7, [0, 37, 214, 202, 175], ⟨areaIndex (0,4,1), true, (113301/1000000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (0,4,1), true, (113301/1000000)⟩, ⟨areaIndex (0,3,1), true, (7727/62500)⟩, ⟨areaIndex (4,1,7), true, (40267/250000)⟩, ⟨areaIndex (0,4,7), true, (79281/500000)⟩, ⟨areaIndex (4,7,8), true, (94459/1000000)⟩, ⟨areaIndex (2,3,6), true, (172413/1000000)⟩, ⟨areaIndex (0,4,6), true, (19819/125000)⟩, ⟨areaIndex (2,4,8), true, (185847/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 49, [24, 21, 8, 196, 177], ⟨areaIndex (2,1,6), true, (8897/62500)⟩⟩, ⟨.polynomial 34, [25, 39, 207, 204, 180], ⟨areaIndex (3,1,9), true, (122433/1000000)⟩⟩, ⟨.polynomial 35, [205, 189, 0, 196, 158], ⟨areaIndex (4,1,9), true, (110489/1000000)⟩⟩, ⟨.polynomial 36, [19, 211, 217, 13, 16, 212, 187], ⟨areaIndex (3,6,7), true, (111047/1000000)⟩⟩, ⟨.polynomial 37, [218, 11, 32, 213, 217, 212, 188], ⟨areaIndex (6,7,8), true, (50621/500000)⟩⟩, ⟨.polynomial 50, [38, 205, 33, 15, 30, 206, 188], ⟨areaIndex (2,7,8), true, (23343/125000)⟩⟩, ⟨.polynomial 46, [211, 7, 220, 30, 39, 202, 23], ⟨areaIndex (0,2,6), true, (13419/100000)⟩⟩, ⟨.polynomial 47, [0, 221, 212], ⟨areaIndex (0,2,7), true, (32019/100000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (0,2,7), true, (32019/100000)⟩, ⟨areaIndex (0,2,6), true, (13419/100000)⟩, ⟨areaIndex (2,7,8), true, (23343/125000)⟩, ⟨areaIndex (6,7,8), true, (50621/500000)⟩, ⟨areaIndex (3,6,7), true, (111047/1000000)⟩, ⟨areaIndex (4,1,9), true, (110489/1000000)⟩, ⟨areaIndex (3,1,9), true, (122433/1000000)⟩, ⟨areaIndex (2,1,6), true, (8897/62500)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 12, [191, 11, 209], ⟨areaIndex (0,3,7), false, (73471/125000)⟩⟩, ⟨.polynomial 39, [25, 223, 5], ⟨areaIndex (0,3,7), true, (318977/1000000)⟩⟩, ⟨.polynomial 40, [16, 192, 223], ⟨areaIndex (4,6,8), false, (501437/1000000)⟩⟩, ⟨.polynomial 13, [14, 193, 15], ⟨areaIndex (0,7,8), false, (7812/15625)⟩⟩, ⟨.polynomial 41, [226, 225, 7], ⟨areaIndex (0,7,8), true, (143621/500000)⟩⟩, ⟨.polynomial 48, [222, 12, 34], ⟨areaIndex (2,4,1), true, (449417/1000000)⟩⟩, ⟨.polynomial 15, [215, 10, 204], ⟨areaIndex (3,4,6), true, (297047/1000000)⟩⟩, ⟨.polynomial 51, [205, 19, 10], ⟨areaIndex (4,6,8), true, (288701/1000000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (4,6,8), true, (288701/1000000)⟩, ⟨areaIndex (3,4,6), true, (297047/1000000)⟩, ⟨areaIndex (2,4,1), true, (449417/1000000)⟩, ⟨areaIndex (0,7,8), true, (143621/500000)⟩, ⟨areaIndex (0,7,8), false, (7812/15625)⟩, ⟨areaIndex (4,6,8), false, (501437/1000000)⟩, ⟨areaIndex (0,3,7), true, (318977/1000000)⟩, ⟨areaIndex (0,3,7), false, (73471/125000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 16, [8, 4], ⟨areaIndex (0,2,8), true, (20463/125000)⟩⟩, ⟨.polynomial 17, [27], ⟨areaIndex (2,3,1), true, (391143/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,5, false⟩, [167, 223, 232, 11, 237, 27, 211], ⟨areaIndex (4,5,6), true, (35969/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 4,8, true⟩, [202, 220, 22, 9, 236, 219], ⟨areaIndex (4,7,8), true, (47233/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,1, false⟩, [11, 16, 234, 36, 20, 223, 22], ⟨areaIndex (4,1,6), true, (107261/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,4, true⟩, [203, 5, 234, 27, 204, 221], ⟨areaIndex (3,4,6), false, (539351/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 0,8, true⟩, [204, 2, 9, 25, 204], ⟨areaIndex (0,7,8), false, (499961/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [205, 3, 10, 26, 249, 33, 234], ⟨areaIndex (2,3,7), true, (51683/250000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (2,3,7), true, (51683/250000)⟩, ⟨areaIndex (0,7,8), false, (499961/1000000)⟩, ⟨areaIndex (3,4,6), false, (539351/1000000)⟩, ⟨areaIndex (4,1,6), true, (107261/500000)⟩, ⟨areaIndex (4,7,8), true, (47233/500000)⟩, ⟨areaIndex (4,5,6), true, (35969/250000)⟩, ⟨areaIndex (2,3,1), true, (391143/1000000)⟩, ⟨areaIndex (0,2,8), true, (20463/125000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 0,4, true⟩, [1, 19, 237, 238, 27, 241], ⟨areaIndex (0,4,6), true, (39647/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 3,1, false⟩, [206, 226, 233, 1, 7, 202], ⟨areaIndex (3,1,7), false, (287181/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [206, 224, 233, 31, 250, 27, 242], ⟨areaIndex (0,1,6), true, (96783/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,3, false⟩, [204, 6, 223, 12, 249, 28], ⟨areaIndex (0,3,6), true, (23107/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [205, 7, 224, 13, 10, 14], ⟨areaIndex (2,1,6), true, (143417/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,1, true⟩, [7, 219, 25, 230, 30, 29, 2], ⟨areaIndex (0,1,7), true, (104813/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,4, true⟩, [19, 25, 10, 220, 5, 247], ⟨areaIndex (0,4,7), true, (15859/100000)⟩⟩, ⟨.polynomial 42, [214, 0, 232], ⟨areaIndex (0,3,7), false, (29387/50000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (0,3,7), false, (29387/50000)⟩, ⟨areaIndex (0,4,7), true, (15859/100000)⟩, ⟨areaIndex (0,1,7), true, (104813/1000000)⟩, ⟨areaIndex (2,1,6), true, (143417/1000000)⟩, ⟨areaIndex (0,3,6), true, (23107/200000)⟩, ⟨areaIndex (0,1,6), true, (96783/1000000)⟩, ⟨areaIndex (3,1,7), false, (287181/500000)⟩, ⟨areaIndex (0,4,6), true, (39647/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 22, [4, 246, 28], ⟨areaIndex (0,3,7), true, (159791/500000)⟩⟩, ⟨.polynomial 0, [215, 8, 246], ⟨areaIndex (4,6,8), false, (501401/1000000)⟩⟩, ⟨.polynomial 1, [216, 3, 14], ⟨areaIndex (0,7,8), false, (499933/1000000)⟩⟩, ⟨.polynomial 23, [11, 243, 236], ⟨areaIndex (2,3,4), true, (98183/250000)⟩⟩, ⟨.polynomial 24, [245, 243, 17], ⟨areaIndex (2,4,5), true, (82469/250000)⟩⟩, ⟨.polynomial 43, [246, 8, 16], ⟨areaIndex (2,4,1), true, (450939/1000000)⟩⟩, ⟨.polynomial 44, [246, 32, 18], ⟨areaIndex (2,4,8), true, (37421/100000)⟩⟩, ⟨.polynomial 26, [8, 252, 256, 253, 4], ⟨areaIndex (0,4,6), true, (79301/500000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (0,4,6), true, (79301/500000)⟩, ⟨areaIndex (2,4,8), true, (37421/100000)⟩, ⟨areaIndex (2,4,1), true, (450939/1000000)⟩, ⟨areaIndex (2,4,5), true, (82469/250000)⟩, ⟨areaIndex (2,3,4), true, (98183/250000)⟩, ⟨areaIndex (0,7,8), false, (499933/1000000)⟩, ⟨areaIndex (4,6,8), false, (501401/1000000)⟩, ⟨areaIndex (0,3,7), true, (159791/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 27, [4, 236, 22, 25, 217], ⟨areaIndex (2,3,6), true, (17423/100000)⟩⟩, ⟨.polynomial 29, [10, 241, 258, 242, 224], ⟨areaIndex (4,7,8), true, (94469/1000000)⟩⟩, ⟨.polynomial 30, [2, 0, 259, 232, 8], ⟨areaIndex (0,4,7), true, (31721/200000)⟩⟩, ⟨.polynomial 6, [5, 244, 251, 246, 224], ⟨areaIndex (4,1,7), true, (80667/500000)⟩⟩, ⟨.polynomial 32, [268, 247, 44, 26, 223], ⟨areaIndex (0,3,1), true, (62099/500000)⟩⟩, ⟨.polynomial 7, [0, 42, 260, 248, 221], ⟨areaIndex (0,4,1), true, (56713/500000)⟩⟩, ⟨.polynomial 34, [28, 43, 252, 249, 225], ⟨areaIndex (3,1,9), true, (122943/1000000)⟩⟩, ⟨.polynomial 35, [250, 234, 0, 241, 203], ⟨areaIndex (4,1,9), true, (110577/1000000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (4,1,9), true, (110577/1000000)⟩, ⟨areaIndex (3,1,9), true, (122943/1000000)⟩, ⟨areaIndex (0,4,1), true, (56713/500000)⟩, ⟨areaIndex (0,3,1), true, (62099/500000)⟩, ⟨areaIndex (4,1,7), true, (80667/500000)⟩, ⟨areaIndex (0,4,7), true, (31721/200000)⟩, ⟨areaIndex (4,7,8), true, (94469/1000000)⟩, ⟨areaIndex (2,3,6), true, (17423/100000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 45, [30, 262, 244, 40, 7, 18, 16], ⟨areaIndex (2,1,6), true, (143627/1000000)⟩⟩, ⟨.polynomial 36, [21, 257, 263, 13, 16, 258, 233], ⟨areaIndex (3,6,7), true, (111579/1000000)⟩⟩, ⟨.polynomial 37, [264, 11, 37, 259, 263, 258, 234], ⟨areaIndex (6,7,8), true, (101687/1000000)⟩⟩, ⟨.polynomial 50, [43, 251, 38, 15, 34, 252, 234], ⟨areaIndex (2,7,8), true, (9401/50000)⟩⟩, ⟨.polynomial 46, [257, 7, 266, 34, 44, 248, 26], ⟨areaIndex (0,2,6), true, (16911/125000)⟩⟩, ⟨.polynomial 47, [0, 267, 258], ⟨areaIndex (0,2,7), true, (40161/125000)⟩⟩, ⟨.polynomial 12, [237, 11, 255], ⟨areaIndex (0,3,7), false, (23509/40000)⟩⟩, ⟨.polynomial 39, [27, 269, 5], ⟨areaIndex (0,3,7), true, (160057/500000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (0,3,7), true, (160057/500000)⟩, ⟨areaIndex (0,3,7), false, (23509/40000)⟩, ⟨areaIndex (0,2,7), true, (40161/125000)⟩, ⟨areaIndex (0,2,6), true, (16911/125000)⟩, ⟨areaIndex (2,7,8), true, (9401/50000)⟩, ⟨areaIndex (6,7,8), true, (101687/1000000)⟩, ⟨areaIndex (3,6,7), true, (111579/1000000)⟩, ⟨areaIndex (2,1,6), true, (143627/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 40, [16, 238, 269], ⟨areaIndex (4,6,8), false, (501387/1000000)⟩⟩, ⟨.polynomial 13, [14, 239, 15], ⟨areaIndex (0,7,8), false, (99983/200000)⟩⟩, ⟨.polynomial 41, [272, 271, 7], ⟨areaIndex (0,7,8), true, (287687/1000000)⟩⟩, ⟨.polynomial 48, [268, 10, 38], ⟨areaIndex (2,4,1), true, (451149/1000000)⟩⟩, ⟨.polynomial 15, [261, 10, 250], ⟨areaIndex (3,4,6), true, (297579/1000000)⟩⟩, ⟨.polynomial 51, [251, 19, 10], ⟨areaIndex (4,6,8), true, (72289/250000)⟩⟩, ⟨.polynomial 16, [8, 4], ⟨areaIndex (0,2,8), true, (82141/500000)⟩⟩, ⟨.polynomial 17, [27], ⟨areaIndex (2,3,1), true, (98183/250000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (2,3,1), true, (98183/250000)⟩, ⟨areaIndex (0,2,8), true, (82141/500000)⟩, ⟨areaIndex (4,6,8), true, (72289/250000)⟩, ⟨areaIndex (3,4,6), true, (297579/1000000)⟩, ⟨areaIndex (2,4,1), true, (451149/1000000)⟩, ⟨areaIndex (0,7,8), true, (287687/1000000)⟩, ⟨areaIndex (0,7,8), false, (99983/200000)⟩, ⟨areaIndex (4,6,8), false, (501387/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,2,7), 6, 4,5, false⟩, [213, 269, 278, 11, 283, 27, 257], ⟨areaIndex (4,5,6), true, (35971/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 4,8, true⟩, [248, 266, 22, 9, 282, 265], ⟨areaIndex (4,7,8), true, (9447/100000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,1, false⟩, [11, 16, 280, 38, 20, 269, 22], ⟨areaIndex (4,1,6), true, (26839/125000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,4, true⟩, [249, 5, 280, 27, 250, 267], ⟨areaIndex (3,4,6), false, (539289/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 0,8, true⟩, [250, 2, 9, 25, 250], ⟨areaIndex (0,7,8), false, (249957/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [251, 3, 10, 26, 295, 33, 280], ⟨areaIndex (2,3,7), true, (41503/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,4, true⟩, [1, 19, 283, 284, 27, 287], ⟨areaIndex (0,4,6), true, (158611/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 3,1, false⟩, [252, 272, 279, 1, 7, 248], ⟨areaIndex (3,1,7), false, (287069/500000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (3,1,7), false, (287069/500000)⟩, ⟨areaIndex (0,4,6), true, (158611/1000000)⟩, ⟨areaIndex (2,3,7), true, (41503/200000)⟩, ⟨areaIndex (0,7,8), false, (249957/500000)⟩, ⟨areaIndex (3,4,6), false, (539289/1000000)⟩, ⟨areaIndex (4,1,6), true, (26839/125000)⟩, ⟨areaIndex (4,7,8), true, (9447/100000)⟩, ⟨areaIndex (4,5,6), true, (35971/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [252, 270, 279, 31, 296, 27, 288], ⟨areaIndex (0,1,6), true, (96853/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,3, false⟩, [250, 6, 269, 12, 295, 28], ⟨areaIndex (0,3,6), true, (115803/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [251, 7, 270, 13, 10, 14], ⟨areaIndex (2,1,6), true, (5763/40000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,1, true⟩, [7, 265, 25, 276, 30, 29, 2], ⟨areaIndex (0,1,7), true, (104997/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,4, true⟩, [19, 25, 10, 266, 5, 293], ⟨areaIndex (0,4,7), true, (158611/1000000)⟩⟩, ⟨.polynomial 42, [260, 0, 278], ⟨areaIndex (0,3,7), false, (587719/1000000)⟩⟩, ⟨.polynomial 22, [4, 292, 28], ⟨areaIndex (0,3,7), true, (160191/500000)⟩⟩, ⟨.polynomial 0, [261, 8, 292], ⟨areaIndex (4,6,8), false, (250689/500000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (4,6,8), false, (250689/500000)⟩, ⟨areaIndex (0,3,7), true, (160191/500000)⟩, ⟨areaIndex (0,3,7), false, (587719/1000000)⟩, ⟨areaIndex (0,4,7), true, (158611/1000000)⟩, ⟨areaIndex (0,1,7), true, (104997/1000000)⟩, ⟨areaIndex (2,1,6), true, (5763/40000)⟩, ⟨areaIndex (0,3,6), true, (115803/1000000)⟩, ⟨areaIndex (0,1,6), true, (96853/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 1, [262, 3, 14], ⟨areaIndex (0,7,8), false, (124977/250000)⟩⟩, ⟨.polynomial 23, [11, 289, 282], ⟨areaIndex (2,3,4), true, (78703/200000)⟩⟩, ⟨.polynomial 24, [291, 289, 17], ⟨areaIndex (2,4,5), true, (82471/250000)⟩⟩, ⟨.polynomial 43, [292, 8, 16], ⟨areaIndex (2,4,1), true, (451787/1000000)⟩⟩, ⟨.polynomial 44, [292, 32, 18], ⟨areaIndex (2,4,8), true, (37549/100000)⟩⟩, ⟨.polynomial 26, [8, 298, 302, 299, 4], ⟨areaIndex (0,4,6), true, (79307/500000)⟩⟩, ⟨.polynomial 27, [4, 282, 22, 25, 263], ⟨areaIndex (2,3,6), true, (17509/100000)⟩⟩, ⟨.polynomial 29, [10, 287, 304, 288, 270], ⟨areaIndex (4,7,8), true, (94471/1000000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (4,7,8), true, (94471/1000000)⟩, ⟨areaIndex (2,3,6), true, (17509/100000)⟩, ⟨areaIndex (0,4,6), true, (79307/500000)⟩, ⟨areaIndex (2,4,8), true, (37549/100000)⟩, ⟨areaIndex (2,4,1), true, (451787/1000000)⟩, ⟨areaIndex (2,4,5), true, (82471/250000)⟩, ⟨areaIndex (2,3,4), true, (78703/200000)⟩, ⟨areaIndex (0,7,8), false, (124977/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 30, [2, 0, 305, 278, 8], ⟨areaIndex (0,4,7), true, (31723/200000)⟩⟩, ⟨.polynomial 6, [5, 290, 297, 292, 270], ⟨areaIndex (4,1,7), true, (80727/500000)⟩⟩, ⟨.polynomial 32, [314, 293, 44, 26, 269], ⟨areaIndex (0,3,1), true, (124459/1000000)⟩⟩, ⟨.polynomial 7, [0, 43, 306, 294, 267], ⟨areaIndex (0,4,1), true, (28371/250000)⟩⟩, ⟨.polynomial 34, [28, 44, 298, 295, 271], ⟨areaIndex (3,1,9), true, (61591/500000)⟩⟩, ⟨.polynomial 35, [296, 280, 0, 287, 249], ⟨areaIndex (4,1,9), true, (55309/500000)⟩⟩, ⟨.polynomial 45, [30, 308, 290, 40, 7, 18, 16], ⟨areaIndex (2,1,6), true, (28853/200000)⟩⟩, ⟨.polynomial 36, [21, 303, 309, 13, 16, 304, 279], ⟨areaIndex (3,6,7), true, (111829/1000000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (3,6,7), true, (111829/1000000)⟩, ⟨areaIndex (2,1,6), true, (28853/200000)⟩, ⟨areaIndex (4,1,9), true, (55309/500000)⟩, ⟨areaIndex (3,1,9), true, (61591/500000)⟩, ⟨areaIndex (0,4,1), true, (28371/250000)⟩, ⟨areaIndex (0,3,1), true, (124459/1000000)⟩, ⟨areaIndex (4,1,7), true, (80727/500000)⟩, ⟨areaIndex (0,4,7), true, (31723/200000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 37, [310, 11, 37, 305, 309, 304, 280], ⟨areaIndex (6,7,8), true, (101919/1000000)⟩⟩, ⟨.polynomial 50, [43, 297, 38, 15, 34, 298, 280], ⟨areaIndex (2,7,8), true, (94341/500000)⟩⟩, ⟨.polynomial 46, [303, 7, 312, 34, 44, 294, 26], ⟨areaIndex (0,2,6), true, (67909/500000)⟩⟩, ⟨.polynomial 47, [0, 313, 304], ⟨areaIndex (0,2,7), true, (160909/500000)⟩⟩, ⟨.polynomial 12, [283, 11, 301], ⟨areaIndex (0,3,7), false, (117543/200000)⟩⟩, ⟨.polynomial 39, [27, 315, 5], ⟨areaIndex (0,3,7), true, (40079/125000)⟩⟩, ⟨.polynomial 40, [16, 284, 315], ⟨areaIndex (4,6,8), false, (4011/8000)⟩⟩, ⟨.polynomial 13, [14, 285, 15], ⟨areaIndex (0,7,8), false, (499903/1000000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (0,7,8), false, (499903/1000000)⟩, ⟨areaIndex (4,6,8), false, (4011/8000)⟩, ⟨areaIndex (0,3,7), true, (40079/125000)⟩, ⟨areaIndex (0,3,7), false, (117543/200000)⟩, ⟨areaIndex (0,2,7), true, (160909/500000)⟩, ⟨areaIndex (0,2,6), true, (67909/500000)⟩, ⟨areaIndex (2,7,8), true, (94341/500000)⟩, ⟨areaIndex (6,7,8), true, (101919/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 41, [318, 317, 7], ⟨areaIndex (0,7,8), true, (287919/1000000)⟩⟩, ⟨.polynomial 48, [314, 10, 38], ⟨areaIndex (2,4,1), true, (451977/1000000)⟩⟩, ⟨.polynomial 15, [307, 10, 296], ⟨areaIndex (3,4,6), true, (297829/1000000)⟩⟩, ⟨.polynomial 51, [297, 19, 10], ⟨areaIndex (4,6,8), true, (28939/100000)⟩⟩, ⟨.polynomial 16, [8, 4], ⟨areaIndex (0,2,8), true, (164557/1000000)⟩⟩, ⟨.polynomial 17, [27], ⟨areaIndex (2,3,1), true, (78703/200000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,5, false⟩, [259, 315, 324, 11, 329, 27, 303], ⟨areaIndex (4,5,6), true, (28777/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 4,8, true⟩, [294, 312, 22, 9, 328, 311], ⟨areaIndex (4,7,8), true, (11809/125000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (4,7,8), true, (11809/125000)⟩, ⟨areaIndex (4,5,6), true, (28777/200000)⟩, ⟨areaIndex (2,3,1), true, (78703/200000)⟩, ⟨areaIndex (0,2,8), true, (164557/1000000)⟩, ⟨areaIndex (4,6,8), true, (28939/100000)⟩, ⟨areaIndex (3,4,6), true, (297829/1000000)⟩, ⟨areaIndex (2,4,1), true, (451977/1000000)⟩, ⟨areaIndex (0,7,8), true, (287919/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 4,1, false⟩, [11, 16, 326, 38, 20, 315, 22], ⟨areaIndex (4,1,6), true, (53699/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,4, true⟩, [295, 5, 326, 27, 296, 313], ⟨areaIndex (3,4,6), false, (21571/40000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 0,8, true⟩, [296, 2, 9, 25, 296], ⟨areaIndex (0,7,8), false, (249951/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [297, 3, 10, 26, 341, 33, 326], ⟨areaIndex (2,3,7), true, (207907/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,4, true⟩, [1, 19, 329, 330, 27, 333], ⟨areaIndex (0,4,6), true, (158617/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 3,1, false⟩, [298, 318, 325, 1, 7, 294], ⟨areaIndex (3,1,7), false, (143507/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [298, 316, 325, 31, 342, 27, 334], ⟨areaIndex (0,1,6), true, (19377/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,3, false⟩, [296, 6, 315, 12, 341, 28], ⟨areaIndex (0,3,6), true, (115927/1000000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (0,3,6), true, (115927/1000000)⟩, ⟨areaIndex (0,1,6), true, (19377/200000)⟩, ⟨areaIndex (3,1,7), false, (143507/250000)⟩, ⟨areaIndex (0,4,6), true, (158617/1000000)⟩, ⟨areaIndex (2,3,7), true, (207907/1000000)⟩, ⟨areaIndex (0,7,8), false, (249951/500000)⟩, ⟨areaIndex (3,4,6), false, (21571/40000)⟩, ⟨areaIndex (4,1,6), true, (53699/250000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [297, 7, 316, 13, 10, 14], ⟨areaIndex (2,1,6), true, (18049/125000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,1, true⟩, [7, 311, 25, 322, 30, 29, 2], ⟨areaIndex (0,1,7), true, (52541/500000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,4, true⟩, [19, 25, 10, 312, 5, 339], ⟨areaIndex (0,4,7), true, (158617/1000000)⟩⟩, ⟨.polynomial 42, [306, 0, 324], ⟨areaIndex (0,3,7), false, (587713/1000000)⟩⟩, ⟨.polynomial 22, [4, 338, 28], ⟨areaIndex (0,3,7), true, (80189/250000)⟩⟩, ⟨.polynomial 0, [307, 8, 338], ⟨areaIndex (4,6,8), false, (125343/250000)⟩⟩, ⟨.polynomial 1, [308, 3, 14], ⟨areaIndex (0,7,8), false, (4999/10000)⟩⟩, ⟨.polynomial 23, [11, 335, 328], ⟨areaIndex (2,3,4), true, (393907/1000000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (2,3,4), true, (393907/1000000)⟩, ⟨areaIndex (0,7,8), false, (4999/10000)⟩, ⟨areaIndex (4,6,8), false, (125343/250000)⟩, ⟨areaIndex (0,3,7), true, (80189/250000)⟩, ⟨areaIndex (0,3,7), false, (587713/1000000)⟩, ⟨areaIndex (0,4,7), true, (158617/1000000)⟩, ⟨areaIndex (0,1,7), true, (52541/500000)⟩, ⟨areaIndex (2,1,6), true, (18049/125000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 24, [337, 335, 17], ⟨areaIndex (2,4,5), true, (65977/200000)⟩⟩, ⟨.polynomial 43, [338, 8, 16], ⟨areaIndex (2,4,1), true, (113047/250000)⟩⟩, ⟨.polynomial 44, [338, 32, 18], ⟨areaIndex (2,4,8), true, (188077/500000)⟩⟩, ⟨.polynomial 26, [8, 344, 348, 345, 4], ⟨areaIndex (0,4,6), true, (79309/500000)⟩⟩, ⟨.polynomial 27, [4, 328, 22, 25, 309], ⟨areaIndex (2,3,6), true, (17551/100000)⟩⟩, ⟨.polynomial 30, [1, 21, 350, 323, 7], ⟨areaIndex (0,4,7), true, (79309/500000)⟩⟩, ⟨.polynomial 6, [4, 335, 342, 337, 315], ⟨areaIndex (4,1,7), true, (16151/100000)⟩⟩, ⟨.polynomial 32, [359, 338, 43, 25, 314], ⟨areaIndex (0,3,1), true, (62293/500000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (0,3,1), true, (62293/500000)⟩, ⟨areaIndex (4,1,7), true, (16151/100000)⟩, ⟨areaIndex (0,4,7), true, (79309/500000)⟩, ⟨areaIndex (2,3,6), true, (17551/100000)⟩, ⟨areaIndex (0,4,6), true, (79309/500000)⟩, ⟨areaIndex (2,4,8), true, (188077/500000)⟩, ⟨areaIndex (2,4,1), true, (113047/250000)⟩, ⟨areaIndex (2,4,5), true, (65977/200000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 7, [0, 42, 351, 339, 312], ⟨areaIndex (0,4,1), true, (14189/125000)⟩⟩, ⟨.polynomial 34, [27, 43, 343, 340, 316], ⟨areaIndex (3,1,9), true, (1233/10000)⟩⟩, ⟨.polynomial 35, [341, 325, 0, 332, 294], ⟨areaIndex (4,1,9), true, (55319/500000)⟩⟩, ⟨.polynomial 45, [29, 353, 335, 39, 6, 17, 15], ⟨areaIndex (2,1,6), true, (5783/40000)⟩⟩, ⟨.polynomial 36, [20, 348, 354, 12, 15, 349, 324], ⟨areaIndex (3,6,7), true, (111949/1000000)⟩⟩, ⟨.polynomial 37, [355, 10, 36, 350, 354, 349, 325], ⟨areaIndex (6,7,8), true, (2551/25000)⟩⟩, ⟨.polynomial 50, [42, 342, 37, 14, 33, 343, 325], ⟨areaIndex (2,7,8), true, (37803/200000)⟩⟩, ⟨.polynomial 46, [348, 7, 357, 33, 43, 339, 25], ⟨areaIndex (0,2,6), true, (136077/1000000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (0,2,6), true, (136077/1000000)⟩, ⟨areaIndex (2,7,8), true, (37803/200000)⟩, ⟨areaIndex (6,7,8), true, (2551/25000)⟩, ⟨areaIndex (3,6,7), true, (111949/1000000)⟩, ⟨areaIndex (2,1,6), true, (5783/40000)⟩, ⟨areaIndex (4,1,9), true, (55319/500000)⟩, ⟨areaIndex (3,1,9), true, (1233/10000)⟩, ⟨areaIndex (0,4,1), true, (14189/125000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 47, [0, 358, 349], ⟨areaIndex (0,2,7), true, (322077/1000000)⟩⟩, ⟨.polynomial 12, [328, 11, 346], ⟨areaIndex (0,3,7), false, (9183/15625)⟩⟩, ⟨.polynomial 40, [14, 328, 359], ⟨areaIndex (4,6,8), false, (501371/1000000)⟩⟩, ⟨.polynomial 13, [13, 329, 35], ⟨areaIndex (0,7,8), false, (499899/1000000)⟩⟩, ⟨.polynomial 41, [362, 361, 6], ⟨areaIndex (0,7,8), true, (7201/25000)⟩⟩, ⟨.polynomial 52, [357, 6, 37], ⟨areaIndex (2,4,8), true, (376487/1000000)⟩⟩, ⟨.polynomial 15, [351, 9, 340], ⟨areaIndex (3,4,6), true, (297949/1000000)⟩⟩, ⟨.polynomial 51, [341, 39, 9], ⟨areaIndex (4,6,8), true, (36189/125000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (4,6,8), true, (36189/125000)⟩, ⟨areaIndex (3,4,6), true, (297949/1000000)⟩, ⟨areaIndex (2,4,8), true, (376487/1000000)⟩, ⟨areaIndex (0,7,8), true, (7201/25000)⟩, ⟨areaIndex (0,7,8), false, (499899/1000000)⟩, ⟨areaIndex (4,6,8), false, (501371/1000000)⟩, ⟨areaIndex (0,3,7), false, (9183/15625)⟩, ⟨areaIndex (0,2,7), true, (322077/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 16, [7, 4], ⟨areaIndex (0,2,8), true, (16469/100000)⟩⟩, ⟨.polynomial 17, [25], ⟨areaIndex (2,3,1), true, (393907/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,1, false⟩, [8, 13, 368, 34, 17, 357, 19], ⟨areaIndex (4,1,6), true, (53709/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,4, true⟩, [337, 3, 368, 23, 338, 355], ⟨areaIndex (3,4,6), false, (53927/100000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [338, 44, 7, 22, 382, 28, 367], ⟨areaIndex (2,3,7), true, (41621/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 3,1, false⟩, [338, 358, 365, 0, 3, 334], ⟨areaIndex (3,1,7), false, (573973/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [338, 356, 365, 25, 382, 22, 374], ⟨areaIndex (0,1,6), true, (96901/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,3, false⟩, [336, 4, 355, 8, 381, 23], ⟨areaIndex (0,3,6), true, (115987/1000000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (0,3,6), true, (115987/1000000)⟩, ⟨areaIndex (0,1,6), true, (96901/1000000)⟩, ⟨areaIndex (3,1,7), false, (573973/1000000)⟩, ⟨areaIndex (2,3,7), true, (41621/200000)⟩, ⟨areaIndex (3,4,6), false, (53927/100000)⟩, ⟨areaIndex (4,1,6), true, (53709/250000)⟩, ⟨areaIndex (2,3,1), true, (393907/1000000)⟩, ⟨areaIndex (0,2,8), true, (16469/100000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(3,4,6), 7, 0,1, true⟩, [4, 350, 19, 361, 24, 23, 1], ⟨areaIndex (0,1,7), true, (105123/1000000)⟩⟩, ⟨.polynomial 22, [1, 375, 20], ⟨areaIndex (0,3,7), true, (40117/125000)⟩⟩, ⟨.polynomial 23, [5, 370, 363], ⟨areaIndex (2,3,4), true, (78821/200000)⟩⟩, ⟨.polynomial 43, [372, 23, 8], ⟨areaIndex (2,4,1), true, (452411/1000000)⟩⟩, ⟨.polynomial 27, [1, 360, 10, 13, 341], ⟨areaIndex (2,3,6), true, (87859/500000)⟩⟩, ⟨.polynomial 6, [1, 366, 373, 368, 346], ⟨areaIndex (4,1,7), true, (80771/500000)⟩⟩, ⟨.polynomial 32, [390, 369, 29, 12, 345], ⟨areaIndex (0,3,1), true, (2493/20000)⟩⟩, ⟨.polynomial 7, [0, 28, 382, 370, 343], ⟨areaIndex (0,4,1), true, (56763/500000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (0,4,1), true, (56763/500000)⟩, ⟨areaIndex (0,3,1), true, (2493/20000)⟩, ⟨areaIndex (4,1,7), true, (80771/500000)⟩, ⟨areaIndex (2,3,6), true, (87859/500000)⟩, ⟨areaIndex (2,4,1), true, (452411/1000000)⟩, ⟨areaIndex (2,3,4), true, (78821/200000)⟩, ⟨areaIndex (0,3,7), true, (40117/125000)⟩, ⟨areaIndex (0,1,7), true, (105123/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 34, [14, 29, 374, 371, 347], ⟨areaIndex (3,1,9), true, (61679/500000)⟩⟩, ⟨.polynomial 35, [372, 356, 0, 363, 325], ⟨areaIndex (4,1,9), true, (13831/125000)⟩⟩, ⟨.polynomial 45, [16, 384, 366, 25, 5, 9, 24], ⟨areaIndex (2,1,6), true, (18091/125000)⟩⟩, ⟨.polynomial 36, [11, 379, 385, 8, 9, 380, 355], ⟨areaIndex (3,6,7), true, (14001/125000)⟩⟩, ⟨.polynomial 37, [386, 22, 23, 381, 385, 380, 356], ⟨areaIndex (6,7,8), true, (102101/1000000)⟩⟩, ⟨.polynomial 50, [28, 373, 24, 10, 20, 374, 356], ⟨areaIndex (2,7,8), true, (189183/1000000)⟩⟩, ⟨.polynomial 46, [379, 7, 388, 20, 29, 370, 16], ⟨areaIndex (0,2,6), true, (68103/500000)⟩⟩, ⟨.polynomial 47, [0, 389, 380], ⟨areaIndex (0,2,7), true, (161103/500000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (0,2,7), true, (161103/500000)⟩, ⟨areaIndex (0,2,6), true, (68103/500000)⟩, ⟨areaIndex (2,7,8), true, (189183/1000000)⟩, ⟨areaIndex (6,7,8), true, (102101/1000000)⟩, ⟨areaIndex (3,6,7), true, (14001/125000)⟩, ⟨areaIndex (2,1,6), true, (18091/125000)⟩, ⟨areaIndex (4,1,9), true, (13831/125000)⟩, ⟨areaIndex (3,1,9), true, (61679/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 41, [390, 389, 3], ⟨areaIndex (0,7,8), true, (288101/1000000)⟩⟩, ⟨.polynomial 52, [385, 3, 65], ⟨areaIndex (2,4,8), true, (75331/200000)⟩⟩, ⟨.polynomial 15, [379, 6, 368], ⟨areaIndex (3,4,6), true, (37251/125000)⟩⟩, ⟨.polynomial 17, [16], ⟨areaIndex (2,3,1), true, (78821/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,1, false⟩, [34, 8, 394, 20, 12, 383, 14], ⟨areaIndex (4,1,6), true, (26857/125000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [363, 69, 4, 47, 407, 18, 392], ⟨areaIndex (2,3,7), true, (41641/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 3,1, false⟩, [363, 383, 390, 0, 2, 359], ⟨areaIndex (3,1,7), false, (114789/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,3, false⟩, [360, 2, 379, 4, 405, 16], ⟨areaIndex (0,3,6), true, (116017/1000000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (0,3,6), true, (116017/1000000)⟩, ⟨areaIndex (3,1,7), false, (114789/200000)⟩, ⟨areaIndex (2,3,7), true, (41641/200000)⟩, ⟨areaIndex (4,1,6), true, (26857/125000)⟩, ⟨areaIndex (2,3,1), true, (78821/200000)⟩, ⟨areaIndex (3,4,6), true, (37251/125000)⟩, ⟨areaIndex (2,4,8), true, (75331/200000)⟩, ⟨areaIndex (0,7,8), true, (288101/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 22, [0, 398, 12], ⟨areaIndex (0,3,7), true, (12841/40000)⟩⟩, ⟨.polynomial 23, [3, 393, 386], ⟨areaIndex (2,3,4), true, (78841/200000)⟩⟩, ⟨.polynomial 43, [395, 15, 5], ⟨areaIndex (2,4,1), true, (56573/125000)⟩⟩, ⟨.polynomial 27, [1, 383, 7, 8, 364], ⟨areaIndex (2,3,6), true, (87911/500000)⟩⟩, ⟨.polynomial 6, [1, 389, 396, 391, 369], ⟨areaIndex (4,1,7), true, (80783/500000)⟩⟩, ⟨.polynomial 32, [413, 392, 21, 9, 368], ⟨areaIndex (0,3,1), true, (62341/500000)⟩⟩, ⟨.polynomial 7, [0, 20, 405, 393, 366], ⟨areaIndex (0,4,1), true, (113533/1000000)⟩⟩, ⟨.polynomial 34, [11, 21, 397, 394, 370], ⟨areaIndex (3,1,9), true, (30847/250000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (3,1,9), true, (30847/250000)⟩, ⟨areaIndex (0,4,1), true, (113533/1000000)⟩, ⟨areaIndex (0,3,1), true, (62341/500000)⟩, ⟨areaIndex (4,1,7), true, (80783/500000)⟩, ⟨areaIndex (2,3,6), true, (87911/500000)⟩, ⟨areaIndex (2,4,1), true, (56573/125000)⟩, ⟨areaIndex (2,3,4), true, (78841/200000)⟩, ⟨areaIndex (0,3,7), true, (12841/40000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 35, [395, 379, 0, 386, 348], ⟨areaIndex (4,1,9), true, (110653/1000000)⟩⟩, ⟨.polynomial 36, [9, 401, 407, 7, 8, 402, 377], ⟨areaIndex (3,6,7), true, (112037/1000000)⟩⟩, ⟨.polynomial 37, [408, 16, 17, 403, 407, 402, 378], ⟨areaIndex (6,7,8), true, (25533/250000)⟩⟩, ⟨.polynomial 46, [400, 5, 409, 15, 19, 391, 12], ⟨areaIndex (0,2,6), true, (136271/1000000)⟩⟩, ⟨.polynomial 11, [399, 410, 5, 2, 6, 386, 379], ⟨areaIndex (1,6,7), true, (105867/1000000)⟩⟩, ⟨.polynomial 47, [1, 411, 402], ⟨areaIndex (0,2,7), true, (322271/1000000)⟩⟩, ⟨.polynomial 39, [14, 412, 4], ⟨areaIndex (0,3,7), true, (160527/500000)⟩⟩, ⟨.polynomial 41, [413, 412, 4], ⟨areaIndex (0,7,8), true, (72033/250000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (0,7,8), true, (72033/250000)⟩, ⟨areaIndex (0,3,7), true, (160527/500000)⟩, ⟨areaIndex (0,2,7), true, (322271/1000000)⟩, ⟨areaIndex (1,6,7), true, (105867/1000000)⟩, ⟨areaIndex (0,2,6), true, (136271/1000000)⟩, ⟨areaIndex (6,7,8), true, (25533/250000)⟩, ⟨areaIndex (3,6,7), true, (112037/1000000)⟩, ⟨areaIndex (4,1,9), true, (110653/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 15, [401, 6, 390], ⟨areaIndex (3,4,6), true, (298037/1000000)⟩⟩, ⟨.polynomial 51, [391, 89, 6], ⟨areaIndex (4,6,8), true, (72401/250000)⟩⟩, ⟨.polynomial 17, [16], ⟨areaIndex (2,3,1), true, (78841/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,1, false⟩, [57, 9, 417, 19, 12, 406, 14], ⟨areaIndex (4,1,6), true, (53717/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [386, 92, 4, 70, 430, 18, 415], ⟨areaIndex (2,3,7), true, (3254/15625)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [385, 403, 412, 17, 429, 15, 421], ⟨areaIndex (0,1,6), true, (6057/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [383, 2, 402, 5, 20, 3], ⟨areaIndex (2,3,6), true, (175869/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [384, 3, 403, 6, 334, 399, 394], ⟨areaIndex (5,6,9), true, (122609/1000000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (5,6,9), true, (122609/1000000)⟩, ⟨areaIndex (2,3,6), true, (175869/1000000)⟩, ⟨areaIndex (0,1,6), true, (6057/62500)⟩, ⟨areaIndex (2,3,7), true, (3254/15625)⟩, ⟨areaIndex (4,1,6), true, (53717/250000)⟩, ⟨areaIndex (2,3,1), true, (78841/200000)⟩, ⟨areaIndex (4,6,8), true, (72401/250000)⟩, ⟨areaIndex (3,4,6), true, (298037/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(4,6,8), 7, 3,4, true⟩, [61, 13, 96, 398, 52, 408], ⟨areaIndex (3,4,7), false, (156069/500000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (3,4,7), false, (156069/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 3]), (-1,[0, 2]), (1,[0]), ((-347/500),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-347/500),[])]
def factor2 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-78841/200000),[])]
def factor4 : Polynomial := [((134023/200000),[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])]
def factor5 : Polynomial := [((721/1000),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor6 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-110653/1000000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-175869/1000000),[])]
def factor9 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-72401/250000),[])]
def factor10 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-122609/1000000),[])]
def factor11 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-6057/62500),[])]
def factor12 : Polynomial := [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8]), ((-322271/1000000),[])]
def factor13 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-3254/15625),[])]
def factor14 : Polynomial := [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3]), ((156069/500000),[])]
def factor15 : Polynomial := [(1,[6, 9]), (-1,[3, 6]), (-1,[9]), (-1,[7, 8]), (1,[7]), (1,[3, 8]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[6, 9]), (-1,[5, 6]), (-1,[7, 8]), (1,[5, 8]), ((-105867/1000000),[])]
def factor17 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-79309/500000),[])]
def factor18 : Polynomial := [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8]), ((-79309/500000),[])]
def factor19 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8]), ((-160527/500000),[])]
def factor22 : Polynomial := [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3]), ((-93/1000),[])]
def factor23 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-72033/250000),[])]
def factor24 : Polynomial := [(1,[5]),(-1,[3])]
def factor25 : Polynomial := [(1,[4]),(-1,[3])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state48, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨areaIndex (0,3,4), true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,4)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,8), true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,1), true, (78841/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((78841/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,4,5), true, (65977/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)
    change (((65977/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,5)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,5), true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,9), true, (110653/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((110653/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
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
  · have he := hb (⟨areaIndex (2,3,6), true, (175869/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((175869/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,6,8), true, (72401/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((72401/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,6,9), true, (122609/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((122609/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,6), true, (6057/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((6057/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,2,7), true, (322271/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)
    change (((322271/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,7), true, (3254/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((3254/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,7), false, (156069/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,7)) ≤ (((156069/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,6,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (1,6,7), true, (105867/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,7) true hs (by decide) (by decide +kernel)
    change (((105867/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,6), true, (79309/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((79309/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,7), true, (79309/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)
    change (((79309/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,5,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,3,7), true, (160527/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)
    change (((160527/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,4,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,7,8), true, (72033/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((72033/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]

def terminalBox : Box := [((31/251),(31657/55000)), ((31/251),(91723/250000)), ((158277/250000),(220/251)), ((163501/200000),(849299/1000000)), ((23343/55000),(740621/1000000)), ((163501/200000),(849299/1000000)), ((286787/1000000),(307697/500000)), ((233561/1000000),(18817/31250)), ((11681/20000),(220/251)), ((411637/1000000),(161721/250000)), ((803969/1000000),1), ((31/251),(36499/200000)), ((31/251),(3409/6250)), ((182137/250000),1)]

def box0 : Box := [((31/251),(31657/55000)), ((31/251),(91723/250000)), ((158277/250000),(220/251)), ((163501/200000),(220/251)), ((23343/55000),(792137/1000000)), ((1636/3125),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((803969/1000000),1), ((31/251),(36499/200000)), ((31/251),(31657/55000)), ((23343/44000),1)]
def cutGroup0 : List Cut := [⟨0,3,true,(355343/500000)⟩, ⟨1,3,true,(163501/200000)⟩, ⟨1,10,true,(803969/1000000)⟩, ⟨1,11,false,(36499/200000)⟩, ⟨2,1,false,(91723/250000)⟩, ⟨2,2,true,(158277/250000)⟩, ⟨3,5,true,(1636/3125)⟩, ⟨4,4,false,(792137/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(31657/55000)), ((31/251),(91723/250000)), ((158277/250000),(220/251)), ((163501/200000),(220/251)), ((23343/55000),(740621/1000000)), ((1636/3125),(849299/1000000)), ((31/251),(307697/500000)), ((233561/1000000),(20033/25000)), ((31/251),(220/251)), ((31/251),(220/251)), ((803969/1000000),1), ((31/251),(36499/200000)), ((31/251),(3409/6250)), ((182137/250000),1)]
def cutGroup1 : List Cut := [⟨5,4,false,(740621/1000000)⟩, ⟨6,13,true,(670481/1000000)⟩, ⟨7,5,false,(849299/1000000)⟩, ⟨7,12,false,(3409/6250)⟩, ⟨7,13,true,(182137/250000)⟩, ⟨8,7,true,(233561/1000000)⟩, ⟨9,6,false,(307697/500000)⟩, ⟨10,7,false,(20033/25000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(31657/55000)), ((31/251),(91723/250000)), ((158277/250000),(220/251)), ((163501/200000),(220/251)), ((23343/55000),(740621/1000000)), ((1636/3125),(849299/1000000)), ((5341/40000),(307697/500000)), ((233561/1000000),(18817/31250)), ((187707/500000),(220/251)), ((69143/250000),(85089/125000)), ((803969/1000000),1), ((31/251),(36499/200000)), ((31/251),(3409/6250)), ((182137/250000),1)]
def cutGroup2 : List Cut := [⟨11,6,true,(5341/40000)⟩, ⟨12,8,true,(184047/500000)⟩, ⟨13,9,true,(69143/250000)⟩, ⟨14,8,true,(187707/500000)⟩, ⟨15,9,false,(47403/62500)⟩, ⟨16,7,false,(28587/40000)⟩, ⟨17,7,false,(18817/31250)⟩, ⟨18,9,false,(85089/125000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def cutGroup3 : List Cut := [⟨19,6,true,(286787/1000000)⟩, ⟨20,8,true,(11681/20000)⟩, ⟨21,9,true,(71459/250000)⟩, ⟨22,9,false,(161721/250000)⟩, ⟨23,9,true,(411637/1000000)⟩, ⟨24,3,false,(849299/1000000)⟩, ⟨24,5,true,(163501/200000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state48, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := p.coarseBox_holds (p.upper_in_radial_octagon 0 p.upperP) (p.upper_in_radial_octagon 1 p.upperQ)
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  exact hbox

theorem coordinate_false (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state48, e.Holds (areaVars W)) : False := by
  have hbox := coordinate_bounds p hs hb
  have hf := coordinateFactors_hold p hs hb
  exact factor25.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor25 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 3)
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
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
  exact coordinate_false p hs hstate48

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_RE.Rmpmpm
