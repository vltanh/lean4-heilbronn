module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABRE
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors

/-! The scalar contradiction of the AB/RE route rmpmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_RE.Rmpmmp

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

open MixedSigns.AB_RE (base)

def facts : List SFact := [Bracket.fact (2,4,7) false, Bracket.fact (0,8,7) true, Bracket.fact (7,9,4) false, Bracket.fact (6,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,9,3) true, Bracket.fact (7,9,2) true, Bracket.fact (7,9,0) true, Bracket.fact (6,9,2) true, Bracket.fact (6,9,0) true, Bracket.fact (1,6,2) false, Bracket.fact (6,8,1) true, Bracket.fact (6,8,5) true, Bracket.fact (6,8,0) true, Bracket.fact (7,2,1) false, Bracket.fact (7,2,5) false, Bracket.fact (7,0,5) false, Bracket.fact (7,0,3) true, Bracket.fact (1,6,4) true, Bracket.fact (5,6,3) true, Bracket.fact (6,0,5) false, Bracket.fact (0,3,6) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,5,7) false, Bracket.fact (5,7,8) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 3)
    (hACP : OrientHolds false (Bracket.eval W (0,3,6)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,3,6) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,5,7) false :: Bracket.fact (5,7,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) false hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) true hFQR, base_holds p hc⟩⟩⟩⟩⟩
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
  have hf1 : SFact.Holds W (Bracket.fact (5,6,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 6) (W 5) (W 0) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        ((hP 2)) (p.vertex_edge_nonneg 2 5) (p.vertex_edge_nonneg 2 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 5 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,3)) (sg := true) ht1 (by decide)) (Bracket.read_sound (b := (0,6,3)) (sg := true) ht1 (by decide))
    apply Bracket.fact_intro (5,6,3) true
    change 0 < sarea (W 5) (W 6) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb2 := (Bracket.fact (5,6,3) true) :: tb1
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
  have hf4 : SFact.Holds W (Bracket.fact (7,0,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 7) (W 0) (W 6) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        ((hQ 5)) (p.vertex_edge_nonneg 5 0) ((hP 5).le)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 0 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,6,5)) (sg := true) ht4 (by decide)) (Bracket.read_sound (b := (6,7,5)) (sg := true) ht4 (by decide))
    apply Bracket.fact_intro (7,0,5) false
    exact h
  let tb5 := (Bracket.fact (7,0,5) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (7,2,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 7) (W 2) (W 3) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        ((hQ 5)) (p.vertex_edge_nonneg 5 1) (p.vertex_edge_nonneg 5 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 2 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,5)) (sg := true) ht5 (by decide)) (Bracket.read_sound (b := (3,7,5)) (sg := true) ht5 (by decide))
    apply Bracket.fact_intro (7,2,5) false
    exact h
  let tb6 := (Bracket.fact (7,2,5) false) :: tb5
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
  have hf10 : SFact.Holds W (Bracket.fact (1,6,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 1) (W 6) (W 5) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 1 (j := 1) (k := 6) (by decide) (by decide)) ((hP 1).le) (p.vertex_edge_nonneg 1 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 1 6 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,5,2)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (5,1,2)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (1,6,2) false
    exact h
  let tb11 := (Bracket.fact (1,6,2) false) :: tb10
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
  have hf16 : SFact.Holds W (Bracket.fact (6,9,3) false) := by
    have hout : ¬ InTriangle (W 3) (W 6) (W 9) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        ((hP 2)) (p.vertex_edge_nonneg 2 6) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,3)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (1,6,3)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (6,9,3) false
    exact h
  let tb17 := (Bracket.fact (6,9,3) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (6,9,8) false) := by
    have hout : ¬ InTriangle (W 8) (W 6) (W 9) (W 1) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hP 3)) (p.vertex_edge_nonneg 3 6) (p.vertex_edge_nonneg 3 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,8)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (1,6,8)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (6,9,8) false
    exact h
  let tb18 := (Bracket.fact (6,9,8) false) :: tb17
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
  have hf19 : SFact.Holds W (Bracket.fact (7,9,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 7) (W 9) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        ((hQ 4)) (p.vertex_edge_nonneg 4 6) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 9 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,4)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (1,7,4)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (7,9,4) false
    exact h
  let tb20 := (Bracket.fact (7,9,4) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (0,8,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 3) (V 0) (V 1) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 0 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hnear hfar
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (2,8,7)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (0,8,7) true
    change 0 < sarea (W 0) (W 8) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb21 := (Bracket.fact (0,8,7) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (2,4,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 1) (V 4) (V 0) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 1) (j := 4) (k := 0) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 4 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,0,7)) (sg := true) ht21 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht21 (by decide))
    apply Bracket.fact_intro (2,4,7) false
    exact h
  let tb22 := (Bracket.fact (2,4,7) false) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  exact ht22

def seeds : List Endpoint := [⟨areaIndex (4,5,1), false, (31657/55000)⟩, ⟨areaIndex (3,4,5), false, (31657/55000)⟩, ⟨areaIndex (2,1,8), false, (2908323117/3465055000)⟩, ⟨areaIndex (2,5,8), false, (2908323117/3465055000)⟩, ⟨areaIndex (2,4,5), false, (69/100)⟩, ⟨areaIndex (2,3,1), false, (41580/63001)⟩, ⟨areaIndex (2,3,5), false, (189/251)⟩, ⟨areaIndex (2,3,4), false, (41580/63001)⟩, ⟨areaIndex (0,5,8), false, (220/251)⟩, ⟨areaIndex (0,4,8), false, (189/251)⟩, ⟨areaIndex (0,2,8), false, (31657/55000)⟩, ⟨areaIndex (0,2,7), false, (514555822101/759275000000)⟩, ⟨areaIndex (0,2,5), false, (69/100)⟩, ⟨areaIndex (0,2,4), false, (69/100)⟩, ⟨areaIndex (0,2,3), false, (5983173/13805000)⟩, ⟨areaIndex (6,7,8), true, (93/1000)⟩, ⟨areaIndex (5,7,8), true, (93/1000)⟩, ⟨areaIndex (5,6,9), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (4,7,8), true, (93/1000)⟩, ⟨areaIndex (4,6,7), true, (93/1000)⟩, ⟨areaIndex (4,1,9), true, (93/1000)⟩, ⟨areaIndex (4,5,9), true, (93/1000)⟩, ⟨areaIndex (4,5,8), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (3,7,9), true, (93/1000)⟩, ⟨areaIndex (3,7,8), true, (93/1000)⟩, ⟨areaIndex (3,6,9), true, (93/1000)⟩, ⟨areaIndex (3,5,9), true, (93/1000)⟩, ⟨areaIndex (3,5,8), true, (279/1000)⟩, ⟨areaIndex (3,5,7), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,7), true, (93/1000)⟩, ⟨areaIndex (3,4,6), true, (279/1000)⟩, ⟨areaIndex (3,4,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,5), true, (279/1000)⟩, ⟨areaIndex (2,7,9), true, (279/1000)⟩, ⟨areaIndex (2,6,9), true, (93/1000)⟩, ⟨areaIndex (2,6,8), true, (93/1000)⟩, ⟨areaIndex (2,6,7), true, (93/1000)⟩, ⟨areaIndex (2,5,8), true, (347/500)⟩, ⟨areaIndex (2,5,7), true, (279/1000)⟩, ⟨areaIndex (2,5,6), true, (93/1000)⟩, ⟨areaIndex (2,5,1), true, (190743992899/759275000000)⟩, ⟨areaIndex (2,4,8), true, (279/1000)⟩, ⟨areaIndex (2,4,7), true, (93/1000)⟩, ⟨areaIndex (2,4,6), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (23343/55000)⟩, ⟨areaIndex (2,4,5), true, (279/1000)⟩, ⟨areaIndex (2,3,9), true, (279/1000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (2,3,4), true, (279/1000)⟩, ⟨areaIndex (0,7,8), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,1,6), true, (93/1000)⟩, ⟨areaIndex (0,5,9), true, (93/1000)⟩, ⟨areaIndex (0,5,1), true, (93/1000)⟩, ⟨areaIndex (0,4,5), true, (556731883/3465055000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,5), true, (23343/55000)⟩, ⟨areaIndex (0,3,4), true, (279/1000)⟩, ⟨areaIndex (0,2,9), true, (93/1000)⟩, ⟨areaIndex (0,2,7), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,5), true, (556731883/3465055000)⟩, ⟨areaIndex (0,2,3), true, (279/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,1) true (31657/55000) (by decide) (by decide +kernel) (by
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
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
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
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (190743992899/759275000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-190743992899/759275000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C1

namespace C2
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,3,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,0,3,5,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,4,5,6,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,4,5,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,2,4,5,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,2,5,8,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨8,2,5,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C11

namespace C12
def rel : Relation := Relation.six 0 3 2 4 5 6
def clause : Clause := [(rel.index facts true).getD []]
end C12

namespace C13
def rel : Relation := Relation.six 0 3 2 5 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C13

namespace C14
def rel : Relation := Relation.six 0 3 2 6 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C14

namespace C15
def rel : Relation := Relation.six 0 6 2 3 4 1
def clause : Clause := [(rel.index facts false).getD []]
end C15

namespace C16
def rel : Relation := Relation.six 0 6 2 3 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C16

namespace C17
def rel : Relation := Relation.six 0 6 2 3 5 8
def clause : Clause := [(rel.index facts true).getD []]
end C17

namespace C18
def rel : Relation := Relation.six 2 8 0 3 5 6
def clause : Clause := [(rel.index facts false).getD []]
end C18

namespace C19
def rel : Relation := Relation.six 4 7 0 3 5 6
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.six 6 9 2 3 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C20

namespace C21
def rel : Relation := Relation.affine (2,3,4,7)
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def rel : Relation := Relation.affine (2,4,7,8)
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def rel : Relation := Relation.affine (2,5,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def rel : Relation := Relation.supportPent (3,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def rel : Relation := Relation.supportPent (0,7,8,3,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def rel : Relation := Relation.supportPent (7,5,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.supportPent (7,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def rel : Relation := Relation.supportPent (8,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def terms : SignedPoly := [((249/1000),[]), (-1,[(2,3,8)])]
def clause : Clause := [(terms.index facts).getD []]
end C34

namespace C35
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [(rel.index facts false).getD []]
end C38

namespace C39
def rel : Relation := Relation.fan (2,3,4) 7
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.fan (2,4,8) 7
def clause : Clause := [(rel.index facts false).getD []]
end C41

namespace C42
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [(rel.index facts true).getD []]
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨0,2,5,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨2,0,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨2,3,4,5,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨4,2,3,5,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨5,2,4,8,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨8,2,3,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C52

namespace C53
def rel : Relation := Relation.six 2 5 0 3 4 6
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.affine (0,2,3,6)
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [(rel.index facts false).getD []]
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨5,0,2,7,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨7,2,3,4,5⟩
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [(rel.index facts false).getD []]
end C60

namespace C61
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [(rel.index facts false).getD []]
end C61

namespace C62
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [(rel.index facts true).getD []]
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C63

namespace C64
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C64

namespace C65
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [(rel.index facts true).getD []]
end C65

namespace C66
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C66

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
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
    equation_clause hs C8.rel false (by decide) (by decide +kernel),
    equation_clause hs C9.rel false (by decide) (by decide +kernel),
    equation_clause hs C10.rel false (by decide) (by decide +kernel),
    equation_clause hs C11.rel false (by decide) (by decide +kernel),
    equation_clause hs C12.rel true (by decide) (by decide +kernel),
    equation_clause hs C13.rel true (by decide) (by decide +kernel),
    equation_clause hs C14.rel true (by decide) (by decide +kernel),
    equation_clause hs C15.rel false (by decide) (by decide +kernel),
    equation_clause hs C16.rel false (by decide) (by decide +kernel),
    equation_clause hs C17.rel true (by decide) (by decide +kernel),
    equation_clause hs C18.rel false (by decide) (by decide +kernel),
    equation_clause hs C19.rel true (by decide) (by decide +kernel),
    equation_clause hs C20.rel false (by decide) (by decide +kernel),
    equation_clause hs C21.rel true (by decide) (by decide +kernel),
    equation_clause hs C22.rel true (by decide) (by decide +kernel),
    equation_clause hs C23.rel true (by decide) (by decide +kernel),
    equation_clause hs C24.rel true (by decide) (by decide +kernel),
    equation_clause hs C25.rel true (by decide) (by decide +kernel),
    equation_clause hs C26.rel true (by decide) (by decide +kernel),
    equation_clause hs C27.rel true (by decide) (by decide +kernel),
    equation_clause hs C28.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (3,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,7,8,3,2) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (7,5,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (7,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C34.terms (by
      have hO := p.occupied_ear 0 0 (by decide) (triangleTests_sound (a := 0) (b := 2) (c := 3) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 0) (j := 1) (by decide) hO
      change sarea (W 2) (W 3) (W 8) < 249/1000 at hcap
      norm_num [C34.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    equation_clause hs C35.rel true (by decide) (by decide +kernel),
    equation_clause hs C36.rel true (by decide) (by decide +kernel),
    equation_clause hs C37.rel true (by decide) (by decide +kernel),
    equation_clause hs C38.rel false (by decide) (by decide +kernel),
    equation_clause hs C39.rel true (by decide) (by decide +kernel),
    equation_clause hs C40.rel true (by decide) (by decide +kernel),
    equation_clause hs C41.rel false (by decide) (by decide +kernel),
    equation_clause hs C42.rel true (by decide) (by decide +kernel),
    equation_clause hs C43.rel true (by decide) (by decide +kernel),
    equation_clause hs C44.rel true (by decide) (by decide +kernel),
    equation_clause hs C45.rel true (by decide) (by decide +kernel),
    equation_clause hs C46.rel false (by decide) (by decide +kernel),
    equation_clause hs C47.rel true (by decide) (by decide +kernel),
    equation_clause hs C48.rel true (by decide) (by decide +kernel),
    equation_clause hs C49.rel true (by decide) (by decide +kernel),
    equation_clause hs C50.rel true (by decide) (by decide +kernel),
    equation_clause hs C51.rel false (by decide) (by decide +kernel),
    equation_clause hs C52.rel false (by decide) (by decide +kernel),
    equation_clause hs C53.rel true (by decide) (by decide +kernel),
    equation_clause hs C54.rel true (by decide) (by decide +kernel),
    equation_clause hs C55.rel true (by decide) (by decide +kernel),
    equation_clause hs C56.rel false (by decide) (by decide +kernel),
    equation_clause hs C57.rel false (by decide) (by decide +kernel),
    equation_clause hs C58.rel true (by decide) (by decide +kernel),
    equation_clause hs C59.rel true (by decide) (by decide +kernel),
    equation_clause hs C60.rel false (by decide) (by decide +kernel),
    equation_clause hs C61.rel false (by decide) (by decide +kernel),
    equation_clause hs C62.rel true (by decide) (by decide +kernel),
    equation_clause hs C63.rel true (by decide) (by decide +kernel),
    equation_clause hs C64.rel false (by decide) (by decide +kernel),
    equation_clause hs C65.rel true (by decide) (by decide +kernel),
    signed_clause hs C66.terms (by
      have h := p.upper_area.2
      norm_num [C66.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [14, 65, 60], ⟨areaIndex (2,3,6), false, (247407/1000000)⟩⟩, ⟨.polynomial 1, [7, 53, 44], ⟨areaIndex (3,5,6), false, (566989/1000000)⟩⟩, ⟨.polynomial 2, [5, 45, 41], ⟨areaIndex (5,6,8), false, (65333/100000)⟩⟩, ⟨.polynomial 3, [71, 61, 69, 64, 15], ⟨areaIndex (0,3,1), true, (11851/125000)⟩⟩, ⟨.polynomial 4, [72, 61, 67, 65, 16], ⟨areaIndex (0,3,9), true, (11851/125000)⟩⟩, ⟨.polynomial 5, [73, 46, 72, 56, 15], ⟨areaIndex (2,3,5), true, (9059/25000)⟩⟩, ⟨.polynomial 6, [53, 47, 51, 49, 10], ⟨areaIndex (2,6,8), true, (131143/1000000)⟩⟩, ⟨.polynomial 7, [75, 36, 68, 58, 13], ⟨areaIndex (0,3,8), true, (31159/200000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (0,3,8), true, (31159/200000)⟩, ⟨areaIndex (2,6,8), true, (131143/1000000)⟩, ⟨areaIndex (2,3,5), true, (9059/25000)⟩, ⟨areaIndex (0,3,9), true, (11851/125000)⟩, ⟨areaIndex (0,3,1), true, (11851/125000)⟩, ⟨areaIndex (5,6,8), false, (65333/100000)⟩, ⟨areaIndex (3,5,6), false, (566989/1000000)⟩, ⟨areaIndex (2,3,6), false, (247407/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [70, 38, 69, 41, 9], ⟨areaIndex (0,3,7), true, (22731/200000)⟩⟩, ⟨.polynomial 9, [62, 39, 3, 42, 10], ⟨areaIndex (2,3,7), true, (25907/250000)⟩⟩, ⟨.polynomial 10, [61, 38, 60, 39, 16], ⟨areaIndex (3,8,9), true, (57431/500000)⟩⟩, ⟨.polynomial 11, [52, 26, 4, 27, 8], ⟨areaIndex (2,7,8), true, (117457/1000000)⟩⟩, ⟨.polynomial 12, [61, 72, 55, 74, 59, 73, 26], ⟨areaIndex (4,5,6), true, (105403/500000)⟩⟩, ⟨.polynomial 13, [56, 4, 53, 74, 55, 73, 27], ⟨areaIndex (5,6,7), true, (87663/500000)⟩⟩, ⟨.polynomial 14, [54, 9, 51, 74, 52, 5, 28], ⟨areaIndex (6,7,9), true, (104599/1000000)⟩⟩, ⟨.polynomial 15, [68, 71, 50, 80, 63, 75, 20], ⟨areaIndex (0,4,6), true, (39731/250000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (0,4,6), true, (39731/250000)⟩, ⟨areaIndex (6,7,9), true, (104599/1000000)⟩, ⟨areaIndex (5,6,7), true, (87663/500000)⟩, ⟨areaIndex (4,5,6), true, (105403/500000)⟩, ⟨areaIndex (2,7,8), true, (117457/1000000)⟩, ⟨areaIndex (3,8,9), true, (57431/500000)⟩, ⟨areaIndex (2,3,7), true, (25907/250000)⟩, ⟨areaIndex (0,3,7), true, (22731/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [10, 72, 47, 81, 60, 76, 21], ⟨areaIndex (0,5,6), true, (29253/200000)⟩⟩, ⟨.polynomial 17, [46, 82, 58, 77, 68, 0, 23], ⟨areaIndex (0,6,8), true, (69119/500000)⟩⟩, ⟨.polynomial 18, [79, 11, 1, 69, 78, 59, 28], ⟨areaIndex (3,5,6), true, (232467/1000000)⟩⟩, ⟨.polynomial 19, [80, 39, 2, 52, 79, 43, 17], ⟨areaIndex (0,4,7), true, (5443/50000)⟩⟩, ⟨.polynomial 20, [49, 58, 61, 47, 71, 37, 26], ⟨areaIndex (6,8,9), true, (131659/1000000)⟩⟩, ⟨.polynomial 21, [11, 67, 54], ⟨areaIndex (2,3,4), true, (72407/250000)⟩⟩, ⟨.polynomial 22, [74, 65, 3], ⟨areaIndex (2,3,5), true, (418467/1000000)⟩⟩, ⟨.polynomial 23, [70, 66, 10], ⟨areaIndex (2,4,5), true, (198403/500000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (2,4,5), true, (198403/500000)⟩, ⟨areaIndex (2,3,5), true, (418467/1000000)⟩, ⟨areaIndex (2,3,4), true, (72407/250000)⟩, ⟨areaIndex (6,8,9), true, (131659/1000000)⟩, ⟨areaIndex (0,4,7), true, (5443/50000)⟩, ⟨areaIndex (3,5,6), true, (232467/1000000)⟩, ⟨areaIndex (0,6,8), true, (69119/500000)⟩, ⟨areaIndex (0,5,6), true, (29253/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [70, 12, 43], ⟨areaIndex (2,4,8), true, (303457/1000000)⟩⟩, ⟨.polynomial 25, [68, 65, 11], ⟨areaIndex (2,5,7), true, (180663/500000)⟩⟩, ⟨.polynomial 26, [29, 14, 42], ⟨areaIndex (2,5,7), false, (628873/1000000)⟩⟩, ⟨.polynomial 27, [67, 65, 12], ⟨areaIndex (2,7,9), true, (290599/1000000)⟩⟩, ⟨.polynomial 28, [21, 66, 7], ⟨areaIndex (2,8,9), true, (177901/500000)⟩⟩, ⟨.polynomial 29, [79, 43], ⟨areaIndex (0,3,9), true, (80399/500000)⟩⟩, ⟨.polynomial 30, [94, 44], ⟨areaIndex (0,3,7), true, (80399/500000)⟩⟩, ⟨.polynomial 31, [5, 42], ⟨areaIndex (0,5,7), true, (121963/1000000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (0,5,7), true, (121963/1000000)⟩, ⟨areaIndex (0,3,7), true, (80399/500000)⟩, ⟨areaIndex (0,3,9), true, (80399/500000)⟩, ⟨areaIndex (2,8,9), true, (177901/500000)⟩, ⟨areaIndex (2,7,9), true, (290599/1000000)⟩, ⟨areaIndex (2,5,7), false, (628873/1000000)⟩, ⟨areaIndex (2,5,7), true, (180663/500000)⟩, ⟨areaIndex (2,4,8), true, (303457/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [4, 43], ⟨areaIndex (0,7,9), true, (98089/1000000)⟩⟩, ⟨.polynomial 33, [4, 43], ⟨areaIndex (0,8,9), true, (155613/1000000)⟩⟩, ⟨.polynomial 34, [], ⟨areaIndex (2,3,8), false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,7, true⟩, [49, 87, 95, 100, 99, 4], ⟨areaIndex (0,6,7), true, (94371/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,5, false⟩, [50, 88, 96, 101, 95, 12, 72], ⟨areaIndex (4,5,6), true, (236731/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 7,8, true⟩, [51, 89, 97, 102, 91, 25, 63], ⟨areaIndex (6,7,8), true, (98247/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 7,9, false⟩, [52, 90, 98, 103, 5, 10, 63], ⟨areaIndex (6,7,9), true, (34123/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 8,9, false⟩, [53, 91, 99, 104, 5, 10, 28], ⟨areaIndex (6,8,9), true, (175307/1000000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (6,8,9), true, (175307/1000000)⟩, ⟨areaIndex (6,7,9), true, (34123/250000)⟩, ⟨areaIndex (6,7,8), true, (98247/1000000)⟩, ⟨areaIndex (4,5,6), true, (236731/1000000)⟩, ⟨areaIndex (0,6,7), true, (94371/1000000)⟩, ⟨areaIndex (2,3,8), false, (249/1000)⟩, ⟨areaIndex (0,8,9), true, (155613/1000000)⟩, ⟨areaIndex (0,7,9), true, (98089/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [51, 80, 4, 105, 32, 91, 66], ⟨areaIndex (3,6,8), true, (101617/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 3,6, true⟩, [50, 60, 95, 21, 101, 75, 0], ⟨areaIndex (3,6,7), true, (58609/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [50, 58, 96, 10, 110, 19, 93], ⟨areaIndex (2,3,7), true, (36817/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,2, true⟩, [50, 76, 89, 0, 57, 56], ⟨areaIndex (0,2,7), false, (111323/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [51, 77, 90, 1, 111, 105, 103], ⟨areaIndex (0,5,7), true, (39567/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,5, false⟩, [52, 78, 91, 2, 21, 81], ⟨areaIndex (4,5,7), true, (23807/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [52, 27, 89, 98, 112, 42, 104], ⟨areaIndex (0,1,6), true, (93223/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,3, false⟩, [51, 10, 90, 94, 25, 24], ⟨areaIndex (2,3,6), true, (47719/500000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (2,3,6), true, (47719/500000)⟩, ⟨areaIndex (0,1,6), true, (93223/1000000)⟩, ⟨areaIndex (4,5,7), true, (23807/250000)⟩, ⟨areaIndex (0,5,7), true, (39567/200000)⟩, ⟨areaIndex (0,2,7), false, (111323/200000)⟩, ⟨areaIndex (2,3,7), true, (36817/250000)⟩, ⟨areaIndex (3,6,7), true, (58609/500000)⟩, ⟨areaIndex (3,6,8), true, (101617/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 2,8, false⟩, [52, 11, 91, 95, 23, 89], ⟨areaIndex (2,6,8), true, (134439/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,5, true⟩, [53, 12, 92, 96, 55, 85], ⟨areaIndex (3,5,6), false, (102481/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 5,8, false⟩, [54, 13, 93, 97, 53, 73], ⟨areaIndex (5,6,8), false, (600541/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,5), 6, 3,8, false⟩, [24, 37, 91, 94, 102, 80, 77], ⟨areaIndex (3,6,8), true, (60253/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,6, false⟩, [53, 6, 82, 85, 112, 36, 35], ⟨areaIndex (0,6,7), true, (56129/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,8, false⟩, [2, 15, 69, 39, 94, 4], ⟨areaIndex (2,7,8), true, (26871/200000)⟩⟩, ⟨.polynomial 35, [119, 1, 94], ⟨areaIndex (0,2,7), true, (149129/500000)⟩⟩, ⟨.polynomial 36, [120, 37, 6], ⟨areaIndex (0,2,8), true, (365677/1000000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (0,2,8), true, (365677/1000000)⟩, ⟨areaIndex (0,2,7), true, (149129/500000)⟩, ⟨areaIndex (2,7,8), true, (26871/200000)⟩, ⟨areaIndex (0,6,7), true, (56129/500000)⟩, ⟨areaIndex (3,6,8), true, (60253/500000)⟩, ⟨areaIndex (5,6,8), false, (600541/1000000)⟩, ⟨areaIndex (3,5,6), false, (102481/200000)⟩, ⟨areaIndex (2,6,8), true, (134439/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 37, [25, 36, 89], ⟨areaIndex (0,3,4), true, (181329/500000)⟩⟩, ⟨.polynomial 38, [12, 111, 73], ⟨areaIndex (0,5,8), true, (76767/200000)⟩⟩, ⟨.polynomial 39, [15, 104, 91], ⟨areaIndex (2,3,4), true, (83317/250000)⟩⟩, ⟨.polynomial 1, [11, 102, 40], ⟨areaIndex (2,3,5), true, (84181/200000)⟩⟩, ⟨.polynomial 40, [107, 103, 23], ⟨areaIndex (2,4,5), true, (422731/1000000)⟩⟩, ⟨.polynomial 41, [107, 7, 80], ⟨areaIndex (2,4,8), true, (64071/200000)⟩⟩, ⟨.polynomial 42, [102, 100, 23], ⟨areaIndex (2,7,9), true, (80623/250000)⟩⟩, ⟨.polynomial 43, [14, 101, 23], ⟨areaIndex (2,8,9), true, (201373/500000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (2,8,9), true, (201373/500000)⟩, ⟨areaIndex (2,7,9), true, (80623/250000)⟩, ⟨areaIndex (2,4,8), true, (64071/200000)⟩, ⟨areaIndex (2,4,5), true, (422731/1000000)⟩, ⟨areaIndex (2,3,5), true, (84181/200000)⟩, ⟨areaIndex (2,3,4), true, (83317/250000)⟩, ⟨areaIndex (0,5,8), true, (76767/200000)⟩, ⟨areaIndex (0,3,4), true, (181329/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 44, [97, 94, 18], ⟨areaIndex (3,4,5), true, (70307/250000)⟩⟩, ⟨.polynomial 45, [98, 23, 85], ⟨areaIndex (3,4,6), true, (151609/500000)⟩⟩, ⟨.polynomial 46, [132, 8, 10, 124, 78], ⟨areaIndex (0,1,8), true, (101021/1000000)⟩⟩, ⟨.polynomial 47, [133, 108, 11, 111, 69], ⟨areaIndex (0,2,5), true, (186347/1000000)⟩⟩, ⟨.polynomial 48, [9, 111, 8, 115, 72], ⟨areaIndex (2,3,6), true, (101649/1000000)⟩⟩, ⟨.polynomial 6, [116, 110, 7, 112, 73], ⟨areaIndex (2,6,8), true, (136717/1000000)⟩⟩, ⟨.polynomial 49, [9, 103, 116, 5, 77], ⟨areaIndex (4,5,7), true, (19839/200000)⟩⟩, ⟨.polynomial 50, [10, 89, 115, 93, 71], ⟨areaIndex (2,5,9), true, (108893/1000000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (2,5,9), true, (108893/1000000)⟩, ⟨areaIndex (4,5,7), true, (19839/200000)⟩, ⟨areaIndex (2,6,8), true, (136717/1000000)⟩, ⟨areaIndex (2,3,6), true, (101649/1000000)⟩, ⟨areaIndex (0,2,5), true, (186347/1000000)⟩, ⟨areaIndex (0,1,8), true, (101021/1000000)⟩, ⟨areaIndex (3,4,6), true, (151609/500000)⟩, ⟨areaIndex (3,4,5), true, (70307/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 51, [113, 94, 0, 95, 76], ⟨areaIndex (5,8,9), true, (13527/125000)⟩⟩, ⟨.polynomial 52, [124, 0, 9, 102, 76], ⟨areaIndex (3,8,9), true, (72933/500000)⟩⟩, ⟨.polynomial 11, [115, 36, 4, 90, 23], ⟨areaIndex (2,7,8), true, (33677/250000)⟩⟩, ⟨.polynomial 12, [14, 135, 118, 18, 122, 136, 89], ⟨areaIndex (4,5,6), true, (259599/1000000)⟩⟩, ⟨.polynomial 13, [119, 45, 116, 137, 50, 136, 90], ⟨areaIndex (5,6,7), true, (50777/250000)⟩⟩, ⟨.polynomial 14, [117, 47, 14, 137, 115, 46, 91], ⟨areaIndex (6,7,9), true, (138207/1000000)⟩⟩, ⟨.polynomial 16, [18, 31, 109, 143, 122, 138, 83], ⟨areaIndex (0,5,6), true, (154657/1000000)⟩⟩, ⟨.polynomial 17, [108, 144, 120, 139, 130, 0, 85], ⟨areaIndex (0,6,8), true, (69637/500000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (0,6,8), true, (69637/500000)⟩, ⟨areaIndex (0,5,6), true, (154657/1000000)⟩, ⟨areaIndex (6,7,9), true, (138207/1000000)⟩, ⟨areaIndex (5,6,7), true, (50777/250000)⟩, ⟨areaIndex (4,5,6), true, (259599/1000000)⟩, ⟨areaIndex (2,7,8), true, (33677/250000)⟩, ⟨areaIndex (3,8,9), true, (72933/500000)⟩, ⟨areaIndex (5,8,9), true, (13527/125000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 53, [23, 123, 14, 12, 140, 19, 86], ⟨areaIndex (0,4,6), true, (172041/1000000)⟩⟩, ⟨.polynomial 18, [142, 11, 2, 132, 141, 122, 91], ⟨areaIndex (3,5,6), true, (237933/1000000)⟩⟩, ⟨.polynomial 19, [143, 102, 3, 115, 142, 11, 32], ⟨areaIndex (0,4,7), true, (3847/31250)⟩⟩, ⟨.polynomial 54, [148, 143, 14], ⟨areaIndex (0,2,3), true, (287649/1000000)⟩⟩, ⟨.polynomial 22, [15, 127, 2], ⟨areaIndex (2,3,5), true, (216291/500000)⟩⟩, ⟨.polynomial 23, [132, 128, 9], ⟨areaIndex (2,4,5), true, (445599/1000000)⟩⟩, ⟨.polynomial 24, [132, 11, 105], ⟨areaIndex (2,4,8), true, (80177/250000)⟩⟩, ⟨.polynomial 25, [130, 127, 10], ⟨areaIndex (2,5,7), true, (97277/250000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (2,5,7), true, (97277/250000)⟩, ⟨areaIndex (2,4,8), true, (80177/250000)⟩, ⟨areaIndex (2,4,5), true, (445599/1000000)⟩, ⟨areaIndex (2,3,5), true, (216291/500000)⟩, ⟨areaIndex (0,2,3), true, (287649/1000000)⟩, ⟨areaIndex (0,4,7), true, (3847/31250)⟩, ⟨areaIndex (3,5,6), true, (237933/1000000)⟩, ⟨areaIndex (0,4,6), true, (172041/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 26, [91, 13, 104], ⟨areaIndex (2,5,7), false, (305811/500000)⟩⟩, ⟨.polynomial 27, [129, 127, 11], ⟨areaIndex (2,7,9), true, (324207/1000000)⟩⟩, ⟨.polynomial 28, [20, 128, 50], ⟨areaIndex (2,8,9), true, (12657/31250)⟩⟩, ⟨.polynomial 55, [124, 121, 20], ⟨areaIndex (3,4,5), true, (57039/200000)⟩⟩, ⟨.polynomial 56, [15, 108, 54], ⟨areaIndex (5,6,8), true, (78871/200000)⟩⟩, ⟨.polynomial 30, [38, 107], ⟨areaIndex (0,3,7), true, (171897/1000000)⟩⟩, ⟨.polynomial 32, [4, 50], ⟨areaIndex (0,7,9), true, (29561/200000)⟩⟩, ⟨.polynomial 33, [4, 105], ⟨areaIndex (0,8,9), true, (8857/50000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (0,8,9), true, (8857/50000)⟩, ⟨areaIndex (0,7,9), true, (29561/200000)⟩, ⟨areaIndex (0,3,7), true, (171897/1000000)⟩, ⟨areaIndex (5,6,8), true, (78871/200000)⟩, ⟨areaIndex (3,4,5), true, (57039/200000)⟩, ⟨areaIndex (2,8,9), true, (12657/31250)⟩, ⟨areaIndex (2,7,9), true, (324207/1000000)⟩, ⟨areaIndex (2,5,7), false, (305811/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 7,8, true⟩, [110, 27, 156, 161, 150, 21, 122], ⟨areaIndex (6,7,8), true, (101949/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 7,9, false⟩, [111, 28, 157, 162, 2, 7, 122], ⟨areaIndex (6,7,9), true, (31093/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 8,9, false⟩, [112, 29, 158, 163, 2, 7, 24], ⟨areaIndex (6,8,9), true, (20881/100000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 3,6, true⟩, [108, 118, 153, 16, 159, 33, 47], ⟨areaIndex (3,6,7), true, (6173/50000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [108, 116, 154, 55, 16, 15, 151], ⟨areaIndex (2,3,7), true, (37421/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [108, 134, 147, 0, 33, 162, 160], ⟨areaIndex (0,5,7), true, (201453/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,5, false⟩, [109, 135, 148, 1, 16, 10], ⟨areaIndex (4,5,7), true, (102977/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,3, false⟩, [107, 27, 146, 150, 44, 18], ⟨areaIndex (2,3,6), true, (103223/1000000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (2,3,6), true, (103223/1000000)⟩, ⟨areaIndex (4,5,7), true, (102977/1000000)⟩, ⟨areaIndex (0,5,7), true, (201453/1000000)⟩, ⟨areaIndex (2,3,7), true, (37421/250000)⟩, ⟨areaIndex (3,6,7), true, (6173/50000)⟩, ⟨areaIndex (6,8,9), true, (20881/100000)⟩, ⟨areaIndex (6,7,9), true, (31093/200000)⟩, ⟨areaIndex (6,7,8), true, (101949/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 2,8, false⟩, [108, 28, 147, 151, 17, 145], ⟨areaIndex (2,6,8), true, (34191/250000)⟩⟩, ⟨.barycentric ⟨(2,7,5), 6, 3,5, true⟩, [16, 28, 145, 148, 111, 135], ⟨areaIndex (3,5,6), false, (509857/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,5), 6, 3,8, false⟩, [17, 29, 146, 149, 157, 135, 132], ⟨areaIndex (3,6,8), true, (60641/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,1, true⟩, [110, 14, 2, 150, 173, 165, 40], ⟨areaIndex (0,1,6), true, (1467/15625)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,6, false⟩, [109, 5, 138, 141, 168, 27, 29], ⟨areaIndex (0,6,7), true, (115733/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [58, 12, 125, 32, 24, 5, 160], ⟨areaIndex (2,3,7), true, (152231/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,8, false⟩, [59, 13, 126, 33, 151, 5], ⟨areaIndex (2,7,8), true, (69497/500000)⟩⟩, ⟨.polynomial 35, [176, 2, 151], ⟨areaIndex (0,2,7), true, (301733/1000000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (0,2,7), true, (301733/1000000)⟩, ⟨areaIndex (2,7,8), true, (69497/500000)⟩, ⟨areaIndex (2,3,7), true, (152231/1000000)⟩, ⟨areaIndex (0,6,7), true, (115733/1000000)⟩, ⟨areaIndex (0,1,6), true, (1467/15625)⟩, ⟨areaIndex (3,6,8), true, (60641/500000)⟩, ⟨areaIndex (3,5,6), false, (509857/1000000)⟩, ⟨areaIndex (2,6,8), true, (34191/250000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 36, [177, 32, 7], ⟨areaIndex (0,2,8), true, (184519/500000)⟩⟩, ⟨.polynomial 37, [19, 30, 146], ⟨areaIndex (0,3,4), true, (388001/1000000)⟩⟩, ⟨.polynomial 38, [12, 168, 130], ⟨areaIndex (0,5,8), true, (387453/1000000)⟩⟩, ⟨.polynomial 39, [5, 161, 148], ⟨areaIndex (2,3,4), true, (338231/1000000)⟩⟩, ⟨.polynomial 1, [12, 159, 34], ⟨areaIndex (2,3,5), true, (108539/250000)⟩⟩, ⟨.polynomial 41, [163, 6, 136], ⟨areaIndex (2,4,8), true, (162497/500000)⟩⟩, ⟨.polynomial 42, [158, 156, 20], ⟨areaIndex (2,7,9), true, (68293/200000)⟩⟩, ⟨.polynomial 43, [14, 157, 20], ⟨areaIndex (2,8,9), true, (219287/500000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (2,8,9), true, (219287/500000)⟩, ⟨areaIndex (2,7,9), true, (68293/200000)⟩, ⟨areaIndex (2,4,8), true, (162497/500000)⟩, ⟨areaIndex (2,3,5), true, (108539/250000)⟩, ⟨areaIndex (2,3,4), true, (338231/1000000)⟩, ⟨areaIndex (0,5,8), true, (387453/1000000)⟩, ⟨areaIndex (0,3,4), true, (388001/1000000)⟩, ⟨areaIndex (0,2,8), true, (184519/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 44, [153, 150, 17], ⟨areaIndex (3,4,5), true, (288977/1000000)⟩⟩, ⟨.polynomial 45, [154, 21, 141], ⟨areaIndex (3,4,6), true, (15473/50000)⟩⟩, ⟨.polynomial 46, [188, 7, 9, 180, 134], ⟨areaIndex (0,1,8), true, (101961/1000000)⟩⟩, ⟨.polynomial 47, [189, 164, 10, 167, 125], ⟨areaIndex (0,2,5), true, (187353/1000000)⟩⟩, ⟨.polynomial 48, [8, 167, 7, 171, 128], ⟨areaIndex (2,3,6), true, (13013/125000)⟩⟩, ⟨.polynomial 6, [172, 166, 7, 168, 129], ⟨areaIndex (2,6,8), true, (68671/500000)⟩⟩, ⟨.polynomial 49, [40, 159, 172, 5, 133], ⟨areaIndex (4,5,7), true, (10351/100000)⟩⟩, ⟨.polynomial 50, [41, 145, 171, 149, 127], ⟨areaIndex (2,5,9), true, (28147/250000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (2,5,9), true, (28147/250000)⟩, ⟨areaIndex (4,5,7), true, (10351/100000)⟩, ⟨areaIndex (2,6,8), true, (68671/500000)⟩, ⟨areaIndex (2,3,6), true, (13013/125000)⟩, ⟨areaIndex (0,2,5), true, (187353/1000000)⟩, ⟨areaIndex (0,1,8), true, (101961/1000000)⟩, ⟨areaIndex (3,4,6), true, (15473/50000)⟩, ⟨areaIndex (3,4,5), true, (288977/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 51, [169, 150, 0, 151, 132], ⟨areaIndex (5,8,9), true, (54357/500000)⟩⟩, ⟨.polynomial 52, [180, 0, 9, 158, 132], ⟨areaIndex (3,8,9), true, (157831/1000000)⟩⟩, ⟨.polynomial 11, [171, 33, 4, 146, 79], ⟨areaIndex (2,7,8), true, (139083/1000000)⟩⟩, ⟨.polynomial 12, [45, 191, 174, 17, 178, 192, 145], ⟨areaIndex (4,5,6), true, (33743/125000)⟩⟩, ⟨.polynomial 13, [175, 38, 172, 193, 44, 192, 146], ⟨areaIndex (5,6,7), true, (211451/1000000)⟩⟩, ⟨.polynomial 16, [16, 25, 164, 198, 177, 193, 138], ⟨areaIndex (0,5,6), true, (78483/500000)⟩⟩, ⟨.polynomial 17, [163, 199, 175, 194, 185, 0, 140], ⟨areaIndex (0,6,8), true, (139559/1000000)⟩⟩, ⟨.polynomial 53, [21, 178, 13, 11, 195, 49, 141], ⟨areaIndex (0,4,6), true, (179953/1000000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (0,4,6), true, (179953/1000000)⟩, ⟨areaIndex (0,6,8), true, (139559/1000000)⟩, ⟨areaIndex (0,5,6), true, (78483/500000)⟩, ⟨areaIndex (5,6,7), true, (211451/1000000)⟩, ⟨areaIndex (4,5,6), true, (33743/125000)⟩, ⟨areaIndex (2,7,8), true, (139083/1000000)⟩, ⟨areaIndex (3,8,9), true, (157831/1000000)⟩, ⟨areaIndex (5,8,9), true, (54357/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 18, [197, 10, 2, 187, 196, 177, 146], ⟨areaIndex (3,5,6), true, (238767/1000000)⟩⟩, ⟨.polynomial 19, [198, 157, 3, 170, 197, 10, 31], ⟨areaIndex (0,4,7), true, (124927/1000000)⟩⟩, ⟨.polynomial 22, [13, 181, 1], ⟨areaIndex (2,3,5), true, (435871/1000000)⟩⟩, ⟨.polynomial 23, [186, 182, 7], ⟨areaIndex (2,4,5), true, (56993/125000)⟩⟩, ⟨.polynomial 24, [186, 9, 159], ⟨areaIndex (2,4,8), true, (325083/1000000)⟩⟩, ⟨.polynomial 25, [184, 181, 8], ⟨areaIndex (2,5,7), true, (397451/1000000)⟩⟩, ⟨.polynomial 26, [145, 11, 158], ⟨areaIndex (2,5,7), false, (607247/1000000)⟩⟩, ⟨.polynomial 28, [17, 181, 44], ⟨areaIndex (2,8,9), true, (27447/62500)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (2,8,9), true, (27447/62500)⟩, ⟨areaIndex (2,5,7), false, (607247/1000000)⟩, ⟨areaIndex (2,5,7), true, (397451/1000000)⟩, ⟨areaIndex (2,4,8), true, (325083/1000000)⟩, ⟨areaIndex (2,4,5), true, (56993/125000)⟩, ⟨areaIndex (2,3,5), true, (435871/1000000)⟩, ⟨areaIndex (0,4,7), true, (124927/1000000)⟩, ⟨areaIndex (3,5,6), true, (238767/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 55, [177, 174, 17], ⟨areaIndex (3,4,5), true, (28951/100000)⟩⟩, ⟨.polynomial 56, [12, 161, 48], ⟨areaIndex (5,6,8), true, (254/625)⟩⟩, ⟨.polynomial 30, [34, 160], ⟨areaIndex (0,3,7), true, (1739/10000)⟩⟩, ⟨.polynomial 32, [28, 103], ⟨areaIndex (0,7,9), true, (155673/1000000)⟩⟩, ⟨.polynomial 33, [4, 158], ⟨areaIndex (0,8,9), true, (192067/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 7,8, true⟩, [163, 24, 209, 214, 203, 18, 175], ⟨areaIndex (6,7,8), true, (12861/125000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 7,9, false⟩, [164, 25, 210, 215, 2, 31, 175], ⟨areaIndex (6,7,9), true, (161369/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 8,9, false⟩, [165, 26, 211, 216, 2, 7, 21], ⟨areaIndex (6,8,9), true, (11321/50000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (6,8,9), true, (11321/50000)⟩, ⟨areaIndex (6,7,9), true, (161369/1000000)⟩, ⟨areaIndex (6,7,8), true, (12861/125000)⟩, ⟨areaIndex (0,8,9), true, (192067/1000000)⟩, ⟨areaIndex (0,7,9), true, (155673/1000000)⟩, ⟨areaIndex (0,3,7), true, (1739/10000)⟩, ⟨areaIndex (5,6,8), true, (254/625)⟩, ⟨areaIndex (3,4,5), true, (28951/100000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,8,4), 7, 3,6, true⟩, [161, 171, 206, 14, 212, 30, 45], ⟨areaIndex (3,6,7), true, (62213/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 4,5, false⟩, [160, 186, 199, 43, 13, 8], ⟨areaIndex (4,5,7), true, (52521/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,3, false⟩, [158, 22, 197, 201, 38, 15], ⟨areaIndex (2,3,6), true, (20867/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,8, false⟩, [159, 23, 198, 202, 14, 196], ⟨areaIndex (2,6,8), true, (68677/500000)⟩⟩, ⟨.barycentric ⟨(2,7,5), 6, 3,5, true⟩, [13, 23, 196, 199, 162, 186], ⟨areaIndex (3,5,6), false, (101621/200000)⟩⟩, ⟨.barycentric ⟨(2,7,5), 6, 3,8, false⟩, [14, 24, 197, 200, 208, 186, 183], ⟨areaIndex (3,6,8), true, (24297/200000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,1, true⟩, [161, 12, 2, 201, 224, 216, 35], ⟨areaIndex (0,1,6), true, (11749/125000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,5, true⟩, [162, 175, 28, 17, 35, 44], ⟨areaIndex (0,5,7), true, (204231/1000000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (0,5,7), true, (204231/1000000)⟩, ⟨areaIndex (0,1,6), true, (11749/125000)⟩, ⟨areaIndex (3,6,8), true, (24297/200000)⟩, ⟨areaIndex (3,5,6), false, (101621/200000)⟩, ⟨areaIndex (2,6,8), true, (68677/500000)⟩, ⟨areaIndex (2,3,6), true, (20867/200000)⟩, ⟨areaIndex (4,5,7), true, (52521/500000)⟩, ⟨areaIndex (3,6,7), true, (62213/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,8,5), 7, 2,3, true⟩, [163, 176, 29, 18, 166, 125], ⟨areaIndex (2,3,7), false, (4309/10000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,6, false⟩, [162, 7, 191, 194, 221, 25, 27], ⟨areaIndex (0,6,7), true, (14673/125000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [111, 12, 178, 29, 23, 7, 213], ⟨areaIndex (2,3,7), true, (153497/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,8, false⟩, [112, 13, 179, 30, 204, 7], ⟨areaIndex (2,7,8), true, (14017/100000)⟩⟩, ⟨.polynomial 35, [229, 2, 204], ⟨areaIndex (0,2,7), true, (37923/125000)⟩⟩, ⟨.polynomial 36, [230, 30, 9], ⟨areaIndex (0,2,8), true, (369913/1000000)⟩⟩, ⟨.polynomial 37, [19, 28, 199], ⟨areaIndex (0,3,4), true, (391827/1000000)⟩⟩, ⟨.polynomial 38, [7, 221, 183], ⟨areaIndex (0,5,8), true, (390231/1000000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (0,5,8), true, (390231/1000000)⟩, ⟨areaIndex (0,3,4), true, (391827/1000000)⟩, ⟨areaIndex (0,2,8), true, (369913/1000000)⟩, ⟨areaIndex (0,2,7), true, (37923/125000)⟩, ⟨areaIndex (2,7,8), true, (14017/100000)⟩, ⟨areaIndex (2,3,7), true, (153497/1000000)⟩, ⟨areaIndex (0,6,7), true, (14673/125000)⟩, ⟨areaIndex (2,3,7), false, (4309/10000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 39, [5, 214, 201], ⟨areaIndex (2,3,4), true, (339497/1000000)⟩⟩, ⟨.polynomial 1, [14, 212, 32], ⟨areaIndex (2,3,5), true, (218051/500000)⟩⟩, ⟨.polynomial 41, [216, 6, 189], ⟨areaIndex (2,4,8), true, (32617/100000)⟩⟩, ⟨.polynomial 42, [211, 209, 20], ⟨areaIndex (2,7,9), true, (347369/1000000)⟩⟩, ⟨.polynomial 43, [16, 210, 20], ⟨areaIndex (2,8,9), true, (228387/500000)⟩⟩, ⟨.polynomial 45, [206, 20, 193], ⟨areaIndex (3,4,6), true, (155213/500000)⟩⟩, ⟨.polynomial 46, [240, 6, 8, 232, 186], ⟨areaIndex (0,1,8), true, (51227/500000)⟩⟩, ⟨.polynomial 47, [241, 216, 9, 219, 177], ⟨areaIndex (0,2,5), true, (37523/200000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (0,2,5), true, (37523/200000)⟩, ⟨areaIndex (0,1,8), true, (51227/500000)⟩, ⟨areaIndex (3,4,6), true, (155213/500000)⟩, ⟨areaIndex (2,8,9), true, (228387/500000)⟩, ⟨areaIndex (2,7,9), true, (347369/1000000)⟩, ⟨areaIndex (2,4,8), true, (32617/100000)⟩, ⟨areaIndex (2,3,5), true, (218051/500000)⟩, ⟨areaIndex (2,3,4), true, (339497/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 48, [7, 219, 6, 223, 180], ⟨areaIndex (2,3,6), true, (104537/1000000)⟩⟩, ⟨.polynomial 6, [224, 218, 6, 220, 181], ⟨areaIndex (2,6,8), true, (137501/1000000)⟩⟩, ⟨.polynomial 57, [2, 194, 10, 36, 181], ⟨areaIndex (0,5,7), true, (8223/40000)⟩⟩, ⟨.polynomial 50, [39, 197, 223, 201, 179], ⟨areaIndex (2,5,9), true, (5713/50000)⟩⟩, ⟨.polynomial 51, [221, 202, 0, 203, 184], ⟨areaIndex (5,8,9), true, (108939/1000000)⟩⟩, ⟨.polynomial 58, [227, 211, 39, 214, 20], ⟨areaIndex (4,5,7), true, (26463/250000)⟩⟩, ⟨.polynomial 52, [233, 1, 9, 211, 185], ⟨areaIndex (3,8,9), true, (81953/500000)⟩⟩, ⟨.polynomial 11, [224, 33, 5, 199, 132], ⟨areaIndex (2,7,8), true, (140193/1000000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (2,7,8), true, (140193/1000000)⟩, ⟨areaIndex (3,8,9), true, (81953/500000)⟩, ⟨areaIndex (4,5,7), true, (26463/250000)⟩, ⟨areaIndex (5,8,9), true, (108939/1000000)⟩, ⟨areaIndex (2,5,9), true, (5713/50000)⟩, ⟨areaIndex (0,5,7), true, (8223/40000)⟩, ⟨areaIndex (2,6,8), true, (137501/1000000)⟩, ⟨areaIndex (2,3,6), true, (104537/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 12, [44, 244, 227, 17, 231, 245, 198], ⟨areaIndex (4,5,6), true, (54597/200000)⟩⟩, ⟨.polynomial 13, [228, 38, 225, 246, 43, 245, 199], ⟨areaIndex (5,6,7), true, (213671/1000000)⟩⟩, ⟨.polynomial 16, [16, 27, 217, 251, 230, 246, 191], ⟨areaIndex (0,5,6), true, (2458/15625)⟩⟩, ⟨.polynomial 17, [216, 252, 228, 247, 238, 0, 193], ⟨areaIndex (0,6,8), true, (69801/500000)⟩⟩, ⟨.polynomial 53, [21, 231, 14, 12, 248, 48, 194], ⟨areaIndex (0,4,6), true, (45513/250000)⟩⟩, ⟨.polynomial 18, [250, 11, 2, 240, 249, 230, 199], ⟨areaIndex (3,5,6), true, (11947/50000)⟩⟩, ⟨.polynomial 19, [251, 210, 3, 223, 250, 8, 33], ⟨areaIndex (0,4,7), true, (2517/20000)⟩⟩, ⟨.polynomial 59, [12, 245, 207], ⟨areaIndex (0,5,8), true, (15663/40000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (0,5,8), true, (15663/40000)⟩, ⟨areaIndex (0,4,7), true, (2517/20000)⟩, ⟨areaIndex (3,5,6), true, (11947/50000)⟩, ⟨areaIndex (0,4,6), true, (45513/250000)⟩, ⟨areaIndex (0,6,8), true, (69801/500000)⟩, ⟨areaIndex (0,5,6), true, (2458/15625)⟩, ⟨areaIndex (5,6,7), true, (213671/1000000)⟩, ⟨areaIndex (4,5,6), true, (54597/200000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 22, [15, 235, 2], ⟨areaIndex (2,3,5), true, (436477/1000000)⟩⟩, ⟨.polynomial 23, [240, 236, 8], ⟨areaIndex (2,4,5), true, (91797/200000)⟩⟩, ⟨.polynomial 24, [240, 10, 213], ⟨areaIndex (2,4,8), true, (326193/1000000)⟩⟩, ⟨.polynomial 25, [238, 235, 9], ⟨areaIndex (2,5,7), true, (399671/1000000)⟩⟩, ⟨.polynomial 26, [199, 12, 212], ⟨areaIndex (2,5,7), false, (606137/1000000)⟩⟩, ⟨.polynomial 28, [19, 235, 45], ⟨areaIndex (2,8,9), true, (456921/1000000)⟩⟩, ⟨.polynomial 56, [12, 214, 48], ⟨areaIndex (5,6,8), true, (409559/1000000)⟩⟩, ⟨.polynomial 30, [34, 213], ⟨areaIndex (0,3,7), true, (174851/1000000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (0,3,7), true, (174851/1000000)⟩, ⟨areaIndex (5,6,8), true, (409559/1000000)⟩, ⟨areaIndex (2,8,9), true, (456921/1000000)⟩, ⟨areaIndex (2,5,7), false, (606137/1000000)⟩, ⟨areaIndex (2,5,7), true, (399671/1000000)⟩, ⟨areaIndex (2,4,8), true, (326193/1000000)⟩, ⟨areaIndex (2,4,5), true, (91797/200000)⟩, ⟨areaIndex (2,3,5), true, (436477/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 32, [28, 156], ⟨areaIndex (0,7,9), true, (31673/200000)⟩⟩, ⟨.polynomial 33, [3, 211], ⟨areaIndex (0,8,9), true, (99919/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 7,8, true⟩, [216, 25, 262, 267, 256, 18, 228], ⟨areaIndex (6,7,8), true, (51563/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 7,9, false⟩, [217, 26, 263, 268, 2, 31, 228], ⟨areaIndex (6,7,9), true, (40837/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 8,9, false⟩, [218, 27, 264, 269, 2, 6, 21], ⟨areaIndex (6,8,9), true, (235447/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 3,6, true⟩, [214, 224, 259, 14, 265, 31, 47], ⟨areaIndex (3,6,7), true, (62307/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,3, false⟩, [210, 21, 249, 253, 37, 13], ⟨areaIndex (2,3,6), true, (104587/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,8, false⟩, [211, 22, 250, 254, 12, 248], ⟨areaIndex (2,6,8), true, (4297/31250)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (2,6,8), true, (4297/31250)⟩, ⟨areaIndex (2,3,6), true, (104587/1000000)⟩, ⟨areaIndex (3,6,7), true, (62307/500000)⟩, ⟨areaIndex (6,8,9), true, (235447/1000000)⟩, ⟨areaIndex (6,7,9), true, (40837/250000)⟩, ⟨areaIndex (6,7,8), true, (51563/500000)⟩, ⟨areaIndex (0,8,9), true, (99919/500000)⟩, ⟨areaIndex (0,7,9), true, (31673/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(2,7,5), 6, 3,5, true⟩, [11, 22, 248, 251, 214, 238], ⟨areaIndex (3,5,6), false, (507657/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,5), 6, 3,8, false⟩, [12, 23, 249, 252, 260, 238, 235], ⟨areaIndex (3,6,8), true, (60769/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,1, true⟩, [213, 11, 2, 253, 276, 268, 35], ⟨areaIndex (0,1,6), true, (94047/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,5, true⟩, [214, 227, 27, 15, 35, 19], ⟨areaIndex (0,5,7), true, (207247/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 2,3, true⟩, [215, 228, 28, 16, 218, 177], ⟨areaIndex (2,3,7), false, (429567/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,6, false⟩, [214, 31, 243, 246, 273, 24, 26], ⟨areaIndex (0,6,7), true, (117779/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [163, 11, 230, 28, 21, 7, 265], ⟨areaIndex (2,3,7), true, (9611/62500)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,8, false⟩, [164, 12, 231, 29, 256, 7], ⟨areaIndex (2,7,8), true, (35117/250000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (2,7,8), true, (35117/250000)⟩, ⟨areaIndex (2,3,7), true, (9611/62500)⟩, ⟨areaIndex (0,6,7), true, (117779/1000000)⟩, ⟨areaIndex (2,3,7), false, (429567/1000000)⟩, ⟨areaIndex (0,5,7), true, (207247/1000000)⟩, ⟨areaIndex (0,1,6), true, (94047/1000000)⟩, ⟨areaIndex (3,6,8), true, (60769/500000)⟩, ⟨areaIndex (3,5,6), false, (507657/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 35, [281, 2, 256], ⟨areaIndex (0,2,7), true, (303779/1000000)⟩⟩, ⟨.polynomial 36, [282, 29, 9], ⟨areaIndex (0,2,8), true, (185053/500000)⟩⟩, ⟨.polynomial 37, [18, 27, 251], ⟨areaIndex (0,3,4), true, (393701/1000000)⟩⟩, ⟨.polynomial 38, [7, 273, 235], ⟨areaIndex (0,5,8), true, (393247/1000000)⟩⟩, ⟨.polynomial 39, [5, 266, 253], ⟨areaIndex (2,3,4), true, (5309/15625)⟩⟩, ⟨.polynomial 1, [14, 264, 31], ⟨areaIndex (2,3,5), true, (436527/1000000)⟩⟩, ⟨.polynomial 41, [268, 6, 241], ⟨areaIndex (2,4,8), true, (81617/250000)⟩⟩, ⟨.polynomial 42, [263, 261, 19], ⟨areaIndex (2,7,9), true, (87337/250000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (2,7,9), true, (87337/250000)⟩, ⟨areaIndex (2,4,8), true, (81617/250000)⟩, ⟨areaIndex (2,3,5), true, (436527/1000000)⟩, ⟨areaIndex (2,3,4), true, (5309/15625)⟩, ⟨areaIndex (0,5,8), true, (393247/1000000)⟩, ⟨areaIndex (0,3,4), true, (393701/1000000)⟩, ⟨areaIndex (0,2,8), true, (185053/500000)⟩, ⟨areaIndex (0,2,7), true, (303779/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 43, [16, 262, 19], ⟨areaIndex (2,8,9), true, (465951/1000000)⟩⟩, ⟨.polynomial 45, [258, 19, 245], ⟨areaIndex (3,4,6), true, (155307/500000)⟩⟩, ⟨.polynomial 46, [292, 6, 8, 284, 238], ⟨areaIndex (0,1,8), true, (51443/500000)⟩⟩, ⟨.polynomial 47, [293, 268, 9, 271, 229], ⟨areaIndex (0,2,5), true, (187673/1000000)⟩⟩, ⟨.polynomial 48, [7, 271, 6, 275, 232], ⟨areaIndex (2,3,6), true, (13079/125000)⟩⟩, ⟨.polynomial 6, [276, 270, 6, 272, 233], ⟨areaIndex (2,6,8), true, (137541/1000000)⟩⟩, ⟨.polynomial 57, [2, 246, 10, 34, 233], ⟨areaIndex (0,5,7), true, (4161/20000)⟩⟩, ⟨.polynomial 50, [37, 249, 275, 253, 231], ⟨areaIndex (2,5,9), true, (114751/1000000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (2,5,9), true, (114751/1000000)⟩, ⟨areaIndex (0,5,7), true, (4161/20000)⟩, ⟨areaIndex (2,6,8), true, (137541/1000000)⟩, ⟨areaIndex (2,3,6), true, (13079/125000)⟩, ⟨areaIndex (0,2,5), true, (187673/1000000)⟩, ⟨areaIndex (0,1,8), true, (51443/500000)⟩, ⟨areaIndex (3,4,6), true, (155307/500000)⟩, ⟨areaIndex (2,8,9), true, (465951/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 51, [273, 254, 0, 255, 236], ⟨areaIndex (5,8,9), true, (21801/200000)⟩⟩, ⟨.polynomial 58, [279, 263, 37, 266, 20], ⟨areaIndex (4,5,7), true, (106661/1000000)⟩⟩, ⟨.polynomial 52, [285, 1, 9, 263, 237], ⟨areaIndex (3,8,9), true, (166963/1000000)⟩⟩, ⟨.polynomial 11, [276, 32, 5, 251, 184], ⟨areaIndex (2,7,8), true, (70237/500000)⟩⟩, ⟨.polynomial 12, [42, 296, 279, 17, 283, 297, 250], ⟨areaIndex (4,5,6), true, (6851/25000)⟩⟩, ⟨.polynomial 13, [280, 37, 277, 298, 41, 297, 251], ⟨areaIndex (5,6,7), true, (214351/1000000)⟩⟩, ⟨.polynomial 16, [16, 27, 269, 303, 282, 298, 243], ⟨areaIndex (0,5,6), true, (4919/31250)⟩⟩, ⟨.polynomial 17, [268, 304, 280, 299, 290, 0, 245], ⟨areaIndex (0,6,8), true, (69807/500000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (0,6,8), true, (69807/500000)⟩, ⟨areaIndex (0,5,6), true, (4919/31250)⟩, ⟨areaIndex (5,6,7), true, (214351/1000000)⟩, ⟨areaIndex (4,5,6), true, (6851/25000)⟩, ⟨areaIndex (2,7,8), true, (70237/500000)⟩, ⟨areaIndex (3,8,9), true, (166963/1000000)⟩, ⟨areaIndex (4,5,7), true, (106661/1000000)⟩, ⟨areaIndex (5,8,9), true, (21801/200000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 53, [21, 283, 14, 12, 300, 46, 246], ⟨areaIndex (0,4,6), true, (18273/100000)⟩⟩, ⟨.polynomial 18, [302, 11, 2, 292, 301, 282, 251], ⟨areaIndex (3,5,6), true, (47797/200000)⟩⟩, ⟨.polynomial 19, [303, 262, 3, 275, 302, 8, 33], ⟨areaIndex (0,4,7), true, (126127/1000000)⟩⟩, ⟨.polynomial 59, [12, 297, 259], ⟨areaIndex (0,5,8), true, (7881/20000)⟩⟩, ⟨.polynomial 22, [15, 287, 2], ⟨areaIndex (2,3,5), true, (436617/1000000)⟩⟩, ⟨.polynomial 23, [292, 288, 8], ⟨areaIndex (2,4,5), true, (11501/25000)⟩⟩, ⟨.polynomial 24, [292, 10, 265], ⟨areaIndex (2,4,8), true, (163237/500000)⟩⟩, ⟨.polynomial 25, [290, 287, 9], ⟨areaIndex (2,5,7), true, (400351/1000000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (2,5,7), true, (400351/1000000)⟩, ⟨areaIndex (2,4,8), true, (163237/500000)⟩, ⟨areaIndex (2,4,5), true, (11501/25000)⟩, ⟨areaIndex (2,3,5), true, (436617/1000000)⟩, ⟨areaIndex (0,5,8), true, (7881/20000)⟩, ⟨areaIndex (0,4,7), true, (126127/1000000)⟩, ⟨areaIndex (3,5,6), true, (47797/200000)⟩, ⟨areaIndex (0,4,6), true, (18273/100000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 26, [251, 12, 264], ⟨areaIndex (2,5,7), false, (18933/31250)⟩⟩, ⟨.polynomial 28, [19, 287, 44], ⟨areaIndex (2,8,9), true, (116497/250000)⟩⟩, ⟨.polynomial 56, [12, 266, 47], ⟨areaIndex (5,6,8), true, (410477/1000000)⟩⟩, ⟨.polynomial 30, [34, 265], ⟨areaIndex (0,3,7), true, (175079/1000000)⟩⟩, ⟨.polynomial 32, [28, 208], ⟨areaIndex (0,7,9), true, (159267/1000000)⟩⟩, ⟨.polynomial 33, [3, 263], ⟨areaIndex (0,8,9), true, (50951/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 7,8, true⟩, [268, 25, 314, 319, 308, 18, 280], ⟨areaIndex (6,7,8), true, (51593/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 7,9, false⟩, [269, 26, 315, 320, 2, 31, 280], ⟨areaIndex (6,7,9), true, (32801/200000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (6,7,9), true, (32801/200000)⟩, ⟨areaIndex (6,7,8), true, (51593/500000)⟩, ⟨areaIndex (0,8,9), true, (50951/250000)⟩, ⟨areaIndex (0,7,9), true, (159267/1000000)⟩, ⟨areaIndex (0,3,7), true, (175079/1000000)⟩, ⟨areaIndex (5,6,8), true, (410477/1000000)⟩, ⟨areaIndex (2,8,9), true, (116497/250000)⟩, ⟨areaIndex (2,5,7), false, (18933/31250)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 8,9, false⟩, [270, 27, 316, 321, 2, 6, 21], ⟨areaIndex (6,8,9), true, (240021/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 3,6, true⟩, [266, 276, 311, 14, 317, 31, 47], ⟨areaIndex (3,6,7), true, (124657/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,3, false⟩, [262, 21, 301, 305, 37, 13], ⟨areaIndex (2,3,6), true, (26161/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,8, false⟩, [263, 22, 302, 306, 12, 300], ⟨areaIndex (2,6,8), true, (68771/500000)⟩⟩, ⟨.barycentric ⟨(2,7,5), 6, 3,5, true⟩, [11, 22, 300, 303, 266, 290], ⟨areaIndex (3,5,6), false, (507543/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,5), 6, 3,8, false⟩, [12, 23, 301, 304, 312, 290, 287], ⟨areaIndex (3,6,8), true, (121551/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,1, true⟩, [265, 11, 2, 305, 328, 320, 35], ⟨areaIndex (0,1,6), true, (18819/200000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,5, true⟩, [266, 279, 27, 15, 35, 19], ⟨areaIndex (0,5,7), true, (13047/62500)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (0,5,7), true, (13047/62500)⟩, ⟨areaIndex (0,1,6), true, (18819/200000)⟩, ⟨areaIndex (3,6,8), true, (121551/1000000)⟩, ⟨areaIndex (3,5,6), false, (507543/1000000)⟩, ⟨areaIndex (2,6,8), true, (68771/500000)⟩, ⟨areaIndex (2,3,6), true, (26161/250000)⟩, ⟨areaIndex (3,6,7), true, (124657/1000000)⟩, ⟨areaIndex (6,8,9), true, (240021/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(2,8,5), 7, 2,3, true⟩, [267, 280, 28, 16, 270, 229], ⟨areaIndex (2,3,7), false, (429159/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,6, false⟩, [266, 31, 295, 298, 325, 24, 26], ⟨areaIndex (0,6,7), true, (7369/62500)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [215, 11, 282, 28, 21, 7, 317], ⟨areaIndex (2,3,7), true, (38461/250000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,8, false⟩, [216, 12, 283, 29, 308, 7], ⟨areaIndex (2,7,8), true, (2196/15625)⟩⟩, ⟨.polynomial 35, [333, 2, 308], ⟨areaIndex (0,2,7), true, (9497/31250)⟩⟩, ⟨.polynomial 36, [334, 29, 9], ⟨areaIndex (0,2,8), true, (92539/250000)⟩⟩, ⟨.polynomial 37, [18, 27, 303], ⟨areaIndex (0,3,4), true, (197103/500000)⟩⟩, ⟨.polynomial 38, [7, 325, 287], ⟨areaIndex (0,5,8), true, (6168/15625)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (0,5,8), true, (6168/15625)⟩, ⟨areaIndex (0,3,4), true, (197103/500000)⟩, ⟨areaIndex (0,2,8), true, (92539/250000)⟩, ⟨areaIndex (0,2,7), true, (9497/31250)⟩, ⟨areaIndex (2,7,8), true, (2196/15625)⟩, ⟨areaIndex (2,3,7), true, (38461/250000)⟩, ⟨areaIndex (0,6,7), true, (7369/62500)⟩, ⟨areaIndex (2,3,7), false, (429159/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 39, [5, 318, 305], ⟨areaIndex (2,3,4), true, (84961/250000)⟩⟩, ⟨.polynomial 1, [14, 316, 31], ⟨areaIndex (2,3,5), true, (436629/1000000)⟩⟩, ⟨.polynomial 41, [320, 6, 293], ⟨areaIndex (2,4,8), true, (20409/62500)⟩⟩, ⟨.polynomial 42, [315, 313, 19], ⟨areaIndex (2,7,9), true, (70001/200000)⟩⟩, ⟨.polynomial 43, [16, 314, 19], ⟨areaIndex (2,8,9), true, (470563/1000000)⟩⟩, ⟨.polynomial 45, [310, 19, 297], ⟨areaIndex (3,4,6), true, (310657/1000000)⟩⟩, ⟨.polynomial 46, [344, 6, 8, 336, 290], ⟨areaIndex (0,1,8), true, (12887/125000)⟩⟩, ⟨.polynomial 47, [345, 320, 9, 323, 281], ⟨areaIndex (0,2,5), true, (187687/1000000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (0,2,5), true, (187687/1000000)⟩, ⟨areaIndex (0,1,8), true, (12887/125000)⟩, ⟨areaIndex (3,4,6), true, (310657/1000000)⟩, ⟨areaIndex (2,8,9), true, (470563/1000000)⟩, ⟨areaIndex (2,7,9), true, (70001/200000)⟩, ⟨areaIndex (2,4,8), true, (20409/62500)⟩, ⟨areaIndex (2,3,5), true, (436629/1000000)⟩, ⟨areaIndex (2,3,4), true, (84961/250000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 48, [7, 323, 6, 327, 284], ⟨areaIndex (2,3,6), true, (20931/200000)⟩⟩, ⟨.polynomial 6, [328, 322, 6, 324, 285], ⟨areaIndex (2,6,8), true, (137551/1000000)⟩⟩, ⟨.polynomial 57, [2, 298, 10, 34, 285], ⟨areaIndex (0,5,7), true, (3267/15625)⟩⟩, ⟨.polynomial 50, [37, 301, 327, 305, 283], ⟨areaIndex (2,5,9), true, (57461/500000)⟩⟩, ⟨.polynomial 51, [325, 306, 0, 307, 288], ⟨areaIndex (5,8,9), true, (27257/250000)⟩⟩, ⟨.polynomial 58, [331, 315, 37, 318, 20], ⟨areaIndex (4,5,7), true, (10691/100000)⟩⟩, ⟨.polynomial 52, [337, 1, 9, 315, 289], ⟨areaIndex (3,8,9), true, (168499/1000000)⟩⟩, ⟨.polynomial 11, [328, 32, 5, 303, 236], ⟨areaIndex (2,7,8), true, (28109/200000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (2,7,8), true, (28109/200000)⟩, ⟨areaIndex (3,8,9), true, (168499/1000000)⟩, ⟨areaIndex (4,5,7), true, (10691/100000)⟩, ⟨areaIndex (5,8,9), true, (27257/250000)⟩, ⟨areaIndex (2,5,9), true, (57461/500000)⟩, ⟨areaIndex (0,5,7), true, (3267/15625)⟩, ⟨areaIndex (2,6,8), true, (137551/1000000)⟩, ⟨areaIndex (2,3,6), true, (20931/200000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 12, [42, 348, 331, 17, 335, 349, 302], ⟨areaIndex (4,5,6), true, (137187/500000)⟩⟩, ⟨.polynomial 13, [332, 37, 329, 350, 41, 349, 303], ⟨areaIndex (5,6,7), true, (107273/500000)⟩⟩, ⟨.polynomial 16, [16, 27, 321, 355, 334, 350, 295], ⟨areaIndex (0,5,6), true, (31491/200000)⟩⟩, ⟨.polynomial 17, [320, 356, 332, 351, 342, 0, 297], ⟨areaIndex (0,6,8), true, (6981/50000)⟩⟩, ⟨.polynomial 53, [21, 335, 14, 12, 352, 46, 298], ⟨areaIndex (0,4,6), true, (182939/1000000)⟩⟩, ⟨.polynomial 18, [354, 11, 2, 344, 353, 334, 303], ⟨areaIndex (3,5,6), true, (239/1000)⟩⟩, ⟨.polynomial 19, [355, 314, 3, 327, 354, 8, 33], ⟨areaIndex (0,4,7), true, (126209/1000000)⟩⟩, ⟨.polynomial 60, [360, 3, 13], ⟨areaIndex (0,2,8), true, (370171/1000000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (0,2,8), true, (370171/1000000)⟩, ⟨areaIndex (0,4,7), true, (126209/1000000)⟩, ⟨areaIndex (3,5,6), true, (239/1000)⟩, ⟨areaIndex (0,4,6), true, (182939/1000000)⟩, ⟨areaIndex (0,6,8), true, (6981/50000)⟩, ⟨areaIndex (0,5,6), true, (31491/200000)⟩, ⟨areaIndex (5,6,7), true, (107273/500000)⟩, ⟨areaIndex (4,5,6), true, (137187/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 59, [13, 350, 312], ⟨areaIndex (0,5,8), true, (24693/62500)⟩⟩, ⟨.polynomial 22, [16, 340, 3], ⟨areaIndex (2,3,5), true, (87331/200000)⟩⟩, ⟨.polynomial 23, [345, 341, 9], ⟨areaIndex (2,4,5), true, (230187/500000)⟩⟩, ⟨.polynomial 25, [342, 339, 9], ⟨areaIndex (2,5,7), true, (200273/500000)⟩⟩, ⟨.polynomial 26, [303, 12, 316], ⟨areaIndex (2,5,7), false, (121157/200000)⟩⟩, ⟨.polynomial 28, [19, 339, 44], ⟨areaIndex (2,8,9), true, (117643/250000)⟩⟩, ⟨.polynomial 56, [12, 318, 47], ⟨areaIndex (5,6,8), true, (102683/250000)⟩⟩, ⟨.polynomial 30, [34, 317], ⟨areaIndex (0,3,7), true, (175151/1000000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (0,3,7), true, (175151/1000000)⟩, ⟨areaIndex (5,6,8), true, (102683/250000)⟩, ⟨areaIndex (2,8,9), true, (117643/250000)⟩, ⟨areaIndex (2,5,7), false, (121157/200000)⟩, ⟨areaIndex (2,5,7), true, (200273/500000)⟩, ⟨areaIndex (2,4,5), true, (230187/500000)⟩, ⟨areaIndex (2,3,5), true, (87331/200000)⟩, ⟨areaIndex (0,5,8), true, (24693/62500)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 32, [28, 260], ⟨areaIndex (0,7,9), true, (159567/1000000)⟩⟩, ⟨.polynomial 33, [3, 315], ⟨areaIndex (0,8,9), true, (12863/62500)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 7,8, true⟩, [320, 25, 366, 371, 360, 18, 332], ⟨areaIndex (6,7,8), true, (51601/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 7,9, false⟩, [321, 26, 367, 372, 2, 31, 332], ⟨areaIndex (6,7,9), true, (164221/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 8,9, false⟩, [322, 27, 368, 373, 2, 6, 21], ⟨areaIndex (6,8,9), true, (121163/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 3,6, true⟩, [318, 328, 363, 14, 369, 31, 47], ⟨areaIndex (3,6,7), true, (124667/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,3, false⟩, [314, 21, 353, 357, 37, 12], ⟨areaIndex (2,3,6), true, (52329/500000)⟩⟩, ⟨.barycentric ⟨(2,7,5), 6, 3,5, true⟩, [10, 21, 351, 354, 317, 341], ⟨areaIndex (3,5,6), false, (253757/500000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (3,5,6), false, (253757/500000)⟩, ⟨areaIndex (2,3,6), true, (52329/500000)⟩, ⟨areaIndex (3,6,7), true, (124667/1000000)⟩, ⟨areaIndex (6,8,9), true, (121163/500000)⟩, ⟨areaIndex (6,7,9), true, (164221/1000000)⟩, ⟨areaIndex (6,7,8), true, (51601/500000)⟩, ⟨areaIndex (0,8,9), true, (12863/62500)⟩, ⟨areaIndex (0,7,9), true, (159567/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(2,7,5), 6, 3,8, false⟩, [11, 22, 352, 355, 363, 341, 338], ⟨areaIndex (3,6,8), true, (60777/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,1, true⟩, [316, 10, 31, 356, 379, 371, 34], ⟨areaIndex (0,1,6), true, (47059/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,5, true⟩, [317, 330, 26, 14, 34, 17], ⟨areaIndex (0,5,7), true, (10467/50000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 2,3, true⟩, [318, 331, 27, 15, 321, 280], ⟨areaIndex (2,3,7), false, (214521/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,6, false⟩, [317, 30, 346, 349, 376, 23, 25], ⟨areaIndex (0,6,7), true, (58973/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [266, 10, 333, 27, 19, 6, 368], ⟨areaIndex (2,3,7), true, (153861/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,8, false⟩, [267, 11, 334, 28, 359, 36], ⟨areaIndex (2,7,8), true, (140563/1000000)⟩⟩, ⟨.polynomial 35, [384, 2, 359], ⟨areaIndex (0,2,7), true, (151973/500000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (0,2,7), true, (151973/500000)⟩, ⟨areaIndex (2,7,8), true, (140563/1000000)⟩, ⟨areaIndex (2,3,7), true, (153861/1000000)⟩, ⟨areaIndex (0,6,7), true, (58973/500000)⟩, ⟨areaIndex (2,3,7), false, (214521/500000)⟩, ⟨areaIndex (0,5,7), true, (10467/50000)⟩, ⟨areaIndex (0,1,6), true, (47059/500000)⟩, ⟨areaIndex (3,6,8), true, (60777/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 37, [16, 25, 353], ⟨areaIndex (0,3,4), true, (9859/25000)⟩⟩, ⟨.polynomial 38, [6, 375, 337], ⟨areaIndex (0,5,8), true, (19767/50000)⟩⟩, ⟨.polynomial 39, [4, 368, 355], ⟨areaIndex (2,3,4), true, (339861/1000000)⟩⟩, ⟨.polynomial 1, [12, 366, 29], ⟨areaIndex (2,3,5), true, (218329/500000)⟩⟩, ⟨.polynomial 41, [370, 5, 343], ⟨areaIndex (2,4,8), true, (326563/1000000)⟩⟩, ⟨.polynomial 42, [365, 363, 17], ⟨areaIndex (2,7,9), true, (350221/1000000)⟩⟩, ⟨.polynomial 43, [44, 364, 17], ⟨areaIndex (2,8,9), true, (472877/1000000)⟩⟩, ⟨.polynomial 45, [360, 17, 347], ⟨areaIndex (3,4,6), true, (310667/1000000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (3,4,6), true, (310667/1000000)⟩, ⟨areaIndex (2,8,9), true, (472877/1000000)⟩, ⟨areaIndex (2,7,9), true, (350221/1000000)⟩, ⟨areaIndex (2,4,8), true, (326563/1000000)⟩, ⟨areaIndex (2,3,5), true, (218329/500000)⟩, ⟨areaIndex (2,3,4), true, (339861/1000000)⟩, ⟨areaIndex (0,5,8), true, (19767/50000)⟩, ⟨areaIndex (0,3,4), true, (9859/25000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 46, [394, 6, 32, 386, 340], ⟨areaIndex (0,1,8), true, (103177/1000000)⟩⟩, ⟨.polynomial 47, [395, 370, 33, 373, 331], ⟨areaIndex (0,2,5), true, (46923/250000)⟩⟩, ⟨.polynomial 48, [7, 373, 6, 377, 334], ⟨areaIndex (2,3,6), true, (104661/1000000)⟩⟩, ⟨.polynomial 6, [378, 372, 6, 374, 335], ⟨areaIndex (2,6,8), true, (68777/500000)⟩⟩, ⟨.polynomial 57, [2, 348, 10, 32, 335], ⟨areaIndex (0,5,7), true, (209461/1000000)⟩⟩, ⟨.polynomial 50, [34, 351, 377, 355, 333], ⟨areaIndex (2,5,9), true, (3593/31250)⟩⟩, ⟨.polynomial 51, [375, 356, 0, 357, 338], ⟨areaIndex (5,8,9), true, (21807/200000)⟩⟩, ⟨.polynomial 58, [381, 365, 35, 368, 19], ⟨areaIndex (4,5,7), true, (53491/500000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (4,5,7), true, (53491/500000)⟩, ⟨areaIndex (5,8,9), true, (21807/200000)⟩, ⟨areaIndex (2,5,9), true, (3593/31250)⟩, ⟨areaIndex (0,5,7), true, (209461/1000000)⟩, ⟨areaIndex (2,6,8), true, (68777/500000)⟩, ⟨areaIndex (2,3,6), true, (104661/1000000)⟩, ⟨areaIndex (0,2,5), true, (46923/250000)⟩, ⟨areaIndex (0,1,8), true, (103177/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 52, [387, 1, 9, 365, 339], ⟨areaIndex (3,8,9), true, (169269/1000000)⟩⟩, ⟨.polynomial 11, [378, 30, 5, 353, 286], ⟨areaIndex (2,7,8), true, (35141/250000)⟩⟩, ⟨.polynomial 12, [39, 398, 381, 17, 385, 399, 352], ⟨areaIndex (4,5,6), true, (274479/1000000)⟩⟩, ⟨.polynomial 13, [382, 35, 379, 400, 39, 399, 353], ⟨areaIndex (5,6,7), true, (53651/250000)⟩⟩, ⟨.polynomial 16, [16, 26, 371, 405, 384, 400, 345], ⟨areaIndex (0,5,6), true, (78737/500000)⟩⟩, ⟨.polynomial 17, [370, 406, 382, 401, 392, 0, 347], ⟨areaIndex (0,6,8), true, (69811/500000)⟩⟩, ⟨.polynomial 53, [21, 385, 14, 12, 402, 43, 348], ⟨areaIndex (0,4,6), true, (45751/250000)⟩⟩, ⟨.polynomial 18, [404, 11, 2, 394, 403, 384, 353], ⟨areaIndex (3,5,6), true, (47801/200000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (3,5,6), true, (47801/200000)⟩, ⟨areaIndex (0,4,6), true, (45751/250000)⟩, ⟨areaIndex (0,6,8), true, (69811/500000)⟩, ⟨areaIndex (0,5,6), true, (78737/500000)⟩, ⟨areaIndex (5,6,7), true, (53651/250000)⟩, ⟨areaIndex (4,5,6), true, (274479/1000000)⟩, ⟨areaIndex (2,7,8), true, (35141/250000)⟩, ⟨areaIndex (3,8,9), true, (169269/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 19, [405, 364, 3, 377, 404, 8, 32], ⟨areaIndex (0,4,7), true, (126233/1000000)⟩⟩, ⟨.polynomial 60, [410, 3, 13], ⟨areaIndex (0,2,8), true, (5784/15625)⟩⟩, ⟨.polynomial 59, [13, 400, 362], ⟨areaIndex (0,5,8), true, (395461/1000000)⟩⟩, ⟨.polynomial 22, [16, 390, 3], ⟨areaIndex (2,3,5), true, (218333/500000)⟩⟩, ⟨.polynomial 23, [395, 391, 9], ⟨areaIndex (2,4,5), true, (460479/1000000)⟩⟩, ⟨.polynomial 25, [392, 389, 9], ⟨areaIndex (2,5,7), true, (100151/250000)⟩⟩, ⟨.polynomial 26, [353, 12, 366], ⟨areaIndex (2,5,7), false, (302883/500000)⟩⟩, ⟨.polynomial 28, [19, 389, 42], ⟨areaIndex (2,8,9), true, (5911/12500)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (2,8,9), true, (5911/12500)⟩, ⟨areaIndex (2,5,7), false, (302883/500000)⟩, ⟨areaIndex (2,5,7), true, (100151/250000)⟩, ⟨areaIndex (2,4,5), true, (460479/1000000)⟩, ⟨areaIndex (2,3,5), true, (218333/500000)⟩, ⟨areaIndex (0,5,8), true, (395461/1000000)⟩, ⟨areaIndex (0,2,8), true, (5784/15625)⟩, ⟨areaIndex (0,4,7), true, (126233/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 56, [12, 368, 45], ⟨areaIndex (5,6,8), true, (205403/500000)⟩⟩, ⟨.polynomial 30, [33, 367], ⟨areaIndex (0,3,7), true, (7007/40000)⟩⟩, ⟨.polynomial 32, [28, 310], ⟨areaIndex (0,7,9), true, (31933/200000)⟩⟩, ⟨.polynomial 33, [3, 365], ⟨areaIndex (0,8,9), true, (103409/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 7,8, true⟩, [370, 25, 416, 421, 410, 18, 382], ⟨areaIndex (6,7,8), true, (51603/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 7,9, false⟩, [371, 26, 417, 422, 2, 31, 382], ⟨areaIndex (6,7,9), true, (41073/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 8,9, false⟩, [372, 27, 418, 423, 2, 6, 21], ⟨areaIndex (6,8,9), true, (48697/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 3,6, true⟩, [368, 378, 413, 14, 419, 31, 46], ⟨areaIndex (3,6,7), true, (12467/100000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (3,6,7), true, (12467/100000)⟩, ⟨areaIndex (6,8,9), true, (48697/200000)⟩, ⟨areaIndex (6,7,9), true, (41073/250000)⟩, ⟨areaIndex (6,7,8), true, (51603/500000)⟩, ⟨areaIndex (0,8,9), true, (103409/500000)⟩, ⟨areaIndex (0,7,9), true, (31933/200000)⟩, ⟨areaIndex (0,3,7), true, (7007/40000)⟩, ⟨areaIndex (5,6,8), true, (205403/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 2,3, false⟩, [364, 21, 403, 407, 37, 12], ⟨areaIndex (2,3,6), true, (52331/500000)⟩⟩, ⟨.barycentric ⟨(2,7,5), 6, 3,5, true⟩, [10, 21, 401, 404, 367, 391], ⟨areaIndex (3,5,6), false, (253753/500000)⟩⟩, ⟨.barycentric ⟨(2,7,5), 6, 3,8, false⟩, [11, 22, 402, 405, 413, 391, 388], ⟨areaIndex (3,6,8), true, (24311/200000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,1, true⟩, [366, 10, 31, 406, 429, 421, 34], ⟨areaIndex (0,1,6), true, (94127/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,5, true⟩, [367, 380, 26, 14, 34, 17], ⟨areaIndex (0,5,7), true, (104773/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 2,3, true⟩, [368, 381, 27, 15, 371, 330], ⟨areaIndex (2,3,7), false, (429007/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,6, false⟩, [367, 30, 396, 399, 426, 23, 25], ⟨areaIndex (0,6,7), true, (117959/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [316, 10, 383, 27, 19, 6, 418], ⟨areaIndex (2,3,7), true, (76933/500000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (2,3,7), true, (76933/500000)⟩, ⟨areaIndex (0,6,7), true, (117959/1000000)⟩, ⟨areaIndex (2,3,7), false, (429007/1000000)⟩, ⟨areaIndex (0,5,7), true, (104773/500000)⟩, ⟨areaIndex (0,1,6), true, (94127/1000000)⟩, ⟨areaIndex (3,6,8), true, (24311/200000)⟩, ⟨areaIndex (3,5,6), false, (253753/500000)⟩, ⟨areaIndex (2,3,6), true, (52331/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 2,8, false⟩, [317, 11, 384, 28, 409, 36], ⟨areaIndex (2,7,8), true, (140569/1000000)⟩⟩, ⟨.polynomial 0, [434, 429, 8], ⟨areaIndex (0,2,3), true, (145331/500000)⟩⟩, ⟨.polynomial 35, [435, 3, 410], ⟨areaIndex (0,2,7), true, (303959/1000000)⟩⟩, ⟨.polynomial 37, [17, 26, 404], ⟨areaIndex (0,3,4), true, (49301/125000)⟩⟩, ⟨.polynomial 38, [7, 426, 388], ⟨areaIndex (0,5,8), true, (197773/500000)⟩⟩, ⟨.polynomial 39, [5, 419, 406], ⟨areaIndex (2,3,4), true, (169933/500000)⟩⟩, ⟨.polynomial 1, [13, 417, 30], ⟨areaIndex (2,3,5), true, (436667/1000000)⟩⟩, ⟨.polynomial 61, [378, 6, 391], ⟨areaIndex (2,5,7), false, (605761/1000000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (2,5,7), false, (605761/1000000)⟩, ⟨areaIndex (2,3,5), true, (436667/1000000)⟩, ⟨areaIndex (2,3,4), true, (169933/500000)⟩, ⟨areaIndex (0,5,8), true, (197773/500000)⟩, ⟨areaIndex (0,3,4), true, (49301/125000)⟩, ⟨areaIndex (0,2,7), true, (303959/1000000)⟩, ⟨areaIndex (0,2,3), true, (145331/500000)⟩, ⟨areaIndex (2,7,8), true, (140569/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 42, [416, 414, 18], ⟨areaIndex (2,7,9), true, (87573/250000)⟩⟩, ⟨.polynomial 43, [45, 415, 18], ⟨areaIndex (2,8,9), true, (474039/1000000)⟩⟩, ⟨.polynomial 45, [411, 18, 398], ⟨areaIndex (3,4,6), true, (31067/100000)⟩⟩, ⟨.polynomial 3, [9, 437, 445, 440, 391], ⟨areaIndex (0,3,1), true, (4819/50000)⟩⟩, ⟨.polynomial 46, [446, 7, 34, 438, 392], ⟨areaIndex (0,1,8), true, (51603/500000)⟩⟩, ⟨.polynomial 47, [447, 422, 35, 425, 383], ⟨areaIndex (0,2,5), true, (187693/1000000)⟩⟩, ⟨.polynomial 48, [8, 425, 7, 429, 386], ⟨areaIndex (2,3,6), true, (104663/1000000)⟩⟩, ⟨.polynomial 57, [1, 399, 10, 33, 386], ⟨areaIndex (0,5,7), true, (209587/1000000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (0,5,7), true, (209587/1000000)⟩, ⟨areaIndex (2,3,6), true, (104663/1000000)⟩, ⟨areaIndex (0,2,5), true, (187693/1000000)⟩, ⟨areaIndex (0,1,8), true, (51603/500000)⟩, ⟨areaIndex (0,3,1), true, (4819/50000)⟩, ⟨areaIndex (3,4,6), true, (31067/100000)⟩, ⟨areaIndex (2,8,9), true, (474039/1000000)⟩, ⟨areaIndex (2,7,9), true, (87573/250000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 50, [35, 402, 428, 406, 384], ⟨areaIndex (2,5,9), true, (7187/62500)⟩⟩, ⟨.polynomial 51, [426, 407, 0, 408, 389], ⟨areaIndex (5,8,9), true, (54519/500000)⟩⟩, ⟨.polynomial 58, [432, 416, 36, 419, 20], ⟨areaIndex (4,5,7), true, (107003/1000000)⟩⟩, ⟨.polynomial 52, [438, 1, 9, 416, 390], ⟨areaIndex (3,8,9), true, (21207/125000)⟩⟩, ⟨.polynomial 12, [39, 448, 431, 16, 435, 449, 402], ⟨areaIndex (4,5,6), true, (17157/62500)⟩⟩, ⟨.polynomial 13, [432, 35, 429, 450, 39, 449, 403], ⟨areaIndex (5,6,7), true, (214621/1000000)⟩⟩, ⟨.polynomial 16, [15, 26, 421, 455, 434, 450, 395], ⟨areaIndex (0,5,6), true, (157481/1000000)⟩⟩, ⟨.polynomial 17, [420, 456, 432, 451, 442, 0, 397], ⟨areaIndex (0,6,8), true, (139623/1000000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (0,6,8), true, (139623/1000000)⟩, ⟨areaIndex (0,5,6), true, (157481/1000000)⟩, ⟨areaIndex (5,6,7), true, (214621/1000000)⟩, ⟨areaIndex (4,5,6), true, (17157/62500)⟩, ⟨areaIndex (3,8,9), true, (21207/125000)⟩, ⟨areaIndex (4,5,7), true, (107003/1000000)⟩, ⟨areaIndex (5,8,9), true, (54519/500000)⟩, ⟨areaIndex (2,5,9), true, (7187/62500)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 53, [20, 435, 13, 10, 452, 43, 398], ⟨areaIndex (0,4,6), true, (11439/62500)⟩⟩, ⟨.polynomial 18, [454, 61, 2, 444, 453, 434, 403], ⟨areaIndex (3,5,6), true, (239007/1000000)⟩⟩, ⟨.polynomial 19, [455, 414, 3, 427, 454, 7, 32], ⟨areaIndex (0,4,7), true, (789/6250)⟩⟩, ⟨.polynomial 54, [460, 455, 12], ⟨areaIndex (0,2,3), true, (290663/1000000)⟩⟩, ⟨.polynomial 54, [410, 456, 13], ⟨areaIndex (0,2,6), false, (7367/31250)⟩⟩, ⟨.polynomial 60, [462, 5, 65], ⟨areaIndex (0,2,8), true, (370177/1000000)⟩⟩, ⟨.polynomial 59, [14, 452, 414], ⟨areaIndex (0,5,8), true, (395587/1000000)⟩⟩, ⟨.polynomial 22, [16, 442, 5], ⟨areaIndex (2,3,5), true, (43667/100000)⟩⟩]
def state49 : List Endpoint := [⟨areaIndex (2,3,5), true, (43667/100000)⟩, ⟨areaIndex (0,5,8), true, (395587/1000000)⟩, ⟨areaIndex (0,2,8), true, (370177/1000000)⟩, ⟨areaIndex (0,2,6), false, (7367/31250)⟩, ⟨areaIndex (0,2,3), true, (290663/1000000)⟩, ⟨areaIndex (0,4,7), true, (789/6250)⟩, ⟨areaIndex (3,5,6), true, (239007/1000000)⟩, ⟨areaIndex (0,4,6), true, (11439/62500)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 23, [447, 443, 11], ⟨areaIndex (2,4,5), true, (14391/31250)⟩⟩, ⟨.polynomial 25, [444, 441, 11], ⟨areaIndex (2,5,7), true, (400621/1000000)⟩⟩, ⟨.polynomial 55, [435, 432, 15], ⟨areaIndex (3,4,5), true, (293003/1000000)⟩⟩, ⟨.polynomial 56, [13, 419, 46], ⟨areaIndex (5,6,8), true, (410827/1000000)⟩⟩, ⟨.polynomial 30, [33, 418], ⟨areaIndex (0,3,7), true, (175183/1000000)⟩⟩, ⟨.polynomial 32, [28, 361], ⟨areaIndex (0,7,9), true, (159697/1000000)⟩⟩, ⟨.polynomial 33, [28, 416], ⟨areaIndex (0,8,9), true, (8293/40000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 7,8, true⟩, [421, 24, 467, 472, 461, 38, 433], ⟨areaIndex (6,7,8), true, (103207/1000000)⟩⟩]
def state50 : List Endpoint := [⟨areaIndex (6,7,8), true, (103207/1000000)⟩, ⟨areaIndex (0,8,9), true, (8293/40000)⟩, ⟨areaIndex (0,7,9), true, (159697/1000000)⟩, ⟨areaIndex (0,3,7), true, (175183/1000000)⟩, ⟨areaIndex (5,6,8), true, (410827/1000000)⟩, ⟨areaIndex (3,4,5), true, (293003/1000000)⟩, ⟨areaIndex (2,5,7), true, (400621/1000000)⟩, ⟨areaIndex (2,4,5), true, (14391/31250)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 7,9, false⟩, [422, 25, 468, 473, 2, 31, 433], ⟨areaIndex (6,7,9), true, (41079/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 8,9, false⟩, [423, 26, 469, 474, 2, 31, 21], ⟨areaIndex (6,8,9), true, (122033/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 3,6, true⟩, [419, 429, 464, 15, 470, 31, 47], ⟨areaIndex (3,6,7), true, (124671/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,5), 6, 3,5, true⟩, [35, 21, 451, 454, 417, 441], ⟨areaIndex (3,5,6), false, (31719/62500)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,1, true⟩, [415, 8, 80, 455, 478, 470, 31], ⟨areaIndex (0,1,6), true, (9413/100000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,5, true⟩, [416, 429, 44, 11, 31, 14], ⟨areaIndex (0,5,7), true, (104807/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 2,3, true⟩, [417, 430, 45, 12, 420, 379], ⟨areaIndex (2,3,7), false, (428997/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,6, false⟩, [416, 28, 445, 448, 475, 22, 24], ⟨areaIndex (0,6,7), true, (29491/250000)⟩⟩]
def state51 : List Endpoint := [⟨areaIndex (0,6,7), true, (29491/250000)⟩, ⟨areaIndex (2,3,7), false, (428997/1000000)⟩, ⟨areaIndex (0,5,7), true, (104807/500000)⟩, ⟨areaIndex (0,1,6), true, (9413/100000)⟩, ⟨areaIndex (3,5,6), false, (31719/62500)⟩, ⟨areaIndex (3,6,7), true, (124671/1000000)⟩, ⟨areaIndex (6,8,9), true, (122033/500000)⟩, ⟨areaIndex (6,7,9), true, (41079/250000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [365, 8, 432, 26, 16, 33, 467], ⟨areaIndex (2,3,7), true, (38467/250000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,8, false⟩, [366, 9, 433, 27, 458, 85], ⟨areaIndex (2,7,8), true, (14057/100000)⟩⟩, ⟨.polynomial 35, [483, 2, 458], ⟨areaIndex (0,2,7), true, (75991/250000)⟩⟩, ⟨.polynomial 37, [14, 24, 452], ⟨areaIndex (0,3,4), true, (394423/1000000)⟩⟩, ⟨.polynomial 38, [6, 474, 436], ⟨areaIndex (0,5,8), true, (197807/500000)⟩⟩, ⟨.polynomial 39, [4, 467, 454], ⟨areaIndex (2,3,4), true, (84967/250000)⟩⟩, ⟨.polynomial 41, [468, 4, 441], ⟨areaIndex (2,4,8), true, (32657/100000)⟩⟩, ⟨.polynomial 42, [463, 461, 14], ⟨areaIndex (2,7,9), true, (87579/250000)⟩⟩]
def state52 : List Endpoint := [⟨areaIndex (2,7,9), true, (87579/250000)⟩, ⟨areaIndex (2,4,8), true, (32657/100000)⟩, ⟨areaIndex (2,3,4), true, (84967/250000)⟩, ⟨areaIndex (0,5,8), true, (197807/500000)⟩, ⟨areaIndex (0,3,4), true, (394423/1000000)⟩, ⟨areaIndex (0,2,7), true, (75991/250000)⟩, ⟨areaIndex (2,7,8), true, (14057/100000)⟩, ⟨areaIndex (2,3,7), true, (38467/250000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 43, [92, 462, 14], ⟨areaIndex (2,8,9), true, (23731/50000)⟩⟩, ⟨.polynomial 45, [458, 14, 445], ⟨areaIndex (3,4,6), true, (310671/1000000)⟩⟩, ⟨.polynomial 62, [446, 445, 18], ⟨areaIndex (4,6,8), true, (289207/1000000)⟩⟩, ⟨.polynomial 46, [493, 6, 29, 485, 439], ⟨areaIndex (0,1,8), true, (20643/200000)⟩⟩, ⟨.polynomial 47, [494, 469, 30, 472, 430], ⟨areaIndex (0,2,5), true, (93847/500000)⟩⟩, ⟨.polynomial 6, [476, 470, 6, 472, 433], ⟨areaIndex (2,6,8), true, (27511/200000)⟩⟩, ⟨.polynomial 57, [1, 446, 9, 28, 433], ⟨areaIndex (0,5,7), true, (209627/1000000)⟩⟩, ⟨.polynomial 50, [30, 449, 475, 453, 431], ⟨areaIndex (2,5,9), true, (57499/500000)⟩⟩]
def state53 : List Endpoint := [⟨areaIndex (2,5,9), true, (57499/500000)⟩, ⟨areaIndex (0,5,7), true, (209627/1000000)⟩, ⟨areaIndex (2,6,8), true, (27511/200000)⟩, ⟨areaIndex (0,2,5), true, (93847/500000)⟩, ⟨areaIndex (0,1,8), true, (20643/200000)⟩, ⟨areaIndex (4,6,8), true, (289207/1000000)⟩, ⟨areaIndex (3,4,6), true, (310671/1000000)⟩, ⟨areaIndex (2,8,9), true, (23731/50000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 63, [29, 450, 463, 454, 432], ⟨areaIndex (3,5,9), true, (115917/1000000)⟩⟩, ⟨.polynomial 58, [479, 463, 31, 466, 18], ⟨areaIndex (4,5,7), true, (107009/1000000)⟩⟩, ⟨.polynomial 52, [485, 48, 9, 463, 437], ⟨areaIndex (3,8,9), true, (169849/1000000)⟩⟩, ⟨.polynomial 12, [34, 495, 478, 15, 482, 496, 449], ⟨areaIndex (4,5,6), true, (137261/500000)⟩⟩, ⟨.polynomial 13, [479, 31, 476, 497, 34, 496, 450], ⟨areaIndex (5,6,7), true, (107313/500000)⟩⟩, ⟨.polynomial 16, [37, 24, 468, 502, 481, 497, 442], ⟨areaIndex (0,5,6), true, (39371/250000)⟩⟩, ⟨.polynomial 64, [58, 485, 25, 16, 498, 486, 451], ⟨areaIndex (3,1,6), true, (116559/1000000)⟩⟩, ⟨.polynomial 53, [19, 482, 13, 10, 499, 38, 445], ⟨areaIndex (0,4,6), true, (18303/100000)⟩⟩]
def state54 : List Endpoint := [⟨areaIndex (0,4,6), true, (18303/100000)⟩, ⟨areaIndex (3,1,6), true, (116559/1000000)⟩, ⟨areaIndex (0,5,6), true, (39371/250000)⟩, ⟨areaIndex (5,6,7), true, (107313/500000)⟩, ⟨areaIndex (4,5,6), true, (137261/500000)⟩, ⟨areaIndex (3,8,9), true, (169849/1000000)⟩, ⟨areaIndex (4,5,7), true, (107009/1000000)⟩, ⟨areaIndex (3,5,9), true, (115917/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 18, [501, 10, 2, 491, 500, 481, 450], ⟨areaIndex (3,5,6), true, (7469/31250)⟩⟩, ⟨.polynomial 19, [502, 461, 3, 474, 501, 7, 29], ⟨areaIndex (0,4,7), true, (63121/500000)⟩⟩, ⟨.polynomial 60, [507, 50, 12], ⟨areaIndex (0,2,8), true, (185089/500000)⟩⟩, ⟨.polynomial 59, [12, 497, 459], ⟨areaIndex (0,5,8), true, (395627/1000000)⟩⟩, ⟨.polynomial 22, [61, 487, 3], ⟨areaIndex (2,3,5), true, (436671/1000000)⟩⟩, ⟨.polynomial 23, [492, 488, 9], ⟨areaIndex (2,4,5), true, (230261/500000)⟩⟩, ⟨.polynomial 25, [489, 486, 9], ⟨areaIndex (2,5,7), true, (200313/500000)⟩⟩, ⟨.polynomial 28, [17, 485, 37], ⟨areaIndex (2,8,9), true, (474621/1000000)⟩⟩]
def state55 : List Endpoint := [⟨areaIndex (2,8,9), true, (474621/1000000)⟩, ⟨areaIndex (2,5,7), true, (200313/500000)⟩, ⟨areaIndex (2,4,5), true, (230261/500000)⟩, ⟨areaIndex (2,3,5), true, (436671/1000000)⟩, ⟨areaIndex (0,5,8), true, (395627/1000000)⟩, ⟨areaIndex (0,2,8), true, (185089/500000)⟩, ⟨areaIndex (0,4,7), true, (63121/500000)⟩, ⟨areaIndex (3,5,6), true, (7469/31250)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 56, [11, 464, 40], ⟨areaIndex (5,6,8), true, (410833/1000000)⟩⟩, ⟨.polynomial 30, [30, 463], ⟨areaIndex (0,3,7), true, (87593/500000)⟩⟩, ⟨.polynomial 32, [26, 406], ⟨areaIndex (0,7,9), true, (39927/250000)⟩⟩, ⟨.polynomial 33, [3, 461], ⟨areaIndex (0,8,9), true, (207579/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 7,9, false⟩, [466, 69, 512, 517, 1, 28, 477], ⟨areaIndex (6,7,9), true, (164323/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 8,9, false⟩, [467, 70, 513, 518, 1, 5, 18], ⟨areaIndex (6,8,9), true, (122179/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,9, false⟩, [461, 487, 500, 37, 22, 21, 476], ⟨areaIndex (5,7,9), true, (99329/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,1, true⟩, [458, 6, 25, 498, 521, 513, 27], ⟨areaIndex (0,1,6), true, (94131/1000000)⟩⟩]
def state56 : List Endpoint := [⟨areaIndex (0,1,6), true, (94131/1000000)⟩, ⟨areaIndex (5,7,9), true, (99329/1000000)⟩, ⟨areaIndex (6,8,9), true, (122179/500000)⟩, ⟨areaIndex (6,7,9), true, (164323/1000000)⟩, ⟨areaIndex (0,8,9), true, (207579/1000000)⟩, ⟨areaIndex (0,7,9), true, (39927/250000)⟩, ⟨areaIndex (0,3,7), true, (87593/500000)⟩, ⟨areaIndex (5,6,8), true, (410833/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(2,8,5), 7, 0,5, true⟩, [459, 472, 38, 9, 27, 12], ⟨areaIndex (0,5,7), true, (52409/250000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 2,3, true⟩, [460, 473, 39, 10, 463, 422], ⟨areaIndex (2,3,7), false, (214497/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,6, false⟩, [459, 24, 488, 491, 518, 18, 20], ⟨areaIndex (0,6,7), true, (23593/200000)⟩⟩, ⟨.polynomial 35, [524, 0, 499], ⟨areaIndex (0,2,7), true, (60793/200000)⟩⟩, ⟨.polynomial 37, [10, 18, 493], ⟨areaIndex (0,3,4), true, (98607/250000)⟩⟩, ⟨.polynomial 38, [4, 515, 477], ⟨areaIndex (0,5,8), true, (98909/250000)⟩⟩, ⟨.polynomial 42, [502, 500, 9], ⟨areaIndex (2,7,9), true, (350323/1000000)⟩⟩, ⟨.polynomial 43, [33, 501, 9], ⟨areaIndex (2,8,9), true, (474913/1000000)⟩⟩]
def state57 : List Endpoint := [⟨areaIndex (2,8,9), true, (474913/1000000)⟩, ⟨areaIndex (2,7,9), true, (350323/1000000)⟩, ⟨areaIndex (0,5,8), true, (98909/250000)⟩, ⟨areaIndex (0,3,4), true, (98607/250000)⟩, ⟨areaIndex (0,2,7), true, (60793/200000)⟩, ⟨areaIndex (0,6,7), true, (23593/200000)⟩, ⟨areaIndex (2,3,7), false, (214497/500000)⟩, ⟨areaIndex (0,5,7), true, (52409/250000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 46, [530, 2, 21, 522, 476], ⟨areaIndex (0,1,8), true, (51609/500000)⟩⟩, ⟨.polynomial 58, [511, 495, 18, 498, 7], ⟨areaIndex (4,5,7), true, (107011/1000000)⟩⟩, ⟨.polynomial 12, [20, 526, 509, 5, 513, 527, 480], ⟨areaIndex (4,5,6), true, (10981/40000)⟩⟩, ⟨.polynomial 13, [510, 17, 507, 528, 20, 527, 481], ⟨areaIndex (5,6,7), true, (53657/250000)⟩⟩, ⟨.polynomial 16, [23, 12, 499, 533, 512, 528, 473], ⟨areaIndex (0,5,6), true, (31497/200000)⟩⟩, ⟨.polynomial 19, [530, 489, 0, 502, 529, 3, 57], ⟨areaIndex (0,4,7), true, (126243/1000000)⟩⟩, ⟨.polynomial 65, [0, 524, 489], ⟨areaIndex (0,4,8), true, (312243/1000000)⟩⟩, ⟨.polynomial 23, [518, 514, 4], ⟨areaIndex (2,4,5), true, (18421/40000)⟩⟩]
def state58 : List Endpoint := [⟨areaIndex (2,4,5), true, (18421/40000)⟩, ⟨areaIndex (0,4,8), true, (312243/1000000)⟩, ⟨areaIndex (0,4,7), true, (126243/1000000)⟩, ⟨areaIndex (0,5,6), true, (31497/200000)⟩, ⟨areaIndex (5,6,7), true, (53657/250000)⟩, ⟨areaIndex (4,5,6), true, (10981/40000)⟩, ⟨areaIndex (4,5,7), true, (107011/1000000)⟩, ⟨areaIndex (0,1,8), true, (51609/500000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 25, [515, 512, 4], ⟨areaIndex (2,5,7), true, (100157/250000)⟩⟩, ⟨.polynomial 55, [506, 503, 7], ⟨areaIndex (3,4,5), true, (293011/1000000)⟩⟩, ⟨.polynomial 56, [6, 490, 66], ⟨areaIndex (5,6,8), true, (82167/200000)⟩⟩, ⟨.polynomial 32, [12, 431], ⟨areaIndex (0,7,9), true, (4991/31250)⟩⟩, ⟨.polynomial 66, [2], ⟨areaIndex (3,5,1), false, (706989/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 7,9, false⟩, [491, 94, 537, 542, 1, 14, 502], ⟨areaIndex (6,7,9), true, (82163/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,1, true⟩, [481, 3, 48, 521, 544, 536, 13], ⟨areaIndex (0,1,6), true, (23533/250000)⟩⟩]
def state59 : List Endpoint := [⟨areaIndex (0,1,6), true, (23533/250000)⟩, ⟨areaIndex (6,7,9), true, (82163/500000)⟩, ⟨areaIndex (3,5,1), false, (706989/1000000)⟩, ⟨areaIndex (0,7,9), true, (4991/31250)⟩, ⟨areaIndex (5,6,8), true, (82167/200000)⟩, ⟨areaIndex (3,4,5), true, (293011/1000000)⟩, ⟨areaIndex (2,5,7), true, (100157/250000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-290663/1000000),[])]
def factor1 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-185089/500000),[])]
def factor2 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-312243/1000000),[])]
def factor4 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-84967/250000),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-32657/100000),[])]
def factor9 : Polynomial := [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1]), ((-347/500),[])]
def factor10 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-474913/1000000),[])]
def factor11 : Polynomial := [((21579/40000),[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])]
def factor12 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor13 : Polynomial := [((706989/1000000),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor14 : Polynomial := [(-1,[4, 5]), (1,[2, 5]), (-1,[2]), ((706989/1000000),[])]
def factor15 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[1, 7]), (1,[0, 1]), (-1,[0, 6]), ((7367/31250),[])]
def factor18 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-104663/1000000),[])]
def factor19 : Polynomial := [(-1,[2, 7]), (1,[1, 7]), ((247407/1000000),[])]
def factor20 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-289207/1000000),[])]
def factor21 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-23533/250000),[])]
def factor22 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-116559/1000000),[])]
def factor23 : Polynomial := [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8]), ((-60793/200000),[])]
def factor24 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-38467/250000),[])]
def factor25 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-93/1000),[])]
def factor26 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-99329/1000000),[])]
def factor27 : Polynomial := [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8]), ((-126243/1000000),[])]
def factor28 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-103207/1000000),[])]
def factor29 : Polynomial := [(1,[6, 9]), (-1,[3, 6]), (-1,[9]), (-1,[7, 8]), (1,[7]), (1,[3, 8]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-82163/500000),[])]
def factor31 : Polynomial := [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6]), ((-93/1000),[])]
def factor32 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]
def factor33 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor34 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-100157/250000),[])]
def factor35 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor36 : Polynomial := [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[5]),(-1,[3])]
def factor38 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor39 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor40 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor41 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor42 : Polynomial := [(1,[4]),(-1,[3])]
def factor43 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
namespace CoordinateRelation44
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation44
def factor44 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation45
def rel : Relation := Relation.quad (2,3,8,4) [7] false
end CoordinateRelation45
def factor45 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation46
def rel : Relation := Relation.quad (2,8,4,5) [6, 7] false
end CoordinateRelation46
def factor46 : Polynomial := [((32/125),[]), (-1,[1]), (-1,[3, 4]), (-1,[11]), (1,[1, 11]), (1,[3, 10])]
namespace CoordinateRelation47
def rel : Relation := Relation.quad (2,8,4,6) [7] false
end CoordinateRelation47
def factor47 : Polynomial := [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (-1,[11]), (1,[1, 11]), (1,[3, 10]), ((-449/1000),[])]
namespace CoordinateRelation48
def rel : Relation := Relation.quad (3,8,4,5) [7] false
end CoordinateRelation48
def factor48 : Polynomial := [((551/1000),[]), (-1,[2]), (-1,[3, 4]), (-1,[11]), (1,[2, 11]), (1,[3, 10])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44, factor45, factor46, factor47, factor48]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state59, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨areaIndex (0,2,3), true, (290663/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((290663/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,2,8), true, (185089/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((185089/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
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
  · have he := hb (⟨areaIndex (0,4,8), true, (312243/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((312243/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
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
  · have he := hb (⟨areaIndex (2,3,4), true, (84967/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((84967/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,4,8), true, (32657/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((32657/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,8), true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,8,9), true, (474913/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)
    change (((474913/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,8,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,4,5), true, (18421/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)
    change (((18421/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,5)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,5), true, (293011/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((293011/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,5,1), false, (706989/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((706989/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,2,6), false, (7367/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,2,6)) ≤ (((7367/31250):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,6), true, (104663/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((104663/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,6), false, (247407/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (2,3,6)) ≤ (((247407/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,6,8), true, (289207/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((289207/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,6), true, (23533/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((23533/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,1,6), true, (116559/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((116559/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,2,7), true, (60793/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)
    change (((60793/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,7)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,7), true, (38467/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((38467/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,7,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,7,9), true, (99329/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((99329/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,7), true, (126243/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)
    change (((126243/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (6,7,8), true, (103207/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((103207/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,6,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (6,7,9), true, (82163/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((82163/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,3,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,5,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,7), true, (100157/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((100157/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,7,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,4,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor43
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation44.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation44.rel.index facts true).getD [] = (CoordinateRelation44.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation44.rel.terms) hs (by decide +kernel) hr
    unfold factor44
    norm_num [CoordinateRelation44.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation45.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation45.rel.index facts true).getD [] = (CoordinateRelation45.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation45.rel.terms) hs (by decide +kernel) hr
    unfold factor45
    norm_num [CoordinateRelation45.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (2,8,4,5) [6, 7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation46.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation46.rel.index facts true).getD [] = (CoordinateRelation46.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation46.rel.terms) hs (by decide +kernel) hr
    unfold factor46
    norm_num [CoordinateRelation46.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (2,8,4,6) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation47.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation47.rel.index facts true).getD [] = (CoordinateRelation47.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation47.rel.terms) hs (by decide +kernel) hr
    unfold factor47
    norm_num [CoordinateRelation47.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,8,4,5) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation48.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation48.rel.index facts true).getD [] = (CoordinateRelation48.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation48.rel.terms) hs (by decide +kernel) hr
    unfold factor48
    norm_num [CoordinateRelation48.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((235923/500000),(505219/1000000)), ((207321/1000000),(248013/1000000)), ((782641/1000000),(823333/1000000)), ((58923/100000),(751847/1000000)), ((4847/8000),(751847/1000000)), ((354769/500000),(83459/100000)), ((321689/1000000),(240379/500000)), ((76407/500000),(331123/1000000)), ((130681/200000),(54657/62500)), ((124091/500000),(626011/1000000)), ((4577/5000),1), ((27157/200000),(416713/1000000)), ((207321/1000000),(496111/1000000)), ((3407/4000),1)]

def box0 : Box := [((96503/250000),(31657/55000)), ((189609/1000000),(74301/200000)), ((125699/200000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((127269/200000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((643137/1000000),1), ((31/251),(141063/250000)), ((31/251),(31657/55000)), ((578633/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(96503/250000)⟩, ⟨0,1,false,(74301/200000)⟩, ⟨0,2,true,(125699/200000)⟩, ⟨1,10,true,(643137/1000000)⟩, ⟨2,1,true,(189609/1000000)⟩, ⟨2,5,true,(127269/200000)⟩, ⟨3,11,false,(141063/250000)⟩, ⟨4,13,true,(578633/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((96503/250000),(31657/55000)), ((189609/1000000),(287457/1000000)), ((125699/200000),(220/251)), ((538371/1000000),(220/251)), ((23343/55000),(220/251)), ((127269/200000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((4577/5000),1), ((135393/1000000),(118379/250000)), ((189609/1000000),(31657/55000)), ((578633/1000000),1)]
def cutGroup1 : List Cut := [⟨5,12,true,(189609/1000000)⟩, ⟨6,11,true,(135393/1000000)⟩, ⟨7,3,true,(123699/250000)⟩, ⟨8,3,true,(538371/1000000)⟩, ⟨8,10,true,(687377/1000000)⟩, ⟨8,11,false,(118379/250000)⟩, ⟨9,1,false,(287457/1000000)⟩, ⟨9,10,true,(4577/5000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((96503/250000),(31657/55000)), ((189609/1000000),(287457/1000000)), ((125699/200000),(54657/62500)), ((538371/1000000),(220/251)), ((89069/200000),(751847/1000000)), ((127269/200000),(83459/100000)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((4577/5000),1), ((135393/1000000),(118379/250000)), ((189609/1000000),(31657/55000)), ((84119/125000),1)]
def cutGroup2 : List Cut := [⟨10,13,true,(586029/1000000)⟩, ⟨11,4,false,(83947/100000)⟩, ⟨12,2,false,(54657/62500)⟩, ⟨13,4,false,(154859/200000)⟩, ⟨14,4,false,(751847/1000000)⟩, ⟨15,13,true,(84119/125000)⟩, ⟨16,4,true,(89069/200000)⟩, ⟨16,5,false,(83459/100000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((96503/250000),(31657/55000)), ((189609/1000000),(287457/1000000)), ((125699/200000),(54657/62500)), ((538371/1000000),(220/251)), ((89069/200000),(751847/1000000)), ((127269/200000),(83459/100000)), ((41969/200000),(574729/1000000)), ((76407/500000),(725453/1000000)), ((31/251),(220/251)), ((31/251),(220/251)), ((4577/5000),1), ((135393/1000000),(118379/250000)), ((189609/1000000),(496111/1000000)), ((3407/4000),1)]
def cutGroup3 : List Cut := [⟨16,12,false,(496111/1000000)⟩, ⟨16,13,true,(3407/4000)⟩, ⟨17,6,false,(806201/1000000)⟩, ⟨18,7,true,(76407/500000)⟩, ⟨19,7,false,(725453/1000000)⟩, ⟨20,6,false,(609761/1000000)⟩, ⟨21,6,true,(41969/200000)⟩, ⟨22,6,false,(574729/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((96503/250000),(31657/55000)), ((189609/1000000),(287457/1000000)), ((125699/200000),(54657/62500)), ((538371/1000000),(220/251)), ((89069/200000),(751847/1000000)), ((127269/200000),(83459/100000)), ((41969/200000),(574729/1000000)), ((76407/500000),(6263/12500)), ((188909/500000),(54657/62500)), ((123503/500000),(699169/1000000)), ((4577/5000),1), ((135393/1000000),(118379/250000)), ((189609/1000000),(496111/1000000)), ((3407/4000),1)]
def cutGroup4 : List Cut := [⟨22,7,false,(6263/12500)⟩, ⟨23,8,true,(188909/500000)⟩, ⟨24,9,true,(14041/62500)⟩, ⟨25,8,false,(54657/62500)⟩, ⟨26,9,false,(26887/31250)⟩, ⟨27,9,false,(712491/1000000)⟩, ⟨28,9,true,(123503/500000)⟩, ⟨29,9,false,(699169/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((96503/250000),(31657/55000)), ((189609/1000000),(287457/1000000)), ((125699/200000),(54657/62500)), ((538371/1000000),(220/251)), ((89069/200000),(751847/1000000)), ((127269/200000),(83459/100000)), ((321689/1000000),(240379/500000)), ((76407/500000),(331123/1000000)), ((130681/200000),(54657/62500)), ((124091/500000),(626011/1000000)), ((4577/5000),1), ((135393/1000000),(118379/250000)), ((189609/1000000),(496111/1000000)), ((3407/4000),1)]
def cutGroup5 : List Cut := [⟨30,8,true,(390761/1000000)⟩, ⟨31,6,false,(240379/500000)⟩, ⟨31,7,false,(331123/1000000)⟩, ⟨32,6,true,(321689/1000000)⟩, ⟨33,8,true,(296721/500000)⟩, ⟨34,8,true,(130681/200000)⟩, ⟨35,9,true,(124091/500000)⟩, ⟨36,9,false,(626011/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((96503/250000),(63883/125000)), ((207321/1000000),(287457/1000000)), ((125699/200000),(216729/250000)), ((538371/1000000),(751847/1000000)), ((89069/200000),(751847/1000000)), ((354769/500000),(83459/100000)), ((321689/1000000),(240379/500000)), ((76407/500000),(331123/1000000)), ((130681/200000),(54657/62500)), ((124091/500000),(626011/1000000)), ((4577/5000),1), ((27157/200000),(118379/250000)), ((207321/1000000),(496111/1000000)), ((3407/4000),1)]
def cutGroup6 : List Cut := [⟨37,3,false,(83459/100000)⟩, ⟨38,11,true,(27157/200000)⟩, ⟨39,2,false,(216729/250000)⟩, ⟨40,12,true,(207321/1000000)⟩, ⟨41,0,false,(63883/125000)⟩, ⟨41,1,true,(207321/1000000)⟩, ⟨41,5,true,(354769/500000)⟩, ⟨42,3,false,(751847/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((96503/250000),(505219/1000000)), ((207321/1000000),(287457/1000000)), ((316939/500000),(823333/1000000)), ((58923/100000),(751847/1000000)), ((4847/8000),(751847/1000000)), ((354769/500000),(83459/100000)), ((321689/1000000),(240379/500000)), ((76407/500000),(331123/1000000)), ((130681/200000),(54657/62500)), ((124091/500000),(626011/1000000)), ((4577/5000),1), ((27157/200000),(416713/1000000)), ((207321/1000000),(496111/1000000)), ((3407/4000),1)]
def cutGroup7 : List Cut := [⟨42,4,true,(538371/1000000)⟩, ⟨43,0,false,(505219/1000000)⟩, ⟨43,4,true,(4847/8000)⟩, ⟨44,2,true,(316939/500000)⟩, ⟨45,3,true,(58923/100000)⟩, ⟨46,11,false,(217617/500000)⟩, ⟨47,11,false,(416713/1000000)⟩, ⟨48,2,false,(823333/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def cutGroup8 : List Cut := [⟨0,0,true,(235923/500000)⟩, ⟨0,1,false,(248013/1000000)⟩, ⟨0,2,true,(782641/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state59, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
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
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state59, e.Holds (areaVars W)) : False := by
  have hbox := coordinate_bounds p hs hb
  have hf := coordinateFactors_hold p hs hb
  exact factor2.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor2 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 3)
    (hACP : OrientHolds false (Bracket.eval W (0,3,6)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : False := by
  have hs := signs_hold p hc hACP hBEP hBFP hCFQ hFQR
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
  exact coordinate_false p hs hstate59

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_RE.Rmpmmp
