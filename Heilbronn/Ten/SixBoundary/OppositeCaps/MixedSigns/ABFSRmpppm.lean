module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABFS
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal

/-! The scalar contradiction of the AB/FS route rmpppm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_FS.Rmpppm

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

open MixedSigns.AB_FS (base)

def facts : List SFact := [Bracket.fact (2,9,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (6,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (6,9,2) false, Bracket.fact (7,8,1) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,2) false, Bracket.fact (6,8,0) false, Bracket.fact (7,8,9) true, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,5) true, Bracket.fact (4,7,9) false, Bracket.fact (7,2,4) true, Bracket.fact (4,6,1) false, Bracket.fact (7,2,1) false, Bracket.fact (3,6,5) false, Bracket.fact (7,0,4) true, Bracket.fact (7,0,3) true, Bracket.fact (2,6,4) false, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) true, Bracket.fact (2,1,6) true, Bracket.fact (3,7,9) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) true :: Bracket.fact (2,1,6) true :: Bracket.fact (3,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) true hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (2,6,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 2) (W 6) (W 0) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 4 (j := 1) (k := 5) (by decide) (by decide)) ((hP 4).le) (p.vertex_edge_nonneg 4 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 2 6 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,0,4)) (sg := true) ht0 (by decide)) (Bracket.read_sound (b := (0,2,4)) (sg := true) ht0 (by decide))
    apply Bracket.fact_intro (2,6,4) false
    exact h
  let tb1 := (Bracket.fact (2,6,4) false) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (7,0,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 0) (W 7) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 2 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 2).le) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 7 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,1,3)) (sg := true) ht1 (by decide)) (Bracket.read_sound (b := (1,0,3)) (sg := true) ht1 (by decide))
    apply Bracket.fact_intro (7,0,3) true
    change 0 < sarea (W 7) (W 0) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb2 := (Bracket.fact (7,0,3) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (7,0,4) true) := by
    have hout : ¬ InTriangle (W 4) (W 0) (W 7) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 4 (j := 1) (k := 4) (by decide) (by decide)) ((hQ 4).le) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 7 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,1,4)) (sg := true) ht2 (by decide)) (Bracket.read_sound (b := (1,0,4)) (sg := true) ht2 (by decide))
    apply Bracket.fact_intro (7,0,4) true
    change 0 < sarea (W 7) (W 0) (W 4)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb3 := (Bracket.fact (7,0,4) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (3,6,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 3) (W 6) (W 2) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 5) (by decide) (by decide)) ((hP 5).le) (p.vertex_edge_nonneg 5 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 3 6 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,5)) (sg := true) ht3 (by decide)) (Bracket.read_sound (b := (2,3,5)) (sg := true) ht3 (by decide))
    apply Bracket.fact_intro (3,6,5) false
    exact h
  let tb4 := (Bracket.fact (3,6,5) false) :: tb3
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
  have hf5 : SFact.Holds W (Bracket.fact (4,6,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 4) (W 6) (W 2) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 7 (j := 1) (k := 5) (by decide) (by decide)) ((hP 7).le) (p.vertex_edge_nonneg 7 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 4 6 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,1)) (sg := true) ht5 (by decide)) (Bracket.read_sound (b := (2,4,1)) (sg := true) ht5 (by decide))
    apply Bracket.fact_intro (4,6,1) false
    exact h
  let tb6 := (Bracket.fact (4,6,1) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (7,2,4) true) := by
    have hout : ¬ InTriangle (W 4) (W 2) (W 7) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 4 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 4).le) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 2 7 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,1,4)) (sg := true) ht6 (by decide)) (Bracket.read_sound (b := (1,2,4)) (sg := true) ht6 (by decide))
    apply Bracket.fact_intro (7,2,4) true
    change 0 < sarea (W 7) (W 2) (W 4)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb7 := (Bracket.fact (7,2,4) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 4) (W 7) (W 3) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 6).le) (p.vertex_edge_nonneg 6 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 4 7 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,3,9)) (sg := true) ht7 (by decide)) (Bracket.read_sound (b := (3,4,9)) (sg := true) ht7 (by decide))
    apply Bracket.fact_intro (4,7,9) false
    exact h
  let tb8 := (Bracket.fact (4,7,9) false) :: tb7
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
  have hf10 : SFact.Holds W (Bracket.fact (7,8,5) true) := by
    have hout : ¬ InTriangle (W 5) (W 8) (W 7) (W 3) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 5).le) (p.vertex_edge_nonneg 5 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 7 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,3,5)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (3,8,5)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (7,8,5) true
    change 0 < sarea (W 7) (W 8) (W 5)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb11 := (Bracket.fact (7,8,5) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (7,8,9) true) := by
    have hout : ¬ InTriangle (W 9) (W 8) (W 7) (W 3) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 6).le) (p.vertex_edge_nonneg 6 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 7 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,3,9)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (3,8,9)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (7,8,9) true
    change 0 < sarea (W 7) (W 8) (W 9)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb12 := (Bracket.fact (7,8,9) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (6,8,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 6) (W 8) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        ((hP 0)) (p.vertex_edge_nonneg 0 3) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 8 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,0)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (4,6,0)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (6,8,0) false
    exact h
  let tb13 := (Bracket.fact (6,8,0) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (6,8,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 6) (W 8) (W 4) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hP 1)) (p.vertex_edge_nonneg 1 3) (p.vertex_edge_nonneg 1 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 8 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,2)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (4,6,2)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (6,8,2) false
    exact h
  let tb14 := (Bracket.fact (6,8,2) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (7,8,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        ((hQ 0)) (p.vertex_edge_nonneg 0 3) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,0)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (4,7,0)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (7,8,0) false
    exact h
  let tb15 := (Bracket.fact (7,8,0) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (7,8,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hQ 1)) (p.vertex_edge_nonneg 1 3) (p.vertex_edge_nonneg 1 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,2)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (4,7,2)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (7,8,2) false
    exact h
  let tb16 := (Bracket.fact (7,8,2) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (7,8,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hQ 7)) (p.vertex_edge_nonneg 7 3) (p.vertex_edge_nonneg 7 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,1)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (4,7,1)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (7,8,1) false
    exact h
  let tb17 := (Bracket.fact (7,8,1) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (6,9,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 6) (W 9) (W 1) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hP 1)) (p.vertex_edge_nonneg 1 6) (p.vertex_edge_nonneg 1 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,2)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (1,6,2)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (6,9,2) false
    exact h
  let tb18 := (Bracket.fact (6,9,2) false) :: tb17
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
  have hf21 : SFact.Holds W (Bracket.fact (0,5,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 5) (V 0) (V 1) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 5) (j := 0) (k := 1) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [← sarea_cycle (V 5) (V 0) (V 1)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht21 (by decide)) (Bracket.read_sound (b := (2,5,7)) (sg := true) ht21 (by decide))
    apply Bracket.fact_intro (0,5,7) true
    change 0 < sarea (W 0) (W 5) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb22 := (Bracket.fact (0,5,7) true) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  have hf22 : SFact.Holds W (Bracket.fact (0,5,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 0) (V 5) (V 6) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 6 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 5 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hfar hnear
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 5 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,9,6)) (sg := true) ht22 (by decide)) (Bracket.read_sound (b := (9,0,6)) (sg := true) ht22 (by decide))
    apply Bracket.fact_intro (0,5,6) false
    exact h
  let tb23 := (Bracket.fact (0,5,6) false) :: tb22
  have ht23 : AllHold (SFact.Holds W) tb23 :=
    List.forall_mem_cons.mpr ⟨hf22,ht22⟩
  have hf23 : SFact.Holds W (Bracket.fact (2,9,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 1) (V 6) (V 0) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 6 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hnear hfar
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 9 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,0,7)) (sg := true) ht23 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht23 (by decide))
    apply Bracket.fact_intro (2,9,7) false
    exact h
  let tb24 := (Bracket.fact (2,9,7) false) :: tb23
  have ht24 : AllHold (SFact.Holds W) tb24 :=
    List.forall_mem_cons.mpr ⟨hf23,ht23⟩
  exact ht24

def seeds : List Endpoint := [⟨areaIndex (4,1,9), false, (31657/55000)⟩, ⟨areaIndex (4,5,1), false, (31657/55000)⟩, ⟨areaIndex (3,4,9), false, (2908323117/3465055000)⟩, ⟨areaIndex (3,4,5), false, (31657/55000)⟩, ⟨areaIndex (2,5,9), false, (189/251)⟩, ⟨areaIndex (2,5,1), false, (2908323117/3465055000)⟩, ⟨areaIndex (2,3,9), false, (189/251)⟩, ⟨areaIndex (0,8,9), false, (220/251)⟩, ⟨areaIndex (0,5,8), false, (220/251)⟩, ⟨areaIndex (0,5,1), false, (41580/63001)⟩, ⟨areaIndex (0,4,9), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,4,8), false, (189/251)⟩, ⟨areaIndex (0,4,1), false, (189/251)⟩, ⟨areaIndex (0,4,5), false, (69/100)⟩, ⟨areaIndex (0,3,9), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,3,1), false, (41580/63001)⟩, ⟨areaIndex (0,2,9), false, (31657/55000)⟩, ⟨areaIndex (0,2,1), false, (5983173/13805000)⟩, ⟨areaIndex (6,7,9), true, (93/1000)⟩, ⟨areaIndex (1,7,9), true, (93/1000)⟩, ⟨areaIndex (1,6,9), true, (93/1000)⟩, ⟨areaIndex (5,7,9), true, (93/1000)⟩, ⟨areaIndex (5,6,7), true, (93/1000)⟩, ⟨areaIndex (5,1,7), true, (93/1000)⟩, ⟨areaIndex (5,1,6), true, (279/1000)⟩, ⟨areaIndex (4,8,9), true, (93/1000)⟩, ⟨areaIndex (4,7,9), true, (93/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,9), true, (93/1000)⟩, ⟨areaIndex (4,5,8), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,1), true, (279/1000)⟩, ⟨areaIndex (3,8,9), true, (93/1000)⟩, ⟨areaIndex (3,7,9), true, (93/1000)⟩, ⟨areaIndex (3,6,9), true, (279/1000)⟩, ⟨areaIndex (3,1,9), true, (279/1000)⟩, ⟨areaIndex (3,5,8), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,9), true, (105001787101/607420000000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,5), true, (31/251)⟩, ⟨areaIndex (2,7,9), true, (93/1000)⟩, ⟨areaIndex (2,1,6), true, (93/1000)⟩, ⟨areaIndex (2,5,1), true, (279/1000)⟩, ⟨areaIndex (2,4,8), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (23343/55000)⟩, ⟨areaIndex (2,3,9), true, (279/1000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (2,3,4), true, (93/1000)⟩, ⟨areaIndex (0,8,9), true, (347/500)⟩, ⟨areaIndex (0,6,9), true, (93/1000)⟩, ⟨areaIndex (0,6,7), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,1,6), true, (93/1000)⟩, ⟨areaIndex (0,5,9), true, (279/1000)⟩, ⟨areaIndex (0,5,7), true, (93/1000)⟩, ⟨areaIndex (0,5,6), true, (93/1000)⟩, ⟨areaIndex (0,5,1), true, (279/1000)⟩, ⟨areaIndex (0,4,9), true, (347/500)⟩, ⟨areaIndex (0,4,7), true, (279/1000)⟩, ⟨areaIndex (0,4,6), true, (93/1000)⟩, ⟨areaIndex (0,4,5), true, (279/1000)⟩, ⟨areaIndex (0,3,9), true, (347/500)⟩, ⟨areaIndex (0,3,5), true, (23343/55000)⟩, ⟨areaIndex (0,3,4), true, (190743992899/759275000000)⟩, ⟨areaIndex (0,2,7), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (279/1000)⟩, ⟨areaIndex (0,2,4), true, (556731883/3465055000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((31657/55000))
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
    cap_seed hs (3,4,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((2908323117/3465055000))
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
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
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
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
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
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((2908323117/3465055000))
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
    cap_seed hs (0,3,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((2908323117/3465055000))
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
    cap_seed hs (0,2,9) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((31657/55000))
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
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (105001787101/607420000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-105001787101/607420000000))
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
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,4,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,4,6,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,4,5,6,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,2,8,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,0,3,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,0,5,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,3,1,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,0,4,5,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,2,4,5,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨8,0,3,4,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,0,2,3,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨9,0,3,4,5⟩
def clause : Clause := [(rel.index facts false).getD []]
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,0,3,4,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,0,4,5,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C16

namespace C17
def rel : Relation := Relation.six 0 3 2 4 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C17

namespace C18
def rel : Relation := Relation.six 0 9 2 4 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C18

namespace C19
def rel : Relation := Relation.six 0 9 3 4 1 7
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.six 2 1 0 4 5 6
def clause : Clause := [(rel.index facts false).getD []]
end C20

namespace C21
def rel : Relation := Relation.six 2 1 0 4 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def rel : Relation := Relation.six 2 6 0 3 4 1
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def rel : Relation := Relation.six 2 6 0 3 1 9
def clause : Clause := [(rel.index facts false).getD []]
end C24

namespace C25
def rel : Relation := Relation.six 3 9 0 2 4 7
def clause : Clause := [(rel.index facts false).getD []]
end C25

namespace C26
def rel : Relation := Relation.six 4 1 2 3 7 9
def clause : Clause := [(rel.index facts false).getD []]
end C26

namespace C27
def rel : Relation := Relation.six 4 1 3 6 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def rel : Relation := Relation.six 5 7 2 4 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C28

namespace C29
def rel : Relation := Relation.six 5 8 0 3 4 9
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def rel : Relation := Relation.six 1 6 0 2 3 9
def clause : Clause := [(rel.index facts false).getD []]
end C30

namespace C31
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C32

namespace C33
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C33

namespace C34
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.affine (0,4,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C36

namespace C37
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C38

namespace C39
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C39

namespace C40
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C40

namespace C41
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.supportPent (2,7,9,1,0) true
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def terms : SignedPoly := [((249/1000),[]), (-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def terms : SignedPoly := [((249/1000),[]), (-1,[(8,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.fan (0,2,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [(rel.index facts false).getD []]
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨0,2,3,4,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨0,3,4,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨0,4,5,1,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨0,4,6,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨3,0,2,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨9,0,3,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨9,3,4,5,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C65

namespace C66
def rel : Relation := Relation.six 0 4 2 3 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C66

namespace C67
def rel : Relation := Relation.six 0 4 3 5 6 9
def clause : Clause := [(rel.index facts true).getD []]
end C67

namespace C68
def rel : Relation := Relation.six 0 9 2 3 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C68

namespace C69
def rel : Relation := Relation.six 0 9 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C69

namespace C70
def rel : Relation := Relation.six 0 9 3 4 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C70

namespace C71
def rel : Relation := Relation.six 2 7 0 3 1 9
def clause : Clause := [(rel.index facts false).getD []]
end C71

namespace C72
def rel : Relation := Relation.six 4 6 0 2 3 9
def clause : Clause := [(rel.index facts true).getD []]
end C72

namespace C73
def rel : Relation := Relation.six 4 7 0 2 3 9
def clause : Clause := [(rel.index facts true).getD []]
end C73

namespace C74
def rel : Relation := Relation.six 6 9 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C74

namespace C75
def rel : Relation := Relation.six 6 9 3 4 1 7
def clause : Clause := [(rel.index facts true).getD []]
end C75

namespace C76
def rel : Relation := Relation.affine (0,2,3,9)
def clause : Clause := [(rel.index facts true).getD []]
end C76

namespace C77
def rel : Relation := Relation.affine (0,2,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C77

namespace C78
def rel : Relation := Relation.affine (0,4,5,8)
def clause : Clause := [(rel.index facts false).getD []]
end C78

namespace C79
def rel : Relation := Relation.supportPent (4,3,2,6,1) false
def clause : Clause := [(rel.index facts true).getD []]
end C79

namespace C80
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C80

namespace C81
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C81

namespace C82
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C82

namespace C83
def rel : Relation := Relation.fan (3,6,9) 7
def clause : Clause := [(rel.index facts false).getD []]
end C83

namespace C84
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [(rel.index facts false).getD []]
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨0,3,4,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨6,0,3,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨6,2,3,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨6,2,3,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨7,0,3,6,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C89

namespace C90
def rel : Relation := Relation.six 3 7 0 4 5 9
def clause : Clause := [(rel.index facts true).getD []]
end C90

namespace C91
def rel : Relation := Relation.six 3 9 0 4 5 6
def clause : Clause := [(rel.index facts false).getD []]
end C91

namespace C92
def rel : Relation := Relation.six 4 1 0 2 3 9
def clause : Clause := [(rel.index facts true).getD []]
end C92

namespace C93
def rel : Relation := Relation.six 5 7 2 3 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C93

namespace C94
def rel : Relation := Relation.six 7 9 2 3 4 8
def clause : Clause := [(rel.index facts false).getD []]
end C94

namespace C95
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [(rel.index facts false).getD []]
end C95

namespace C96
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C96

namespace C97
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C97

namespace C98
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [(rel.index facts true).getD []]
end C98

namespace C99
def rel : Relation := Relation.supportPent (9,4,8,3,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C99

namespace C100
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C100

namespace C101
def rel : Relation := Relation.fan (0,4,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C101

namespace C102
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [(rel.index facts false).getD []]
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨0,4,1,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨3,0,4,8,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨6,0,3,4,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨7,0,2,3,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨7,0,3,4,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨9,3,1,6,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C108

namespace C109
def rel : Relation := Relation.six 0 6 3 4 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C109

namespace C110
def rel : Relation := Relation.six 4 5 0 3 6 9
def clause : Clause := [(rel.index facts false).getD []]
end C110

namespace C111
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C111

namespace C112
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [(rel.index facts true).getD []]
end C112

namespace C113
def rel : Relation := Relation.affine (3,6,7,9)
def clause : Clause := [(rel.index facts true).getD []]
end C113

namespace C114
def rel : Relation := Relation.supportPent (0,1,9,7,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨3,0,4,7,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨6,0,2,4,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨9,0,2,3,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C117

namespace C118
def rel : Relation := Relation.six 0 6 3 4 7 8
def clause : Clause := [(rel.index facts false).getD []]
end C118

namespace C119
def rel : Relation := Relation.six 2 9 0 3 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C119

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel true (by decide) (by decide +kernel),
    equation_clause hs C2.rel true (by decide) (by decide +kernel),
    equation_clause hs C3.rel false (by decide) (by decide +kernel),
    equation_clause hs C4.rel true (by decide) (by decide +kernel),
    equation_clause hs C5.rel false (by decide) (by decide +kernel),
    equation_clause hs C6.rel true (by decide) (by decide +kernel),
    equation_clause hs C7.rel true (by decide) (by decide +kernel),
    equation_clause hs C8.rel false (by decide) (by decide +kernel),
    equation_clause hs C9.rel true (by decide) (by decide +kernel),
    equation_clause hs C10.rel true (by decide) (by decide +kernel),
    equation_clause hs C11.rel true (by decide) (by decide +kernel),
    equation_clause hs C12.rel false (by decide) (by decide +kernel),
    equation_clause hs C13.rel true (by decide) (by decide +kernel),
    equation_clause hs C14.rel false (by decide) (by decide +kernel),
    equation_clause hs C15.rel false (by decide) (by decide +kernel),
    equation_clause hs C16.rel false (by decide) (by decide +kernel),
    equation_clause hs C17.rel false (by decide) (by decide +kernel),
    equation_clause hs C18.rel true (by decide) (by decide +kernel),
    equation_clause hs C19.rel true (by decide) (by decide +kernel),
    equation_clause hs C20.rel false (by decide) (by decide +kernel),
    equation_clause hs C21.rel true (by decide) (by decide +kernel),
    equation_clause hs C22.rel true (by decide) (by decide +kernel),
    equation_clause hs C23.rel true (by decide) (by decide +kernel),
    equation_clause hs C24.rel false (by decide) (by decide +kernel),
    equation_clause hs C25.rel false (by decide) (by decide +kernel),
    equation_clause hs C26.rel false (by decide) (by decide +kernel),
    equation_clause hs C27.rel true (by decide) (by decide +kernel),
    equation_clause hs C28.rel false (by decide) (by decide +kernel),
    equation_clause hs C29.rel true (by decide) (by decide +kernel),
    equation_clause hs C30.rel false (by decide) (by decide +kernel),
    equation_clause hs C31.rel true (by decide) (by decide +kernel),
    equation_clause hs C32.rel false (by decide) (by decide +kernel),
    equation_clause hs C33.rel false (by decide) (by decide +kernel),
    equation_clause hs C34.rel true (by decide) (by decide +kernel),
    equation_clause hs C35.rel true (by decide) (by decide +kernel),
    equation_clause hs C36.rel false (by decide) (by decide +kernel),
    equation_clause hs C37.rel true (by decide) (by decide +kernel),
    equation_clause hs C38.rel false (by decide) (by decide +kernel),
    equation_clause hs C39.rel false (by decide) (by decide +kernel),
    equation_clause hs C40.rel false (by decide) (by decide +kernel),
    equation_clause hs C41.rel true (by decide) (by decide +kernel),
    equation_clause hs C42.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (2,7,9,1,0) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C44.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 0) (by decide) hO
      change sarea (W 0) (W 2) (W 3) < 249/1000 at hcap
      norm_num [C44.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C45.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 3) (by decide) hO
      change sarea (W 8) (W 4) (W 5) < 249/1000 at hcap
      norm_num [C45.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    equation_clause hs C46.rel true (by decide) (by decide +kernel),
    equation_clause hs C47.rel true (by decide) (by decide +kernel),
    equation_clause hs C48.rel true (by decide) (by decide +kernel),
    equation_clause hs C49.rel true (by decide) (by decide +kernel),
    equation_clause hs C50.rel true (by decide) (by decide +kernel),
    equation_clause hs C51.rel true (by decide) (by decide +kernel),
    equation_clause hs C52.rel true (by decide) (by decide +kernel),
    equation_clause hs C53.rel true (by decide) (by decide +kernel),
    equation_clause hs C54.rel true (by decide) (by decide +kernel),
    equation_clause hs C55.rel true (by decide) (by decide +kernel),
    equation_clause hs C56.rel true (by decide) (by decide +kernel),
    equation_clause hs C57.rel false (by decide) (by decide +kernel),
    equation_clause hs C58.rel false (by decide) (by decide +kernel),
    equation_clause hs C59.rel false (by decide) (by decide +kernel),
    equation_clause hs C60.rel false (by decide) (by decide +kernel),
    equation_clause hs C61.rel false (by decide) (by decide +kernel),
    equation_clause hs C62.rel true (by decide) (by decide +kernel),
    equation_clause hs C63.rel false (by decide) (by decide +kernel),
    equation_clause hs C64.rel false (by decide) (by decide +kernel),
    equation_clause hs C65.rel true (by decide) (by decide +kernel),
    equation_clause hs C66.rel true (by decide) (by decide +kernel),
    equation_clause hs C67.rel true (by decide) (by decide +kernel),
    equation_clause hs C68.rel true (by decide) (by decide +kernel),
    equation_clause hs C69.rel false (by decide) (by decide +kernel),
    equation_clause hs C70.rel true (by decide) (by decide +kernel),
    equation_clause hs C71.rel false (by decide) (by decide +kernel),
    equation_clause hs C72.rel true (by decide) (by decide +kernel),
    equation_clause hs C73.rel true (by decide) (by decide +kernel),
    equation_clause hs C74.rel false (by decide) (by decide +kernel),
    equation_clause hs C75.rel true (by decide) (by decide +kernel),
    equation_clause hs C76.rel true (by decide) (by decide +kernel),
    equation_clause hs C77.rel true (by decide) (by decide +kernel),
    equation_clause hs C78.rel false (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (4,3,2,6,1) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C80.terms (by
      have h := p.upper_area.1
      norm_num [C80.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C81.terms (by
      have h := p.upper_area.2
      norm_num [C81.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    equation_clause hs C82.rel true (by decide) (by decide +kernel),
    equation_clause hs C83.rel false (by decide) (by decide +kernel),
    equation_clause hs C84.rel false (by decide) (by decide +kernel),
    equation_clause hs C85.rel false (by decide) (by decide +kernel),
    equation_clause hs C86.rel false (by decide) (by decide +kernel),
    equation_clause hs C87.rel false (by decide) (by decide +kernel),
    equation_clause hs C88.rel true (by decide) (by decide +kernel),
    equation_clause hs C89.rel true (by decide) (by decide +kernel),
    equation_clause hs C90.rel true (by decide) (by decide +kernel),
    equation_clause hs C91.rel false (by decide) (by decide +kernel),
    equation_clause hs C92.rel true (by decide) (by decide +kernel),
    equation_clause hs C93.rel false (by decide) (by decide +kernel),
    equation_clause hs C94.rel false (by decide) (by decide +kernel),
    equation_clause hs C95.rel false (by decide) (by decide +kernel),
    equation_clause hs C96.rel false (by decide) (by decide +kernel),
    equation_clause hs C97.rel false (by decide) (by decide +kernel),
    equation_clause hs C98.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (9,4,8,3,6) false (by decide +kernel) (by decide +kernel),
    equation_clause hs C100.rel true (by decide) (by decide +kernel),
    equation_clause hs C101.rel true (by decide) (by decide +kernel),
    equation_clause hs C102.rel false (by decide) (by decide +kernel),
    equation_clause hs C103.rel false (by decide) (by decide +kernel),
    equation_clause hs C104.rel false (by decide) (by decide +kernel),
    equation_clause hs C105.rel true (by decide) (by decide +kernel),
    equation_clause hs C106.rel false (by decide) (by decide +kernel),
    equation_clause hs C107.rel true (by decide) (by decide +kernel),
    equation_clause hs C108.rel true (by decide) (by decide +kernel),
    equation_clause hs C109.rel false (by decide) (by decide +kernel),
    equation_clause hs C110.rel false (by decide) (by decide +kernel),
    equation_clause hs C111.rel false (by decide) (by decide +kernel),
    equation_clause hs C112.rel true (by decide) (by decide +kernel),
    equation_clause hs C113.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,7,2) false (by decide +kernel) (by decide +kernel),
    equation_clause hs C115.rel true (by decide) (by decide +kernel),
    equation_clause hs C116.rel true (by decide) (by decide +kernel),
    equation_clause hs C117.rel false (by decide) (by decide +kernel),
    equation_clause hs C118.rel false (by decide) (by decide +kernel),
    equation_clause hs C119.rel true (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [12, 62, 55], ⟨areaIndex (4,1,6), false, (566989/1000000)⟩⟩, ⟨.polynomial 1, [72, 55, 70, 65, 16], ⟨areaIndex (0,2,9), true, (153241/500000)⟩⟩, ⟨.polynomial 2, [72, 56, 71, 62, 18], ⟨areaIndex (0,4,1), true, (9059/25000)⟩⟩, ⟨.polynomial 3, [69, 55, 67, 65, 13], ⟨areaIndex (0,3,6), true, (26183/250000)⟩⟩, ⟨.polynomial 4, [66, 60, 64, 62, 17], ⟨areaIndex (0,6,9), true, (131143/1000000)⟩⟩, ⟨.polynomial 5, [76, 37, 69, 53, 11], ⟨areaIndex (0,3,8), true, (243/2500)⟩⟩, ⟨.polynomial 6, [72, 31, 66, 45, 8], ⟨areaIndex (0,4,8), true, (26183/250000)⟩⟩, ⟨.polynomial 7, [0, 35, 67, 36, 20], ⟨areaIndex (4,8,9), true, (21531/200000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (4,8,9), true, (21531/200000)⟩, ⟨areaIndex (0,4,8), true, (26183/250000)⟩, ⟨areaIndex (0,3,8), true, (243/2500)⟩, ⟨areaIndex (0,6,9), true, (131143/1000000)⟩, ⟨areaIndex (0,3,6), true, (26183/250000)⟩, ⟨areaIndex (0,4,1), true, (9059/25000)⟩, ⟨areaIndex (0,2,9), true, (153241/500000)⟩, ⟨areaIndex (4,1,6), false, (566989/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [48, 34, 46, 35, 8], ⟨areaIndex (3,4,7), true, (48253/500000)⟩⟩, ⟨.polynomial 9, [6, 32, 68, 36, 10], ⟨areaIndex (0,1,7), true, (25907/250000)⟩⟩, ⟨.polynomial 10, [56, 34, 53, 41, 15], ⟨areaIndex (4,1,6), true, (85997/500000)⟩⟩, ⟨.polynomial 11, [57, 34, 55, 38, 12], ⟨areaIndex (2,1,7), true, (22731/200000)⟩⟩, ⟨.polynomial 12, [6, 4, 63, 51, 23], ⟨areaIndex (3,8,9), true, (99611/1000000)⟩⟩, ⟨.polynomial 13, [11, 46, 77, 55, 19], ⟨areaIndex (0,7,9), true, (123567/1000000)⟩⟩, ⟨.polynomial 14, [78, 42, 70, 52, 24], ⟨areaIndex (3,5,9), true, (67179/500000)⟩⟩, ⟨.polynomial 15, [75, 48, 1, 53, 29], ⟨areaIndex (4,7,9), true, (51173/500000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (4,7,9), true, (51173/500000)⟩, ⟨areaIndex (3,5,9), true, (67179/500000)⟩, ⟨areaIndex (0,7,9), true, (123567/1000000)⟩, ⟨areaIndex (3,8,9), true, (99611/1000000)⟩, ⟨areaIndex (2,1,7), true, (22731/200000)⟩, ⟨areaIndex (4,1,6), true, (85997/500000)⟩, ⟨areaIndex (0,1,7), true, (25907/250000)⟩, ⟨areaIndex (3,4,7), true, (48253/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [72, 8, 67, 44, 26], ⟨areaIndex (5,8,9), true, (56341/500000)⟩⟩, ⟨.polynomial 17, [63, 13, 6, 88, 60, 83, 32], ⟨areaIndex (2,4,6), true, (25397/200000)⟩⟩, ⟨.polynomial 18, [64, 13, 61, 78, 0, 72, 34], ⟨areaIndex (4,1,6), true, (28669/125000)⟩⟩, ⟨.polynomial 19, [59, 5, 46, 83, 10, 73, 29], ⟨areaIndex (3,1,7), true, (150073/1000000)⟩⟩, ⟨.polynomial 20, [83, 63, 78, 66, 82, 64, 37], ⟨areaIndex (4,5,6), true, (105403/500000)⟩⟩, ⟨.polynomial 21, [83, 9, 74, 67, 82, 64, 38], ⟨areaIndex (4,6,7), true, (87663/500000)⟩⟩, ⟨.polynomial 22, [88, 65, 62, 90, 19, 71, 37], ⟨areaIndex (2,4,6), true, (29253/200000)⟩⟩, ⟨.polynomial 23, [88, 66, 60, 91, 82, 72, 38], ⟨areaIndex (2,5,6), true, (39731/250000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (2,5,6), true, (39731/250000)⟩, ⟨areaIndex (2,4,6), true, (29253/200000)⟩, ⟨areaIndex (4,6,7), true, (87663/500000)⟩, ⟨areaIndex (4,5,6), true, (105403/500000)⟩, ⟨areaIndex (3,1,7), true, (150073/1000000)⟩, ⟨areaIndex (4,1,6), true, (28669/125000)⟩, ⟨areaIndex (2,4,6), true, (25397/200000)⟩, ⟨areaIndex (5,8,9), true, (56341/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [59, 92, 78, 73, 88, 67, 39], ⟨areaIndex (2,6,9), true, (150211/1000000)⟩⟩, ⟨.polynomial 25, [95, 58, 86, 72, 92, 63, 39], ⟨areaIndex (2,4,7), true, (84003/500000)⟩⟩, ⟨.polynomial 26, [59, 72, 68, 66, 73, 53, 26], ⟨areaIndex (2,3,7), true, (18223/100000)⟩⟩, ⟨.polynomial 27, [45, 67, 60, 8, 61, 54, 27], ⟨areaIndex (3,6,7), true, (18839/125000)⟩⟩, ⟨.polynomial 28, [74, 50, 71, 58, 5, 51, 27], ⟨areaIndex (2,5,7), true, (5443/50000)⟩⟩, ⟨.polynomial 29, [95, 12, 89, 65, 93, 58, 37], ⟨areaIndex (3,4,9), true, (179569/1000000)⟩⟩, ⟨.polynomial 30, [101, 50, 77, 85, 94, 73, 46], ⟨areaIndex (3,1,6), true, (172239/1000000)⟩⟩, ⟨.polynomial 31, [27, 86, 0], ⟨areaIndex (0,3,1), true, (369971/1000000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (0,3,1), true, (369971/1000000)⟩, ⟨areaIndex (3,1,6), true, (172239/1000000)⟩, ⟨areaIndex (3,4,9), true, (179569/1000000)⟩, ⟨areaIndex (2,5,7), true, (5443/50000)⟩, ⟨areaIndex (3,6,7), true, (18839/125000)⟩, ⟨areaIndex (2,3,7), true, (18223/100000)⟩, ⟨areaIndex (2,4,7), true, (84003/500000)⟩, ⟨areaIndex (2,6,9), true, (150211/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [28, 85, 4], ⟨areaIndex (0,3,7), true, (87111/250000)⟩⟩, ⟨.polynomial 33, [47, 19, 66], ⟨areaIndex (0,3,7), false, (622763/1000000)⟩⟩, ⟨.polynomial 34, [96, 92, 13], ⟨areaIndex (0,4,5), true, (198403/500000)⟩⟩, ⟨.polynomial 35, [97, 90, 16], ⟨areaIndex (0,4,1), true, (51919/125000)⟩⟩, ⟨.polynomial 36, [98, 89, 14], ⟨areaIndex (0,4,7), true, (180663/500000)⟩⟩, ⟨.polynomial 37, [94, 27, 60], ⟨areaIndex (0,5,1), true, (72407/250000)⟩⟩, ⟨.polynomial 38, [95, 24, 59], ⟨areaIndex (0,5,9), true, (309567/1000000)⟩⟩, ⟨.polynomial 39, [12, 81, 72], ⟨areaIndex (2,3,9), true, (36823/100000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (2,3,9), true, (36823/100000)⟩, ⟨areaIndex (0,5,9), true, (309567/1000000)⟩, ⟨areaIndex (0,5,1), true, (72407/250000)⟩, ⟨areaIndex (0,4,7), true, (180663/500000)⟩, ⟨areaIndex (0,4,1), true, (51919/125000)⟩, ⟨areaIndex (0,4,5), true, (198403/500000)⟩, ⟨areaIndex (0,3,7), false, (622763/1000000)⟩, ⟨areaIndex (0,3,7), true, (87111/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [14, 82, 24], ⟨areaIndex (2,4,9), true, (45419/125000)⟩⟩, ⟨.polynomial 41, [21, 74, 60], ⟨areaIndex (3,1,9), true, (336073/1000000)⟩⟩, ⟨.polynomial 42, [69, 26, 61], ⟨areaIndex (4,1,9), true, (144173/500000)⟩⟩, ⟨.polynomial 43, [110, 60], ⟨areaIndex (2,1,7), true, (80399/500000)⟩⟩, ⟨.polynomial 44, [], ⟨areaIndex (0,2,3), false, (249/1000)⟩⟩, ⟨.polynomial 45, [], ⟨areaIndex (4,5,8), false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [63, 89, 101, 114, 112, 96, 86], ⟨areaIndex (3,4,6), true, (39613/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [64, 90, 102, 115, 14, 20, 27], ⟨areaIndex (3,6,7), true, (199539/1000000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (3,6,7), true, (199539/1000000)⟩, ⟨areaIndex (3,4,6), true, (39613/200000)⟩, ⟨areaIndex (4,5,8), false, (249/1000)⟩, ⟨areaIndex (0,2,3), false, (249/1000)⟩, ⟨areaIndex (2,1,7), true, (80399/500000)⟩, ⟨areaIndex (4,1,9), true, (144173/500000)⟩, ⟨areaIndex (3,1,9), true, (336073/1000000)⟩, ⟨areaIndex (2,4,9), true, (45419/125000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [65, 91, 103, 116, 112, 8, 6], ⟨areaIndex (3,6,9), true, (6559/15625)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,9, false⟩, [66, 92, 104, 117, 109, 8, 6], ⟨areaIndex (4,6,9), true, (78297/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [67, 93, 105, 118, 36, 92, 69], ⟨areaIndex (6,7,9), true, (99559/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [17, 3, 104, 47, 105, 9, 70], ⟨areaIndex (1,6,9), true, (129299/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,4, true⟩, [66, 3, 47, 48, 118, 62], ⟨areaIndex (0,4,6), false, (249159/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [67, 4, 48, 49, 18, 94, 81], ⟨areaIndex (4,5,6), true, (249709/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,4, true⟩, [68, 87, 40, 21, 120, 64], ⟨areaIndex (0,4,7), false, (292889/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [69, 88, 41, 22, 20, 96, 83], ⟨areaIndex (4,5,7), true, (131153/1000000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (4,5,7), true, (131153/1000000)⟩, ⟨areaIndex (0,4,7), false, (292889/500000)⟩, ⟨areaIndex (4,5,6), true, (249709/1000000)⟩, ⟨areaIndex (0,4,6), false, (249159/1000000)⟩, ⟨areaIndex (1,6,9), true, (129299/1000000)⟩, ⟨areaIndex (6,7,9), true, (99559/1000000)⟩, ⟨areaIndex (4,6,9), true, (78297/200000)⟩, ⟨areaIndex (3,6,9), true, (6559/15625)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 4,9, false⟩, [70, 89, 42, 23, 116, 26], ⟨areaIndex (4,7,9), true, (103333/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,1, true⟩, [70, 3, 115, 119, 21, 19], ⟨areaIndex (0,1,6), true, (95019/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,9, true⟩, [71, 4, 116, 120, 118, 19], ⟨areaIndex (0,6,9), true, (135263/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,9, true⟩, [72, 5, 117, 121, 73, 29, 44], ⟨areaIndex (3,6,9), false, (142691/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 4,9, true⟩, [73, 6, 118, 122, 70, 88], ⟨areaIndex (4,6,9), false, (600541/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 5,1, true⟩, [74, 7, 119, 123, 70, 62], ⟨areaIndex (5,1,6), false, (279829/500000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 4,1, true⟩, [7, 40, 115, 124, 74, 89], ⟨areaIndex (4,1,6), false, (49913/100000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,3, false⟩, [73, 13, 4, 125, 129, 127], ⟨areaIndex (0,3,6), true, (58691/500000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (0,3,6), true, (58691/500000)⟩, ⟨areaIndex (4,1,6), false, (49913/100000)⟩, ⟨areaIndex (5,1,6), false, (279829/500000)⟩, ⟨areaIndex (4,6,9), false, (600541/1000000)⟩, ⟨areaIndex (3,6,9), false, (142691/250000)⟩, ⟨areaIndex (0,6,9), true, (135263/1000000)⟩, ⟨areaIndex (0,1,6), true, (95019/1000000)⟩, ⟨areaIndex (4,7,9), true, (103333/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,4,9), 6, 2,3, false⟩, [74, 14, 5, 126, 135, 114, 24], ⟨areaIndex (2,3,6), true, (15437/125000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,3, false⟩, [75, 8, 51, 28, 136, 115, 25], ⟨areaIndex (2,3,7), true, (52871/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 0,1, true⟩, [72, 99, 108, 0, 135, 34, 120], ⟨areaIndex (0,1,7), true, (7509/50000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 1,6, false⟩, [71, 88, 109, 38, 110, 91, 15], ⟨areaIndex (1,6,7), true, (6061/50000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,4, true⟩, [8, 17, 101, 20, 134, 15, 78], ⟨areaIndex (0,4,7), false, (276471/500000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,9, true⟩, [9, 18, 102, 21, 133, 10], ⟨areaIndex (0,7,9), true, (71547/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, true⟩, [71, 93, 97, 14, 47, 46, 113], ⟨areaIndex (2,6,7), true, (56129/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,6, true⟩, [71, 90, 14, 98, 24, 40, 22], ⟨areaIndex (3,6,7), true, (216407/1000000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (3,6,7), true, (216407/1000000)⟩, ⟨areaIndex (2,6,7), true, (56129/500000)⟩, ⟨areaIndex (0,7,9), true, (71547/500000)⟩, ⟨areaIndex (0,4,7), false, (276471/500000)⟩, ⟨areaIndex (1,6,7), true, (6061/50000)⟩, ⟨areaIndex (0,1,7), true, (7509/50000)⟩, ⟨areaIndex (2,3,7), true, (52871/250000)⟩, ⟨areaIndex (2,3,6), true, (15437/125000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [10, 4, 94, 95, 113, 112, 25], ⟨areaIndex (3,4,7), true, (185899/1000000)⟩⟩, ⟨.polynomial 46, [141, 126, 2], ⟨areaIndex (0,2,7), true, (149129/500000)⟩⟩, ⟨.polynomial 47, [142, 15, 49], ⟨areaIndex (0,2,9), true, (189237/500000)⟩⟩, ⟨.polynomial 48, [11, 17, 44], ⟨areaIndex (0,3,1), true, (1202/3125)⟩⟩, ⟨.polynomial 49, [12, 129, 4], ⟨areaIndex (0,3,7), true, (426789/1000000)⟩⟩, ⟨.polynomial 50, [139, 135, 23], ⟨areaIndex (0,4,5), true, (435709/1000000)⟩⟩, ⟨.polynomial 0, [140, 20, 59], ⟨areaIndex (0,4,1), true, (417371/1000000)⟩⟩, ⟨.polynomial 51, [136, 12, 102], ⟨areaIndex (0,5,1), true, (16809/50000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (0,5,1), true, (16809/50000)⟩, ⟨areaIndex (0,4,1), true, (417371/1000000)⟩, ⟨areaIndex (0,4,5), true, (435709/1000000)⟩, ⟨areaIndex (0,3,7), true, (426789/1000000)⟩, ⟨areaIndex (0,3,1), true, (1202/3125)⟩, ⟨areaIndex (0,2,9), true, (189237/500000)⟩, ⟨areaIndex (0,2,7), true, (149129/500000)⟩, ⟨areaIndex (3,4,7), true, (185899/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 52, [137, 10, 101], ⟨areaIndex (0,5,9), true, (164547/500000)⟩⟩, ⟨.polynomial 53, [15, 123, 114], ⟨areaIndex (2,3,9), true, (99371/250000)⟩⟩, ⟨.polynomial 54, [53, 38, 105], ⟨areaIndex (2,5,1), true, (181329/500000)⟩⟩, ⟨.polynomial 55, [27, 110, 106], ⟨areaIndex (4,5,1), true, (317153/1000000)⟩⟩, ⟨.polynomial 56, [107, 106, 16], ⟨areaIndex (5,1,6), true, (15361/50000)⟩⟩, ⟨.polynomial 57, [107, 106, 34], ⟨areaIndex (5,6,9), true, (285559/1000000)⟩⟩, ⟨.polynomial 58, [157, 146, 11, 152, 100], ⟨areaIndex (0,2,4), true, (190177/1000000)⟩⟩, ⟨.polynomial 59, [153, 6, 151, 9, 97], ⟨areaIndex (0,3,5), true, (229383/500000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (0,3,5), true, (229383/500000)⟩, ⟨areaIndex (0,2,4), true, (190177/1000000)⟩, ⟨areaIndex (5,6,9), true, (285559/1000000)⟩, ⟨areaIndex (5,1,6), true, (15361/50000)⟩, ⟨areaIndex (4,5,1), true, (317153/1000000)⟩, ⟨areaIndex (2,5,1), true, (181329/500000)⟩, ⟨areaIndex (2,3,9), true, (99371/250000)⟩, ⟨areaIndex (0,5,9), true, (164547/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 60, [9, 146, 150, 8, 101], ⟨areaIndex (0,1,6), true, (20313/200000)⟩⟩, ⟨.polynomial 61, [151, 19, 149, 142, 20], ⟨areaIndex (0,6,9), true, (140791/1000000)⟩⟩, ⟨.polynomial 62, [161, 48, 14, 8, 104], ⟨areaIndex (2,3,1), true, (219393/1000000)⟩⟩, ⟨.polynomial 5, [162, 78, 155, 139, 97], ⟨areaIndex (0,3,8), true, (98017/1000000)⟩⟩, ⟨.polynomial 63, [158, 121, 14, 131, 95], ⟨areaIndex (0,4,8), true, (11099/100000)⟩⟩, ⟨.polynomial 7, [0, 121, 153, 122, 106], ⟨areaIndex (4,8,9), true, (54249/500000)⟩⟩, ⟨.polynomial 12, [2, 0, 145, 133, 105], ⟨areaIndex (3,8,9), true, (99837/1000000)⟩⟩, ⟨.polynomial 15, [155, 128, 25, 65, 109], ⟨areaIndex (4,7,9), true, (107511/1000000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (4,7,9), true, (107511/1000000)⟩, ⟨areaIndex (3,8,9), true, (99837/1000000)⟩, ⟨areaIndex (4,8,9), true, (54249/500000)⟩, ⟨areaIndex (0,4,8), true, (11099/100000)⟩, ⟨areaIndex (0,3,8), true, (98017/1000000)⟩, ⟨areaIndex (2,3,1), true, (219393/1000000)⟩, ⟨areaIndex (0,6,9), true, (140791/1000000)⟩, ⟨areaIndex (0,1,6), true, (20313/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 64, [160, 45, 6, 129, 36], ⟨areaIndex (0,7,9), true, (28799/200000)⟩⟩, ⟨.polynomial 16, [16, 3, 148, 125, 107], ⟨areaIndex (5,8,9), true, (59719/500000)⟩⟩, ⟨.polynomial 65, [68, 12, 49, 126, 37], ⟨areaIndex (3,5,9), true, (18799/125000)⟩⟩, ⟨.polynomial 66, [132, 12, 141, 165, 17, 62, 109], ⟨areaIndex (2,3,7), true, (110011/500000)⟩⟩, ⟨.polynomial 67, [14, 166, 51, 22, 1, 162, 110], ⟨areaIndex (3,5,6), true, (160023/500000)⟩⟩, ⟨.polynomial 68, [10, 11, 144, 165, 36, 155, 117], ⟨areaIndex (3,1,6), true, (23219/125000)⟩⟩, ⟨.polynomial 69, [143, 156, 18, 166, 142, 21, 112], ⟨areaIndex (3,5,1), true, (442333/1000000)⟩⟩, ⟨.polynomial 70, [143, 13, 1, 163, 56, 157, 117], ⟨areaIndex (4,1,6), true, (30841/125000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (4,1,6), true, (30841/125000)⟩, ⟨areaIndex (3,5,1), true, (442333/1000000)⟩, ⟨areaIndex (3,1,6), true, (23219/125000)⟩, ⟨areaIndex (3,5,6), true, (160023/500000)⟩, ⟨areaIndex (2,3,7), true, (110011/500000)⟩, ⟨areaIndex (3,5,9), true, (18799/125000)⟩, ⟨areaIndex (5,8,9), true, (59719/500000)⟩, ⟨areaIndex (0,7,9), true, (28799/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 20, [26, 147, 162, 150, 166, 21, 121], ⟨areaIndex (4,5,6), true, (16399/62500)⟩⟩, ⟨.polynomial 21, [167, 61, 158, 151, 68, 148, 122], ⟨areaIndex (4,6,7), true, (50777/250000)⟩⟩, ⟨.polynomial 23, [18, 149, 3, 174, 26, 41, 121], ⟨areaIndex (2,5,6), true, (4747/25000)⟩⟩, ⟨.polynomial 24, [65, 175, 161, 42, 171, 150, 122], ⟨areaIndex (2,6,9), true, (3251/20000)⟩⟩, ⟨.polynomial 71, [32, 150, 66, 34, 162, 8, 122], ⟨areaIndex (2,1,7), true, (93211/500000)⟩⟩, ⟨.polynomial 72, [180, 59, 27, 171, 34, 62, 123], ⟨areaIndex (2,4,6), true, (44183/250000)⟩⟩, ⟨.polynomial 73, [181, 14, 28, 73, 35, 37, 124], ⟨areaIndex (2,4,7), true, (266853/1000000)⟩⟩, ⟨.polynomial 28, [157, 133, 154, 55, 1, 134, 48], ⟨areaIndex (2,5,7), true, (27289/200000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (2,5,7), true, (27289/200000)⟩, ⟨areaIndex (2,4,7), true, (266853/1000000)⟩, ⟨areaIndex (2,4,6), true, (44183/250000)⟩, ⟨areaIndex (2,1,7), true, (93211/500000)⟩, ⟨areaIndex (2,6,9), true, (3251/20000)⟩, ⟨areaIndex (2,5,6), true, (4747/25000)⟩, ⟨areaIndex (4,6,7), true, (50777/250000)⟩, ⟨areaIndex (4,5,6), true, (16399/62500)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 29, [178, 14, 172, 148, 176, 141, 120], ⟨areaIndex (3,4,9), true, (90753/500000)⟩⟩, ⟨.polynomial 30, [184, 61, 31, 24, 177, 156, 129], ⟨areaIndex (3,1,6), true, (203163/1000000)⟩⟩, ⟨.polynomial 74, [155, 62, 30, 65, 154, 28, 53], ⟨areaIndex (3,5,1), true, (112523/250000)⟩⟩, ⟨.polynomial 75, [155, 64, 142, 66, 42, 63, 54], ⟨areaIndex (3,1,7), true, (5481/31250)⟩⟩, ⟨.polynomial 76, [71, 41, 130], ⟨areaIndex (2,3,9), false, (22183/31250)⟩⟩, ⟨.polynomial 77, [185, 28, 160], ⟨areaIndex (0,2,1), true, (57513/200000)⟩⟩, ⟨.polynomial 31, [54, 29, 4], ⟨areaIndex (0,3,1), true, (42211/100000)⟩⟩, ⟨.polynomial 33, [133, 22, 152], ⟨areaIndex (0,3,7), false, (120467/200000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (0,3,7), false, (120467/200000)⟩, ⟨areaIndex (0,3,1), true, (42211/100000)⟩, ⟨areaIndex (0,2,1), true, (57513/200000)⟩, ⟨areaIndex (2,3,9), false, (22183/31250)⟩, ⟨areaIndex (3,1,7), true, (5481/31250)⟩, ⟨areaIndex (3,5,1), true, (112523/250000)⟩, ⟨areaIndex (3,1,6), true, (203163/1000000)⟩, ⟨areaIndex (3,4,9), true, (90753/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 34, [182, 178, 15], ⟨areaIndex (0,4,5), true, (7006/15625)⟩⟩, ⟨.polynomial 78, [0, 129, 75], ⟨areaIndex (0,4,8), false, (677111/1000000)⟩⟩, ⟨.polynomial 35, [184, 33, 18], ⟨areaIndex (0,4,1), true, (441293/1000000)⟩⟩, ⟨.polynomial 36, [185, 176, 17], ⟨areaIndex (0,4,7), true, (97277/250000)⟩⟩, ⟨.polynomial 39, [24, 166, 157], ⟨areaIndex (2,3,9), true, (203011/500000)⟩⟩, ⟨.polynomial 40, [14, 167, 29], ⟨areaIndex (2,4,9), true, (116841/250000)⟩⟩, ⟨.polynomial 41, [10, 159, 145], ⟨areaIndex (3,1,9), true, (22587/62500)⟩⟩, ⟨.polynomial 42, [154, 31, 146], ⟨areaIndex (4,1,9), true, (293511/1000000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (4,1,9), true, (293511/1000000)⟩, ⟨areaIndex (3,1,9), true, (22587/62500)⟩, ⟨areaIndex (2,4,9), true, (116841/250000)⟩, ⟨areaIndex (2,3,9), true, (203011/500000)⟩, ⟨areaIndex (0,4,7), true, (97277/250000)⟩, ⟨areaIndex (0,4,1), true, (441293/1000000)⟩, ⟨areaIndex (0,4,8), false, (677111/1000000)⟩, ⟨areaIndex (0,4,5), true, (7006/15625)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 79, [168, 65], ⟨areaIndex (3,4,6), true, (217341/1000000)⟩⟩, ⟨.polynomial 80, [45], ⟨areaIndex (3,4,1), false, (682847/1000000)⟩⟩, ⟨.polynomial 81, [15], ⟨areaIndex (3,4,5), false, (137477/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [148, 174, 42, 199, 54, 31, 15], ⟨areaIndex (3,6,7), true, (47959/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [149, 175, 43, 200, 196, 7, 5], ⟨areaIndex (3,6,9), true, (443221/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,9, false⟩, [150, 176, 44, 201, 193, 7, 5], ⟨areaIndex (4,6,9), true, (105047/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [151, 177, 45, 202, 37, 176, 153], ⟨areaIndex (6,7,9), true, (51971/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,4, true⟩, [15, 3, 188, 71, 201, 66], ⟨areaIndex (0,4,6), false, (4173/20000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (0,4,6), false, (4173/20000)⟩, ⟨areaIndex (6,7,9), true, (51971/500000)⟩, ⟨areaIndex (4,6,9), true, (105047/250000)⟩, ⟨areaIndex (3,6,9), true, (443221/1000000)⟩, ⟨areaIndex (3,6,7), true, (47959/200000)⟩, ⟨areaIndex (3,4,5), false, (137477/250000)⟩, ⟨areaIndex (3,4,1), false, (682847/1000000)⟩, ⟨areaIndex (3,4,6), true, (217341/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [16, 4, 189, 72, 190, 9, 155], ⟨areaIndex (1,6,9), true, (134439/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,3, true⟩, [151, 4, 47, 73, 151], ⟨areaIndex (0,3,6), false, (127659/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,8, true⟩, [152, 5, 48, 74, 46, 145], ⟨areaIndex (0,6,8), false, (125091/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [153, 6, 49, 75, 18, 180, 167], ⟨areaIndex (4,5,6), true, (285783/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [154, 173, 43, 63, 19, 181, 168], ⟨areaIndex (4,5,7), true, (137611/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,9, false⟩, [155, 174, 44, 64, 201, 28], ⟨areaIndex (4,7,9), true, (27009/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,1, true⟩, [155, 2, 200, 204, 19, 62], ⟨areaIndex (0,1,6), true, (104789/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,9, true⟩, [156, 3, 201, 205, 157, 30, 44], ⟨areaIndex (3,6,9), false, (284171/500000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (3,6,9), false, (284171/500000)⟩, ⟨areaIndex (0,1,6), true, (104789/1000000)⟩, ⟨areaIndex (4,7,9), true, (27009/250000)⟩, ⟨areaIndex (4,5,7), true, (137611/1000000)⟩, ⟨areaIndex (4,5,6), true, (285783/1000000)⟩, ⟨areaIndex (0,6,8), false, (125091/500000)⟩, ⟨areaIndex (0,3,6), false, (127659/500000)⟩, ⟨areaIndex (1,6,9), true, (134439/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 8,9, true⟩, [157, 4, 202, 206, 151, 50, 46], ⟨areaIndex (6,8,9), false, (1219/2000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 0,9, true⟩, [76, 39, 198, 207, 205, 48], ⟨areaIndex (0,6,9), true, (140943/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,1, true⟩, [77, 40, 199, 208, 161, 186, 30], ⟨areaIndex (3,1,6), false, (168549/500000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,7, true⟩, [78, 41, 200, 209, 27, 74], ⟨areaIndex (3,6,7), false, (184227/500000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 4,1, true⟩, [79, 42, 201, 210, 160, 175], ⟨areaIndex (4,1,6), false, (96811/200000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,3, false⟩, [159, 15, 3, 211, 215, 213], ⟨areaIndex (0,3,6), true, (59541/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,3, false⟩, [160, 16, 4, 212, 221, 200, 25], ⟨areaIndex (2,3,6), true, (127683/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,3, false⟩, [161, 9, 54, 27, 222, 201, 26], ⟨areaIndex (2,3,7), true, (47623/200000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (2,3,7), true, (47623/200000)⟩, ⟨areaIndex (2,3,6), true, (127683/1000000)⟩, ⟨areaIndex (0,3,6), true, (59541/500000)⟩, ⟨areaIndex (4,1,6), false, (96811/200000)⟩, ⟨areaIndex (3,6,7), false, (184227/500000)⟩, ⟨areaIndex (3,1,6), false, (168549/500000)⟩, ⟨areaIndex (0,6,9), true, (140943/1000000)⟩, ⟨areaIndex (6,8,9), false, (1219/2000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,3,9), 7, 0,1, true⟩, [35, 185, 194, 0, 34, 33, 206], ⟨areaIndex (0,1,7), true, (161607/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 1,6, false⟩, [157, 174, 195, 41, 196, 68, 16], ⟨areaIndex (1,6,7), true, (63483/500000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,3, true⟩, [10, 19, 187, 22, 16, 168], ⟨areaIndex (0,3,7), false, (73783/125000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,4, true⟩, [11, 20, 188, 23, 221, 19, 165], ⟨areaIndex (0,4,7), false, (536683/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,8, true⟩, [12, 21, 189, 24, 64, 17, 163], ⟨areaIndex (0,7,8), false, (74473/125000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,9, true⟩, [13, 22, 190, 25, 221, 11], ⟨areaIndex (0,7,9), true, (74993/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, true⟩, [159, 181, 185, 17, 48, 51, 201], ⟨areaIndex (2,6,7), true, (61091/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [160, 182, 186, 18, 28, 29], ⟨areaIndex (3,4,7), false, (137759/250000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (3,4,7), false, (137759/250000)⟩, ⟨areaIndex (2,6,7), true, (61091/500000)⟩, ⟨areaIndex (0,7,9), true, (74993/500000)⟩, ⟨areaIndex (0,7,8), false, (74473/125000)⟩, ⟨areaIndex (0,4,7), false, (536683/1000000)⟩, ⟨areaIndex (0,3,7), false, (73783/125000)⟩, ⟨areaIndex (1,6,7), true, (63483/500000)⟩, ⟨areaIndex (0,1,7), true, (161607/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 3,6, true⟩, [160, 179, 18, 187, 31, 46, 27], ⟨areaIndex (3,6,7), true, (244241/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 8,9, true⟩, [100, 26, 19, 55, 67, 16], ⟨areaIndex (7,8,9), false, (279091/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [100, 8, 184, 185, 203, 202, 33], ⟨areaIndex (3,4,7), true, (94551/500000)⟩⟩, ⟨.polynomial 46, [231, 216, 4], ⟨areaIndex (0,2,7), true, (154091/500000)⟩⟩, ⟨.polynomial 47, [232, 18, 56], ⟨areaIndex (0,2,9), true, (396493/1000000)⟩⟩, ⟨.polynomial 48, [15, 22, 51], ⟨areaIndex (0,3,1), true, (213517/500000)⟩⟩, ⟨.polynomial 49, [16, 219, 5], ⟨areaIndex (0,3,7), true, (456323/1000000)⟩⟩, ⟨.polynomial 82, [17, 21, 34], ⟨areaIndex (0,3,9), true, (351623/500000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (0,3,9), true, (351623/500000)⟩, ⟨areaIndex (0,3,7), true, (456323/1000000)⟩, ⟨areaIndex (0,3,1), true, (213517/500000)⟩, ⟨areaIndex (0,2,9), true, (396493/1000000)⟩, ⟨areaIndex (0,2,7), true, (154091/500000)⟩, ⟨areaIndex (3,4,7), true, (94551/500000)⟩, ⟨areaIndex (7,8,9), false, (279091/1000000)⟩, ⟨areaIndex (3,6,7), true, (244241/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 50, [230, 226, 28], ⟨areaIndex (0,4,5), true, (471783/1000000)⟩⟩, ⟨.polynomial 0, [231, 26, 65], ⟨areaIndex (0,4,1), true, (444517/1000000)⟩⟩, ⟨.polynomial 51, [227, 17, 193], ⟨areaIndex (0,5,1), true, (347607/1000000)⟩⟩, ⟨.polynomial 52, [228, 13, 192], ⟨areaIndex (0,5,9), true, (167993/500000)⟩⟩, ⟨.polynomial 53, [20, 214, 205], ⟨areaIndex (2,3,9), true, (84823/200000)⟩⟩, ⟨.polynomial 83, [29, 12, 38], ⟨areaIndex (3,7,9), false, (220159/1000000)⟩⟩, ⟨.polynomial 55, [33, 201, 197], ⟨areaIndex (4,5,1), true, (323611/1000000)⟩⟩, ⟨.polynomial 84, [202, 33, 194], ⟨areaIndex (4,1,9), true, (73509/250000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (4,1,9), true, (73509/250000)⟩, ⟨areaIndex (4,5,1), true, (323611/1000000)⟩, ⟨areaIndex (3,7,9), false, (220159/1000000)⟩, ⟨areaIndex (2,3,9), true, (84823/200000)⟩, ⟨areaIndex (0,5,9), true, (167993/500000)⟩, ⟨areaIndex (0,5,1), true, (347607/1000000)⟩, ⟨areaIndex (0,4,1), true, (444517/1000000)⟩, ⟨areaIndex (0,4,5), true, (471783/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 56, [199, 198, 22], ⟨areaIndex (5,1,6), true, (156483/500000)⟩⟩, ⟨.polynomial 57, [199, 198, 42], ⟨areaIndex (5,6,9), true, (144971/500000)⟩⟩, ⟨.polynomial 58, [249, 238, 13, 244, 192], ⟨areaIndex (0,2,4), true, (19557/100000)⟩⟩, ⟨.polynomial 85, [245, 232, 12, 241, 23], ⟨areaIndex (0,3,6), true, (122607/1000000)⟩⟩, ⟨.polynomial 60, [10, 238, 242, 9, 193], ⟨areaIndex (0,1,6), true, (26691/250000)⟩⟩, ⟨.polynomial 62, [252, 54, 15, 8, 195], ⟨areaIndex (2,3,1), true, (15989/62500)⟩⟩, ⟨.polynomial 5, [253, 87, 14, 230, 65], ⟨areaIndex (0,3,8), true, (105213/1000000)⟩⟩, ⟨.polynomial 63, [249, 212, 14, 222, 52], ⟨areaIndex (0,4,8), true, (122273/1000000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (0,4,8), true, (122273/1000000)⟩, ⟨areaIndex (0,3,8), true, (105213/1000000)⟩, ⟨areaIndex (2,3,1), true, (15989/62500)⟩, ⟨areaIndex (0,1,6), true, (26691/250000)⟩, ⟨areaIndex (0,3,6), true, (122607/1000000)⟩, ⟨areaIndex (0,2,4), true, (19557/100000)⟩, ⟨areaIndex (5,6,9), true, (144971/500000)⟩, ⟨areaIndex (5,1,6), true, (156483/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 7, [0, 212, 244, 213, 197], ⟨areaIndex (4,8,9), true, (110019/1000000)⟩⟩, ⟨.polynomial 86, [5, 50, 238, 52, 37], ⟨areaIndex (0,6,9), true, (146459/1000000)⟩⟩, ⟨.polynomial 87, [35, 9, 229, 85, 39], ⟨areaIndex (2,5,6), true, (103419/500000)⟩⟩, ⟨.polynomial 88, [36, 50, 230, 54, 40], ⟨areaIndex (2,6,9), true, (173199/1000000)⟩⟩, ⟨.polynomial 89, [21, 53, 241, 221, 40], ⟨areaIndex (0,7,9), true, (152203/1000000)⟩⟩, ⟨.polynomial 12, [6, 4, 240, 228, 67], ⟨areaIndex (3,8,9), true, (56207/500000)⟩⟩, ⟨.polynomial 15, [250, 223, 1, 77, 204], ⟨areaIndex (4,7,9), true, (109811/1000000)⟩⟩, ⟨.polynomial 64, [23, 56, 5, 224, 47], ⟨areaIndex (0,7,9), true, (152579/1000000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (0,7,9), true, (152579/1000000)⟩, ⟨areaIndex (4,7,9), true, (109811/1000000)⟩, ⟨areaIndex (3,8,9), true, (56207/500000)⟩, ⟨areaIndex (0,7,9), true, (152203/1000000)⟩, ⟨areaIndex (2,6,9), true, (173199/1000000)⟩, ⟨areaIndex (2,5,6), true, (103419/500000)⟩, ⟨areaIndex (0,6,9), true, (146459/1000000)⟩, ⟨areaIndex (4,8,9), true, (110019/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 65, [79, 14, 59, 220, 131], ⟨areaIndex (3,5,9), true, (39067/250000)⟩⟩, ⟨.polynomial 66, [226, 14, 235, 259, 20, 69, 203], ⟨areaIndex (2,3,7), true, (123061/500000)⟩⟩, ⟨.polynomial 67, [16, 260, 61, 25, 1, 256, 204], ⟨areaIndex (3,5,6), true, (353229/1000000)⟩⟩, ⟨.polynomial 70, [235, 9, 81, 255, 66, 249, 209], ⟨areaIndex (4,1,6), true, (133063/500000)⟩⟩, ⟨.polynomial 21, [258, 87, 249, 242, 72, 239, 213], ⟨areaIndex (4,6,7), true, (26821/125000)⟩⟩, ⟨.polynomial 71, [31, 239, 70, 33, 251, 3, 211], ⟨areaIndex (2,1,7), true, (103641/500000)⟩⟩, ⟨.polynomial 90, [29, 231, 226, 31, 26, 35, 208], ⟨areaIndex (3,5,7), true, (89267/500000)⟩⟩, ⟨.polynomial 91, [30, 66, 257, 86, 261, 6, 213], ⟨areaIndex (4,5,6), true, (143279/500000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (4,5,6), true, (143279/500000)⟩, ⟨areaIndex (3,5,7), true, (89267/500000)⟩, ⟨areaIndex (2,1,7), true, (103641/500000)⟩, ⟨areaIndex (4,6,7), true, (26821/125000)⟩, ⟨areaIndex (4,1,6), true, (133063/500000)⟩, ⟨areaIndex (3,5,6), true, (353229/1000000)⟩, ⟨areaIndex (2,3,7), true, (123061/500000)⟩, ⟨areaIndex (3,5,9), true, (39067/250000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 92, [271, 24, 27, 30, 35, 240, 214], ⟨areaIndex (2,4,1), true, (457687/1000000)⟩⟩, ⟨.polynomial 27, [66, 241, 234, 5, 68, 228, 53], ⟨areaIndex (4,1,9), true, (298773/1000000)⟩⟩, ⟨.polynomial 72, [273, 68, 29, 264, 37, 73, 216], ⟨areaIndex (2,4,6), true, (196221/1000000)⟩⟩, ⟨.polynomial 73, [274, 12, 30, 79, 38, 40, 217], ⟨areaIndex (2,4,7), true, (149057/500000)⟩⟩, ⟨.polynomial 93, [22, 226, 247, 5, 53, 227, 57], ⟨areaIndex (2,5,7), true, (77529/500000)⟩⟩, ⟨.polynomial 30, [276, 68, 32, 24, 37, 248, 221], ⟨areaIndex (3,1,6), true, (107009/500000)⟩⟩, ⟨.polynomial 74, [247, 69, 31, 73, 246, 28, 145], ⟨areaIndex (3,5,1), true, (235697/500000)⟩⟩, ⟨.polynomial 75, [247, 72, 234, 74, 44, 70, 146], ⟨areaIndex (3,1,7), true, (46107/250000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (3,1,7), true, (46107/250000)⟩, ⟨areaIndex (3,5,1), true, (235697/500000)⟩, ⟨areaIndex (3,1,6), true, (107009/500000)⟩, ⟨areaIndex (2,5,7), true, (77529/500000)⟩, ⟨areaIndex (2,4,7), true, (149057/500000)⟩, ⟨areaIndex (2,4,6), true, (196221/1000000)⟩, ⟨areaIndex (4,1,9), true, (298773/1000000)⟩, ⟨areaIndex (2,4,1), true, (457687/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 94, [247, 250, 253, 241, 256, 17, 46], ⟨areaIndex (2,3,4), true, (98571/1000000)⟩⟩, ⟨.polynomial 76, [164, 44, 223], ⟨areaIndex (2,3,9), false, (691837/1000000)⟩⟩, ⟨.polynomial 77, [278, 29, 253], ⟨areaIndex (0,2,1), true, (73191/250000)⟩⟩, ⟨.polynomial 95, [56, 87, 51], ⟨areaIndex (0,3,4), false, (11753/15625)⟩⟩, ⟨.polynomial 31, [32, 31, 6], ⟨areaIndex (0,3,1), true, (443389/1000000)⟩⟩, ⟨.polynomial 32, [33, 266, 52], ⟨areaIndex (0,3,7), true, (57481/125000)⟩⟩, ⟨.polynomial 96, [34, 28, 81], ⟨areaIndex (0,3,9), true, (712287/1000000)⟩⟩, ⟨.polynomial 34, [277, 273, 15], ⟨areaIndex (0,4,5), true, (236279/500000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (0,4,5), true, (236279/500000)⟩, ⟨areaIndex (0,3,9), true, (712287/1000000)⟩, ⟨areaIndex (0,3,7), true, (57481/125000)⟩, ⟨areaIndex (0,3,1), true, (443389/1000000)⟩, ⟨areaIndex (0,3,4), false, (11753/15625)⟩, ⟨areaIndex (0,2,1), true, (73191/250000)⟩, ⟨areaIndex (2,3,9), false, (691837/1000000)⟩, ⟨areaIndex (2,3,4), true, (98571/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 35, [278, 35, 20], ⟨areaIndex (0,4,1), true, (46589/100000)⟩⟩, ⟨.polynomial 36, [279, 270, 20], ⟨areaIndex (0,4,7), true, (50071/125000)⟩⟩, ⟨.polynomial 97, [280, 228, 32], ⟨areaIndex (4,6,9), false, (599871/1000000)⟩⟩, ⟨.polynomial 39, [9, 261, 252], ⟨areaIndex (2,3,7), false, (505837/1000000)⟩⟩, ⟨.polynomial 39, [26, 262, 253], ⟨areaIndex (2,3,9), true, (216061/500000)⟩⟩, ⟨.polynomial 40, [17, 263, 30], ⟨areaIndex (2,4,9), true, (20037/40000)⟩⟩, ⟨.polynomial 41, [14, 255, 241], ⟨areaIndex (3,1,9), true, (92607/250000)⟩⟩, ⟨.polynomial 98, [26, 4, 88], ⟨areaIndex (4,7,9), false, (281361/1000000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (4,7,9), false, (281361/1000000)⟩, ⟨areaIndex (3,1,9), true, (92607/250000)⟩, ⟨areaIndex (2,4,9), true, (20037/40000)⟩, ⟨areaIndex (2,3,9), true, (216061/500000)⟩, ⟨areaIndex (2,3,7), false, (505837/1000000)⟩, ⟨areaIndex (4,6,9), false, (599871/1000000)⟩, ⟨areaIndex (0,4,7), true, (50071/125000)⟩, ⟨areaIndex (0,4,1), true, (46589/100000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 98, [27, 33, 89], ⟨areaIndex (4,6,9), true, (428321/1000000)⟩⟩, ⟨.polynomial 79, [265, 76], ⟨areaIndex (3,4,6), true, (44719/200000)⟩⟩, ⟨.polynomial 99, [1, 82], ⟨areaIndex (3,4,9), true, (190361/1000000)⟩⟩, ⟨.polynomial 81, [20], ⟨areaIndex (3,4,5), false, (264303/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [245, 271, 47, 296, 14, 34, 20], ⟨areaIndex (3,6,7), true, (64681/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [246, 272, 48, 297, 14, 8, 6], ⟨areaIndex (3,6,9), true, (458981/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,9, false⟩, [247, 273, 49, 298, 290, 8, 28], ⟨areaIndex (4,6,9), true, (216689/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [248, 274, 50, 299, 39, 273, 250], ⟨areaIndex (6,7,9), true, (13223/125000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (6,7,9), true, (13223/125000)⟩, ⟨areaIndex (4,6,9), true, (216689/500000)⟩, ⟨areaIndex (3,6,9), true, (458981/1000000)⟩, ⟨areaIndex (3,6,7), true, (64681/250000)⟩, ⟨areaIndex (3,4,5), false, (264303/500000)⟩, ⟨areaIndex (3,4,9), true, (190361/1000000)⟩, ⟨areaIndex (3,4,6), true, (44719/200000)⟩, ⟨areaIndex (4,6,9), true, (428321/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 0,4, true⟩, [77, 3, 285, 52, 298, 76], ⟨areaIndex (0,4,6), false, (88653/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,8, true⟩, [78, 4, 286, 53, 50, 76], ⟨areaIndex (0,6,8), false, (112097/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 2,3, true⟩, [79, 5, 287, 54, 189, 14], ⟨areaIndex (2,3,6), false, (313563/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [80, 6, 288, 55, 289, 12, 254], ⟨areaIndex (1,6,9), true, (13671/100000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,2, true⟩, [250, 6, 50, 56, 191, 252], ⟨areaIndex (0,2,6), false, (203843/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,3, true⟩, [251, 7, 51, 57, 251], ⟨areaIndex (0,3,6), false, (23389/100000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [252, 8, 52, 58, 22, 279, 266], ⟨areaIndex (4,5,6), true, (305881/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [253, 272, 47, 25, 23, 280, 267], ⟨areaIndex (4,5,7), true, (140601/1000000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (4,5,7), true, (140601/1000000)⟩, ⟨areaIndex (4,5,6), true, (305881/1000000)⟩, ⟨areaIndex (0,3,6), false, (23389/100000)⟩, ⟨areaIndex (0,2,6), false, (203843/1000000)⟩, ⟨areaIndex (1,6,9), true, (13671/100000)⟩, ⟨areaIndex (2,3,6), false, (313563/1000000)⟩, ⟨areaIndex (0,6,8), false, (112097/500000)⟩, ⟨areaIndex (0,4,6), false, (88653/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 4,9, false⟩, [254, 273, 48, 26, 300, 13], ⟨areaIndex (4,7,9), true, (55751/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,1, true⟩, [254, 2, 299, 303, 24, 70], ⟨areaIndex (0,1,6), true, (21929/200000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 0,3, false⟩, [86, 45, 295, 304, 308, 28], ⟨areaIndex (0,3,6), true, (61609/500000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 0,9, true⟩, [87, 46, 296, 305, 303, 51], ⟨areaIndex (0,6,9), true, (1467/10000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 2,9, true⟩, [88, 47, 297, 306, 260, 22, 286], ⟨areaIndex (2,6,9), false, (136591/500000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,1, true⟩, [89, 48, 298, 307, 260, 285, 37], ⟨areaIndex (3,1,6), false, (1303/4000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,7, true⟩, [90, 49, 299, 308, 91, 83], ⟨areaIndex (3,6,7), false, (176463/500000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,9, true⟩, [91, 50, 300, 309, 261, 20, 73], ⟨areaIndex (3,6,9), false, (138401/250000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (3,6,9), false, (138401/250000)⟩, ⟨areaIndex (3,6,7), false, (176463/500000)⟩, ⟨areaIndex (3,1,6), false, (1303/4000)⟩, ⟨areaIndex (2,6,9), false, (136591/500000)⟩, ⟨areaIndex (0,6,9), true, (1467/10000)⟩, ⟨areaIndex (0,3,6), true, (61609/500000)⟩, ⟨areaIndex (0,1,6), true, (21929/200000)⟩, ⟨areaIndex (4,7,9), true, (55751/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,4,7), 6, 4,1, true⟩, [92, 51, 301, 310, 260, 275], ⟨areaIndex (4,1,6), false, (475907/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 4,9, true⟩, [93, 52, 302, 311, 259, 25], ⟨areaIndex (4,6,9), false, (597197/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 8,9, true⟩, [94, 53, 303, 312, 257, 65, 88], ⟨areaIndex (6,8,9), false, (602023/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,3, false⟩, [261, 20, 7, 313, 322, 42, 30], ⟨areaIndex (2,3,6), true, (131549/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,3, false⟩, [262, 11, 60, 34, 323, 43, 31], ⟨areaIndex (2,3,7), true, (255857/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 0,1, true⟩, [43, 286, 295, 0, 42, 40, 307], ⟨areaIndex (0,1,7), true, (83477/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 1,6, false⟩, [258, 275, 296, 49, 297, 77, 18], ⟨areaIndex (1,6,7), true, (8073/62500)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,2, true⟩, [7, 23, 288, 26, 210, 18, 271], ⟨areaIndex (0,2,7), false, (45073/100000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (0,2,7), false, (45073/100000)⟩, ⟨areaIndex (1,6,7), true, (8073/62500)⟩, ⟨areaIndex (0,1,7), true, (83477/500000)⟩, ⟨areaIndex (2,3,7), true, (255857/1000000)⟩, ⟨areaIndex (2,3,6), true, (131549/1000000)⟩, ⟨areaIndex (6,8,9), false, (602023/1000000)⟩, ⟨areaIndex (4,6,9), false, (597197/1000000)⟩, ⟨areaIndex (4,1,6), false, (475907/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(3,9,6), 7, 0,3, true⟩, [8, 24, 289, 27, 18, 270], ⟨areaIndex (0,3,7), false, (577241/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,4, true⟩, [9, 25, 290, 28, 323, 24, 267], ⟨areaIndex (0,4,7), false, (129933/250000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,9, true⟩, [10, 26, 291, 29, 43, 14], ⟨areaIndex (0,7,9), true, (160749/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 1,9, true⟩, [11, 27, 292, 30, 36, 23], ⟨areaIndex (1,7,9), true, (23437/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, true⟩, [261, 283, 287, 20, 57, 73, 303], ⟨areaIndex (2,6,7), true, (128071/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 8,9, true⟩, [11, 29, 20, 64, 76, 10], ⟨areaIndex (7,8,9), false, (51919/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [200, 7, 284, 285, 303, 302, 36], ⟨areaIndex (3,4,7), true, (190141/1000000)⟩⟩, ⟨.polynomial 46, [331, 316, 2], ⟨areaIndex (0,2,7), true, (314071/1000000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (0,2,7), true, (314071/1000000)⟩, ⟨areaIndex (3,4,7), true, (190141/1000000)⟩, ⟨areaIndex (7,8,9), false, (51919/200000)⟩, ⟨areaIndex (2,6,7), true, (128071/1000000)⟩, ⟨areaIndex (1,7,9), true, (23437/250000)⟩, ⟨areaIndex (0,7,9), true, (160749/1000000)⟩, ⟨areaIndex (0,4,7), false, (129933/250000)⟩, ⟨areaIndex (0,3,7), false, (577241/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 47, [332, 20, 76], ⟨areaIndex (0,2,9), true, (412899/1000000)⟩⟩, ⟨.polynomial 48, [22, 23, 59], ⟨areaIndex (0,3,1), true, (446881/1000000)⟩⟩, ⟨.polynomial 49, [23, 319, 37], ⟨areaIndex (0,3,7), true, (237471/500000)⟩⟩, ⟨.polynomial 82, [24, 23, 37], ⟨areaIndex (0,3,9), true, (728899/1000000)⟩⟩, ⟨.polynomial 100, [282, 1, 301], ⟨areaIndex (0,7,9), false, (67847/250000)⟩⟩, ⟨.polynomial 50, [331, 327, 30], ⟨areaIndex (0,4,5), true, (491881/1000000)⟩⟩, ⟨.polynomial 0, [332, 28, 74], ⟨areaIndex (0,4,1), true, (468771/1000000)⟩⟩, ⟨.polynomial 101, [13, 333, 324], ⟨areaIndex (4,6,7), false, (83433/250000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (4,6,7), false, (83433/250000)⟩, ⟨areaIndex (0,4,1), true, (468771/1000000)⟩, ⟨areaIndex (0,4,5), true, (491881/1000000)⟩, ⟨areaIndex (0,7,9), false, (67847/250000)⟩, ⟨areaIndex (0,3,9), true, (728899/1000000)⟩, ⟨areaIndex (0,3,7), true, (237471/500000)⟩, ⟨areaIndex (0,3,1), true, (446881/1000000)⟩, ⟨areaIndex (0,2,9), true, (412899/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 52, [329, 13, 293], ⟨areaIndex (0,5,9), true, (346749/1000000)⟩⟩, ⟨.polynomial 53, [20, 315, 306], ⟨areaIndex (2,3,9), true, (441857/1000000)⟩⟩, ⟨.polynomial 102, [66, 307, 14], ⟨areaIndex (3,1,9), true, (46397/125000)⟩⟩, ⟨.polynomial 56, [298, 297, 20], ⟨areaIndex (5,1,6), true, (9849/31250)⟩⟩, ⟨.polynomial 103, [5, 329, 338, 22, 18], ⟨areaIndex (0,1,6), true, (22751/200000)⟩⟩, ⟨.polynomial 62, [348, 2, 11, 3, 291], ⟨areaIndex (2,3,1), true, (276383/1000000)⟩⟩, ⟨.polynomial 5, [349, 88, 10, 326, 68], ⟨areaIndex (0,3,8), true, (113093/1000000)⟩⟩, ⟨.polynomial 104, [0, 52, 11, 318, 67], ⟨areaIndex (3,8,9), true, (118741/1000000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (3,8,9), true, (118741/1000000)⟩, ⟨areaIndex (0,3,8), true, (113093/1000000)⟩, ⟨areaIndex (2,3,1), true, (276383/1000000)⟩, ⟨areaIndex (0,1,6), true, (22751/200000)⟩, ⟨areaIndex (5,1,6), true, (9849/31250)⟩, ⟨areaIndex (3,1,9), true, (46397/125000)⟩, ⟨areaIndex (2,3,9), true, (441857/1000000)⟩, ⟨areaIndex (0,5,9), true, (346749/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 63, [346, 309, 10, 319, 52], ⟨areaIndex (0,4,8), true, (8171/62500)⟩⟩, ⟨.polynomial 7, [0, 309, 341, 310, 294], ⟨areaIndex (4,8,9), true, (2779/25000)⟩⟩, ⟨.polynomial 105, [344, 53, 335, 56, 10], ⟨areaIndex (0,3,6), true, (67203/500000)⟩⟩, ⟨.polynomial 86, [0, 51, 336, 53, 36], ⟨areaIndex (0,6,9), true, (10077/62500)⟩⟩, ⟨.polynomial 87, [32, 8, 327, 89, 38], ⟨areaIndex (2,5,6), true, (5703/25000)⟩⟩, ⟨.polynomial 88, [33, 49, 328, 55, 39], ⟨areaIndex (2,6,9), true, (46561/250000)⟩⟩, ⟨.polynomial 88, [34, 50, 329, 56, 41], ⟨areaIndex (3,1,6), true, (222083/1000000)⟩⟩, ⟨.polynomial 106, [23, 320, 20, 329, 18], ⟨areaIndex (2,3,7), true, (270381/1000000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (2,3,7), true, (270381/1000000)⟩, ⟨areaIndex (3,1,6), true, (222083/1000000)⟩, ⟨areaIndex (2,6,9), true, (46561/250000)⟩, ⟨areaIndex (2,5,6), true, (5703/25000)⟩, ⟨areaIndex (0,6,9), true, (10077/62500)⟩, ⟨areaIndex (0,3,6), true, (67203/500000)⟩, ⟨areaIndex (4,8,9), true, (2779/25000)⟩, ⟨areaIndex (0,4,8), true, (8171/62500)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 107, [70, 321, 29, 25, 31], ⟨areaIndex (4,7,9), true, (58743/500000)⟩⟩, ⟨.polynomial 89, [22, 57, 342, 322, 42], ⟨areaIndex (0,7,9), true, (83431/500000)⟩⟩, ⟨.polynomial 108, [15, 58, 323, 54, 42], ⟨areaIndex (1,7,9), true, (93891/1000000)⟩⟩, ⟨.polynomial 109, [320, 8, 327, 353, 330, 349, 57], ⟨areaIndex (3,4,5), true, (13291/100000)⟩⟩, ⟨.polynomial 70, [332, 8, 5, 352, 66, 346, 306], ⟨areaIndex (4,1,6), true, (289933/1000000)⟩⟩, ⟨.polynomial 21, [355, 95, 346, 92, 75, 336, 310], ⟨areaIndex (4,6,7), true, (114321/500000)⟩⟩, ⟨.polynomial 90, [24, 327, 322, 27, 21, 31, 304], ⟨areaIndex (3,5,7), true, (92839/500000)⟩⟩, ⟨.polynomial 110, [12, 323, 65, 25, 11, 3, 309], ⟨areaIndex (4,5,6), true, (61881/200000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (4,5,6), true, (61881/200000)⟩, ⟨areaIndex (3,5,7), true, (92839/500000)⟩, ⟨areaIndex (4,6,7), true, (114321/500000)⟩, ⟨areaIndex (4,1,6), true, (289933/1000000)⟩, ⟨areaIndex (3,4,5), true, (13291/100000)⟩, ⟨areaIndex (1,7,9), true, (93891/1000000)⟩, ⟨areaIndex (0,7,9), true, (83431/500000)⟩, ⟨areaIndex (4,7,9), true, (58743/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 27, [64, 336, 329, 3, 66, 323, 49], ⟨areaIndex (4,1,9), true, (324559/1000000)⟩⟩, ⟨.polynomial 72, [368, 66, 23, 359, 32, 71, 311], ⟨areaIndex (2,4,6), true, (206973/1000000)⟩⟩, ⟨.polynomial 73, [369, 9, 24, 80, 33, 35, 312], ⟨areaIndex (2,4,7), true, (31743/100000)⟩⟩, ⟨.polynomial 93, [21, 321, 342, 4, 47, 322, 53], ⟨areaIndex (2,5,7), true, (2648/15625)⟩⟩, ⟨.polynomial 30, [371, 64, 26, 23, 32, 343, 316], ⟨areaIndex (3,1,6), true, (227187/1000000)⟩⟩, ⟨.polynomial 75, [341, 69, 328, 71, 38, 65, 51], ⟨areaIndex (3,1,7), true, (190181/1000000)⟩⟩, ⟨.polynomial 94, [341, 344, 347, 335, 350, 13, 40], ⟨areaIndex (2,3,4), true, (108723/1000000)⟩⟩, ⟨.polynomial 77, [371, 26, 346], ⟨areaIndex (0,2,1), true, (59951/200000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (0,2,1), true, (59951/200000)⟩, ⟨areaIndex (2,3,4), true, (108723/1000000)⟩, ⟨areaIndex (3,1,7), true, (190181/1000000)⟩, ⟨areaIndex (3,1,6), true, (227187/1000000)⟩, ⟨areaIndex (2,5,7), true, (2648/15625)⟩, ⟨areaIndex (2,4,7), true, (31743/100000)⟩, ⟨areaIndex (2,4,6), true, (206973/1000000)⟩, ⟨areaIndex (4,1,9), true, (324559/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 31, [21, 27, 3], ⟨areaIndex (0,3,1), true, (118837/250000)⟩⟩, ⟨.polynomial 32, [22, 358, 76], ⟨areaIndex (0,3,7), true, (48613/100000)⟩⟩, ⟨.polynomial 96, [23, 22, 76], ⟨areaIndex (0,3,9), true, (754619/1000000)⟩⟩, ⟨.polynomial 96, [24, 321, 23], ⟨areaIndex (3,6,9), false, (135923/250000)⟩⟩, ⟨.polynomial 34, [370, 366, 12], ⟨areaIndex (0,4,5), true, (99081/200000)⟩⟩, ⟨.polynomial 35, [371, 32, 16], ⟨areaIndex (0,4,1), true, (31043/62500)⟩⟩, ⟨.polynomial 36, [372, 363, 16], ⟨areaIndex (0,4,7), true, (207321/500000)⟩⟩, ⟨.polynomial 111, [0, 21, 22], ⟨areaIndex (0,4,9), true, (69899/100000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (0,4,9), true, (69899/100000)⟩, ⟨areaIndex (0,4,7), true, (207321/500000)⟩, ⟨areaIndex (0,4,1), true, (31043/62500)⟩, ⟨areaIndex (0,4,5), true, (99081/200000)⟩, ⟨areaIndex (3,6,9), false, (135923/250000)⟩, ⟨areaIndex (0,3,9), true, (754619/1000000)⟩, ⟨areaIndex (0,3,7), true, (48613/100000)⟩, ⟨areaIndex (0,3,1), true, (118837/250000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 112, [77, 26, 4], ⟨areaIndex (2,3,9), false, (671011/1000000)⟩⟩, ⟨.polynomial 39, [25, 355, 346], ⟨areaIndex (2,3,9), true, (456381/1000000)⟩⟩, ⟨.polynomial 40, [15, 356, 25], ⟨areaIndex (2,4,9), true, (131979/250000)⟩⟩, ⟨.polynomial 41, [13, 348, 24], ⟨areaIndex (3,1,9), true, (23567/62500)⟩⟩, ⟨.polynomial 113, [87, 8, 84], ⟨areaIndex (3,7,9), false, (11199/62500)⟩⟩, ⟨.polynomial 98, [23, 28, 85], ⟨areaIndex (4,6,9), true, (56489/125000)⟩⟩, ⟨.polynomial 114, [14, 62], ⟨areaIndex (0,1,7), true, (41921/250000)⟩⟩, ⟨.polynomial 79, [359, 70], ⟨areaIndex (3,4,6), true, (9079/40000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (3,4,6), true, (9079/40000)⟩, ⟨areaIndex (0,1,7), true, (41921/250000)⟩, ⟨areaIndex (4,6,9), true, (56489/125000)⟩, ⟨areaIndex (3,7,9), false, (11199/62500)⟩, ⟨areaIndex (3,1,9), true, (23567/62500)⟩, ⟨areaIndex (2,4,9), true, (131979/250000)⟩, ⟨areaIndex (2,3,9), true, (456381/1000000)⟩, ⟨areaIndex (2,3,9), false, (671011/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 99, [2, 12], ⟨areaIndex (3,4,9), true, (42347/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [338, 364, 44, 389, 15, 33, 19], ⟨areaIndex (3,6,7), true, (54947/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [339, 365, 45, 390, 15, 8, 6], ⟨areaIndex (3,6,9), true, (478901/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,9, false⟩, [340, 366, 46, 391, 11, 8, 26], ⟨areaIndex (4,6,9), true, (229139/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [341, 367, 47, 392, 34, 366, 33], ⟨areaIndex (6,7,9), true, (1363/12500)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,4, true⟩, [68, 3, 378, 42, 391, 67], ⟨areaIndex (0,4,6), false, (463/3125)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [69, 4, 379, 43, 380, 10, 35], ⟨areaIndex (1,6,9), true, (69487/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,3, true⟩, [341, 4, 43, 44, 341], ⟨areaIndex (0,3,6), false, (199197/1000000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (0,3,6), false, (199197/1000000)⟩, ⟨areaIndex (1,6,9), true, (69487/500000)⟩, ⟨areaIndex (0,4,6), false, (463/3125)⟩, ⟨areaIndex (6,7,9), true, (1363/12500)⟩, ⟨areaIndex (4,6,9), true, (229139/500000)⟩, ⟨areaIndex (3,6,9), true, (478901/1000000)⟩, ⟨areaIndex (3,6,7), true, (54947/200000)⟩, ⟨areaIndex (3,4,9), true, (42347/200000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 0,8, true⟩, [342, 5, 44, 45, 49, 335], ⟨areaIndex (0,6,8), false, (186293/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [343, 362, 39, 23, 20, 37, 357], ⟨areaIndex (4,5,7), true, (145521/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,8, true⟩, [344, 363, 40, 24, 49, 369, 48], ⟨areaIndex (4,7,8), true, (107699/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,9, false⟩, [345, 364, 41, 25, 19, 10], ⟨areaIndex (4,7,9), true, (119543/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 0,1, true⟩, [74, 38, 385, 394, 22, 13], ⟨areaIndex (0,1,6), true, (118881/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,1, true⟩, [75, 39, 386, 395, 348, 373, 31], ⟨areaIndex (3,1,6), false, (15691/50000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,9, true⟩, [76, 40, 387, 396, 348, 13, 17], ⟨areaIndex (3,6,9), false, (533129/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,3, false⟩, [345, 11, 51, 397, 406, 32, 21], ⟨areaIndex (2,3,6), true, (136283/1000000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (2,3,6), true, (136283/1000000)⟩, ⟨areaIndex (3,6,9), false, (533129/1000000)⟩, ⟨areaIndex (3,1,6), false, (15691/50000)⟩, ⟨areaIndex (0,1,6), true, (118881/1000000)⟩, ⟨areaIndex (4,7,9), true, (119543/1000000)⟩, ⟨areaIndex (4,7,8), true, (107699/1000000)⟩, ⟨areaIndex (4,5,7), true, (145521/1000000)⟩, ⟨areaIndex (0,6,8), false, (186293/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,4,9), 7, 2,3, false⟩, [346, 4, 46, 25, 407, 33, 22], ⟨areaIndex (2,3,7), true, (275641/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 1,6, false⟩, [341, 358, 379, 37, 380, 61, 10], ⟨areaIndex (1,6,7), true, (65393/500000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,3, true⟩, [3, 13, 371, 16, 10, 352], ⟨areaIndex (0,3,7), false, (555997/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,4, true⟩, [4, 14, 372, 17, 405, 13, 349], ⟨areaIndex (0,4,7), false, (495713/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,1, true⟩, [5, 15, 373, 18, 35, 7, 394], ⟨areaIndex (0,1,7), true, (35143/200000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,9, true⟩, [6, 16, 374, 19, 34, 57], ⟨areaIndex (0,7,9), true, (91233/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, true⟩, [343, 365, 369, 12, 44, 57, 385], ⟨areaIndex (2,6,7), true, (133247/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [281, 5, 365, 366, 51, 383, 23], ⟨areaIndex (3,4,7), true, (196981/1000000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (3,4,7), true, (196981/1000000)⟩, ⟨areaIndex (2,6,7), true, (133247/1000000)⟩, ⟨areaIndex (0,7,9), true, (91233/500000)⟩, ⟨areaIndex (0,1,7), true, (35143/200000)⟩, ⟨areaIndex (0,4,7), false, (495713/1000000)⟩, ⟨areaIndex (0,3,7), false, (555997/1000000)⟩, ⟨areaIndex (1,6,7), true, (65393/500000)⟩, ⟨areaIndex (2,3,7), true, (275641/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 46, [412, 397, 1], ⟨areaIndex (0,2,7), true, (319247/1000000)⟩⟩, ⟨.polynomial 49, [62, 398, 23], ⟨areaIndex (0,3,7), true, (502141/1000000)⟩⟩, ⟨.polynomial 49, [7, 399, 24], ⟨areaIndex (0,3,6), false, (94131/500000)⟩⟩, ⟨.polynomial 49, [8, 64, 400], ⟨areaIndex (3,6,7), false, (328591/1000000)⟩⟩, ⟨.polynomial 100, [2, 6, 381], ⟨areaIndex (0,3,9), true, (777607/1000000)⟩⟩, ⟨.polynomial 100, [363, 3, 382], ⟨areaIndex (0,7,9), false, (244189/1000000)⟩⟩, ⟨.polynomial 0, [412, 17, 57], ⟨areaIndex (0,4,1), true, (250907/500000)⟩⟩, ⟨.polynomial 101, [11, 413, 404], ⟨areaIndex (4,6,7), false, (309713/1000000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (4,6,7), false, (309713/1000000)⟩, ⟨areaIndex (0,4,1), true, (250907/500000)⟩, ⟨areaIndex (0,7,9), false, (244189/1000000)⟩, ⟨areaIndex (0,3,9), true, (777607/1000000)⟩, ⟨areaIndex (3,6,7), false, (328591/1000000)⟩, ⟨areaIndex (0,3,6), false, (94131/500000)⟩, ⟨areaIndex (0,3,7), true, (502141/1000000)⟩, ⟨areaIndex (0,2,7), true, (319247/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 53, [15, 394, 385], ⟨areaIndex (2,3,9), true, (461641/1000000)⟩⟩, ⟨.polynomial 85, [6, 13, 7, 415, 406], ⟨areaIndex (0,3,4), false, (501343/1000000)⟩⟩, ⟨.polynomial 103, [3, 407, 416, 13, 14], ⟨areaIndex (0,1,6), true, (12711/100000)⟩⟩, ⟨.polynomial 5, [426, 75, 6, 403, 42], ⟨areaIndex (0,3,8), true, (12423/100000)⟩⟩, ⟨.polynomial 115, [10, 395, 0, 12, 2], ⟨areaIndex (3,7,8), true, (70979/500000)⟩⟩, ⟨.polynomial 116, [419, 14, 410, 59, 5], ⟨areaIndex (0,2,6), true, (1277/12500)⟩⟩, ⟨.polynomial 105, [420, 36, 411, 38, 6], ⟨areaIndex (0,3,6), true, (37663/250000)⟩⟩, ⟨.polynomial 86, [0, 34, 412, 36, 11], ⟨areaIndex (0,6,9), true, (92767/500000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (0,6,9), true, (92767/500000)⟩, ⟨areaIndex (0,3,6), true, (37663/250000)⟩, ⟨areaIndex (0,2,6), true, (1277/12500)⟩, ⟨areaIndex (3,7,8), true, (70979/500000)⟩, ⟨areaIndex (0,3,8), true, (12423/100000)⟩, ⟨areaIndex (0,1,6), true, (12711/100000)⟩, ⟨areaIndex (0,3,4), false, (501343/1000000)⟩, ⟨areaIndex (2,3,9), true, (461641/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 88, [24, 33, 403, 37, 26], ⟨areaIndex (2,6,9), true, (202273/1000000)⟩⟩, ⟨.polynomial 106, [16, 394, 15, 403, 11], ⟨areaIndex (2,3,7), true, (312827/1000000)⟩⟩, ⟨.polynomial 89, [16, 37, 415, 395, 14], ⟨areaIndex (0,7,9), true, (24119/125000)⟩⟩, ⟨.polynomial 117, [14, 2, 3, 10, 28], ⟨areaIndex (0,2,9), true, (91137/200000)⟩⟩, ⟨.polynomial 13, [0, 397, 15, 406, 14], ⟨areaIndex (2,3,9), true, (234851/500000)⟩⟩, ⟨.polynomial 118, [34, 6, 8, 427, 404, 418, 36], ⟨areaIndex (3,4,7), true, (51097/250000)⟩⟩, ⟨.polynomial 19, [406, 3, 393, 17, 0, 420, 376], ⟨areaIndex (3,1,7), true, (25797/125000)⟩⟩, ⟨.polynomial 119, [8, 409, 420, 2, 21, 6, 383], ⟨areaIndex (3,6,7), true, (138349/500000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (3,6,7), true, (138349/500000)⟩, ⟨areaIndex (3,1,7), true, (25797/125000)⟩, ⟨areaIndex (3,4,7), true, (51097/250000)⟩, ⟨areaIndex (2,3,9), true, (234851/500000)⟩, ⟨areaIndex (0,2,9), true, (91137/200000)⟩, ⟨areaIndex (0,7,9), true, (24119/125000)⟩, ⟨areaIndex (2,3,7), true, (312827/1000000)⟩, ⟨areaIndex (2,6,9), true, (202273/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 32, [9, 421, 0], ⟨areaIndex (0,3,7), true, (10407/20000)⟩⟩, ⟨.polynomial 96, [10, 383, 9], ⟨areaIndex (3,6,9), false, (62893/125000)⟩⟩, ⟨.polynomial 113, [0, 403, 45], ⟨areaIndex (3,6,7), false, (18819/62500)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [388, 414, 16, 13, 2, 9, 4], ⟨areaIndex (3,6,7), true, (38121/125000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (3,6,7), true, (38121/125000)⟩, ⟨areaIndex (3,6,7), false, (18819/62500)⟩, ⟨areaIndex (3,6,9), false, (62893/125000)⟩, ⟨areaIndex (0,3,7), true, (10407/20000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : False := by
  have hs := signs_hold p hc hEHQ hACP hAEP hBHP hCQS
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
  exact false_of_endpoints (index := areaIndex (3,6,7))
    (l := 0) (u := 1) (low := (38121/125000)) (high := (18819/62500))
    hstate46 (by decide +kernel) (by decide +kernel) (by norm_num)

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_FS.Rmpppm
