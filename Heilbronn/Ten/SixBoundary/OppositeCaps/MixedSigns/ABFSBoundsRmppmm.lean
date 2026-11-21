module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABFS
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal

/-! The scalar contradiction of the AB/FS route BoundsRmppmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_FS.BoundsRmppmm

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

namespace Stage0

def facts : List SFact := [Bracket.fact (2,9,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (7,8,1) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,2) false, Bracket.fact (6,8,0) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (6,8,5) true, Bracket.fact (4,6,1) false, Bracket.fact (7,2,4) true, Bracket.fact (4,6,9) false, Bracket.fact (7,2,1) false, Bracket.fact (3,6,9) false, Bracket.fact (3,6,5) false, Bracket.fact (7,0,4) true, Bracket.fact (7,0,3) true, Bracket.fact (2,6,4) false, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, base_holds p hc⟩⟩⟩⟩⟩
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
  have hf4 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 3) (W 6) (W 2) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 4) (by decide) (by decide)) ((hP 6).le) (p.vertex_edge_nonneg 6 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 3 6 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,9)) (sg := true) ht4 (by decide)) (Bracket.read_sound (b := (2,3,9)) (sg := true) ht4 (by decide))
    apply Bracket.fact_intro (3,6,9) false
    exact h
  let tb5 := (Bracket.fact (3,6,9) false) :: tb4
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
  have hf6 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 4) (W 6) (W 2) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 6) (by decide) (by decide)) ((hP 6).le) (p.vertex_edge_nonneg 6 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 4 6 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,9)) (sg := true) ht6 (by decide)) (Bracket.read_sound (b := (2,4,9)) (sg := true) ht6 (by decide))
    apply Bracket.fact_intro (4,6,9) false
    exact h
  let tb7 := (Bracket.fact (4,6,9) false) :: tb6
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
  have hf10 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    have hout : ¬ InTriangle (W 9) (W 8) (W 6) (W 3) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 5) (by decide) (by decide)) ((hP 6).le) (p.vertex_edge_nonneg 6 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,9)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (3,8,9)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (6,8,9) true
    change 0 < sarea (W 6) (W 8) (W 9)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb11 := (Bracket.fact (6,8,9) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (6,8,1) true) := by
    have hout : ¬ InTriangle (W 1) (W 8) (W 6) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 7 (j := 1) (k := 4) (by decide) (by decide)) ((hP 7).le) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,1)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (3,8,1)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (6,8,1) true
    change 0 < sarea (W 6) (W 8) (W 1)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb12 := (Bracket.fact (6,8,1) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (7,8,5) true) := by
    have hout : ¬ InTriangle (W 5) (W 8) (W 7) (W 3) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 5).le) (p.vertex_edge_nonneg 5 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 7 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,3,5)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (3,8,5)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (7,8,5) true
    change 0 < sarea (W 7) (W 8) (W 5)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb13 := (Bracket.fact (7,8,5) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (6,8,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 6) (W 8) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        ((hP 0)) (p.vertex_edge_nonneg 0 3) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 8 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,0)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (4,6,0)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (6,8,0) false
    exact h
  let tb14 := (Bracket.fact (6,8,0) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (6,8,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 6) (W 8) (W 4) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hP 1)) (p.vertex_edge_nonneg 1 3) (p.vertex_edge_nonneg 1 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 8 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,2)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (4,6,2)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (6,8,2) false
    exact h
  let tb15 := (Bracket.fact (6,8,2) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (7,8,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        ((hQ 0)) (p.vertex_edge_nonneg 0 3) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,0)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (4,7,0)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (7,8,0) false
    exact h
  let tb16 := (Bracket.fact (7,8,0) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (7,8,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hQ 1)) (p.vertex_edge_nonneg 1 3) (p.vertex_edge_nonneg 1 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,2)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (4,7,2)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (7,8,2) false
    exact h
  let tb17 := (Bracket.fact (7,8,2) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (7,8,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hQ 7)) (p.vertex_edge_nonneg 7 3) (p.vertex_edge_nonneg 7 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,1)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (4,7,1)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (7,8,1) false
    exact h
  let tb18 := (Bracket.fact (7,8,1) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (0,5,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 5) (V 0) (V 1) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 5) (j := 0) (k := 1) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [← sarea_cycle (V 5) (V 0) (V 1)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (2,5,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (0,5,7) true
    change 0 < sarea (W 0) (W 5) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb19 := (Bracket.fact (0,5,7) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (0,5,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 0) (V 5) (V 6) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 6 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 5 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hfar hnear
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 5 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,9,6)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (9,0,6)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (0,5,6) false
    exact h
  let tb20 := (Bracket.fact (0,5,6) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (2,9,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 1) (V 6) (V 0) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 6 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hnear hfar
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 9 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,0,7)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (2,9,7) false
    exact h
  let tb21 := (Bracket.fact (2,9,7) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨areaIndex (4,5,9), false, (27134527/55220000)⟩, ⟨areaIndex (3,1,8), false, (69/100)⟩, ⟨areaIndex (3,5,1), false, (220/251)⟩, ⟨areaIndex (2,1,9), false, (31657/55000)⟩, ⟨areaIndex (2,1,8), false, (2908323117/3465055000)⟩, ⟨areaIndex (2,5,1), false, (2908323117/3465055000)⟩, ⟨areaIndex (2,4,1), false, (220/251)⟩, ⟨areaIndex (2,3,5), false, (189/251)⟩, ⟨areaIndex (0,5,9), false, (41580/63001)⟩, ⟨areaIndex (0,5,1), false, (41580/63001)⟩, ⟨areaIndex (0,4,1), false, (189/251)⟩, ⟨areaIndex (0,4,5), false, (69/100)⟩, ⟨areaIndex (0,3,1), false, (41580/63001)⟩, ⟨areaIndex (0,3,5), false, (220/251)⟩, ⟨areaIndex (0,2,7), false, (514555822101/759275000000)⟩, ⟨areaIndex (0,2,1), false, (5983173/13805000)⟩, ⟨areaIndex (0,2,5), false, (69/100)⟩, ⟨areaIndex (6,7,9), true, (93/1000)⟩, ⟨areaIndex (1,7,9), true, (93/1000)⟩, ⟨areaIndex (1,6,8), true, (93/1000)⟩, ⟨areaIndex (1,6,7), true, (93/1000)⟩, ⟨areaIndex (5,7,9), true, (93/1000)⟩, ⟨areaIndex (5,6,9), true, (279/1000)⟩, ⟨areaIndex (5,6,7), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (5,1,8), true, (279/1000)⟩, ⟨areaIndex (5,1,7), true, (93/1000)⟩, ⟨areaIndex (5,1,6), true, (279/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,8), true, (93/1000)⟩, ⟨areaIndex (4,5,1), true, (279/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,5), true, (31/251)⟩, ⟨areaIndex (2,7,9), true, (93/1000)⟩, ⟨areaIndex (2,6,9), true, (93/1000)⟩, ⟨areaIndex (2,6,7), true, (93/1000)⟩, ⟨areaIndex (2,1,9), true, (279/1000)⟩, ⟨areaIndex (2,1,8), true, (279/1000)⟩, ⟨areaIndex (2,1,7), true, (279/1000)⟩, ⟨areaIndex (2,1,6), true, (93/1000)⟩, ⟨areaIndex (2,5,9), true, (279/1000)⟩, ⟨areaIndex (2,5,1), true, (347/500)⟩, ⟨areaIndex (2,4,8), true, (93/1000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,1), true, (279/1000)⟩, ⟨areaIndex (0,6,7), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,1,6), true, (93/1000)⟩, ⟨areaIndex (0,5,9), true, (279/1000)⟩, ⟨areaIndex (0,5,7), true, (93/1000)⟩, ⟨areaIndex (0,5,6), true, (93/1000)⟩, ⟨areaIndex (0,5,1), true, (279/1000)⟩, ⟨areaIndex (0,4,6), true, (93/1000)⟩, ⟨areaIndex (0,4,5), true, (279/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,2,9), true, (279/1000)⟩, ⟨areaIndex (0,2,8), true, (93/1000)⟩, ⟨areaIndex (0,2,7), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,5), true, (279/1000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,9) true (27134527/55220000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((27134527/55220000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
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
    cap_seed hs (2,1,9) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((31657/55000))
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
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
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
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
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
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨2,5,1,6,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨5,0,2,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨1,2,3,4,5⟩
def clause : Clause := [(rel.index facts false).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,3,4,5,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨7,0,2,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C6

namespace C7
def rel : Relation := Relation.six 0 5 2 1 6 9
def clause : Clause := [(rel.index facts true).getD []]
end C7

namespace C8
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [(rel.index facts false).getD []]
end C8

namespace C9
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C9

namespace C10
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C10

namespace C11
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C11

namespace C12
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C12

namespace C13
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [(rel.index facts true).getD []]
end C13

namespace C14
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C14

namespace C15
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C15

namespace C16
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C16

namespace C17
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C17

namespace C18
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C18

namespace C19
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C20

namespace C21
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [(rel.index facts false).getD []]
end C21

namespace C22
def rel : Relation := Relation.six 2 1 0 5 6 9
def clause : Clause := [(rel.index facts false).getD []]
end C22

namespace C23
def rel : Relation := Relation.six 5 1 0 2 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C24

namespace C25
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C25

namespace C26
def rel : Relation := Relation.six 3 4 2 5 1 8
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def rel : Relation := Relation.plucker ⟨2,3,5,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C27

namespace C28
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C28

namespace C29
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C29

namespace C30
def rel : Relation := Relation.six 6 9 2 3 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C30

namespace C31
def rel : Relation := Relation.six 6 9 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C31

namespace C32
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C32

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel true (by decide) (by decide +kernel),
    equation_clause hs C2.rel true (by decide) (by decide +kernel),
    equation_clause hs C3.rel false (by decide) (by decide +kernel),
    equation_clause hs C4.rel false (by decide) (by decide +kernel),
    equation_clause hs C5.rel true (by decide) (by decide +kernel),
    equation_clause hs C6.rel false (by decide) (by decide +kernel),
    equation_clause hs C7.rel true (by decide) (by decide +kernel),
    equation_clause hs C8.rel false (by decide) (by decide +kernel),
    equation_clause hs C9.rel true (by decide) (by decide +kernel),
    equation_clause hs C10.rel true (by decide) (by decide +kernel),
    equation_clause hs C11.rel true (by decide) (by decide +kernel),
    equation_clause hs C12.rel false (by decide) (by decide +kernel),
    equation_clause hs C13.rel true (by decide) (by decide +kernel),
    signed_clause hs C14.terms (by
      have h := p.upper_area.1
      norm_num [C14.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    equation_clause hs C15.rel true (by decide) (by decide +kernel),
    equation_clause hs C16.rel true (by decide) (by decide +kernel),
    equation_clause hs C17.rel true (by decide) (by decide +kernel),
    equation_clause hs C18.rel true (by decide) (by decide +kernel),
    equation_clause hs C19.rel true (by decide) (by decide +kernel),
    equation_clause hs C20.rel false (by decide) (by decide +kernel),
    equation_clause hs C21.rel false (by decide) (by decide +kernel),
    equation_clause hs C22.rel false (by decide) (by decide +kernel),
    equation_clause hs C23.rel true (by decide) (by decide +kernel),
    equation_clause hs C24.rel false (by decide) (by decide +kernel),
    equation_clause hs C25.rel false (by decide) (by decide +kernel),
    equation_clause hs C26.rel true (by decide) (by decide +kernel),
    equation_clause hs C27.rel false (by decide) (by decide +kernel),
    signed_clause hs C28.terms (by simpa [C28.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    equation_clause hs C29.rel false (by decide) (by decide +kernel),
    equation_clause hs C30.rel false (by decide) (by decide +kernel),
    equation_clause hs C31.rel false (by decide) (by decide +kernel),
    equation_clause hs C32.rel false (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [5, 40, 26], ⟨areaIndex (2,5,7), false, (46733/100000)⟩⟩, ⟨.polynomial 1, [44, 37, 43, 42, 4], ⟨areaIndex (2,5,6), true, (157213/1000000)⟩⟩, ⟨.polynomial 2, [48, 34, 47, 35, 3], ⟨areaIndex (2,3,4), true, (11851/125000)⟩⟩, ⟨.polynomial 3, [65, 29, 54, 46, 12], ⟨areaIndex (2,5,7), true, (68553/500000)⟩⟩, ⟨.polynomial 4, [50, 34, 47, 37, 10], ⟨areaIndex (3,5,1), true, (424859/1000000)⟩⟩, ⟨.polynomial 5, [38, 32, 36, 35, 7], ⟨areaIndex (4,1,6), true, (164701/1000000)⟩⟩, ⟨.polynomial 6, [65, 32, 57, 46, 5], ⟨areaIndex (0,1,7), true, (111043/1000000)⟩⟩, ⟨.polynomial 7, [48, 57, 43, 60, 45, 59, 23], ⟨areaIndex (1,6,9), true, (112813/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (1,6,9), true, (112813/1000000)⟩, ⟨areaIndex (0,1,7), true, (111043/1000000)⟩, ⟨areaIndex (4,1,6), true, (164701/1000000)⟩, ⟨areaIndex (3,5,1), true, (424859/1000000)⟩, ⟨areaIndex (2,5,7), true, (68553/500000)⟩, ⟨areaIndex (2,3,4), true, (11851/125000)⟩, ⟨areaIndex (2,5,6), true, (157213/1000000)⟩, ⟨areaIndex (2,5,7), false, (46733/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [63, 39, 60, 41, 62, 3, 20], ⟨areaIndex (4,5,6), true, (158987/1000000)⟩⟩, ⟨.polynomial 9, [69, 61, 7], ⟨areaIndex (0,2,5), true, (343213/1000000)⟩⟩, ⟨.polynomial 10, [64, 62, 1], ⟨areaIndex (0,4,5), true, (344987/1000000)⟩⟩, ⟨.polynomial 11, [62, 4, 37], ⟨areaIndex (0,5,1), true, (297043/1000000)⟩⟩, ⟨.polynomial 12, [8, 47, 33], ⟨areaIndex (2,5,9), true, (161553/500000)⟩⟩, ⟨.polynomial 13, [54, 49, 5], ⟨areaIndex (2,1,9), true, (298813/1000000)⟩⟩, ⟨.polynomial 14, [44], ⟨areaIndex (3,4,1), false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [29, 52, 62, 75, 63, 1, 33], ⟨areaIndex (1,6,9), true, (121243/1000000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (1,6,9), true, (121243/1000000)⟩, ⟨areaIndex (3,4,1), false, (721/1000)⟩, ⟨areaIndex (2,1,9), true, (298813/1000000)⟩, ⟨areaIndex (2,5,9), true, (161553/500000)⟩, ⟨areaIndex (0,5,1), true, (297043/1000000)⟩, ⟨areaIndex (0,4,5), true, (344987/1000000)⟩, ⟨areaIndex (0,2,5), true, (343213/1000000)⟩, ⟨areaIndex (4,5,6), true, (158987/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [28, 47, 65, 72, 5, 50, 46], ⟨areaIndex (4,5,6), true, (88313/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 5,9, true⟩, [28, 0, 69, 71, 25, 17], ⟨areaIndex (5,6,9), false, (548311/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [28, 12, 67, 72, 81, 15, 64], ⟨areaIndex (2,3,6), true, (23239/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [29, 13, 68, 73, 77, 63, 58], ⟨areaIndex (2,6,8), true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 0,2, true⟩, [29, 46, 13, 71, 36, 35], ⟨areaIndex (0,2,7), false, (111323/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,5, false⟩, [30, 47, 14, 72, 11, 64], ⟨areaIndex (2,5,7), true, (29231/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,5, true⟩, [27, 48, 62, 0, 29, 24], ⟨areaIndex (3,5,7), false, (8929/15625)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,5, false⟩, [26, 7, 59, 64, 66, 10], ⟨areaIndex (2,5,6), true, (164339/1000000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (2,5,6), true, (164339/1000000)⟩, ⟨areaIndex (3,5,7), false, (8929/15625)⟩, ⟨areaIndex (2,5,7), true, (29231/200000)⟩, ⟨areaIndex (0,2,7), false, (111323/200000)⟩, ⟨areaIndex (2,6,8), true, (28993/250000)⟩, ⟨areaIndex (2,3,6), true, (23239/200000)⟩, ⟨areaIndex (5,6,9), false, (548311/1000000)⟩, ⟨areaIndex (4,5,6), true, (88313/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 5,1, true⟩, [27, 8, 60, 65, 29, 48], ⟨areaIndex (5,1,6), false, (553073/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [7, 42, 46, 48, 13, 74, 73], ⟨areaIndex (0,1,7), true, (15951/125000)⟩⟩, ⟨.polynomial 15, [86, 78, 2], ⟨areaIndex (0,2,5), true, (350339/1000000)⟩⟩, ⟨.polynomial 16, [81, 79, 10], ⟨areaIndex (0,4,5), true, (181313/500000)⟩⟩, ⟨.polynomial 17, [79, 2, 54], ⟨areaIndex (0,5,1), true, (39201/125000)⟩⟩, ⟨.polynomial 18, [10, 70, 60], ⟨areaIndex (2,3,1), true, (60439/200000)⟩⟩, ⟨.polynomial 19, [8, 65, 51], ⟨areaIndex (2,5,9), true, (66431/200000)⟩⟩, ⟨.polynomial 20, [72, 11, 50], ⟨areaIndex (2,1,8), true, (75493/250000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (2,1,8), true, (75493/250000)⟩, ⟨areaIndex (2,5,9), true, (66431/200000)⟩, ⟨areaIndex (2,3,1), true, (60439/200000)⟩, ⟨areaIndex (0,5,1), true, (39201/125000)⟩, ⟨areaIndex (0,4,5), true, (181313/500000)⟩, ⟨areaIndex (0,2,5), true, (350339/1000000)⟩, ⟨areaIndex (0,1,7), true, (15951/125000)⟩, ⟨areaIndex (5,1,6), false, (553073/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 21, [73, 68, 16], ⟨areaIndex (2,1,9), true, (307243/1000000)⟩⟩, ⟨.polynomial 1, [76, 69, 2, 74, 36], ⟨areaIndex (2,5,6), true, (165801/1000000)⟩⟩, ⟨.polynomial 2, [4, 66, 79, 67, 35], ⟨areaIndex (2,3,4), true, (48967/500000)⟩⟩, ⟨.polynomial 3, [8, 61, 86, 78, 44], ⟨areaIndex (2,5,7), true, (147159/1000000)⟩⟩, ⟨.polynomial 7, [77, 86, 72, 7, 3, 88, 52], ⟨areaIndex (1,6,9), true, (30321/250000)⟩⟩, ⟨.polynomial 22, [89, 4, 59, 98, 87, 78, 42], ⟨areaIndex (0,6,9), true, (95871/1000000)⟩⟩, ⟨.polynomial 23, [97, 62, 73, 9, 95, 64, 43], ⟨areaIndex (0,7,9), true, (1509/15625)⟩⟩, ⟨.polynomial 9, [99, 91, 5], ⟨areaIndex (0,2,5), true, (351801/1000000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (0,2,5), true, (351801/1000000)⟩, ⟨areaIndex (0,7,9), true, (1509/15625)⟩, ⟨areaIndex (0,6,9), true, (95871/1000000)⟩, ⟨areaIndex (1,6,9), true, (30321/250000)⟩, ⟨areaIndex (2,5,7), true, (147159/1000000)⟩, ⟨areaIndex (2,3,4), true, (48967/500000)⟩, ⟨areaIndex (2,5,6), true, (165801/1000000)⟩, ⟨areaIndex (2,1,9), true, (307243/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 24, [100, 2, 76], ⟨areaIndex (0,2,9), true, (281871/1000000)⟩⟩, ⟨.polynomial 25, [92, 2, 62], ⟨areaIndex (0,5,9), true, (17661/62500)⟩⟩, ⟨.polynomial 12, [6, 77, 63], ⟨areaIndex (2,5,9), true, (333159/1000000)⟩⟩, ⟨.polynomial 13, [84, 79, 6], ⟨areaIndex (2,1,9), true, (76821/250000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [23, 81, 91, 104, 92, 0, 62], ⟨areaIndex (1,6,9), true, (64401/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [57, 76, 94, 101, 17, 79, 75], ⟨areaIndex (4,5,6), true, (179111/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [56, 40, 95, 100, 109, 11, 16], ⟨areaIndex (2,3,6), true, (59723/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [57, 41, 96, 101, 105, 91, 15], ⟨areaIndex (2,6,8), true, (118809/1000000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (2,6,8), true, (118809/1000000)⟩, ⟨areaIndex (2,3,6), true, (59723/500000)⟩, ⟨areaIndex (4,5,6), true, (179111/1000000)⟩, ⟨areaIndex (1,6,9), true, (64401/500000)⟩, ⟨areaIndex (2,1,9), true, (76821/250000)⟩, ⟨areaIndex (2,5,9), true, (333159/1000000)⟩, ⟨areaIndex (0,5,9), true, (17661/62500)⟩, ⟨areaIndex (0,2,9), true, (281871/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,5, false⟩, [57, 74, 22, 99, 8, 91], ⟨areaIndex (2,5,7), true, (29473/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,5, false⟩, [52, 4, 85, 90, 92, 6], ⟨areaIndex (2,5,6), true, (165963/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [32, 67, 71, 73, 21, 99, 98], ⟨areaIndex (0,1,7), true, (130417/1000000)⟩⟩, ⟨.polynomial 15, [111, 103, 1], ⟨areaIndex (0,2,5), true, (351963/1000000)⟩⟩, ⟨.polynomial 16, [106, 104, 6], ⟨areaIndex (0,4,5), true, (365111/1000000)⟩⟩, ⟨.polynomial 17, [104, 2, 79], ⟨areaIndex (0,5,1), true, (316417/1000000)⟩⟩, ⟨.polynomial 18, [7, 95, 85], ⟨areaIndex (2,3,1), true, (152723/500000)⟩⟩, ⟨.polynomial 19, [6, 90, 76], ⟨areaIndex (2,5,9), true, (66673/200000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (2,5,9), true, (66673/200000)⟩, ⟨areaIndex (2,3,1), true, (152723/500000)⟩, ⟨areaIndex (0,5,1), true, (316417/1000000)⟩, ⟨areaIndex (0,4,5), true, (365111/1000000)⟩, ⟨areaIndex (0,2,5), true, (351963/1000000)⟩, ⟨areaIndex (0,1,7), true, (130417/1000000)⟩, ⟨areaIndex (2,5,6), true, (165963/1000000)⟩, ⟨areaIndex (2,5,7), true, (29473/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 20, [97, 8, 75], ⟨areaIndex (2,1,8), true, (304809/1000000)⟩⟩, ⟨.polynomial 21, [98, 93, 12], ⟨areaIndex (2,1,9), true, (157401/500000)⟩⟩, ⟨.polynomial 1, [101, 94, 2, 99, 61], ⟨areaIndex (2,5,6), true, (165997/1000000)⟩⟩, ⟨.polynomial 2, [4, 91, 104, 92, 60], ⟨areaIndex (2,3,4), true, (24593/250000)⟩⟩, ⟨.polynomial 3, [8, 86, 111, 103, 69], ⟨areaIndex (2,5,7), true, (36847/250000)⟩⟩, ⟨.polynomial 22, [113, 3, 83, 122, 19, 102, 66], ⟨areaIndex (0,6,9), true, (19421/200000)⟩⟩, ⟨.polynomial 23, [121, 86, 97, 8, 21, 88, 67], ⟨areaIndex (0,7,9), true, (19441/200000)⟩⟩, ⟨.polynomial 9, [123, 115, 4], ⟨areaIndex (0,2,5), true, (351997/1000000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (0,2,5), true, (351997/1000000)⟩, ⟨areaIndex (0,7,9), true, (19441/200000)⟩, ⟨areaIndex (0,6,9), true, (19421/200000)⟩, ⟨areaIndex (2,5,7), true, (36847/250000)⟩, ⟨areaIndex (2,3,4), true, (24593/250000)⟩, ⟨areaIndex (2,5,6), true, (165997/1000000)⟩, ⟨areaIndex (2,1,9), true, (157401/500000)⟩, ⟨areaIndex (2,1,8), true, (304809/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 24, [124, 2, 100], ⟨areaIndex (0,2,9), true, (56621/200000)⟩⟩, ⟨.polynomial 25, [116, 2, 86], ⟨areaIndex (0,5,9), true, (56641/200000)⟩⟩, ⟨.polynomial 12, [5, 101, 87], ⟨areaIndex (2,5,9), true, (83347/250000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [46, 104, 114, 127, 115, 9, 85], ⟨areaIndex (1,6,9), true, (65029/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [80, 99, 117, 124, 15, 102, 98], ⟨areaIndex (4,5,6), true, (179461/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [79, 63, 118, 123, 132, 9, 14], ⟨areaIndex (2,3,6), true, (59951/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [80, 64, 119, 124, 128, 114, 13], ⟨areaIndex (2,6,8), true, (2979/25000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,5, false⟩, [80, 97, 20, 122, 7, 114], ⟨areaIndex (2,5,7), true, (2303/15625)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (2,5,7), true, (2303/15625)⟩, ⟨areaIndex (2,6,8), true, (2979/25000)⟩, ⟨areaIndex (2,3,6), true, (59951/500000)⟩, ⟨areaIndex (4,5,6), true, (179461/1000000)⟩, ⟨areaIndex (1,6,9), true, (65029/500000)⟩, ⟨areaIndex (2,5,9), true, (83347/250000)⟩, ⟨areaIndex (0,5,9), true, (56641/200000)⟩, ⟨areaIndex (0,2,9), true, (56621/200000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 2,5, false⟩, [75, 4, 108, 113, 115, 5], ⟨areaIndex (2,5,6), true, (83/500)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [55, 90, 94, 96, 19, 122, 121], ⟨areaIndex (0,1,7), true, (65447/500000)⟩⟩, ⟨.polynomial 15, [134, 126, 1], ⟨areaIndex (0,2,5), true, (44/125)⟩⟩, ⟨.polynomial 16, [129, 127, 6], ⟨areaIndex (0,4,5), true, (365461/1000000)⟩⟩, ⟨.polynomial 17, [127, 2, 102], ⟨areaIndex (0,5,1), true, (158447/500000)⟩⟩, ⟨.polynomial 18, [7, 118, 108], ⟨areaIndex (2,3,1), true, (152951/500000)⟩⟩, ⟨.polynomial 19, [6, 113, 99], ⟨areaIndex (2,5,9), true, (20837/62500)⟩⟩, ⟨.polynomial 20, [120, 8, 98], ⟨areaIndex (2,1,8), true, (7629/25000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (2,1,8), true, (7629/25000)⟩, ⟨areaIndex (2,5,9), true, (20837/62500)⟩, ⟨areaIndex (2,3,1), true, (152951/500000)⟩, ⟨areaIndex (0,5,1), true, (158447/500000)⟩, ⟨areaIndex (0,4,5), true, (365461/1000000)⟩, ⟨areaIndex (0,2,5), true, (44/125)⟩, ⟨areaIndex (0,1,7), true, (65447/500000)⟩, ⟨areaIndex (2,5,6), true, (83/500)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 21, [121, 116, 12], ⟨areaIndex (2,1,9), true, (158029/500000)⟩⟩, ⟨.polynomial 1, [124, 117, 2, 122, 84], ⟨areaIndex (2,5,6), true, (166001/1000000)⟩⟩, ⟨.polynomial 2, [4, 114, 127, 115, 83], ⟨areaIndex (2,3,4), true, (49217/500000)⟩⟩, ⟨.polynomial 3, [8, 109, 134, 126, 92], ⟨areaIndex (2,5,7), true, (147393/1000000)⟩⟩, ⟨.polynomial 22, [136, 3, 106, 145, 18, 125, 89], ⟨areaIndex (0,6,9), true, (97313/1000000)⟩⟩, ⟨.polynomial 23, [144, 109, 120, 8, 20, 111, 90], ⟨areaIndex (0,7,9), true, (19479/200000)⟩⟩, ⟨.polynomial 24, [146, 1, 122], ⟨areaIndex (0,2,9), true, (283313/1000000)⟩⟩, ⟨.polynomial 25, [138, 1, 108], ⟨areaIndex (0,5,9), true, (56679/200000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (0,5,9), true, (56679/200000)⟩, ⟨areaIndex (0,2,9), true, (283313/1000000)⟩, ⟨areaIndex (0,7,9), true, (19479/200000)⟩, ⟨areaIndex (0,6,9), true, (97313/1000000)⟩, ⟨areaIndex (2,5,7), true, (147393/1000000)⟩, ⟨areaIndex (2,3,4), true, (49217/500000)⟩, ⟨areaIndex (2,5,6), true, (166001/1000000)⟩, ⟨areaIndex (2,1,9), true, (158029/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 12, [4, 123, 109], ⟨areaIndex (2,5,9), true, (333393/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [68, 126, 136, 149, 137, 8, 107], ⟨areaIndex (1,6,9), true, (32567/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [102, 121, 139, 146, 14, 124, 120], ⟨areaIndex (4,5,6), true, (179511/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [101, 85, 140, 145, 154, 8, 13], ⟨areaIndex (2,3,6), true, (59983/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [102, 86, 141, 146, 150, 136, 12], ⟨areaIndex (2,6,8), true, (119203/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [75, 110, 114, 116, 16, 142, 141], ⟨areaIndex (0,1,7), true, (5239/40000)⟩⟩, ⟨.polynomial 16, [148, 146, 3], ⟨areaIndex (0,4,5), true, (365511/1000000)⟩⟩, ⟨.polynomial 17, [146, 1, 121], ⟨areaIndex (0,5,1), true, (12679/40000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (0,5,1), true, (12679/40000)⟩, ⟨areaIndex (0,4,5), true, (365511/1000000)⟩, ⟨areaIndex (0,1,7), true, (5239/40000)⟩, ⟨areaIndex (2,6,8), true, (119203/1000000)⟩, ⟨areaIndex (2,3,6), true, (59983/500000)⟩, ⟨areaIndex (4,5,6), true, (179511/1000000)⟩, ⟨areaIndex (1,6,9), true, (32567/250000)⟩, ⟨areaIndex (2,5,9), true, (333393/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 18, [4, 137, 127], ⟨areaIndex (2,3,1), true, (152983/500000)⟩⟩, ⟨.polynomial 20, [138, 4, 116], ⟨areaIndex (2,1,8), true, (305203/1000000)⟩⟩, ⟨.polynomial 21, [139, 134, 8], ⟨areaIndex (2,1,9), true, (79067/250000)⟩⟩, ⟨.polynomial 2, [2, 131, 144, 132, 100], ⟨areaIndex (2,3,4), true, (98443/1000000)⟩⟩, ⟨.polynomial 22, [152, 1, 122, 161, 12, 141, 105], ⟨areaIndex (0,6,9), true, (48679/500000)⟩⟩, ⟨.polynomial 26, [144, 133, 126, 1, 3, 135, 86], ⟨areaIndex (2,5,8), true, (179891/1000000)⟩⟩, ⟨.polynomial 23, [161, 126, 137, 6, 15, 128, 107], ⟨areaIndex (0,7,9), true, (97427/1000000)⟩⟩, ⟨.polynomial 24, [163, 2, 139], ⟨areaIndex (0,2,9), true, (141679/500000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (0,2,9), true, (141679/500000)⟩, ⟨areaIndex (0,7,9), true, (97427/1000000)⟩, ⟨areaIndex (2,5,8), true, (179891/1000000)⟩, ⟨areaIndex (0,6,9), true, (48679/500000)⟩, ⟨areaIndex (2,3,4), true, (98443/1000000)⟩, ⟨areaIndex (2,1,9), true, (79067/250000)⟩, ⟨areaIndex (2,1,8), true, (305203/1000000)⟩, ⟨areaIndex (2,3,1), true, (152983/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 25, [155, 1, 125], ⟨areaIndex (0,5,9), true, (283427/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [84, 142, 152, 165, 153, 6, 123], ⟨areaIndex (1,6,9), true, (130303/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [118, 137, 155, 162, 11, 140, 136], ⟨areaIndex (4,5,6), true, (89759/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [117, 101, 156, 161, 170, 7, 10], ⟨areaIndex (2,3,6), true, (4799/40000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [118, 102, 157, 162, 166, 152, 10], ⟨areaIndex (2,6,8), true, (14901/125000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [91, 126, 130, 132, 13, 158, 157], ⟨areaIndex (0,1,7), true, (32747/250000)⟩⟩, ⟨.polynomial 16, [164, 162, 3], ⟨areaIndex (0,4,5), true, (182759/500000)⟩⟩, ⟨.polynomial 17, [162, 1, 137], ⟨areaIndex (0,5,1), true, (79247/250000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (0,5,1), true, (79247/250000)⟩, ⟨areaIndex (0,4,5), true, (182759/500000)⟩, ⟨areaIndex (0,1,7), true, (32747/250000)⟩, ⟨areaIndex (2,6,8), true, (14901/125000)⟩, ⟨areaIndex (2,3,6), true, (4799/40000)⟩, ⟨areaIndex (4,5,6), true, (89759/500000)⟩, ⟨areaIndex (1,6,9), true, (130303/1000000)⟩, ⟨areaIndex (0,5,9), true, (283427/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 18, [4, 153, 143], ⟨areaIndex (2,3,1), true, (12239/40000)⟩⟩, ⟨.polynomial 20, [154, 4, 132], ⟨areaIndex (2,1,8), true, (38151/125000)⟩⟩, ⟨.polynomial 21, [155, 150, 8], ⟨areaIndex (2,1,9), true, (316303/1000000)⟩⟩, ⟨.polynomial 27, [2, 13, 160, 158, 119], ⟨areaIndex (2,3,5), true, (5699/40000)⟩⟩, ⟨.polynomial 2, [3, 148, 161, 149, 117], ⟨areaIndex (2,3,4), true, (24611/250000)⟩⟩, ⟨.polynomial 4, [4, 147, 160, 150, 119], ⟨areaIndex (2,4,1), true, (216723/500000)⟩⟩, ⟨.polynomial 4, [5, 148, 161, 151, 124], ⟨areaIndex (3,5,1), true, (216723/500000)⟩⟩, ⟨.polynomial 22, [171, 4, 141, 180, 14, 160, 124], ⟨areaIndex (0,6,9), true, (19473/200000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (0,6,9), true, (19473/200000)⟩, ⟨areaIndex (3,5,1), true, (216723/500000)⟩, ⟨areaIndex (2,4,1), true, (216723/500000)⟩, ⟨areaIndex (2,3,4), true, (24611/250000)⟩, ⟨areaIndex (2,3,5), true, (5699/40000)⟩, ⟨areaIndex (2,1,9), true, (316303/1000000)⟩, ⟨areaIndex (2,1,8), true, (38151/125000)⟩, ⟨areaIndex (2,3,1), true, (12239/40000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 26, [163, 152, 145, 3, 6, 154, 105], ⟨areaIndex (2,5,8), true, (179893/1000000)⟩⟩, ⟨.polynomial 23, [180, 145, 156, 9, 17, 147, 126], ⟨areaIndex (0,7,9), true, (97433/1000000)⟩⟩, ⟨.polynomial 24, [182, 2, 158], ⟨areaIndex (0,2,9), true, (56673/200000)⟩⟩, ⟨.polynomial 25, [174, 1, 144], ⟨areaIndex (0,5,9), true, (283433/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [103, 161, 171, 184, 172, 9, 142], ⟨areaIndex (1,6,9), true, (130309/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [137, 156, 174, 181, 14, 159, 155], ⟨areaIndex (4,5,6), true, (179519/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [136, 120, 175, 180, 189, 9, 13], ⟨areaIndex (2,3,6), true, (14997/125000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [102, 147, 150, 153, 11, 14, 0], ⟨areaIndex (2,3,7), true, (31007/200000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (2,3,7), true, (31007/200000)⟩, ⟨areaIndex (2,3,6), true, (14997/125000)⟩, ⟨areaIndex (4,5,6), true, (179519/1000000)⟩, ⟨areaIndex (1,6,9), true, (130309/1000000)⟩, ⟨areaIndex (0,5,9), true, (283433/1000000)⟩, ⟨areaIndex (0,2,9), true, (56673/200000)⟩, ⟨areaIndex (0,7,9), true, (97433/1000000)⟩, ⟨areaIndex (2,5,8), true, (179893/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [110, 145, 149, 151, 16, 177, 176], ⟨areaIndex (0,1,7), true, (130991/1000000)⟩⟩, ⟨.polynomial 16, [183, 181, 3], ⟨areaIndex (0,4,5), true, (365519/1000000)⟩⟩, ⟨.polynomial 17, [181, 1, 156], ⟨areaIndex (0,5,1), true, (316991/1000000)⟩⟩, ⟨.polynomial 18, [4, 172, 162], ⟨areaIndex (2,3,1), true, (38247/125000)⟩⟩, ⟨.polynomial 21, [173, 168, 7], ⟨areaIndex (2,1,9), true, (316309/1000000)⟩⟩, ⟨.polynomial 27, [1, 12, 178, 176, 137], ⟨areaIndex (2,3,5), true, (35619/250000)⟩⟩, ⟨.polynomial 22, [186, 1, 156, 195, 10, 175, 139], ⟨areaIndex (0,6,9), true, (97367/1000000)⟩⟩, ⟨.polynomial 23, [194, 159, 170, 4, 12, 161, 140], ⟨areaIndex (0,7,9), true, (19487/200000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (0,7,9), true, (19487/200000)⟩, ⟨areaIndex (0,6,9), true, (97367/1000000)⟩, ⟨areaIndex (2,3,5), true, (35619/250000)⟩, ⟨areaIndex (2,1,9), true, (316309/1000000)⟩, ⟨areaIndex (2,3,1), true, (38247/125000)⟩, ⟨areaIndex (0,5,1), true, (316991/1000000)⟩, ⟨areaIndex (0,4,5), true, (365519/1000000)⟩, ⟨areaIndex (0,1,7), true, (130991/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 25, [187, 0, 157], ⟨areaIndex (0,5,9), true, (56687/200000)⟩⟩, ⟨.polynomial 28, [6], ⟨areaIndex (0,3,1), true, (316991/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [117, 175, 185, 198, 186, 5, 156], ⟨areaIndex (1,6,9), true, (13031/100000)⟩⟩, ⟨.polynomial 21, [180, 175, 0], ⟨areaIndex (2,1,9), true, (31631/100000)⟩⟩, ⟨.polynomial 29, [22, 164, 0, 170, 145], ⟨areaIndex (4,1,9), true, (153171/1000000)⟩⟩, ⟨.polynomial 30, [7, 2, 22, 177, 9, 163, 146], ⟨areaIndex (3,6,9), true, (10741/62500)⟩⟩, ⟨.polynomial 31, [176, 3, 172, 0, 175, 164, 144], ⟨areaIndex (4,6,9), true, (52041/250000)⟩⟩, ⟨.polynomial 32, [197, 8, 0], ⟨areaIndex (0,4,9), true, (398531/1000000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (0,4,9), true, (398531/1000000)⟩, ⟨areaIndex (4,6,9), true, (52041/250000)⟩, ⟨areaIndex (3,6,9), true, (10741/62500)⟩, ⟨areaIndex (4,1,9), true, (153171/1000000)⟩, ⟨areaIndex (2,1,9), true, (31631/100000)⟩, ⟨areaIndex (1,6,9), true, (13031/100000)⟩, ⟨areaIndex (0,3,1), true, (316991/1000000)⟩, ⟨areaIndex (0,5,9), true, (56687/200000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-316991/1000000),[])]
def factor1 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-398531/1000000),[])]
def factor2 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-56687/200000),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-38247/125000),[])]
def factor4 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-333393/1000000),[])]
def factor5 : Polynomial := [(1,[4, 5]), (-1,[1, 5]), (1,[1]), ((-347/500),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), ((721/1000),[])]
def factor8 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-153171/1000000),[])]
def factor9 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-14997/125000),[])]
def factor11 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-279/1000),[])]
def factor12 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1]), ((-166001/1000000),[])]
def factor14 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-31007/200000),[])]
def factor15 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-130991/1000000),[])]
def factor16 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-147393/1000000),[])]
def factor17 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6]), ((-93/1000),[])]
def factor19 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[2]),(-1,[4])]
def factor22 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
namespace CoordinateRelation27
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation27
def factor27 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation28
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation28
def factor28 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation29
def rel : Relation := Relation.quad (2,7,9,1) [6] false
end CoordinateRelation29
def factor29 : Polynomial := [(1,[5, 12]), (-1,[1, 5]), (1,[8, 13]), (-1,[9, 12]), (1,[1, 9]), ((-449/1000),[])]
namespace CoordinateRelation30
def terms : SignedPoly := earSupportTerms (5,7,0,2,3) true (323761/250000)
end CoordinateRelation30
def factor30 : Polynomial := [((-180897/250000),[2]), ((180897/250000),[1]), ((323761/250000),[2, 9]), ((-323761/250000),[1, 9])]
namespace CoordinateRelation31
def terms : SignedPoly := earSupportTerms (3,8,4,5,0) true (147452449/100000000)
end CoordinateRelation31
def factor31 : Polynomial := [((220/251),[2, 11]), ((15010564699/25100000000),[0, 2]), ((-15010564699/25100000000),[0, 10]), ((-147452449/100000000),[4, 11]), ((147452449/100000000),[10]), ((-147452449/100000000),[2])]
def factor32 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-31631/100000),[])]
def factor37 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((721/1000),[])]
def factor38 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor39 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor40 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-93/1000),[])]
def factor41 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor42 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state17, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨areaIndex (0,3,1), true, (316991/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((316991/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,9), true, (398531/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((398531/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,5,9), true, (56687/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((56687/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,1), true, (38247/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((38247/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,9), true, (333393/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((333393/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,1), true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,1)) at he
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
  · have he := hb (⟨areaIndex (4,5,1), true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,1)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,9), true, (153171/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((153171/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,6), true, (14997/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((14997/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,6,9), true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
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
  · have he := hb (⟨areaIndex (2,5,6), true, (166001/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)
    change (((166001/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,7), true, (31007/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((31007/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,7), true, (130991/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((130991/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,7), true, (147393/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((147393/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,6,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,5,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (2,7,9,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation29.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation29.rel.index facts true).getD [] = (CoordinateRelation29.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation29.rel.terms) hs (by decide +kernel) hr
    unfold factor29
    norm_num [CoordinateRelation29.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := ear_support_clause hs 5 7 0 2 3 true (3049/10000) (2641/5000) (3049/10000) (323761/250000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (5,7,0) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (5,7,0), true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (7,0,2) true (2641/5000) (279/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (7,0,2), true, (279/1000)⟩) (by decide +kernel)))
      (square_floor hs (0,2,3) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (0,2,3), true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation30.terms) hs (by decide +kernel) hr
    have hU := hb (⟨areaIndex (3,5,7), false, (8929/15625)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,7)) ≤ (((8929/15625):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (2,3,5)) :=
      Bracket.read_sound (b := (2,3,5)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (2,3,5)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor30
    norm_num [CoordinateRelation30.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have hr := ear_support_clause hs 3 8 4 5 0 true (3049/10000) (3049/10000) (1209/2000) (147452449/100000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (3,8,4) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (3,8,4), true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (8,4,5) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (8,4,5), true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (4,5,0) true (1209/2000) (365519/1000000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (4,5,0), true, (365519/1000000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation31.terms) hs (by decide +kernel) hr
    have hU := hb (⟨areaIndex (0,3,5), false, (220/251)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,3,5)) ≤ (((220/251):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (0,3,8)) :=
      Bracket.read_sound (b := (0,3,8)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (0,3,8)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor31
    norm_num [CoordinateRelation31.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := hb (⟨areaIndex (0,2,3), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,2,1), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,1,9), true, (31631/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((31631/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,1), false, (721/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((721/1000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,7,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,1,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((126459/1000000),(14209/31250)), ((31327/250000),(50901/100000)), ((451/625),(34401/40000)), ((46051/100000),(790861/1000000)), ((451/625),(34401/40000)), ((540503/1000000),(868629/1000000)), ((125279/1000000),(8189/20000)), ((52191/200000),(606227/1000000)), ((336647/1000000),(611631/1000000)), ((72769/125000),(855303/1000000)), ((881601/1000000),1), ((126459/1000000),(45681/100000)), ((38027/250000),(48387/100000)), ((729297/1000000),1)]

def box0 : Box := [((31/251),(514837/1000000)), ((31/251),(131851/250000)), ((118149/250000),(220/251)), ((23343/55000),(220/251)), ((446879/1000000),(220/251)), ((485163/1000000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((23343/44000),1), ((31/251),(31657/55000)), ((31/251),(553121/1000000)), ((114077/200000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(514837/1000000)⟩, ⟨0,5,true,(485163/1000000)⟩, ⟨1,13,true,(559201/1000000)⟩, ⟨2,4,true,(446879/1000000)⟩, ⟨2,12,false,(553121/1000000)⟩, ⟨2,13,true,(114077/200000)⟩, ⟨3,1,false,(131851/250000)⟩, ⟨3,2,true,(118149/250000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(514837/1000000)), ((31/251),(131851/250000)), ((118149/250000),(220/251)), ((23343/55000),(203467/250000)), ((358737/500000),(220/251)), ((485163/1000000),(220/251)), ((31/251),(220/251)), ((159333/1000000),(629477/1000000)), ((31/251),(220/251)), ((31/251),(220/251)), ((81627/125000),1), ((31/251),(31657/55000)), ((31/251),(271551/500000)), ((165953/250000),1)]
def cutGroup1 : List Cut := [⟨4,12,false,(271551/500000)⟩, ⟨5,4,true,(358737/500000)⟩, ⟨6,10,true,(81627/125000)⟩, ⟨7,3,false,(203467/250000)⟩, ⟨8,13,true,(605343/1000000)⟩, ⟨9,13,true,(165953/250000)⟩, ⟨10,7,true,(159333/1000000)⟩, ⟨11,7,false,(629477/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(514837/1000000)), ((31/251),(131851/250000)), ((118149/250000),(220/251)), ((23343/55000),(203467/250000)), ((358737/500000),(220/251)), ((485163/1000000),(220/251)), ((31/251),(222143/500000)), ((25367/100000),(629477/1000000)), ((173961/1000000),(685987/1000000)), ((134123/250000),(220/251)), ((81627/125000),1), ((31/251),(31657/55000)), ((31/251),(271551/500000)), ((165953/250000),1)]
def cutGroup2 : List Cut := [⟨12,6,false,(611057/1000000)⟩, ⟨13,6,false,(145287/250000)⟩, ⟨14,9,true,(205893/1000000)⟩, ⟨15,8,true,(173961/1000000)⟩, ⟨16,8,false,(685987/1000000)⟩, ⟨17,9,true,(134123/250000)⟩, ⟨18,7,true,(25367/100000)⟩, ⟨19,6,false,(222143/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(514837/1000000)), ((31/251),(131851/250000)), ((358737/500000),(865289/1000000)), ((452679/1000000),(203467/250000)), ((358737/500000),(865289/1000000)), ((485163/1000000),(874627/1000000)), ((31/251),(222143/500000)), ((25367/100000),(629477/1000000)), ((173961/1000000),(161721/250000)), ((134123/250000),(220/251)), ((81627/125000),1), ((31/251),(96939/200000)), ((61907/500000),(271551/500000)), ((165953/250000),1)]
def cutGroup3 : List Cut := [⟨20,8,false,(161721/250000)⟩, ⟨21,2,true,(358737/500000)⟩, ⟨22,2,false,(865289/1000000)⟩, ⟨22,3,true,(452679/1000000)⟩, ⟨22,11,false,(96939/200000)⟩, ⟨23,4,false,(865289/1000000)⟩, ⟨24,5,false,(874627/1000000)⟩, ⟨25,12,true,(61907/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((5017/40000),(463159/1000000)), ((31033/250000),(131851/250000)), ((358737/500000),(865289/1000000)), ((452679/1000000),(203467/250000)), ((358737/500000),(865289/1000000)), ((268287/500000),(874627/1000000)), ((31/251),(222143/500000)), ((25367/100000),(629477/1000000)), ((38403/125000),(161721/250000)), ((34921/62500),(220/251)), ((188827/250000),1), ((31/251),(96939/200000)), ((61907/500000),(271551/500000)), ((165953/250000),1)]
def cutGroup4 : List Cut := [⟨26,1,true,(61907/500000)⟩, ⟨27,5,true,(268287/500000)⟩, ⟨28,0,false,(463159/1000000)⟩, ⟨29,8,true,(38403/125000)⟩, ⟨30,9,true,(34921/62500)⟩, ⟨31,10,true,(188827/250000)⟩, ⟨32,0,true,(5017/40000)⟩, ⟨33,1,true,(31033/250000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((5017/40000),(463159/1000000)), ((31033/250000),(257727/500000)), ((358737/500000),(432451/500000)), ((452679/1000000),(203467/250000)), ((719593/1000000),(865289/1000000)), ((268287/500000),(874627/1000000)), ((31/251),(222143/500000)), ((25367/100000),(629477/1000000)), ((38403/125000),(161721/250000)), ((34921/62500),(220/251)), ((188827/250000),1), ((125479/1000000),(96939/200000)), ((72157/500000),(66487/125000)), ((165953/250000),1)]
def cutGroup5 : List Cut := [⟨2,12,false,(270603/500000)⟩, ⟨34,12,true,(31033/250000)⟩, ⟨35,11,true,(125479/1000000)⟩, ⟨3,1,false,(257727/500000)⟩, ⟨4,12,false,(66487/125000)⟩, ⟨5,4,true,(719593/1000000)⟩, ⟨36,12,true,(72157/500000)⟩, ⟨6,2,false,(432451/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((5017/40000),(463159/1000000)), ((31033/250000),(257727/500000)), ((358737/500000),(432451/500000)), ((113663/250000),(792867/1000000)), ((719593/1000000),(865289/1000000)), ((268287/500000),(871009/1000000)), ((31/251),(222143/500000)), ((25367/100000),(24521/40000)), ((38403/125000),(161721/250000)), ((34921/62500),(220/251)), ((875301/1000000),1), ((125479/1000000),(96939/200000)), ((72157/500000),(24573/50000)), ((721343/1000000),1)]
def cutGroup6 : List Cut := [⟨6,3,true,(113663/250000)⟩, ⟨6,10,true,(875301/1000000)⟩, ⟨37,3,false,(99203/125000)⟩, ⟨7,3,false,(792867/1000000)⟩, ⟨9,5,false,(871009/1000000)⟩, ⟨9,13,true,(721343/1000000)⟩, ⟨11,7,false,(24521/40000)⟩, ⟨11,12,false,(24573/50000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((5017/40000),(463159/1000000)), ((31033/250000),(257727/500000)), ((719593/1000000),(432451/500000)), ((113663/250000),(792867/1000000)), ((719593/1000000),(865289/1000000)), ((268287/500000),(871009/1000000)), ((62367/500000),(104057/250000)), ((25949/100000),(24521/40000)), ((38403/125000),(620403/1000000)), ((576579/1000000),(214991/250000)), ((875301/1000000),1), ((125479/1000000),(96939/200000)), ((72157/500000),(24573/50000)), ((721343/1000000),1)]
def cutGroup7 : List Cut := [⟨38,6,true,(62367/500000)⟩, ⟨39,9,false,(871009/1000000)⟩, ⟨40,9,false,(214991/250000)⟩, ⟨17,9,true,(576579/1000000)⟩, ⟨18,7,true,(25949/100000)⟩, ⟨19,6,false,(104057/250000)⟩, ⟨20,8,false,(620403/1000000)⟩, ⟨21,2,true,(719593/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((25109/200000),(463159/1000000)), ((31033/250000),(257727/500000)), ((719593/1000000),(860637/1000000)), ((91441/200000),(792867/1000000)), ((719593/1000000),(860637/1000000)), ((268287/500000),(870171/1000000)), ((62367/500000),(104057/250000)), ((25949/100000),(24521/40000)), ((38403/125000),(620403/1000000)), ((576579/1000000),(214991/250000)), ((875301/1000000),1), ((25109/200000),(461207/1000000)), ((72157/500000),(24573/50000)), ((721343/1000000),1)]
def cutGroup8 : List Cut := [⟨21,4,false,(432451/500000)⟩, ⟨41,0,true,(25109/200000)⟩, ⟨42,11,true,(25109/200000)⟩, ⟨22,2,false,(860637/1000000)⟩, ⟨22,3,true,(91441/200000)⟩, ⟨22,11,false,(461207/1000000)⟩, ⟨23,4,false,(860637/1000000)⟩, ⟨24,5,false,(870171/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((63201/500000),(114131/250000)), ((62519/500000),(50901/100000)), ((719593/1000000),(860637/1000000)), ((91441/200000),(792867/1000000)), ((719593/1000000),(860637/1000000)), ((21597/40000),(870171/1000000)), ((62367/500000),(104057/250000)), ((25949/100000),(24521/40000)), ((16511/50000),(620403/1000000)), ((576579/1000000),(214991/250000)), ((875301/1000000),1), ((126427/1000000),(461207/1000000)), ((72157/500000),(24573/50000)), ((721343/1000000),1)]
def cutGroup9 : List Cut := [⟨26,1,true,(62447/500000)⟩, ⟨27,5,true,(21597/40000)⟩, ⟨28,0,false,(114131/250000)⟩, ⟨29,8,true,(16511/50000)⟩, ⟨32,0,true,(63201/500000)⟩, ⟨33,1,true,(62519/500000)⟩, ⟨35,11,true,(126427/1000000)⟩, ⟨3,1,false,(50901/100000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((63201/500000),(114131/250000)), ((62519/500000),(50901/100000)), ((719593/1000000),(860453/1000000)), ((458087/1000000),(790861/1000000)), ((451/625),(860637/1000000)), ((21597/40000),(868743/1000000)), ((62367/500000),(104057/250000)), ((25949/100000),(24521/40000)), ((16511/50000),(620403/1000000)), ((576579/1000000),(214991/250000)), ((881601/1000000),1), ((126427/1000000),(461207/1000000)), ((38027/250000),(24573/50000)), ((721343/1000000),1)]
def cutGroup10 : List Cut := [⟨5,4,true,(451/625)⟩, ⟨36,12,true,(38027/250000)⟩, ⟨6,2,false,(860453/1000000)⟩, ⟨6,3,true,(458087/1000000)⟩, ⟨6,10,true,(881601/1000000)⟩, ⟨37,3,false,(791561/1000000)⟩, ⟨7,3,false,(790861/1000000)⟩, ⟨9,5,false,(868743/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((63201/500000),(114131/250000)), ((62519/500000),(50901/100000)), ((719593/1000000),(860453/1000000)), ((458087/1000000),(790861/1000000)), ((451/625),(860637/1000000)), ((21597/40000),(868743/1000000)), ((125279/1000000),(8189/20000)), ((52191/200000),(606227/1000000)), ((16511/50000),(620403/1000000)), ((72769/125000),(855303/1000000)), ((881601/1000000),1), ((126427/1000000),(461207/1000000)), ((38027/250000),(48387/100000)), ((729297/1000000),1)]
def cutGroup11 : List Cut := [⟨9,13,true,(729297/1000000)⟩, ⟨11,7,false,(606227/1000000)⟩, ⟨11,12,false,(48387/100000)⟩, ⟨38,6,true,(125279/1000000)⟩, ⟨40,9,false,(855303/1000000)⟩, ⟨17,9,true,(72769/125000)⟩, ⟨18,7,true,(52191/200000)⟩, ⟨19,6,false,(8189/20000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((126459/1000000),(114131/250000)), ((62519/500000),(50901/100000)), ((451/625),(34401/40000)), ((46051/100000),(790861/1000000)), ((451/625),(860453/1000000)), ((21597/40000),(868743/1000000)), ((125279/1000000),(8189/20000)), ((52191/200000),(606227/1000000)), ((16511/50000),(611631/1000000)), ((72769/125000),(855303/1000000)), ((881601/1000000),1), ((126459/1000000),(45681/100000)), ((38027/250000),(48387/100000)), ((729297/1000000),1)]
def cutGroup12 : List Cut := [⟨20,8,false,(611631/1000000)⟩, ⟨21,2,true,(451/625)⟩, ⟨21,4,false,(860453/1000000)⟩, ⟨41,0,true,(126459/1000000)⟩, ⟨42,11,true,(126459/1000000)⟩, ⟨22,2,false,(34401/40000)⟩, ⟨22,3,true,(46051/100000)⟩, ⟨22,11,false,(45681/100000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def cutGroup13 : List Cut := [⟨23,4,false,(34401/40000)⟩, ⟨24,5,false,(868629/1000000)⟩, ⟨26,1,true,(31327/250000)⟩, ⟨27,5,true,(540503/1000000)⟩, ⟨28,0,false,(14209/31250)⟩, ⟨29,8,true,(336647/1000000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state17, e.Holds (areaVars W)) :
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
  have hbox := refineBox_sound hbox hf cutCheck9
  have hbox := refineBox_sound hbox hf cutCheck10
  have hbox := refineBox_sound hbox hf cutCheck11
  have hbox := refineBox_sound hbox hf cutCheck12
  have hbox := refineBox_sound hbox hf cutCheck13
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hEHQ hACP hAEP hBHP hBPS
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
  exact coordinate_bounds p hs hstate17


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (2,9,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (7,8,1) false, Bracket.fact (6,8,0) false, Bracket.fact (6,8,1) true, Bracket.fact (4,6,1) false, Bracket.fact (3,6,9) false, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (2,4,6) true, Bracket.fact (0,7,8) false, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-7657730423/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    apply Bracket.fact_intro (0,4,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((78149828163/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,4,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-55537254441/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-1769212299/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,6) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-124589803081/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,7) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-146601689193/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,1,7) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-13511906559/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,6,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-85013148411/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,7,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-6243/20000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (3,5,6) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-17589942143/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (4,6,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-232560832273/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,6,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-82885725807/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (5,7,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((32678416543/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (6,8,9) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 3) (W 6) (W 2) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 4) (by decide) (by decide)) ((hP 6).le) (p.vertex_edge_nonneg 6 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 3 6 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,9)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (2,3,9)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (3,6,9) false
    exact h
  let tb14 := (Bracket.fact (3,6,9) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (4,6,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 4) (W 6) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 7 (j := 1) (k := 5) (by decide) (by decide)) ((hP 7).le) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 4 6 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,1)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (3,4,1)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (4,6,1) false
    exact h
  let tb15 := (Bracket.fact (4,6,1) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (6,8,1) true) := by
    have hout : ¬ InTriangle (W 1) (W 8) (W 6) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 7 (j := 1) (k := 4) (by decide) (by decide)) ((hP 7).le) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,1)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (3,8,1)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (6,8,1) true
    change 0 < sarea (W 6) (W 8) (W 1)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb16 := (Bracket.fact (6,8,1) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (6,8,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 6) (W 8) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        ((hP 0)) (p.vertex_edge_nonneg 0 3) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 8 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,0)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (4,6,0)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (6,8,0) false
    exact h
  let tb17 := (Bracket.fact (6,8,0) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (7,8,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hQ 7)) (p.vertex_edge_nonneg 7 3) (p.vertex_edge_nonneg 7 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,1)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (4,7,1)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (7,8,1) false
    exact h
  let tb18 := (Bracket.fact (7,8,1) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (0,5,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 5) (V 0) (V 1) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 5) (j := 0) (k := 1) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [← sarea_cycle (V 5) (V 0) (V 1)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (2,5,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (0,5,7) true
    change 0 < sarea (W 0) (W 5) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb19 := (Bracket.fact (0,5,7) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (0,5,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 0) (V 5) (V 6) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 6 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 5 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hfar hnear
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 5 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,9,6)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (9,0,6)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (0,5,6) false
    exact h
  let tb20 := (Bracket.fact (0,5,6) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (2,9,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 1) (V 6) (V 0) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 6 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hnear hfar
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 9 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,0,7)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (2,9,7) false
    exact h
  let tb21 := (Bracket.fact (2,9,7) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨areaIndex (4,5,9), false, (83961158951/200000000000)⟩, ⟨areaIndex (3,5,7), false, (261689/500000)⟩, ⟨areaIndex (3,5,1), false, (34401/40000)⟩, ⟨areaIndex (3,4,5), false, (174/625)⟩, ⟨areaIndex (2,1,9), false, (24771087729/50000000000)⟩, ⟨areaIndex (2,5,1), false, (162782361687/200000000000)⟩, ⟨areaIndex (2,3,5), false, (734717/1000000)⟩, ⟨areaIndex (0,1,8), false, (74217/100000)⟩, ⟨areaIndex (0,5,9), false, (618394524097/1000000000000)⟩, ⟨areaIndex (0,5,1), false, (2553139017/4000000000)⟩, ⟨areaIndex (0,4,1), false, (74217/100000)⟩, ⟨areaIndex (0,4,5), false, (98826531/156250000)⟩, ⟨areaIndex (0,3,7), false, (704170305729/1000000000000)⟩, ⟨areaIndex (0,3,1), false, (2553139017/4000000000)⟩, ⟨areaIndex (0,3,5), false, (34401/40000)⟩, ⟨areaIndex (0,3,4), false, (29752207373/40000000000)⟩, ⟨areaIndex (0,2,9), false, (25291541037/50000000000)⟩, ⟨areaIndex (0,2,7), false, (241009158639/500000000000)⟩, ⟨areaIndex (6,7,9), true, (93/1000)⟩, ⟨areaIndex (1,7,9), true, (93/1000)⟩, ⟨areaIndex (1,6,7), true, (93/1000)⟩, ⟨areaIndex (5,7,9), true, (93/1000)⟩, ⟨areaIndex (5,6,9), true, (279/1000)⟩, ⟨areaIndex (5,6,7), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (5,1,7), true, (93/1000)⟩, ⟨areaIndex (5,1,6), true, (279/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,8), true, (93/1000)⟩, ⟨areaIndex (4,5,6), true, (746755903/5000000000)⟩, ⟨areaIndex (4,5,1), true, (279/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (451/625)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (18868280807/40000000000)⟩, ⟨areaIndex (3,4,5), true, (5599/40000)⟩, ⟨areaIndex (2,7,9), true, (93/1000)⟩, ⟨areaIndex (2,6,9), true, (93/1000)⟩, ⟨areaIndex (2,6,7), true, (93/1000)⟩, ⟨areaIndex (2,1,7), true, (279/1000)⟩, ⟨areaIndex (2,1,6), true, (93/1000)⟩, ⟨areaIndex (2,5,9), true, (279/1000)⟩, ⟨areaIndex (2,5,1), true, (347/500)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,1), true, (279/1000)⟩, ⟨areaIndex (0,6,7), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,5,8), true, (239461315731/500000000000)⟩, ⟨areaIndex (0,5,7), true, (93/1000)⟩, ⟨areaIndex (0,5,6), true, (93/1000)⟩, ⟨areaIndex (0,4,7), true, (279/1000)⟩, ⟨areaIndex (0,4,6), true, (93/1000)⟩, ⟨areaIndex (0,3,8), true, (111486380859/1000000000000)⟩, ⟨areaIndex (0,3,5), true, (451/625)⟩, ⟨areaIndex (0,3,4), true, (57423469/156250000)⟩, ⟨areaIndex (0,2,7), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,9) true (83961158951/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((83961158951/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,7) true (261689/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 true
              [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2])] ((261689/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (34401/40000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((34401/40000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (174/625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((174/625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (24771087729/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((24771087729/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (162782361687/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((162782361687/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (734717/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((734717/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (74217/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((74217/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (618394524097/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((618394524097/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (2553139017/4000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((2553139017/4000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (74217/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((74217/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (98826531/156250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((98826531/156250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (704170305729/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((704170305729/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (2553139017/4000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((2553139017/4000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (34401/40000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((34401/40000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (29752207373/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((29752207373/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (25291541037/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((25291541037/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,7) true (241009158639/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 true
              [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8])] ((241009158639/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (746755903/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-746755903/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (451/625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-451/625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (18868280807/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-18868280807/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (5599/40000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-5599/40000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (239461315731/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-239461315731/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,8) true (111486380859/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-111486380859/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (451/625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-451/625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (57423469/156250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-57423469/156250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C1

namespace C2
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,4,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,3,5,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,5,1,6,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,2,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,3,4,5,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨6,0,4,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨6,2,5,1,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨7,0,2,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C13

namespace C14
def rel : Relation := Relation.six 0 4 2 3 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C14

namespace C15
def rel : Relation := Relation.six 0 6 3 4 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C15

namespace C16
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [(rel.index facts false).getD []]
end C16

namespace C17
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [(rel.index facts true).getD []]
end C17

namespace C18
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C18

namespace C19
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C22

namespace C23
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C24

namespace C25
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [(rel.index facts false).getD []]
end C30

namespace C31
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.plucker ⟨0,4,5,1,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C32

namespace C33
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.plucker ⟨5,0,4,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C36

namespace C37
def rel : Relation := Relation.plucker ⟨5,2,1,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C37

namespace C38
def rel : Relation := Relation.six 0 5 3 1 6 8
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def rel : Relation := Relation.six 2 9 0 1 6 7
def clause : Clause := [(rel.index facts false).getD []]
end C39

namespace C40
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def rel : Relation := Relation.affine (2,3,5,1)
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.six 6 9 2 3 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨6,0,3,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C44

namespace C45
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C45

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel true (by decide) (by decide +kernel),
    equation_clause hs C2.rel true (by decide) (by decide +kernel),
    equation_clause hs C3.rel false (by decide) (by decide +kernel),
    equation_clause hs C4.rel false (by decide) (by decide +kernel),
    equation_clause hs C5.rel true (by decide) (by decide +kernel),
    equation_clause hs C6.rel true (by decide) (by decide +kernel),
    equation_clause hs C7.rel true (by decide) (by decide +kernel),
    equation_clause hs C8.rel true (by decide) (by decide +kernel),
    equation_clause hs C9.rel false (by decide) (by decide +kernel),
    equation_clause hs C10.rel true (by decide) (by decide +kernel),
    equation_clause hs C11.rel false (by decide) (by decide +kernel),
    equation_clause hs C12.rel false (by decide) (by decide +kernel),
    equation_clause hs C13.rel false (by decide) (by decide +kernel),
    equation_clause hs C14.rel false (by decide) (by decide +kernel),
    equation_clause hs C15.rel false (by decide) (by decide +kernel),
    equation_clause hs C16.rel false (by decide) (by decide +kernel),
    equation_clause hs C17.rel true (by decide) (by decide +kernel),
    equation_clause hs C18.rel true (by decide) (by decide +kernel),
    equation_clause hs C19.rel true (by decide) (by decide +kernel),
    equation_clause hs C20.rel true (by decide) (by decide +kernel),
    equation_clause hs C21.rel true (by decide) (by decide +kernel),
    equation_clause hs C22.rel false (by decide) (by decide +kernel),
    equation_clause hs C23.rel true (by decide) (by decide +kernel),
    signed_clause hs C24.terms (by
      have h := p.upper_area.1
      norm_num [C24.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    equation_clause hs C25.rel true (by decide) (by decide +kernel),
    equation_clause hs C26.rel true (by decide) (by decide +kernel),
    equation_clause hs C27.rel true (by decide) (by decide +kernel),
    equation_clause hs C28.rel true (by decide) (by decide +kernel),
    equation_clause hs C29.rel true (by decide) (by decide +kernel),
    equation_clause hs C30.rel false (by decide) (by decide +kernel),
    equation_clause hs C31.rel true (by decide) (by decide +kernel),
    equation_clause hs C32.rel false (by decide) (by decide +kernel),
    equation_clause hs C33.rel true (by decide) (by decide +kernel),
    equation_clause hs C34.rel true (by decide) (by decide +kernel),
    equation_clause hs C35.rel true (by decide) (by decide +kernel),
    equation_clause hs C36.rel false (by decide) (by decide +kernel),
    equation_clause hs C37.rel false (by decide) (by decide +kernel),
    equation_clause hs C38.rel true (by decide) (by decide +kernel),
    equation_clause hs C39.rel false (by decide) (by decide +kernel),
    equation_clause hs C40.rel true (by decide) (by decide +kernel),
    equation_clause hs C41.rel true (by decide) (by decide +kernel),
    equation_clause hs C42.rel true (by decide) (by decide +kernel),
    equation_clause hs C43.rel false (by decide) (by decide +kernel),
    equation_clause hs C44.rel false (by decide) (by decide +kernel),
    equation_clause hs C45.rel false (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [51, 49, 29], ⟨areaIndex (0,4,5), true, (335351/1000000)⟩⟩, ⟨.polynomial 0, [12, 52, 50], ⟨areaIndex (4,5,6), false, (44649/100000)⟩⟩, ⟨.polynomial 1, [7, 42, 28], ⟨areaIndex (2,5,6), false, (55239/125000)⟩⟩, ⟨.polynomial 2, [8, 42, 28], ⟨areaIndex (2,5,7), false, (55239/125000)⟩⟩, ⟨.polynomial 3, [61, 54, 59, 58, 16], ⟨areaIndex (0,2,4), true, (182459/1000000)⟩⟩, ⟨.polynomial 4, [62, 53, 60, 58, 17], ⟨areaIndex (0,2,5), true, (74547/250000)⟩⟩, ⟨.polynomial 5, [60, 55, 59, 57, 17], ⟨areaIndex (0,3,6), true, (8007/50000)⟩⟩, ⟨.polynomial 6, [49, 44, 48, 47, 11], ⟨areaIndex (2,5,6), true, (3653/20000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (2,5,6), true, (3653/20000)⟩, ⟨areaIndex (0,3,6), true, (8007/50000)⟩, ⟨areaIndex (0,2,5), true, (74547/250000)⟩, ⟨areaIndex (0,2,4), true, (182459/1000000)⟩, ⟨areaIndex (2,5,7), false, (55239/125000)⟩, ⟨areaIndex (2,5,6), false, (55239/125000)⟩, ⟨areaIndex (4,5,6), false, (44649/100000)⟩, ⟨areaIndex (0,4,5), true, (335351/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [61, 41, 60, 43, 23], ⟨areaIndex (3,5,8), true, (111203/1000000)⟩⟩, ⟨.polynomial 8, [53, 0, 52, 41, 15], ⟨areaIndex (3,1,8), true, (133567/1000000)⟩⟩, ⟨.polynomial 9, [4, 35, 58, 52, 19], ⟨areaIndex (2,5,7), true, (36141/250000)⟩⟩, ⟨.polynomial 10, [45, 37, 42, 41, 13], ⟨areaIndex (4,1,6), true, (45799/250000)⟩⟩, ⟨.polynomial 11, [63, 38, 61, 0, 10], ⟨areaIndex (0,1,6), true, (96271/1000000)⟩⟩, ⟨.polynomial 12, [53, 35, 50, 39, 10], ⟨areaIndex (1,6,9), true, (11743/100000)⟩⟩, ⟨.polynomial 13, [69, 39, 62, 53, 10], ⟨areaIndex (0,1,7), true, (11743/100000)⟩⟩, ⟨.polynomial 14, [59, 66, 46, 10, 55, 69, 25], ⟨areaIndex (2,3,6), true, (25969/250000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (2,3,6), true, (25969/250000)⟩, ⟨areaIndex (0,1,7), true, (11743/100000)⟩, ⟨areaIndex (1,6,9), true, (11743/100000)⟩, ⟨areaIndex (0,1,6), true, (96271/1000000)⟩, ⟨areaIndex (4,1,6), true, (45799/250000)⟩, ⟨areaIndex (2,5,7), true, (36141/250000)⟩, ⟨areaIndex (3,1,8), true, (133567/1000000)⟩, ⟨areaIndex (3,5,8), true, (111203/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [44, 9, 7, 67, 49, 65, 19], ⟨areaIndex (0,6,8), true, (121709/1000000)⟩⟩, ⟨.polynomial 16, [16, 48, 66, 51, 68, 49, 30], ⟨areaIndex (4,5,6), true, (22273/100000)⟩⟩, ⟨.polynomial 17, [9, 5, 65, 49, 70, 44, 32], ⟨areaIndex (1,6,8), true, (25101/250000)⟩⟩, ⟨.polynomial 18, [70, 68, 1], ⟨areaIndex (0,4,5), true, (40873/100000)⟩⟩, ⟨.polynomial 19, [71, 7, 8], ⟨areaIndex (0,4,1), true, (372467/1000000)⟩⟩, ⟨.polynomial 20, [69, 6, 46], ⟨areaIndex (0,5,1), true, (30343/100000)⟩⟩, ⟨.polynomial 21, [6, 62, 53], ⟨areaIndex (2,3,1), true, (72469/250000)⟩⟩, ⟨.polynomial 22, [12, 59, 44], ⟨areaIndex (2,5,9), true, (82641/250000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (2,5,9), true, (82641/250000)⟩, ⟨areaIndex (2,3,1), true, (72469/250000)⟩, ⟨areaIndex (0,5,1), true, (30343/100000)⟩, ⟨areaIndex (0,4,1), true, (372467/1000000)⟩, ⟨areaIndex (0,4,5), true, (40873/100000)⟩, ⟨areaIndex (1,6,8), true, (25101/250000)⟩, ⟨areaIndex (4,5,6), true, (22273/100000)⟩, ⟨areaIndex (0,6,8), true, (121709/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [64, 61, 10], ⟨areaIndex (2,1,9), true, (30343/100000)⟩⟩, ⟨.polynomial 24, [55], ⟨areaIndex (3,4,1), false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [43, 64, 71, 82, 72, 1, 45], ⟨areaIndex (1,6,9), true, (167/1250)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,1, true⟩, [38, 9, 76, 78, 6, 5], ⟨areaIndex (0,1,6), true, (49691/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,5, true⟩, [39, 10, 77, 79, 42, 63], ⟨areaIndex (3,5,6), false, (586531/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 5,9, true⟩, [40, 11, 78, 80, 37, 29], ⟨areaIndex (5,6,9), false, (498267/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [39, 55, 15, 78, 10, 60], ⟨areaIndex (4,5,7), true, (25051/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [38, 12, 14, 3, 88, 8, 74], ⟨areaIndex (2,3,6), true, (25057/200000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (2,3,6), true, (25057/200000)⟩, ⟨areaIndex (4,5,7), true, (25051/250000)⟩, ⟨areaIndex (5,6,9), false, (498267/1000000)⟩, ⟨areaIndex (3,5,6), false, (586531/1000000)⟩, ⟨areaIndex (0,1,6), true, (49691/500000)⟩, ⟨areaIndex (1,6,9), true, (167/1250)⟩, ⟨areaIndex (3,4,1), false, (721/1000)⟩, ⟨areaIndex (2,1,9), true, (30343/100000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [37, 58, 72, 24, 75, 23, 22], ⟨areaIndex (3,6,8), true, (104183/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,5, false⟩, [37, 6, 70, 73, 75, 9], ⟨areaIndex (2,5,6), true, (192329/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,1, true⟩, [38, 7, 71, 74, 39, 58], ⟨areaIndex (5,1,6), false, (490881/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,5, false⟩, [0, 55, 58, 60, 77, 1], ⟨areaIndex (2,5,7), true, (167919/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [6, 54, 57, 59, 14, 8, 82], ⟨areaIndex (0,1,7), true, (133467/1000000)⟩⟩, ⟨.polynomial 25, [30, 9, 68], ⟨areaIndex (0,3,1), true, (176261/500000)⟩⟩, ⟨.polynomial 26, [89, 10, 26], ⟨areaIndex (0,4,1), true, (187789/500000)⟩⟩, ⟨.polynomial 27, [87, 2, 64], ⟨areaIndex (0,5,1), true, (319467/1000000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (0,5,1), true, (319467/1000000)⟩, ⟨areaIndex (0,4,1), true, (187789/500000)⟩, ⟨areaIndex (0,3,1), true, (176261/500000)⟩, ⟨areaIndex (0,1,7), true, (133467/1000000)⟩, ⟨areaIndex (2,5,7), true, (167919/1000000)⟩, ⟨areaIndex (5,1,6), false, (490881/1000000)⟩, ⟨areaIndex (2,5,6), true, (192329/1000000)⟩, ⟨areaIndex (3,6,8), true, (104183/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 28, [8, 80, 71], ⟨areaIndex (2,3,1), true, (62257/200000)⟩⟩, ⟨.polynomial 29, [5, 77, 62], ⟨areaIndex (2,5,9), true, (353919/1000000)⟩⟩, ⟨.polynomial 30, [82, 79, 15], ⟨areaIndex (2,1,9), true, (799/2500)⟩⟩, ⟨.polynomial 31, [12, 70, 68], ⟨areaIndex (4,5,1), true, (71551/250000)⟩⟩, ⟨.polynomial 32, [5, 93, 95, 4, 55], ⟨areaIndex (0,1,6), true, (102197/1000000)⟩⟩, ⟨.polynomial 6, [87, 82, 3, 85, 49], ⟨areaIndex (2,5,6), true, (98357/500000)⟩⟩, ⟨.polynomial 33, [8, 37, 98, 78, 60], ⟨areaIndex (3,1,8), true, (139123/1000000)⟩⟩, ⟨.polynomial 34, [82, 0, 80, 79, 21], ⟨areaIndex (3,5,8), true, (60043/500000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (3,5,8), true, (60043/500000)⟩, ⟨areaIndex (3,1,8), true, (139123/1000000)⟩, ⟨areaIndex (2,5,6), true, (98357/500000)⟩, ⟨areaIndex (0,1,6), true, (102197/1000000)⟩, ⟨areaIndex (4,5,1), true, (71551/250000)⟩, ⟨areaIndex (2,1,9), true, (799/2500)⟩, ⟨areaIndex (2,5,9), true, (353919/1000000)⟩, ⟨areaIndex (2,3,1), true, (62257/200000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 35, [80, 15, 0, 79, 19], ⟨areaIndex (3,1,8), true, (29443/200000)⟩⟩, ⟨.polynomial 36, [29, 74, 97, 5, 58], ⟨areaIndex (4,5,7), true, (101253/1000000)⟩⟩, ⟨.polynomial 37, [92, 73, 4, 75, 15], ⟨areaIndex (2,5,7), true, (27/160)⟩⟩, ⟨.polynomial 10, [85, 77, 82, 7, 53], ⟨areaIndex (4,1,6), true, (7359/40000)⟩⟩, ⟨.polynomial 38, [83, 99, 19, 12, 3, 101, 66], ⟨areaIndex (1,6,8), true, (13301/125000)⟩⟩, ⟨.polynomial 15, [81, 46, 5, 104, 86, 102, 56], ⟨areaIndex (0,6,8), true, (31169/250000)⟩⟩, ⟨.polynomial 39, [9, 90, 99, 11, 17, 91, 70], ⟨areaIndex (1,6,7), true, (12761/125000)⟩⟩, ⟨.polynomial 16, [35, 86, 104, 89, 106, 87, 68], ⟨areaIndex (4,5,6), true, (233421/1000000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (4,5,6), true, (233421/1000000)⟩, ⟨areaIndex (1,6,7), true, (12761/125000)⟩, ⟨areaIndex (0,6,8), true, (31169/250000)⟩, ⟨areaIndex (1,6,8), true, (13301/125000)⟩, ⟨areaIndex (4,1,6), true, (7359/40000)⟩, ⟨areaIndex (2,5,7), true, (27/160)⟩, ⟨areaIndex (4,5,7), true, (101253/1000000)⟩, ⟨areaIndex (3,1,8), true, (29443/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 18, [107, 105, 0], ⟨areaIndex (0,4,5), true, (419421/1000000)⟩⟩, ⟨.polynomial 19, [108, 12, 5], ⟨areaIndex (0,4,1), true, (94793/250000)⟩⟩, ⟨.polynomial 22, [7, 94, 79], ⟨areaIndex (2,5,9), true, (1419/4000)⟩⟩, ⟨.polynomial 40, [9, 86, 84], ⟨areaIndex (4,5,1), true, (287253/1000000)⟩⟩, ⟨.polynomial 41, [85, 83, 5], ⟨areaIndex (5,1,6), true, (36011/125000)⟩⟩, ⟨.polynomial 24, [1], ⟨areaIndex (3,4,1), false, (712747/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [79, 100, 107, 118, 108, 19, 81], ⟨areaIndex (1,6,9), true, (136719/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,1, true⟩, [74, 7, 112, 114, 5, 23], ⟨areaIndex (0,1,6), true, (51363/500000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (0,1,6), true, (51363/500000)⟩, ⟨areaIndex (1,6,9), true, (136719/1000000)⟩, ⟨areaIndex (3,4,1), false, (712747/1000000)⟩, ⟨areaIndex (5,1,6), true, (36011/125000)⟩, ⟨areaIndex (4,5,1), true, (287253/1000000)⟩, ⟨areaIndex (2,5,9), true, (1419/4000)⟩, ⟨areaIndex (0,4,1), true, (94793/250000)⟩, ⟨areaIndex (0,4,5), true, (419421/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [73, 89, 27, 112, 7, 4], ⟨areaIndex (4,5,7), true, (25741/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [72, 12, 11, 1, 122, 24, 108], ⟨areaIndex (2,3,6), true, (129669/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [71, 5, 106, 20, 109, 18, 17], ⟨areaIndex (3,6,8), true, (54599/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,5, false⟩, [71, 4, 104, 107, 109, 8], ⟨areaIndex (2,5,6), true, (19687/100000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,5, false⟩, [33, 13, 91, 93, 110, 0], ⟨areaIndex (2,5,7), true, (8439/50000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [39, 87, 90, 92, 29, 5, 115], ⟨areaIndex (0,1,7), true, (34271/250000)⟩⟩, ⟨.polynomial 26, [121, 6, 18], ⟨areaIndex (0,4,1), true, (379701/1000000)⟩⟩, ⟨.polynomial 27, [119, 1, 96], ⟨areaIndex (0,5,1), true, (80771/250000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (0,5,1), true, (80771/250000)⟩, ⟨areaIndex (0,4,1), true, (379701/1000000)⟩, ⟨areaIndex (0,1,7), true, (34271/250000)⟩, ⟨areaIndex (2,5,7), true, (8439/50000)⟩, ⟨areaIndex (2,5,6), true, (19687/100000)⟩, ⟨areaIndex (3,6,8), true, (54599/500000)⟩, ⟨areaIndex (2,3,6), true, (129669/1000000)⟩, ⟨areaIndex (4,5,7), true, (25741/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 28, [6, 112, 103], ⟨areaIndex (2,3,1), true, (315669/1000000)⟩⟩, ⟨.polynomial 29, [4, 109, 94], ⟨areaIndex (2,5,9), true, (17739/50000)⟩⟩, ⟨.polynomial 30, [114, 111, 11], ⟨areaIndex (2,1,9), true, (322719/1000000)⟩⟩, ⟨.polynomial 31, [10, 102, 100], ⟨areaIndex (4,5,1), true, (72241/250000)⟩⟩, ⟨.polynomial 32, [5, 125, 127, 4, 87], ⟨areaIndex (0,1,6), true, (12917/125000)⟩⟩, ⟨.polynomial 6, [119, 114, 3, 117, 81], ⟨areaIndex (2,5,6), true, (63/320)⟩⟩, ⟨.polynomial 34, [113, 29, 111, 110, 16], ⟨areaIndex (3,5,8), true, (61533/500000)⟩⟩, ⟨.polynomial 35, [111, 12, 0, 110, 50], ⟨areaIndex (3,1,8), true, (153857/1000000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (3,1,8), true, (153857/1000000)⟩, ⟨areaIndex (3,5,8), true, (61533/500000)⟩, ⟨areaIndex (2,5,6), true, (63/320)⟩, ⟨areaIndex (0,1,6), true, (12917/125000)⟩, ⟨areaIndex (4,5,1), true, (72241/250000)⟩, ⟨areaIndex (2,1,9), true, (322719/1000000)⟩, ⟨areaIndex (2,5,9), true, (17739/50000)⟩, ⟨areaIndex (2,3,1), true, (315669/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 36, [23, 105, 128, 4, 89], ⟨areaIndex (4,5,7), true, (103213/1000000)⟩⟩, ⟨.polynomial 10, [115, 20, 112, 5, 83], ⟨areaIndex (4,1,6), true, (94629/500000)⟩⟩, ⟨.polynomial 38, [113, 129, 15, 10, 2, 131, 96], ⟨areaIndex (1,6,8), true, (13681/125000)⟩⟩, ⟨.polynomial 15, [111, 76, 4, 134, 116, 132, 86], ⟨areaIndex (0,6,8), true, (15709/125000)⟩⟩, ⟨.polynomial 39, [7, 120, 129, 9, 14, 121, 100], ⟨areaIndex (1,6,7), true, (6471/62500)⟩⟩, ⟨.polynomial 16, [28, 116, 134, 119, 136, 117, 98], ⟨areaIndex (4,5,6), true, (234979/1000000)⟩⟩, ⟨.polynomial 18, [137, 135, 0], ⟨areaIndex (0,4,5), true, (420979/1000000)⟩⟩, ⟨.polynomial 19, [138, 10, 5], ⟨areaIndex (0,4,1), true, (192797/500000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (0,4,1), true, (192797/500000)⟩, ⟨areaIndex (0,4,5), true, (420979/1000000)⟩, ⟨areaIndex (4,5,6), true, (234979/1000000)⟩, ⟨areaIndex (1,6,7), true, (6471/62500)⟩, ⟨areaIndex (0,6,8), true, (15709/125000)⟩, ⟨areaIndex (1,6,8), true, (13681/125000)⟩, ⟨areaIndex (4,1,6), true, (94629/500000)⟩, ⟨areaIndex (4,5,7), true, (103213/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 40, [7, 115, 113], ⟨areaIndex (4,5,1), true, (289213/1000000)⟩⟩, ⟨.polynomial 41, [114, 112, 4], ⟨areaIndex (5,1,6), true, (4524/15625)⟩⟩, ⟨.polynomial 24, [1], ⟨areaIndex (3,4,1), false, (710787/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [108, 129, 136, 147, 137, 16, 110], ⟨areaIndex (1,6,9), true, (137321/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,1, true⟩, [103, 6, 141, 143, 4, 20], ⟨areaIndex (0,1,6), true, (52101/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [102, 118, 23, 141, 6, 4], ⟨areaIndex (4,5,7), true, (103477/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [101, 11, 10, 1, 151, 21, 137], ⟨areaIndex (2,3,6), true, (8169/62500)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [100, 5, 135, 17, 138, 16, 15], ⟨areaIndex (3,6,8), true, (22231/200000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (3,6,8), true, (22231/200000)⟩, ⟨areaIndex (2,3,6), true, (8169/62500)⟩, ⟨areaIndex (4,5,7), true, (103477/1000000)⟩, ⟨areaIndex (0,1,6), true, (52101/500000)⟩, ⟨areaIndex (1,6,9), true, (137321/1000000)⟩, ⟨areaIndex (3,4,1), false, (710787/1000000)⟩, ⟨areaIndex (5,1,6), true, (4524/15625)⟩, ⟨areaIndex (4,5,1), true, (289213/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [66, 114, 117, 119, 24, 3, 142], ⟨areaIndex (0,1,7), true, (27607/200000)⟩⟩, ⟨.polynomial 26, [148, 4, 15], ⟨areaIndex (0,4,1), true, (19323/50000)⟩⟩, ⟨.polynomial 27, [146, 1, 123], ⟨areaIndex (0,5,1), true, (64807/200000)⟩⟩, ⟨.polynomial 28, [4, 139, 130], ⟨areaIndex (2,3,1), true, (9897/31250)⟩⟩, ⟨.polynomial 30, [140, 137, 8], ⟨areaIndex (2,1,9), true, (323321/1000000)⟩⟩, ⟨.polynomial 31, [7, 128, 126], ⟨areaIndex (4,5,1), true, (289477/1000000)⟩⟩, ⟨.polynomial 32, [4, 151, 153, 3, 113], ⟨areaIndex (0,1,6), true, (104469/1000000)⟩⟩, ⟨.polynomial 34, [138, 23, 136, 135, 12], ⟨areaIndex (3,5,8), true, (124713/1000000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (3,5,8), true, (124713/1000000)⟩, ⟨areaIndex (0,1,6), true, (104469/1000000)⟩, ⟨areaIndex (4,5,1), true, (289477/1000000)⟩, ⟨areaIndex (2,1,9), true, (323321/1000000)⟩, ⟨areaIndex (2,3,1), true, (9897/31250)⟩, ⟨areaIndex (0,5,1), true, (64807/200000)⟩, ⟨areaIndex (0,4,1), true, (19323/50000)⟩, ⟨areaIndex (0,1,7), true, (27607/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 35, [136, 8, 0, 135, 75], ⟨areaIndex (3,1,8), true, (78263/500000)⟩⟩, ⟨.polynomial 36, [18, 130, 153, 3, 114], ⟨areaIndex (4,5,7), true, (20703/200000)⟩⟩, ⟨.polynomial 10, [140, 16, 137, 4, 108], ⟨areaIndex (4,1,6), true, (190107/1000000)⟩⟩, ⟨.polynomial 38, [138, 154, 11, 8, 2, 156, 121], ⟨areaIndex (1,6,8), true, (22119/200000)⟩⟩, ⟨.polynomial 15, [136, 101, 4, 159, 141, 157, 111], ⟨areaIndex (0,6,8), true, (63111/500000)⟩⟩, ⟨.polynomial 39, [6, 145, 154, 8, 12, 146, 125], ⟨areaIndex (1,6,7), true, (10403/100000)⟩⟩, ⟨.polynomial 16, [23, 141, 159, 144, 161, 142, 123], ⟨areaIndex (4,5,6), true, (117603/500000)⟩⟩, ⟨.polynomial 18, [162, 160, 0], ⟨areaIndex (0,4,5), true, (210603/500000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (0,4,5), true, (210603/500000)⟩, ⟨areaIndex (4,5,6), true, (117603/500000)⟩, ⟨areaIndex (1,6,7), true, (10403/100000)⟩, ⟨areaIndex (0,6,8), true, (63111/500000)⟩, ⟨areaIndex (1,6,8), true, (22119/200000)⟩, ⟨areaIndex (4,1,6), true, (190107/1000000)⟩, ⟨areaIndex (4,5,7), true, (20703/200000)⟩, ⟨areaIndex (3,1,8), true, (78263/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 19, [163, 9, 5], ⟨areaIndex (0,4,1), true, (48447/125000)⟩⟩, ⟨.polynomial 40, [7, 140, 138], ⟨areaIndex (4,5,1), true, (57903/200000)⟩⟩, ⟨.polynomial 41, [139, 137, 4], ⟨areaIndex (5,1,6), true, (29003/100000)⟩⟩, ⟨.polynomial 24, [1], ⟨areaIndex (3,4,1), false, (142097/200000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [133, 154, 161, 172, 162, 15, 135], ⟨areaIndex (1,6,9), true, (137437/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,1, true⟩, [128, 6, 166, 168, 4, 18], ⟨areaIndex (0,1,6), true, (104633/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [127, 143, 21, 166, 6, 4], ⟨areaIndex (4,5,7), true, (51777/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [126, 11, 10, 1, 176, 19, 162], ⟨areaIndex (2,3,6), true, (26209/200000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (2,3,6), true, (26209/200000)⟩, ⟨areaIndex (4,5,7), true, (51777/500000)⟩, ⟨areaIndex (0,1,6), true, (104633/1000000)⟩, ⟨areaIndex (1,6,9), true, (137437/1000000)⟩, ⟨areaIndex (3,4,1), false, (142097/200000)⟩, ⟨areaIndex (5,1,6), true, (29003/100000)⟩, ⟨areaIndex (4,5,1), true, (57903/200000)⟩, ⟨areaIndex (0,4,1), true, (48447/125000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [125, 5, 160, 42, 163, 16, 15], ⟨areaIndex (3,6,8), true, (111989/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [91, 139, 142, 144, 22, 3, 167], ⟨areaIndex (0,1,7), true, (138293/1000000)⟩⟩, ⟨.polynomial 26, [173, 4, 15], ⟨areaIndex (0,4,1), true, (19387/50000)⟩⟩, ⟨.polynomial 27, [171, 1, 148], ⟨areaIndex (0,5,1), true, (324293/1000000)⟩⟩, ⟨.polynomial 28, [4, 164, 155], ⟨areaIndex (2,3,1), true, (63409/200000)⟩⟩, ⟨.polynomial 30, [165, 162, 8], ⟨areaIndex (2,1,9), true, (323437/1000000)⟩⟩, ⟨.polynomial 31, [7, 153, 151], ⟨areaIndex (4,5,1), true, (144777/500000)⟩⟩, ⟨.polynomial 32, [4, 176, 178, 3, 138], ⟨areaIndex (0,1,6), true, (20939/200000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (0,1,6), true, (20939/200000)⟩, ⟨areaIndex (4,5,1), true, (144777/500000)⟩, ⟨areaIndex (2,1,9), true, (323437/1000000)⟩, ⟨areaIndex (2,3,1), true, (63409/200000)⟩, ⟨areaIndex (0,5,1), true, (324293/1000000)⟩, ⟨areaIndex (0,4,1), true, (19387/50000)⟩, ⟨areaIndex (0,1,7), true, (138293/1000000)⟩, ⟨areaIndex (3,6,8), true, (111989/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 34, [163, 23, 161, 160, 12], ⟨areaIndex (3,5,8), true, (31323/250000)⟩⟩, ⟨.polynomial 35, [161, 8, 0, 160, 100], ⟨areaIndex (3,1,8), true, (39411/250000)⟩⟩, ⟨.polynomial 36, [18, 155, 178, 3, 139], ⟨areaIndex (4,5,7), true, (103559/1000000)⟩⟩, ⟨.polynomial 10, [165, 16, 162, 4, 133], ⟨areaIndex (4,1,6), true, (190387/1000000)⟩⟩, ⟨.polynomial 38, [163, 179, 11, 8, 2, 181, 146], ⟨areaIndex (1,6,8), true, (13883/125000)⟩⟩, ⟨.polynomial 15, [161, 126, 4, 184, 166, 182, 136], ⟨areaIndex (0,6,8), true, (25283/200000)⟩⟩, ⟨.polynomial 39, [6, 170, 179, 8, 12, 171, 150], ⟨areaIndex (1,6,7), true, (5207/50000)⟩⟩, ⟨.polynomial 16, [23, 166, 184, 169, 186, 167, 148], ⟨areaIndex (4,5,6), true, (235239/1000000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (4,5,6), true, (235239/1000000)⟩, ⟨areaIndex (1,6,7), true, (5207/50000)⟩, ⟨areaIndex (0,6,8), true, (25283/200000)⟩, ⟨areaIndex (1,6,8), true, (13883/125000)⟩, ⟨areaIndex (4,1,6), true, (190387/1000000)⟩, ⟨areaIndex (4,5,7), true, (103559/1000000)⟩, ⟨areaIndex (3,1,8), true, (39411/250000)⟩, ⟨areaIndex (3,5,8), true, (31323/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 18, [187, 185, 0], ⟨areaIndex (0,4,5), true, (421239/1000000)⟩⟩, ⟨.polynomial 19, [188, 9, 5], ⟨areaIndex (0,4,1), true, (194041/500000)⟩⟩, ⟨.polynomial 40, [7, 165, 163], ⟨areaIndex (4,5,1), true, (289559/1000000)⟩⟩, ⟨.polynomial 41, [164, 162, 4], ⟨areaIndex (5,1,6), true, (14507/50000)⟩⟩, ⟨.polynomial 24, [1], ⟨areaIndex (3,4,1), false, (710441/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [158, 179, 186, 197, 187, 15, 160], ⟨areaIndex (1,6,9), true, (6873/50000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,1, true⟩, [153, 6, 191, 193, 4, 18], ⟨areaIndex (0,1,6), true, (52373/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [152, 168, 21, 191, 6, 4], ⟨areaIndex (4,5,7), true, (20713/200000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (4,5,7), true, (20713/200000)⟩, ⟨areaIndex (0,1,6), true, (52373/500000)⟩, ⟨areaIndex (1,6,9), true, (6873/50000)⟩, ⟨areaIndex (3,4,1), false, (710441/1000000)⟩, ⟨areaIndex (5,1,6), true, (14507/50000)⟩, ⟨areaIndex (4,5,1), true, (289559/1000000)⟩, ⟨areaIndex (0,4,1), true, (194041/500000)⟩, ⟨areaIndex (0,4,5), true, (421239/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [151, 11, 10, 1, 201, 19, 187], ⟨areaIndex (2,3,6), true, (131161/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [150, 5, 185, 67, 188, 16, 15], ⟨areaIndex (3,6,8), true, (56163/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [116, 164, 167, 169, 22, 3, 192], ⟨areaIndex (0,1,7), true, (69181/500000)⟩⟩, ⟨.polynomial 26, [198, 4, 15], ⟨areaIndex (0,4,1), true, (388133/1000000)⟩⟩, ⟨.polynomial 27, [196, 1, 173], ⟨areaIndex (0,5,1), true, (162181/500000)⟩⟩, ⟨.polynomial 28, [4, 189, 180], ⟨areaIndex (2,3,1), true, (317161/1000000)⟩⟩, ⟨.polynomial 30, [190, 187, 8], ⟨areaIndex (2,1,9), true, (16173/50000)⟩⟩, ⟨.polynomial 31, [7, 178, 176], ⟨areaIndex (4,5,1), true, (57913/200000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (4,5,1), true, (57913/200000)⟩, ⟨areaIndex (2,1,9), true, (16173/50000)⟩, ⟨areaIndex (2,3,1), true, (317161/1000000)⟩, ⟨areaIndex (0,5,1), true, (162181/500000)⟩, ⟨areaIndex (0,4,1), true, (388133/1000000)⟩, ⟨areaIndex (0,1,7), true, (69181/500000)⟩, ⟨areaIndex (3,6,8), true, (56163/500000)⟩, ⟨areaIndex (2,3,6), true, (131161/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 32, [4, 201, 203, 3, 163], ⟨areaIndex (0,1,6), true, (104763/1000000)⟩⟩, ⟨.polynomial 34, [188, 23, 186, 185, 12], ⟨areaIndex (3,5,8), true, (1569/12500)⟩⟩, ⟨.polynomial 35, [186, 8, 0, 185, 125], ⟨areaIndex (3,1,8), true, (31619/200000)⟩⟩, ⟨.polynomial 36, [18, 180, 203, 3, 164], ⟨areaIndex (4,5,7), true, (51783/500000)⟩⟩, ⟨.polynomial 10, [190, 16, 187, 4, 158], ⟨areaIndex (4,1,6), true, (11903/62500)⟩⟩, ⟨.polynomial 38, [188, 204, 11, 8, 2, 206, 171], ⟨areaIndex (1,6,8), true, (111249/1000000)⟩⟩, ⟨.polynomial 15, [186, 151, 4, 209, 191, 207, 161], ⟨areaIndex (0,6,8), true, (31623/250000)⟩⟩, ⟨.polynomial 39, [6, 195, 204, 8, 12, 196, 175], ⟨areaIndex (1,6,7), true, (10417/100000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (1,6,7), true, (10417/100000)⟩, ⟨areaIndex (0,6,8), true, (31623/250000)⟩, ⟨areaIndex (1,6,8), true, (111249/1000000)⟩, ⟨areaIndex (4,1,6), true, (11903/62500)⟩, ⟨areaIndex (4,5,7), true, (51783/500000)⟩, ⟨areaIndex (3,1,8), true, (31619/200000)⟩, ⟨areaIndex (3,5,8), true, (1569/12500)⟩, ⟨areaIndex (0,1,6), true, (104763/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 16, [23, 191, 209, 194, 211, 192, 173], ⟨areaIndex (4,5,6), true, (58811/250000)⟩⟩, ⟨.polynomial 18, [212, 210, 0], ⟨areaIndex (0,4,5), true, (105311/250000)⟩⟩, ⟨.polynomial 19, [213, 9, 5], ⟨areaIndex (0,4,1), true, (388211/1000000)⟩⟩, ⟨.polynomial 40, [7, 190, 188], ⟨areaIndex (4,5,1), true, (144783/500000)⟩⟩, ⟨.polynomial 41, [189, 187, 4], ⟨areaIndex (5,1,6), true, (29017/100000)⟩⟩, ⟨.polynomial 24, [1], ⟨areaIndex (3,4,1), false, (355217/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [183, 204, 211, 222, 212, 15, 185], ⟨areaIndex (1,6,9), true, (17183/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,1, true⟩, [178, 6, 216, 218, 4, 18], ⟨areaIndex (0,1,6), true, (4191/40000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (0,1,6), true, (4191/40000)⟩, ⟨areaIndex (1,6,9), true, (17183/125000)⟩, ⟨areaIndex (3,4,1), false, (355217/500000)⟩, ⟨areaIndex (5,1,6), true, (29017/100000)⟩, ⟨areaIndex (4,5,1), true, (144783/500000)⟩, ⟨areaIndex (0,4,1), true, (388211/1000000)⟩, ⟨areaIndex (0,4,5), true, (105311/250000)⟩, ⟨areaIndex (4,5,6), true, (58811/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [177, 193, 21, 216, 6, 4], ⟨areaIndex (4,5,7), true, (103567/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [176, 11, 10, 1, 226, 19, 212], ⟨areaIndex (2,3,6), true, (32801/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [175, 5, 210, 92, 213, 16, 15], ⟨areaIndex (3,6,8), true, (112461/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [141, 189, 192, 194, 22, 3, 217], ⟨areaIndex (0,1,7), true, (6919/50000)⟩⟩, ⟨.polynomial 26, [223, 4, 15], ⟨areaIndex (0,4,1), true, (388223/1000000)⟩⟩, ⟨.polynomial 27, [221, 1, 198], ⟨areaIndex (0,5,1), true, (16219/50000)⟩⟩, ⟨.polynomial 28, [4, 214, 205], ⟨areaIndex (2,3,1), true, (79301/250000)⟩⟩, ⟨.polynomial 30, [215, 212, 8], ⟨areaIndex (2,1,9), true, (40433/125000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (2,1,9), true, (40433/125000)⟩, ⟨areaIndex (2,3,1), true, (79301/250000)⟩, ⟨areaIndex (0,5,1), true, (16219/50000)⟩, ⟨areaIndex (0,4,1), true, (388223/1000000)⟩, ⟨areaIndex (0,1,7), true, (6919/50000)⟩, ⟨areaIndex (3,6,8), true, (112461/1000000)⟩, ⟨areaIndex (2,3,6), true, (32801/250000)⟩, ⟨areaIndex (4,5,7), true, (103567/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 31, [7, 203, 201], ⟨areaIndex (4,5,1), true, (289567/1000000)⟩⟩, ⟨.polynomial 32, [4, 226, 228, 3, 188], ⟨areaIndex (0,1,6), true, (104779/1000000)⟩⟩, ⟨.polynomial 34, [213, 23, 211, 210, 12], ⟨areaIndex (3,5,8), true, (12561/100000)⟩⟩, ⟨.polynomial 35, [211, 8, 0, 210, 150], ⟨areaIndex (3,1,8), true, (6331/40000)⟩⟩, ⟨.polynomial 10, [214, 15, 211, 3, 182], ⟨areaIndex (4,1,6), true, (38093/200000)⟩⟩, ⟨.polynomial 38, [212, 228, 10, 7, 1, 230, 195], ⟨areaIndex (1,6,8), true, (111321/1000000)⟩⟩, ⟨.polynomial 15, [210, 175, 3, 233, 215, 231, 185], ⟨areaIndex (0,6,8), true, (63261/500000)⟩⟩, ⟨.polynomial 39, [5, 219, 228, 7, 11, 220, 199], ⟨areaIndex (1,6,7), true, (104177/1000000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (1,6,7), true, (104177/1000000)⟩, ⟨areaIndex (0,6,8), true, (63261/500000)⟩, ⟨areaIndex (1,6,8), true, (111321/1000000)⟩, ⟨areaIndex (4,1,6), true, (38093/200000)⟩, ⟨areaIndex (3,1,8), true, (6331/40000)⟩, ⟨areaIndex (3,5,8), true, (12561/100000)⟩, ⟨areaIndex (0,1,6), true, (104779/1000000)⟩, ⟨areaIndex (4,5,1), true, (289567/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 19, [235, 6, 3], ⟨areaIndex (0,4,1), true, (97061/250000)⟩⟩, ⟨.polynomial 41, [210, 208, 1], ⟨areaIndex (5,1,6), true, (290177/1000000)⟩⟩, ⟨.polynomial 24, [9], ⟨areaIndex (3,4,1), false, (710433/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [204, 225, 232, 243, 233, 11, 206], ⟨areaIndex (1,6,9), true, (27493/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,1, true⟩, [199, 27, 237, 239, 3, 14], ⟨areaIndex (0,1,6), true, (52391/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [196, 7, 6, 0, 246, 14, 232], ⟨areaIndex (2,3,6), true, (131221/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [195, 4, 230, 112, 233, 11, 10], ⟨areaIndex (3,6,8), true, (22503/200000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [161, 209, 212, 214, 17, 2, 237], ⟨areaIndex (0,1,7), true, (27677/200000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (0,1,7), true, (27677/200000)⟩, ⟨areaIndex (3,6,8), true, (22503/200000)⟩, ⟨areaIndex (2,3,6), true, (131221/1000000)⟩, ⟨areaIndex (0,1,6), true, (52391/500000)⟩, ⟨areaIndex (1,6,9), true, (27493/200000)⟩, ⟨areaIndex (3,4,1), false, (710433/1000000)⟩, ⟨areaIndex (5,1,6), true, (290177/1000000)⟩, ⟨areaIndex (0,4,1), true, (97061/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 26, [243, 3, 11], ⟨areaIndex (0,4,1), true, (388247/1000000)⟩⟩, ⟨.polynomial 27, [241, 1, 218], ⟨areaIndex (0,5,1), true, (64877/200000)⟩⟩, ⟨.polynomial 28, [4, 234, 225], ⟨areaIndex (2,3,1), true, (317221/1000000)⟩⟩, ⟨.polynomial 30, [235, 232, 7], ⟨areaIndex (2,1,9), true, (64693/200000)⟩⟩, ⟨.polynomial 32, [3, 245, 247, 2, 207], ⟨areaIndex (0,1,6), true, (104783/1000000)⟩⟩, ⟨.polynomial 34, [232, 17, 230, 229, 10], ⟨areaIndex (3,5,8), true, (62823/500000)⟩⟩, ⟨.polynomial 35, [230, 7, 0, 229, 169], ⟨areaIndex (3,1,8), true, (158347/1000000)⟩⟩, ⟨.polynomial 10, [233, 13, 230, 22, 201], ⟨areaIndex (4,1,6), true, (190469/1000000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (4,1,6), true, (190469/1000000)⟩, ⟨areaIndex (3,1,8), true, (158347/1000000)⟩, ⟨areaIndex (3,5,8), true, (62823/500000)⟩, ⟨areaIndex (0,1,6), true, (104783/1000000)⟩, ⟨areaIndex (2,1,9), true, (64693/200000)⟩, ⟨areaIndex (2,3,1), true, (317221/1000000)⟩, ⟨areaIndex (0,5,1), true, (64877/200000)⟩, ⟨areaIndex (0,4,1), true, (388247/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 38, [231, 247, 9, 6, 1, 249, 214], ⟨areaIndex (1,6,8), true, (2227/20000)⟩⟩, ⟨.polynomial 15, [229, 194, 3, 252, 234, 250, 204], ⟨areaIndex (0,6,8), true, (63267/500000)⟩⟩, ⟨.polynomial 39, [5, 238, 247, 6, 10, 239, 218], ⟨areaIndex (1,6,7), true, (52089/500000)⟩⟩, ⟨.polynomial 19, [254, 6, 3], ⟨areaIndex (0,4,1), true, (97063/250000)⟩⟩, ⟨.polynomial 42, [9, 209, 236], ⟨areaIndex (2,3,5), true, (224909/1000000)⟩⟩, ⟨.polynomial 41, [230, 228, 2], ⟨areaIndex (5,1,6), true, (145089/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,1, true⟩, [217, 45, 255, 257, 2, 12], ⟨areaIndex (0,1,6), true, (6549/62500)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [214, 6, 5, 0, 264, 12, 250], ⟨areaIndex (2,3,6), true, (131227/1000000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (2,3,6), true, (131227/1000000)⟩, ⟨areaIndex (0,1,6), true, (6549/62500)⟩, ⟨areaIndex (5,1,6), true, (145089/500000)⟩, ⟨areaIndex (2,3,5), true, (224909/1000000)⟩, ⟨areaIndex (0,4,1), true, (97063/250000)⟩, ⟨areaIndex (1,6,7), true, (52089/500000)⟩, ⟨areaIndex (0,6,8), true, (63267/500000)⟩, ⟨areaIndex (1,6,8), true, (2227/20000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [213, 2, 248, 130, 251, 10, 9], ⟨areaIndex (3,6,8), true, (14067/125000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [179, 227, 230, 232, 15, 2, 255], ⟨areaIndex (0,1,7), true, (69193/500000)⟩⟩, ⟨.polynomial 25, [203, 3, 241], ⟨areaIndex (0,3,1), true, (89481/250000)⟩⟩, ⟨.polynomial 27, [259, 1, 236], ⟨areaIndex (0,5,1), true, (162193/500000)⟩⟩, ⟨.polynomial 28, [4, 252, 243], ⟨areaIndex (2,3,1), true, (317227/1000000)⟩⟩, ⟨.polynomial 34, [248, 14, 246, 245, 26], ⟨areaIndex (3,5,8), true, (6283/50000)⟩⟩, ⟨.polynomial 35, [246, 5, 0, 245, 185], ⟨areaIndex (3,1,8), true, (1267/8000)⟩⟩, ⟨.polynomial 38, [246, 262, 6, 3, 0, 264, 229], ⟨areaIndex (1,6,8), true, (111361/1000000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (1,6,8), true, (111361/1000000)⟩, ⟨areaIndex (3,1,8), true, (1267/8000)⟩, ⟨areaIndex (3,5,8), true, (6283/50000)⟩, ⟨areaIndex (2,3,1), true, (317227/1000000)⟩, ⟨areaIndex (0,5,1), true, (162193/500000)⟩, ⟨areaIndex (0,3,1), true, (89481/250000)⟩, ⟨areaIndex (0,1,7), true, (69193/500000)⟩, ⟨areaIndex (3,6,8), true, (14067/125000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 15, [244, 209, 2, 267, 249, 265, 219], ⟨areaIndex (0,6,8), true, (63269/500000)⟩⟩, ⟨.polynomial 39, [10, 253, 262, 21, 7, 254, 233], ⟨areaIndex (1,6,7), true, (104179/1000000)⟩⟩, ⟨.polynomial 43, [13, 30, 250, 255, 5, 240, 223], ⟨areaIndex (3,6,9), true, (229179/1000000)⟩⟩, ⟨.polynomial 41, [244, 242, 1], ⟨areaIndex (5,1,6), true, (290179/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [227, 4, 3, 13, 277, 7, 263], ⟨areaIndex (2,3,6), true, (13123/100000)⟩⟩, ⟨.polynomial 28, [0, 261, 252], ⟨areaIndex (2,3,1), true, (31723/100000)⟩⟩, ⟨.polynomial 10, [256, 2, 253, 45, 224], ⟨areaIndex (4,1,6), true, (19047/100000)⟩⟩, ⟨.polynomial 44, [216, 245, 272, 4, 194], ⟨areaIndex (0,6,9), true, (112513/1000000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (0,6,9), true, (112513/1000000)⟩, ⟨areaIndex (4,1,6), true, (19047/100000)⟩, ⟨areaIndex (2,3,1), true, (31723/100000)⟩, ⟨areaIndex (2,3,6), true, (13123/100000)⟩, ⟨areaIndex (5,1,6), true, (290179/1000000)⟩, ⟨areaIndex (3,6,9), true, (229179/1000000)⟩, ⟨areaIndex (1,6,7), true, (104179/1000000)⟩, ⟨areaIndex (0,6,8), true, (63269/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 45, [280, 0, 261], ⟨areaIndex (0,2,9), true, (298513/1000000)⟩⟩, ⟨.polynomial 19, [276, 18, 2], ⟨areaIndex (0,4,1), true, (194127/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,1, true⟩, [237, 65, 275, 277, 0, 14], ⟨areaIndex (0,1,6), true, (20957/200000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (0,1,6), true, (20957/200000)⟩, ⟨areaIndex (0,4,1), true, (194127/500000)⟩, ⟨areaIndex (0,2,9), true, (298513/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-298513/1000000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-89481/250000),[])]
def factor3 : Polynomial := [((144689/250000),[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])]
def factor4 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-31723/100000),[])]
def factor6 : Polynomial := [(1,[4, 5]), (-1,[1, 5]), (1,[1]), ((-347/500),[])]
def factor7 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-64693/200000),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-279/1000),[])]
def factor11 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-20957/200000),[])]
def factor12 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[2]),(-1,[4])]
def factor18 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
namespace CoordinateRelation23
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation23
def factor23 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation24
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation24
def factor24 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation25
def rel : Relation := Relation.quad (2,7,9,1) [6] false
end CoordinateRelation25
def factor25 : Polynomial := [(1,[5, 12]), (-1,[1, 5]), (1,[8, 13]), (-1,[9, 12]), (1,[1, 9]), ((-449/1000),[])]
namespace CoordinateRelation26
def rel : Relation := Relation.quad (5,9,1,6) [7] false
end CoordinateRelation26
def factor26 : Polynomial := [(-1,[4, 7]), (-1,[5, 6]), (1,[6]), (1,[4, 13]), (1,[5, 12]), (-1,[12]), ((-449/1000),[])]
namespace CoordinateRelation27
def terms : SignedPoly := earSupportTerms (5,7,0,2,3) true (323761/250000)
end CoordinateRelation27
def factor27 : Polynomial := [((-385833/500000),[2]), ((385833/500000),[1]), ((323761/250000),[2, 9]), ((-323761/250000),[1, 9])]
def factor28 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state28, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨areaIndex (0,2,3), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,2,9), true, (298513/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((298513/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,3,1), true, (89481/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((89481/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,5), true, (105311/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)
    change (((105311/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,5)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,1), true, (31723/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((31723/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,1), true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,1)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,1,9), true, (64693/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((64693/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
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
  · have he := hb (⟨areaIndex (5,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,6,9), true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,6), true, (20957/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((20957/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,1,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,6,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,5,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation23.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation23.rel.index facts true).getD [] = (CoordinateRelation23.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation23.rel.terms) hs (by decide +kernel) hr
    unfold factor23
    norm_num [CoordinateRelation23.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation24.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation24.rel.index facts true).getD [] = (CoordinateRelation24.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation24.rel.terms) hs (by decide +kernel) hr
    unfold factor24
    norm_num [CoordinateRelation24.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (2,7,9,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation25.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation25.rel.index facts true).getD [] = (CoordinateRelation25.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation25.rel.terms) hs (by decide +kernel) hr
    unfold factor25
    norm_num [CoordinateRelation25.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (5,9,1,6) [7] false (by decide +kernel)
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
  · have hr := ear_support_clause hs 5 7 0 2 3 true (3049/10000) (2641/5000) (3049/10000) (323761/250000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (5,7,0) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (5,7,0), true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (7,0,2) true (2641/5000) (279/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (7,0,2), true, (279/1000)⟩) (by decide +kernel)))
      (square_floor hs (0,2,3) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (0,2,3), true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation27.terms) hs (by decide +kernel) hr
    have hU := hb (⟨areaIndex (3,5,7), false, (261689/500000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,7)) ≤ (((261689/500000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (2,3,5)) :=
      Bracket.read_sound (b := (2,3,5)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (2,3,5)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor27
    norm_num [CoordinateRelation27.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := hb (⟨areaIndex (2,1,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((34151/250000),(13537/31250)), ((10401/62500),(238999/500000)), ((730561/1000000),(847127/1000000)), ((96353/200000),(93119/125000)), ((730561/1000000),(847127/1000000)), ((582333/1000000),(213357/250000)), ((20737/125000),(2383/6250)), ((281769/1000000),(177/320)), ((75759/200000),(29579/50000)), ((620243/1000000),(105861/125000)), ((45137/50000),1), ((34151/250000),(399791/1000000)), ((212629/1000000),(581/1250)), ((49781/62500),1)]

def box0 : Box := [((126579/1000000),(452451/1000000)), ((3599/25000),(247409/500000)), ((451/625),(34401/40000)), ((46051/100000),(753211/1000000)), ((181031/250000),(34401/40000)), ((542757/1000000),(868629/1000000)), ((125279/1000000),(8189/20000)), ((52191/200000),(606227/1000000)), ((336647/1000000),(611631/1000000)), ((72769/125000),(855303/1000000)), ((881601/1000000),1), ((32469/250000),(45681/100000)), ((38027/250000),(48387/100000)), ((729297/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(126579/1000000)⟩, ⟨1,1,true,(3599/25000)⟩, ⟨2,0,false,(452451/1000000)⟩, ⟨2,5,true,(542757/1000000)⟩, ⟨3,3,false,(753211/1000000)⟩, ⟨4,11,true,(32469/250000)⟩, ⟨5,1,false,(247409/500000)⟩, ⟨6,4,true,(181031/250000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((126579/1000000),(452451/1000000)), ((3599/25000),(247409/500000)), ((451/625),(850803/1000000)), ((463927/1000000),(753211/1000000)), ((181031/250000),(34401/40000)), ((272697/500000),(863113/1000000)), ((125279/1000000),(8189/20000)), ((52191/200000),(606227/1000000)), ((336647/1000000),(611631/1000000)), ((72769/125000),(855303/1000000)), ((35723/40000),1), ((32469/250000),(10479/25000)), ((36127/200000),(48387/100000)), ((749013/1000000),1)]
def cutGroup1 : List Cut := [⟨6,5,true,(272697/500000)⟩, ⟨7,12,true,(36127/200000)⟩, ⟨8,2,false,(850803/1000000)⟩, ⟨8,3,true,(463927/1000000)⟩, ⟨8,10,true,(35723/40000)⟩, ⟨8,11,false,(10479/25000)⟩, ⟨9,5,false,(863113/1000000)⟩, ⟨9,13,true,(749013/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((126579/1000000),(452451/1000000)), ((3599/25000),(247409/500000)), ((451/625),(850803/1000000)), ((463927/1000000),(753211/1000000)), ((181031/250000),(34401/40000)), ((272697/500000),(863113/1000000)), ((142267/1000000),(15941/40000)), ((66893/250000),(294669/500000)), ((336647/1000000),(608141/1000000)), ((294283/500000),(106541/125000)), ((35723/40000),1), ((32469/250000),(10479/25000)), ((36127/200000),(482511/1000000)), ((749013/1000000),1)]
def cutGroup2 : List Cut := [⟨10,7,false,(294669/500000)⟩, ⟨10,12,false,(482511/1000000)⟩, ⟨11,6,true,(142267/1000000)⟩, ⟨12,9,false,(106541/125000)⟩, ⟨13,9,true,(294283/500000)⟩, ⟨14,7,true,(66893/250000)⟩, ⟨15,6,false,(15941/40000)⟩, ⟨16,8,false,(608141/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((13157/100000),(452451/1000000)), ((3599/25000),(247409/500000)), ((181031/250000),(212599/250000)), ((468677/1000000),(753211/1000000)), ((181031/250000),(212599/250000)), ((272697/500000),(863113/1000000)), ((142267/1000000),(15941/40000)), ((66893/250000),(294669/500000)), ((336647/1000000),(608141/1000000)), ((294283/500000),(106541/125000)), ((35723/40000),1), ((13157/100000),(52013/125000)), ((36127/200000),(482511/1000000)), ((749013/1000000),1)]
def cutGroup3 : List Cut := [⟨17,2,true,(181031/250000)⟩, ⟨17,4,false,(850803/1000000)⟩, ⟨18,0,true,(13157/100000)⟩, ⟨19,11,true,(13157/100000)⟩, ⟨20,2,false,(212599/250000)⟩, ⟨20,3,true,(468677/1000000)⟩, ⟨20,11,false,(52013/125000)⟩, ⟨21,4,false,(212599/250000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((65823/500000),(442517/1000000)), ((152459/1000000),(247409/500000)), ((181031/250000),(212599/250000)), ((468677/1000000),(753211/1000000)), ((181031/250000),(212599/250000)), ((275131/500000),(172229/200000)), ((142267/1000000),(15941/40000)), ((66893/250000),(146811/250000)), ((70819/200000),(608141/1000000)), ((29793/50000),(106541/125000)), ((35723/40000),1), ((13157/100000),(52013/125000)), ((36127/200000),(482511/1000000)), ((749013/1000000),1)]
def cutGroup4 : List Cut := [⟨22,5,false,(172229/200000)⟩, ⟨23,5,true,(275131/500000)⟩, ⟨24,0,false,(442517/1000000)⟩, ⟨25,8,true,(70819/200000)⟩, ⟨26,7,false,(146811/250000)⟩, ⟨27,9,true,(29793/50000)⟩, ⟨0,0,true,(65823/500000)⟩, ⟨1,1,true,(152459/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((65823/500000),(88051/200000)), ((152459/1000000),(96403/200000)), ((181031/250000),(212599/250000)), ((468677/1000000),(93637/125000)), ((728181/1000000),(212599/250000)), ((11509/20000),(172229/200000)), ((142267/1000000),(15941/40000)), ((66893/250000),(146811/250000)), ((70819/200000),(608141/1000000)), ((29793/50000),(106541/125000)), ((35723/40000),1), ((133249/1000000),(52013/125000)), ((206491/1000000),(482511/1000000)), ((749013/1000000),1)]
def cutGroup5 : List Cut := [⟨2,0,false,(88051/200000)⟩, ⟨2,5,true,(69067/125000)⟩, ⟨3,3,false,(93637/125000)⟩, ⟨4,11,true,(133249/1000000)⟩, ⟨5,1,false,(96403/200000)⟩, ⟨6,4,true,(728181/1000000)⟩, ⟨6,5,true,(11509/20000)⟩, ⟨7,12,true,(206491/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((65823/500000),(88051/200000)), ((152459/1000000),(96403/200000)), ((181031/250000),(848989/1000000)), ((117589/250000),(93637/125000)), ((728181/1000000),(212599/250000)), ((11509/20000),(855569/1000000)), ((142267/1000000),(15941/40000)), ((66893/250000),(566707/1000000)), ((70819/200000),(608141/1000000)), ((29793/50000),(106541/125000)), ((448673/500000),1), ((133249/1000000),(411989/1000000)), ((206491/1000000),(14671/31250)), ((393949/500000),1)]
def cutGroup6 : List Cut := [⟨8,2,false,(848989/1000000)⟩, ⟨8,3,true,(117589/250000)⟩, ⟨8,10,true,(448673/500000)⟩, ⟨8,11,false,(411989/1000000)⟩, ⟨9,5,false,(855569/1000000)⟩, ⟨9,13,true,(393949/500000)⟩, ⟨10,7,false,(566707/1000000)⟩, ⟨10,12,false,(14671/31250)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((65823/500000),(88051/200000)), ((152459/1000000),(96403/200000)), ((728181/1000000),(848989/1000000)), ((117589/250000),(93637/125000)), ((728181/1000000),(212599/250000)), ((11509/20000),(855569/1000000)), ((160173/1000000),(385583/1000000)), ((34209/125000),(566707/1000000)), ((70819/200000),(119181/200000)), ((302269/500000),(169899/200000)), ((448673/500000),1), ((133249/1000000),(411989/1000000)), ((206491/1000000),(14671/31250)), ((393949/500000),1)]
def cutGroup7 : List Cut := [⟨11,6,true,(72373/500000)⟩, ⟨12,9,false,(169899/200000)⟩, ⟨13,9,true,(302269/500000)⟩, ⟨14,7,true,(34209/125000)⟩, ⟨28,6,true,(160173/1000000)⟩, ⟨15,6,false,(385583/1000000)⟩, ⟨16,8,false,(119181/200000)⟩, ⟨17,2,true,(728181/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((133519/1000000),(88051/200000)), ((152459/1000000),(96403/200000)), ((728181/1000000),(848923/1000000)), ((237829/500000),(93637/125000)), ((728181/1000000),(848923/1000000)), ((11509/20000),(427619/500000)), ((160173/1000000),(385583/1000000)), ((34209/125000),(566707/1000000)), ((70819/200000),(119181/200000)), ((302269/500000),(169899/200000)), ((448673/500000),1), ((133519/1000000),(406957/1000000)), ((206491/1000000),(14671/31250)), ((393949/500000),1)]
def cutGroup8 : List Cut := [⟨17,4,false,(848989/1000000)⟩, ⟨18,0,true,(133519/1000000)⟩, ⟨19,11,true,(133519/1000000)⟩, ⟨20,2,false,(848923/1000000)⟩, ⟨20,3,true,(237829/500000)⟩, ⟨20,11,false,(406957/1000000)⟩, ⟨21,4,false,(848923/1000000)⟩, ⟨22,5,false,(427619/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((133531/1000000),(433617/1000000)), ((10401/62500),(96403/200000)), ((728181/1000000),(848923/1000000)), ((237829/500000),(93119/125000)), ((728181/1000000),(848923/1000000)), ((11509/20000),(427619/500000)), ((160173/1000000),(385583/1000000)), ((34209/125000),(28033/50000)), ((92381/250000),(119181/200000)), ((302269/500000),(169899/200000)), ((448673/500000),1), ((68131/500000),(406957/1000000)), ((206491/1000000),(14671/31250)), ((393949/500000),1)]
def cutGroup9 : List Cut := [⟨24,0,false,(435883/1000000)⟩, ⟨25,8,true,(92381/250000)⟩, ⟨26,7,false,(28033/50000)⟩, ⟨0,0,true,(133531/1000000)⟩, ⟨1,1,true,(10401/62500)⟩, ⟨2,0,false,(433617/1000000)⟩, ⟨3,3,false,(93119/125000)⟩, ⟨4,11,true,(68131/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((133531/1000000),(433617/1000000)), ((10401/62500),(238999/500000)), ((728181/1000000),(847213/1000000)), ((478401/1000000),(93119/125000)), ((730561/1000000),(848923/1000000)), ((582333/1000000),(427619/500000)), ((160173/1000000),(385583/1000000)), ((34209/125000),(28033/50000)), ((92381/250000),(119181/200000)), ((302269/500000),(169899/200000)), ((45137/50000),1), ((68131/500000),(402813/1000000)), ((212629/1000000),(14671/31250)), ((393949/500000),1)]
def cutGroup10 : List Cut := [⟨5,1,false,(238999/500000)⟩, ⟨6,4,true,(730561/1000000)⟩, ⟨6,5,true,(582333/1000000)⟩, ⟨7,12,true,(212629/1000000)⟩, ⟨8,2,false,(847213/1000000)⟩, ⟨8,3,true,(478401/1000000)⟩, ⟨8,10,true,(45137/50000)⟩, ⟨8,11,false,(402813/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((133531/1000000),(433617/1000000)), ((10401/62500),(238999/500000)), ((728181/1000000),(847213/1000000)), ((478401/1000000),(93119/125000)), ((730561/1000000),(848923/1000000)), ((582333/1000000),(426921/500000)), ((20737/125000),(2383/6250)), ((281769/1000000),(28033/50000)), ((92381/250000),(119181/200000)), ((613399/1000000),(105861/125000)), ((45137/50000),1), ((68131/500000),(402813/1000000)), ((212629/1000000),(581/1250)), ((49781/62500),1)]
def cutGroup11 : List Cut := [⟨9,5,false,(426921/500000)⟩, ⟨9,13,true,(49781/62500)⟩, ⟨10,12,false,(581/1250)⟩, ⟨12,9,false,(105861/125000)⟩, ⟨13,9,true,(613399/1000000)⟩, ⟨14,7,true,(281769/1000000)⟩, ⟨28,6,true,(20737/125000)⟩, ⟨15,6,false,(2383/6250)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((34151/250000),(433617/1000000)), ((10401/62500),(238999/500000)), ((730561/1000000),(847127/1000000)), ((96353/200000),(93119/125000)), ((730561/1000000),(847213/1000000)), ((582333/1000000),(426921/500000)), ((20737/125000),(2383/6250)), ((281769/1000000),(28033/50000)), ((92381/250000),(29579/50000)), ((620243/1000000),(105861/125000)), ((45137/50000),1), ((34151/250000),(402813/1000000)), ((212629/1000000),(581/1250)), ((49781/62500),1)]
def cutGroup12 : List Cut := [⟨16,8,false,(29579/50000)⟩, ⟨16,9,true,(620243/1000000)⟩, ⟨17,2,true,(730561/1000000)⟩, ⟨17,4,false,(847213/1000000)⟩, ⟨18,0,true,(34151/250000)⟩, ⟨19,11,true,(34151/250000)⟩, ⟨20,2,false,(847127/1000000)⟩, ⟨20,3,true,(96353/200000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def cutGroup13 : List Cut := [⟨20,11,false,(399791/1000000)⟩, ⟨21,4,false,(847127/1000000)⟩, ⟨22,5,false,(213357/250000)⟩, ⟨24,0,false,(13537/31250)⟩, ⟨25,8,true,(75759/200000)⟩, ⟨26,7,false,(177/320)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state28, e.Holds (areaVars W)) :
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
  have hbox := refineBox_sound hbox hf cutCheck13
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hACP hAEP hBHP hBPS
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
  exact coordinate_bounds p hbox hs hstate28


end Stage1

theorem bounds_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := Stage0.phaseOne_box p hc hEHQ hACP hAEP hBHP hBPS
  exact Stage1.phaseOne_box p hc hbox hEHQ hACP hAEP hBHP hBPS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_FS.BoundsRmppmm
