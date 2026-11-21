module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABFS
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal

/-! The scalar contradiction of the AB/FS route Rmppmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_FS.Rmppmp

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

def facts : List SFact := [Bracket.fact (2,9,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (6,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,8,1) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,2) false, Bracket.fact (6,8,0) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,5) true, Bracket.fact (4,6,1) false, Bracket.fact (7,2,4) true, Bracket.fact (7,2,1) false, Bracket.fact (3,6,5) false, Bracket.fact (7,0,4) true, Bracket.fact (7,0,3) true, Bracket.fact (2,6,4) false, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, base_holds p hc⟩⟩⟩⟩⟩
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
  have hf5 : SFact.Holds W (Bracket.fact (7,2,4) true) := by
    have hout : ¬ InTriangle (W 4) (W 2) (W 7) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 4 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 4).le) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 2 7 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,1,4)) (sg := true) ht5 (by decide)) (Bracket.read_sound (b := (1,2,4)) (sg := true) ht5 (by decide))
    apply Bracket.fact_intro (7,2,4) true
    change 0 < sarea (W 7) (W 2) (W 4)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb6 := (Bracket.fact (7,2,4) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (4,6,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 4) (W 6) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 7 (j := 1) (k := 5) (by decide) (by decide)) ((hP 7).le) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 4 6 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,1)) (sg := true) ht6 (by decide)) (Bracket.read_sound (b := (3,4,1)) (sg := true) ht6 (by decide))
    apply Bracket.fact_intro (4,6,1) false
    exact h
  let tb7 := (Bracket.fact (4,6,1) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (6,8,5) true) := by
    have hout : ¬ InTriangle (W 5) (W 8) (W 6) (W 3) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 6) (by decide) (by decide)) ((hP 5).le) (p.vertex_edge_nonneg 5 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,5)) (sg := true) ht7 (by decide)) (Bracket.read_sound (b := (3,8,5)) (sg := true) ht7 (by decide))
    apply Bracket.fact_intro (6,8,5) true
    change 0 < sarea (W 6) (W 8) (W 5)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb8 := (Bracket.fact (6,8,5) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (6,8,1) true) := by
    have hout : ¬ InTriangle (W 1) (W 8) (W 6) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 7 (j := 1) (k := 4) (by decide) (by decide)) ((hP 7).le) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,1)) (sg := true) ht8 (by decide)) (Bracket.read_sound (b := (3,8,1)) (sg := true) ht8 (by decide))
    apply Bracket.fact_intro (6,8,1) true
    change 0 < sarea (W 6) (W 8) (W 1)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb9 := (Bracket.fact (6,8,1) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (7,8,5) true) := by
    have hout : ¬ InTriangle (W 5) (W 8) (W 7) (W 3) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 5).le) (p.vertex_edge_nonneg 5 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 7 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,3,5)) (sg := true) ht9 (by decide)) (Bracket.read_sound (b := (3,8,5)) (sg := true) ht9 (by decide))
    apply Bracket.fact_intro (7,8,5) true
    change 0 < sarea (W 7) (W 8) (W 5)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb10 := (Bracket.fact (7,8,5) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (6,8,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 6) (W 8) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        ((hP 0)) (p.vertex_edge_nonneg 0 3) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 8 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,0)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (4,6,0)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (6,8,0) false
    exact h
  let tb11 := (Bracket.fact (6,8,0) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (6,8,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 6) (W 8) (W 4) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hP 1)) (p.vertex_edge_nonneg 1 3) (p.vertex_edge_nonneg 1 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 8 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,2)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (4,6,2)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (6,8,2) false
    exact h
  let tb12 := (Bracket.fact (6,8,2) false) :: tb11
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
  have hf15 : SFact.Holds W (Bracket.fact (6,9,3) false) := by
    have hout : ¬ InTriangle (W 3) (W 6) (W 9) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        ((hP 2)) (p.vertex_edge_nonneg 2 6) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,3)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (1,6,3)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (6,9,3) false
    exact h
  let tb16 := (Bracket.fact (6,9,3) false) :: tb15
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

def seeds : List Endpoint := [⟨areaIndex (3,1,8), false, (69/100)⟩, ⟨areaIndex (3,5,9), false, (189/251)⟩, ⟨areaIndex (3,5,1), false, (220/251)⟩, ⟨areaIndex (2,1,8), false, (2908323117/3465055000)⟩, ⟨areaIndex (2,5,9), false, (189/251)⟩, ⟨areaIndex (2,5,1), false, (2908323117/3465055000)⟩, ⟨areaIndex (2,4,9), false, (220/251)⟩, ⟨areaIndex (2,4,1), false, (220/251)⟩, ⟨areaIndex (2,3,9), false, (189/251)⟩, ⟨areaIndex (2,3,5), false, (189/251)⟩, ⟨areaIndex (0,5,9), false, (41580/63001)⟩, ⟨areaIndex (0,5,1), false, (41580/63001)⟩, ⟨areaIndex (0,4,1), false, (189/251)⟩, ⟨areaIndex (0,3,1), false, (41580/63001)⟩, ⟨areaIndex (0,3,5), false, (220/251)⟩, ⟨areaIndex (0,2,1), false, (5983173/13805000)⟩, ⟨areaIndex (0,2,5), false, (69/100)⟩, ⟨areaIndex (6,7,9), true, (93/1000)⟩, ⟨areaIndex (1,7,9), true, (93/1000)⟩, ⟨areaIndex (1,6,8), true, (93/1000)⟩, ⟨areaIndex (1,6,7), true, (93/1000)⟩, ⟨areaIndex (5,7,9), true, (93/1000)⟩, ⟨areaIndex (5,6,9), true, (279/1000)⟩, ⟨areaIndex (5,6,7), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (5,1,8), true, (279/1000)⟩, ⟨areaIndex (5,1,7), true, (93/1000)⟩, ⟨areaIndex (5,1,6), true, (279/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,8), true, (93/1000)⟩, ⟨areaIndex (4,5,1), true, (279/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,5), true, (31/251)⟩, ⟨areaIndex (2,7,9), true, (279/1000)⟩, ⟨areaIndex (2,6,9), true, (93/1000)⟩, ⟨areaIndex (2,6,8), true, (93/1000)⟩, ⟨areaIndex (2,6,7), true, (93/1000)⟩, ⟨areaIndex (2,1,9), true, (93/1000)⟩, ⟨areaIndex (2,1,7), true, (279/1000)⟩, ⟨areaIndex (2,1,6), true, (93/1000)⟩, ⟨areaIndex (2,5,9), true, (347/500)⟩, ⟨areaIndex (2,5,7), true, (93/1000)⟩, ⟨areaIndex (2,5,1), true, (347/500)⟩, ⟨areaIndex (2,4,8), true, (93/1000)⟩, ⟨areaIndex (2,3,9), true, (279/1000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (2,3,1), true, (279/1000)⟩, ⟨areaIndex (0,6,7), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,1,6), true, (93/1000)⟩, ⟨areaIndex (0,5,7), true, (93/1000)⟩, ⟨areaIndex (0,5,6), true, (93/1000)⟩, ⟨areaIndex (0,4,6), true, (93/1000)⟩, ⟨areaIndex (0,4,5), true, (279/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,4), true, (190743992899/759275000000)⟩, ⟨areaIndex (0,2,8), true, (93/1000)⟩, ⟨areaIndex (0,2,7), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,5), true, (279/1000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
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
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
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
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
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
    cost_seed p.domain hs (2,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (190743992899/759275000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-190743992899/759275000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,5,1,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,5,1,6,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,5,1,6,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,5,6,7,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,2,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,2,3,4,5⟩
def clause : Clause := [(rel.index facts false).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,3,4,5,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨7,0,2,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨9,0,2,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C11

namespace C12
def rel : Relation := Relation.six 0 4 3 5 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C12

namespace C13
def rel : Relation := Relation.six 2 9 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C13

namespace C14
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [(rel.index facts false).getD []]
end C14

namespace C15
def rel : Relation := Relation.six 3 6 2 5 1 9
def clause : Clause := [(rel.index facts false).getD []]
end C15

namespace C16
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C16

namespace C17
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C17

namespace C18
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C18

namespace C19
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C20

namespace C21
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C21

namespace C22
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def rel : Relation := Relation.supportPent (2,0,1,9,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C24

namespace C25
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C25

namespace C26
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [(rel.index facts false).getD []]
end C32

namespace C33
def rel : Relation := Relation.plucker ⟨5,0,2,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def rel : Relation := Relation.plucker ⟨5,2,1,7,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.plucker ⟨5,2,6,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C35

namespace C36
def rel : Relation := Relation.six 0 5 2 1 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.six 0 5 2 6 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.six 7 9 0 2 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C38

namespace C39
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def rel : Relation := Relation.affine (5,6,7,9)
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.six 0 6 2 3 4 1
def clause : Clause := [(rel.index facts false).getD []]
end C44

namespace C45
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C45

namespace C46
def rel : Relation := Relation.six 3 4 2 5 1 8
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨2,3,5,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C48

namespace C49
def rel : Relation := Relation.six 0 6 2 5 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.six 6 9 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C50

namespace C51
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C51

namespace C52
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C52

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel true (by decide) (by decide +kernel),
    equation_clause hs C2.rel false (by decide) (by decide +kernel),
    equation_clause hs C3.rel true (by decide) (by decide +kernel),
    equation_clause hs C4.rel false (by decide) (by decide +kernel),
    equation_clause hs C5.rel true (by decide) (by decide +kernel),
    equation_clause hs C6.rel true (by decide) (by decide +kernel),
    equation_clause hs C7.rel false (by decide) (by decide +kernel),
    equation_clause hs C8.rel false (by decide) (by decide +kernel),
    equation_clause hs C9.rel true (by decide) (by decide +kernel),
    equation_clause hs C10.rel false (by decide) (by decide +kernel),
    equation_clause hs C11.rel true (by decide) (by decide +kernel),
    equation_clause hs C12.rel false (by decide) (by decide +kernel),
    equation_clause hs C13.rel false (by decide) (by decide +kernel),
    equation_clause hs C14.rel false (by decide) (by decide +kernel),
    equation_clause hs C15.rel false (by decide) (by decide +kernel),
    equation_clause hs C16.rel true (by decide) (by decide +kernel),
    equation_clause hs C17.rel true (by decide) (by decide +kernel),
    equation_clause hs C18.rel true (by decide) (by decide +kernel),
    equation_clause hs C19.rel true (by decide) (by decide +kernel),
    equation_clause hs C20.rel false (by decide) (by decide +kernel),
    equation_clause hs C21.rel false (by decide) (by decide +kernel),
    equation_clause hs C22.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (2,0,1,9,7) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C24.terms (by simpa [C24.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C25.terms (by
      have h := p.upper_area.1
      norm_num [C25.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    equation_clause hs C26.rel true (by decide) (by decide +kernel),
    equation_clause hs C27.rel true (by decide) (by decide +kernel),
    equation_clause hs C28.rel true (by decide) (by decide +kernel),
    equation_clause hs C29.rel true (by decide) (by decide +kernel),
    equation_clause hs C30.rel true (by decide) (by decide +kernel),
    equation_clause hs C31.rel true (by decide) (by decide +kernel),
    equation_clause hs C32.rel false (by decide) (by decide +kernel),
    equation_clause hs C33.rel true (by decide) (by decide +kernel),
    equation_clause hs C34.rel true (by decide) (by decide +kernel),
    equation_clause hs C35.rel false (by decide) (by decide +kernel),
    equation_clause hs C36.rel true (by decide) (by decide +kernel),
    equation_clause hs C37.rel true (by decide) (by decide +kernel),
    equation_clause hs C38.rel false (by decide) (by decide +kernel),
    equation_clause hs C39.rel true (by decide) (by decide +kernel),
    equation_clause hs C40.rel true (by decide) (by decide +kernel),
    equation_clause hs C41.rel true (by decide) (by decide +kernel),
    equation_clause hs C42.rel true (by decide) (by decide +kernel),
    equation_clause hs C43.rel true (by decide) (by decide +kernel),
    equation_clause hs C44.rel false (by decide) (by decide +kernel),
    equation_clause hs C45.rel false (by decide) (by decide +kernel),
    equation_clause hs C46.rel true (by decide) (by decide +kernel),
    equation_clause hs C47.rel false (by decide) (by decide +kernel),
    equation_clause hs C48.rel false (by decide) (by decide +kernel),
    equation_clause hs C49.rel true (by decide) (by decide +kernel),
    equation_clause hs C50.rel false (by decide) (by decide +kernel),
    equation_clause hs C51.rel false (by decide) (by decide +kernel),
    equation_clause hs C52.rel false (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [5, 43, 26], ⟨areaIndex (2,1,7), false, (65333/100000)⟩⟩, ⟨.polynomial 1, [5, 36, 22], ⟨areaIndex (2,5,7), false, (380989/1000000)⟩⟩, ⟨.polynomial 1, [6, 45, 23], ⟨areaIndex (2,7,9), false, (566989/1000000)⟩⟩, ⟨.polynomial 2, [66, 42, 65, 45, 8], ⟨areaIndex (0,2,9), true, (107811/1000000)⟩⟩, ⟨.polynomial 3, [48, 42, 47, 45, 3], ⟨areaIndex (2,5,6), true, (112027/1000000)⟩⟩, ⟨.polynomial 4, [49, 41, 0, 44, 9], ⟨areaIndex (2,1,6), true, (1991/20000)⟩⟩, ⟨.polynomial 5, [49, 42, 48, 44, 3], ⟨areaIndex (2,5,6), true, (129087/1000000)⟩⟩, ⟨.polynomial 6, [56, 39, 54, 40, 7], ⟨areaIndex (2,3,4), true, (11851/125000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (2,3,4), true, (11851/125000)⟩, ⟨areaIndex (2,5,6), true, (129087/1000000)⟩, ⟨areaIndex (2,1,6), true, (1991/20000)⟩, ⟨areaIndex (2,5,6), true, (112027/1000000)⟩, ⟨areaIndex (0,2,9), true, (107811/1000000)⟩, ⟨areaIndex (2,7,9), false, (566989/1000000)⟩, ⟨areaIndex (2,5,7), false, (380989/1000000)⟩, ⟨areaIndex (2,1,7), false, (65333/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [71, 34, 61, 52, 19], ⟨areaIndex (2,5,7), true, (68553/500000)⟩⟩, ⟨.polynomial 8, [58, 39, 53, 42, 16], ⟨areaIndex (3,5,1), true, (424859/1000000)⟩⟩, ⟨.polynomial 9, [43, 37, 41, 40, 12], ⟨areaIndex (4,1,6), true, (164701/1000000)⟩⟩, ⟨.polynomial 10, [71, 37, 64, 51, 9], ⟨areaIndex (0,1,7), true, (8513/62500)⟩⟩, ⟨.polynomial 11, [8, 36, 63, 54, 22], ⟨areaIndex (2,1,9), true, (14123/125000)⟩⟩, ⟨.polynomial 12, [3, 68, 40, 71, 44, 69, 25], ⟨areaIndex (3,5,6), true, (90007/500000)⟩⟩, ⟨.polynomial 13, [48, 1, 44, 60, 47, 56, 20], ⟨areaIndex (3,5,1), true, (22039/50000)⟩⟩, ⟨.polynomial 14, [71, 46, 69, 48, 70, 0, 28], ⟨areaIndex (4,5,6), true, (16123/100000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (4,5,6), true, (16123/100000)⟩, ⟨areaIndex (3,5,1), true, (22039/50000)⟩, ⟨areaIndex (3,5,6), true, (90007/500000)⟩, ⟨areaIndex (2,1,9), true, (14123/125000)⟩, ⟨areaIndex (0,1,7), true, (8513/62500)⟩, ⟨areaIndex (4,1,6), true, (164701/1000000)⟩, ⟨areaIndex (3,5,1), true, (424859/1000000)⟩, ⟨areaIndex (2,5,7), true, (68553/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [40, 64, 3, 2, 58, 47, 21], ⟨areaIndex (3,6,9), true, (111433/1000000)⟩⟩, ⟨.polynomial 16, [78, 71, 10], ⟨areaIndex (0,2,5), true, (315087/1000000)⟩⟩, ⟨.polynomial 17, [73, 72, 2], ⟨areaIndex (0,4,5), true, (34723/100000)⟩⟩, ⟨.polynomial 18, [72, 7, 45], ⟨areaIndex (0,5,1), true, (10069/31250)⟩⟩, ⟨.polynomial 19, [68, 14, 51], ⟨areaIndex (2,3,1), true, (5711/20000)⟩⟩, ⟨.polynomial 20, [14, 25, 57], ⟨areaIndex (5,6,9), false, (265451/500000)⟩⟩, ⟨.polynomial 21, [13, 26, 43], ⟨areaIndex (2,7,9), false, (522883/1000000)⟩⟩, ⟨.polynomial 22, [17, 60, 42], ⟨areaIndex (2,1,8), true, (5711/20000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (2,1,8), true, (5711/20000)⟩, ⟨areaIndex (2,7,9), false, (522883/1000000)⟩, ⟨areaIndex (5,6,9), false, (265451/500000)⟩, ⟨areaIndex (2,3,1), true, (5711/20000)⟩, ⟨areaIndex (0,5,1), true, (10069/31250)⟩, ⟨areaIndex (0,4,5), true, (34723/100000)⟩, ⟨areaIndex (0,2,5), true, (315087/1000000)⟩, ⟨areaIndex (3,6,9), true, (111433/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [84, 1], ⟨areaIndex (0,2,9), true, (27279/200000)⟩⟩, ⟨.polynomial 24, [5], ⟨areaIndex (0,3,1), true, (10069/31250)⟩⟩, ⟨.polynomial 25, [56], ⟨areaIndex (3,4,1), false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [40, 58, 79, 84, 8, 61, 57], ⟨areaIndex (4,5,6), true, (88471/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [40, 17, 80, 83, 92, 20, 7], ⟨areaIndex (2,3,6), true, (29251/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [41, 18, 81, 84, 88, 74, 5], ⟨areaIndex (2,6,8), true, (116781/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 0,2, true⟩, [41, 56, 18, 83, 46, 45], ⟨areaIndex (0,2,7), false, (111323/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,5, false⟩, [42, 57, 19, 84, 13, 75], ⟨areaIndex (2,5,7), true, (142191/1000000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (2,5,7), true, (142191/1000000)⟩, ⟨areaIndex (0,2,7), false, (111323/200000)⟩, ⟨areaIndex (2,6,8), true, (116781/1000000)⟩, ⟨areaIndex (2,3,6), true, (29251/250000)⟩, ⟨areaIndex (4,5,6), true, (88471/500000)⟩, ⟨areaIndex (3,4,1), false, (721/1000)⟩, ⟨areaIndex (0,3,1), true, (10069/31250)⟩, ⟨areaIndex (0,2,9), true, (27279/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,9, false⟩, [43, 58, 20, 85, 7, 36, 19], ⟨areaIndex (2,7,9), false, (505639/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [41, 16, 69, 4, 95, 7, 84], ⟨areaIndex (0,1,6), true, (121309/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,1, true⟩, [38, 56, 70, 27, 78, 21], ⟨areaIndex (2,1,6), true, (105083/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [39, 56, 70, 3, 97, 15, 86], ⟨areaIndex (0,1,7), true, (177927/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,5, false⟩, [3, 53, 72, 74, 4, 78], ⟨areaIndex (2,5,6), true, (153797/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,5, false⟩, [15, 54, 58, 60, 0, 79], ⟨areaIndex (2,5,7), true, (148511/1000000)⟩⟩, ⟨.polynomial 26, [99, 92, 1], ⟨areaIndex (0,2,5), true, (339797/1000000)⟩⟩, ⟨.polynomial 27, [94, 93, 11], ⟨areaIndex (0,4,5), true, (181471/500000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (0,4,5), true, (181471/500000)⟩, ⟨areaIndex (0,2,5), true, (339797/1000000)⟩, ⟨areaIndex (2,5,7), true, (148511/1000000)⟩, ⟨areaIndex (2,5,6), true, (153797/1000000)⟩, ⟨areaIndex (0,1,7), true, (177927/1000000)⟩, ⟨areaIndex (2,1,6), true, (105083/1000000)⟩, ⟨areaIndex (0,1,6), true, (121309/1000000)⟩, ⟨areaIndex (2,7,9), false, (505639/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 28, [93, 4, 66], ⟨areaIndex (0,5,1), true, (363927/1000000)⟩⟩, ⟨.polynomial 29, [12, 6, 72], ⟨areaIndex (2,3,1), true, (315087/1000000)⟩⟩, ⟨.polynomial 30, [13, 78, 25], ⟨areaIndex (2,3,9), true, (321437/1000000)⟩⟩, ⟨.polynomial 31, [47, 6, 79], ⟨areaIndex (5,6,9), false, (31637/62500)⟩⟩, ⟨.polynomial 32, [9, 82, 64], ⟨areaIndex (2,1,7), true, (291083/1000000)⟩⟩, ⟨.polynomial 4, [89, 81, 8, 32, 49], ⟨areaIndex (2,1,6), true, (108791/1000000)⟩⟩, ⟨.polynomial 5, [8, 82, 88, 84, 13], ⟨areaIndex (2,5,6), true, (154959/1000000)⟩⟩, ⟨.polynomial 6, [5, 79, 94, 80, 47], ⟨areaIndex (2,3,4), true, (12459/125000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (2,3,4), true, (12459/125000)⟩, ⟨areaIndex (2,5,6), true, (154959/1000000)⟩, ⟨areaIndex (2,1,6), true, (108791/1000000)⟩, ⟨areaIndex (2,1,7), true, (291083/1000000)⟩, ⟨areaIndex (5,6,9), false, (31637/62500)⟩, ⟨areaIndex (2,3,9), true, (321437/1000000)⟩, ⟨areaIndex (2,3,1), true, (315087/1000000)⟩, ⟨areaIndex (0,5,1), true, (363927/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 33, [9, 72, 7, 90, 53], ⟨areaIndex (0,5,9), true, (338563/1000000)⟩⟩, ⟨.polynomial 34, [11, 73, 91, 75, 54], ⟨areaIndex (5,7,9), true, (11669/125000)⟩⟩, ⟨.polynomial 35, [3, 0, 92, 73, 6], ⟨areaIndex (2,5,7), true, (78041/500000)⟩⟩, ⟨.polynomial 11, [26, 75, 102, 93, 61], ⟨areaIndex (2,1,9), true, (29253/250000)⟩⟩, ⟨.polynomial 12, [37, 107, 79, 110, 83, 12, 64], ⟨areaIndex (3,5,6), true, (48087/250000)⟩⟩, ⟨.polynomial 36, [7, 106, 91, 12, 8, 107, 69], ⟨areaIndex (1,6,7), true, (102947/1000000)⟩⟩, ⟨.polynomial 37, [92, 5, 89, 108, 90, 107, 70], ⟨areaIndex (6,7,9), true, (95771/1000000)⟩⟩, ⟨.polynomial 13, [89, 3, 85, 12, 88, 97, 61], ⟨areaIndex (3,5,1), true, (56857/125000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (3,5,1), true, (56857/125000)⟩, ⟨areaIndex (6,7,9), true, (95771/1000000)⟩, ⟨areaIndex (1,6,7), true, (102947/1000000)⟩, ⟨areaIndex (3,5,6), true, (48087/250000)⟩, ⟨areaIndex (2,1,9), true, (29253/250000)⟩, ⟨areaIndex (2,5,7), true, (78041/500000)⟩, ⟨areaIndex (5,7,9), true, (11669/125000)⟩, ⟨areaIndex (0,5,9), true, (338563/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 15, [80, 27, 4, 3, 98, 87, 61], ⟨areaIndex (3,6,9), true, (29169/250000)⟩⟩, ⟨.polynomial 38, [18, 75, 16, 92, 119, 7, 62], ⟨areaIndex (0,7,9), true, (84483/500000)⟩⟩, ⟨.polynomial 19, [29, 12, 89], ⟨areaIndex (2,3,1), true, (63759/200000)⟩⟩, ⟨.polynomial 20, [12, 63, 95], ⟨areaIndex (5,6,9), false, (50503/100000)⟩⟩, ⟨.polynomial 21, [9, 64, 10], ⟨areaIndex (2,7,9), false, (100711/200000)⟩⟩, ⟨.polynomial 39, [15, 99, 7], ⟨areaIndex (2,1,7), true, (152369/500000)⟩⟩, ⟨.polynomial 22, [16, 32, 81], ⟨areaIndex (2,1,8), true, (79643/250000)⟩⟩, ⟨.polynomial 40, [101, 99, 8], ⟨areaIndex (2,7,9), true, (281771/1000000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (2,7,9), true, (281771/1000000)⟩, ⟨areaIndex (2,1,8), true, (79643/250000)⟩, ⟨areaIndex (2,1,7), true, (152369/500000)⟩, ⟨areaIndex (2,7,9), false, (100711/200000)⟩, ⟨areaIndex (5,6,9), false, (50503/100000)⟩, ⟨areaIndex (2,3,1), true, (63759/200000)⟩, ⟨areaIndex (0,7,9), true, (84483/500000)⟩, ⟨areaIndex (3,6,9), true, (29169/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 41, [90, 87, 10], ⟨areaIndex (5,1,6), true, (288947/1000000)⟩⟩, ⟨.polynomial 42, [88, 15, 10], ⟨areaIndex (5,6,9), true, (282123/1000000)⟩⟩, ⟨.polynomial 23, [126, 5], ⟨areaIndex (0,2,9), true, (70833/500000)⟩⟩, ⟨.polynomial 24, [26], ⟨areaIndex (0,3,1), true, (363927/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [81, 99, 34, 125, 28, 102, 98], ⟨areaIndex (4,5,6), true, (44789/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [81, 58, 35, 124, 133, 21, 10], ⟨areaIndex (2,3,6), true, (60981/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [82, 59, 36, 125, 129, 115, 7], ⟨areaIndex (2,6,8), true, (120859/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [79, 14, 107, 1, 133, 3, 122], ⟨areaIndex (0,1,6), true, (126461/1000000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (0,1,6), true, (126461/1000000)⟩, ⟨areaIndex (2,6,8), true, (120859/1000000)⟩, ⟨areaIndex (2,3,6), true, (60981/500000)⟩, ⟨areaIndex (4,5,6), true, (44789/250000)⟩, ⟨areaIndex (0,3,1), true, (363927/1000000)⟩, ⟨areaIndex (0,2,9), true, (70833/500000)⟩, ⟨areaIndex (5,6,9), true, (282123/1000000)⟩, ⟨areaIndex (5,1,6), true, (288947/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 5,9, false⟩, [77, 98, 10, 21, 114, 96], ⟨areaIndex (5,7,9), true, (94191/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,1, true⟩, [77, 7, 109, 26, 117, 21], ⟨areaIndex (2,1,6), true, (54897/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [78, 1, 10, 23, 136, 33, 125], ⟨areaIndex (0,1,7), true, (194381/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 2,9, false⟩, [79, 2, 11, 24, 79], ⟨areaIndex (2,7,9), false, (125679/250000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,5, false⟩, [0, 21, 112, 114, 25, 118], ⟨areaIndex (2,5,6), true, (157261/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,5, false⟩, [17, 22, 4, 100, 0, 119], ⟨areaIndex (2,5,7), true, (19641/125000)⟩⟩, ⟨.polynomial 26, [139, 132, 1], ⟨areaIndex (0,2,5), true, (343261/1000000)⟩⟩, ⟨.polynomial 27, [134, 133, 10], ⟨areaIndex (0,4,5), true, (91289/250000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (0,4,5), true, (91289/250000)⟩, ⟨areaIndex (0,2,5), true, (343261/1000000)⟩, ⟨areaIndex (2,5,7), true, (19641/125000)⟩, ⟨areaIndex (2,5,6), true, (157261/1000000)⟩, ⟨areaIndex (2,7,9), false, (125679/250000)⟩, ⟨areaIndex (0,1,7), true, (194381/1000000)⟩, ⟨areaIndex (2,1,6), true, (54897/500000)⟩, ⟨areaIndex (5,7,9), true, (94191/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 28, [133, 5, 106], ⟨areaIndex (0,5,1), true, (380381/1000000)⟩⟩, ⟨.polynomial 43, [134, 23, 8], ⟨areaIndex (0,5,9), true, (356157/1000000)⟩⟩, ⟨.polynomial 29, [12, 8, 113], ⟨areaIndex (2,3,1), true, (81189/250000)⟩⟩, ⟨.polynomial 30, [13, 119, 26], ⟨areaIndex (2,3,9), true, (165819/500000)⟩⟩, ⟨.polynomial 31, [88, 7, 120], ⟨areaIndex (5,6,9), false, (62841/125000)⟩⟩, ⟨.polynomial 1, [89, 7, 12], ⟨areaIndex (2,7,9), false, (50167/100000)⟩⟩, ⟨.polynomial 32, [12, 124, 32], ⟨areaIndex (2,1,7), true, (305741/1000000)⟩⟩, ⟨.polynomial 4, [131, 123, 10, 35, 91], ⟨areaIndex (2,1,6), true, (13769/125000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (2,1,6), true, (13769/125000)⟩, ⟨areaIndex (2,1,7), true, (305741/1000000)⟩, ⟨areaIndex (2,7,9), false, (50167/100000)⟩, ⟨areaIndex (5,6,9), false, (62841/125000)⟩, ⟨areaIndex (2,3,9), true, (165819/500000)⟩, ⟨areaIndex (2,3,1), true, (81189/250000)⟩, ⟨areaIndex (0,5,9), true, (356157/1000000)⟩, ⟨areaIndex (0,5,1), true, (380381/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 5, [10, 124, 130, 126, 2], ⟨areaIndex (2,5,6), true, (78891/500000)⟩⟩, ⟨.polynomial 6, [6, 121, 136, 122, 89], ⟨areaIndex (2,3,4), true, (4039/40000)⟩⟩, ⟨.polynomial 34, [12, 114, 132, 116, 95], ⟨areaIndex (5,7,9), true, (94307/1000000)⟩⟩, ⟨.polynomial 35, [2, 0, 133, 114, 6], ⟨areaIndex (2,5,7), true, (157981/1000000)⟩⟩, ⟨.polynomial 9, [125, 27, 123, 122, 94], ⟨areaIndex (4,1,6), true, (169517/1000000)⟩⟩, ⟨.polynomial 11, [26, 117, 144, 135, 103], ⟨areaIndex (2,1,9), true, (58877/500000)⟩⟩, ⟨.polynomial 12, [38, 149, 29, 152, 125, 14, 106], ⟨areaIndex (3,5,6), true, (197679/1000000)⟩⟩, ⟨.polynomial 36, [7, 148, 133, 14, 8, 149, 111], ⟨areaIndex (1,6,7), true, (107323/1000000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (1,6,7), true, (107323/1000000)⟩, ⟨areaIndex (3,5,6), true, (197679/1000000)⟩, ⟨areaIndex (2,1,9), true, (58877/500000)⟩, ⟨areaIndex (4,1,6), true, (169517/1000000)⟩, ⟨areaIndex (2,5,7), true, (157981/1000000)⟩, ⟨areaIndex (5,7,9), true, (94307/1000000)⟩, ⟨areaIndex (2,3,4), true, (4039/40000)⟩, ⟨areaIndex (2,5,6), true, (78891/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 37, [134, 14, 32, 150, 132, 149, 112], ⟨areaIndex (6,7,9), true, (24629/250000)⟩⟩, ⟨.polynomial 44, [7, 25, 130, 158, 14, 152, 104], ⟨areaIndex (0,3,6), true, (94059/1000000)⟩⟩, ⟨.polynomial 13, [132, 4, 128, 14, 131, 140, 104], ⟨areaIndex (3,5,1), true, (458207/1000000)⟩⟩, ⟨.polynomial 15, [123, 29, 5, 4, 141, 130, 104], ⟨areaIndex (3,6,9), true, (1846/15625)⟩⟩, ⟨.polynomial 38, [21, 118, 19, 36, 162, 9, 105], ⟨areaIndex (0,7,9), true, (176181/1000000)⟩⟩, ⟨.polynomial 19, [31, 13, 132], ⟨areaIndex (2,3,1), true, (162557/500000)⟩⟩, ⟨.polynomial 20, [13, 106, 138], ⟨areaIndex (5,6,9), false, (502207/1000000)⟩⟩, ⟨.polynomial 21, [11, 107, 12], ⟨areaIndex (2,7,9), false, (500701/1000000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (2,7,9), false, (500701/1000000)⟩, ⟨areaIndex (5,6,9), false, (502207/1000000)⟩, ⟨areaIndex (2,3,1), true, (162557/500000)⟩, ⟨areaIndex (0,7,9), true, (176181/1000000)⟩, ⟨areaIndex (3,6,9), true, (1846/15625)⟩, ⟨areaIndex (3,5,1), true, (458207/1000000)⟩, ⟨areaIndex (0,3,6), true, (94059/1000000)⟩, ⟨areaIndex (6,7,9), true, (24629/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 39, [16, 142, 8], ⟨areaIndex (2,1,7), true, (12419/40000)⟩⟩, ⟨.polynomial 22, [17, 34, 124], ⟨areaIndex (2,1,8), true, (324011/1000000)⟩⟩, ⟨.polynomial 40, [144, 142, 9], ⟨areaIndex (2,7,9), true, (71129/250000)⟩⟩, ⟨.polynomial 41, [133, 130, 11], ⟨areaIndex (5,1,6), true, (293323/1000000)⟩⟩, ⟨.polynomial 42, [131, 17, 11], ⟨areaIndex (5,6,9), true, (285823/1000000)⟩⟩, ⟨.polynomial 23, [169, 5], ⟨areaIndex (0,2,9), true, (28489/200000)⟩⟩, ⟨.polynomial 24, [29], ⟨areaIndex (0,3,1), true, (380381/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [124, 142, 39, 13, 31, 145, 141], ⟨areaIndex (4,5,6), true, (179717/1000000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (4,5,6), true, (179717/1000000)⟩, ⟨areaIndex (0,3,1), true, (380381/1000000)⟩, ⟨areaIndex (0,2,9), true, (28489/200000)⟩, ⟨areaIndex (5,6,9), true, (285823/1000000)⟩, ⟨areaIndex (5,1,6), true, (293323/1000000)⟩, ⟨areaIndex (2,7,9), true, (71129/250000)⟩, ⟨areaIndex (2,1,8), true, (324011/1000000)⟩, ⟨areaIndex (2,1,7), true, (12419/40000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [124, 19, 40, 167, 176, 22, 10], ⟨areaIndex (2,3,6), true, (123007/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [125, 20, 41, 168, 172, 158, 7], ⟨areaIndex (2,6,8), true, (121531/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [122, 14, 150, 1, 176, 3, 165], ⟨areaIndex (0,1,6), true, (128493/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,9, false⟩, [120, 141, 10, 23, 157, 139], ⟨areaIndex (5,7,9), true, (94401/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,1, true⟩, [120, 7, 152, 27, 160, 22], ⟨areaIndex (2,1,6), true, (27597/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [121, 1, 10, 25, 179, 36, 168], ⟨areaIndex (0,1,7), true, (100793/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 2,9, false⟩, [122, 2, 11, 26, 122], ⟨areaIndex (2,7,9), false, (500607/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,5, false⟩, [0, 22, 155, 157, 27, 161], ⟨areaIndex (2,5,6), true, (39569/250000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (2,5,6), true, (39569/250000)⟩, ⟨areaIndex (2,7,9), false, (500607/1000000)⟩, ⟨areaIndex (0,1,7), true, (100793/500000)⟩, ⟨areaIndex (2,1,6), true, (27597/250000)⟩, ⟨areaIndex (5,7,9), true, (94401/1000000)⟩, ⟨areaIndex (0,1,6), true, (128493/1000000)⟩, ⟨areaIndex (2,6,8), true, (121531/1000000)⟩, ⟨areaIndex (2,3,6), true, (123007/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(5,9,6), 7, 2,5, false⟩, [17, 23, 4, 143, 0, 162], ⟨areaIndex (2,5,7), true, (39567/250000)⟩⟩, ⟨.polynomial 26, [182, 175, 1], ⟨areaIndex (0,2,5), true, (86069/250000)⟩⟩, ⟨.polynomial 27, [177, 176, 10], ⟨areaIndex (0,4,5), true, (365717/1000000)⟩⟩, ⟨.polynomial 28, [176, 5, 149], ⟨areaIndex (0,5,1), true, (193793/500000)⟩⟩, ⟨.polynomial 43, [177, 23, 8], ⟨areaIndex (0,5,9), true, (181791/500000)⟩⟩, ⟨.polynomial 29, [12, 8, 156], ⟨areaIndex (2,3,1), true, (65279/200000)⟩⟩, ⟨.polynomial 30, [13, 162, 26], ⟨areaIndex (2,3,9), true, (334151/1000000)⟩⟩, ⟨.polynomial 31, [131, 7, 163], ⟨areaIndex (5,6,9), false, (501713/1000000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (5,6,9), false, (501713/1000000)⟩, ⟨areaIndex (2,3,9), true, (334151/1000000)⟩, ⟨areaIndex (2,3,1), true, (65279/200000)⟩, ⟨areaIndex (0,5,9), true, (181791/500000)⟩, ⟨areaIndex (0,5,1), true, (193793/500000)⟩, ⟨areaIndex (0,4,5), true, (365717/1000000)⟩, ⟨areaIndex (0,2,5), true, (86069/250000)⟩, ⟨areaIndex (2,5,7), true, (39567/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 1, [132, 7, 12], ⟨areaIndex (2,7,9), false, (3127/6250)⟩⟩, ⟨.polynomial 32, [12, 167, 33], ⟨areaIndex (2,1,7), true, (310711/1000000)⟩⟩, ⟨.polynomial 4, [174, 166, 10, 36, 134], ⟨areaIndex (2,1,6), true, (55233/500000)⟩⟩, ⟨.polynomial 5, [10, 167, 173, 169, 2], ⟨areaIndex (2,5,6), true, (7921/50000)⟩⟩, ⟨.polynomial 6, [6, 164, 179, 165, 132], ⟨areaIndex (2,3,4), true, (25299/250000)⟩⟩, ⟨.polynomial 34, [12, 157, 175, 159, 138], ⟨areaIndex (5,7,9), true, (94433/1000000)⟩⟩, ⟨.polynomial 35, [2, 0, 176, 157, 6], ⟨areaIndex (2,5,7), true, (158461/1000000)⟩⟩, ⟨.polynomial 9, [168, 27, 166, 165, 137], ⟨areaIndex (4,1,6), true, (42909/250000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (4,1,6), true, (42909/250000)⟩, ⟨areaIndex (2,5,7), true, (158461/1000000)⟩, ⟨areaIndex (5,7,9), true, (94433/1000000)⟩, ⟨areaIndex (2,3,4), true, (25299/250000)⟩, ⟨areaIndex (2,5,6), true, (7921/50000)⟩, ⟨areaIndex (2,1,6), true, (55233/500000)⟩, ⟨areaIndex (2,1,7), true, (310711/1000000)⟩, ⟨areaIndex (2,7,9), false, (3127/6250)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 11, [26, 160, 187, 178, 146], ⟨areaIndex (2,1,9), true, (14733/125000)⟩⟩, ⟨.polynomial 12, [38, 192, 29, 195, 168, 14, 149], ⟨areaIndex (3,5,6), true, (99811/500000)⟩⟩, ⟨.polynomial 36, [7, 191, 176, 14, 8, 192, 154], ⟨areaIndex (1,6,7), true, (109007/1000000)⟩⟩, ⟨.polynomial 37, [177, 14, 32, 193, 175, 192, 155], ⟨areaIndex (6,7,9), true, (99887/1000000)⟩⟩, ⟨.polynomial 44, [7, 25, 173, 201, 14, 195, 147], ⟨areaIndex (0,3,6), true, (94499/1000000)⟩⟩, ⟨.polynomial 13, [175, 4, 171, 14, 174, 183, 147], ⟨areaIndex (3,5,1), true, (459023/1000000)⟩⟩, ⟨.polynomial 15, [166, 29, 5, 4, 184, 173, 147], ⟨areaIndex (3,6,9), true, (59279/500000)⟩⟩, ⟨.polynomial 38, [21, 161, 19, 36, 205, 9, 148], ⟨areaIndex (0,7,9), true, (89997/500000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (0,7,9), true, (89997/500000)⟩, ⟨areaIndex (3,6,9), true, (59279/500000)⟩, ⟨areaIndex (3,5,1), true, (459023/1000000)⟩, ⟨areaIndex (0,3,6), true, (94499/1000000)⟩, ⟨areaIndex (6,7,9), true, (99887/1000000)⟩, ⟨areaIndex (1,6,7), true, (109007/1000000)⟩, ⟨areaIndex (3,5,6), true, (99811/500000)⟩, ⟨areaIndex (2,1,9), true, (14733/125000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 19, [31, 13, 175], ⟨areaIndex (2,3,1), true, (326473/1000000)⟩⟩, ⟨.polynomial 20, [13, 149, 181], ⟨areaIndex (5,6,9), false, (501569/1000000)⟩⟩, ⟨.polynomial 21, [11, 150, 12], ⟨areaIndex (2,7,9), false, (100019/200000)⟩⟩, ⟨.polynomial 39, [16, 185, 8], ⟨areaIndex (2,1,7), true, (312473/1000000)⟩⟩, ⟨.polynomial 22, [17, 34, 167], ⟨areaIndex (2,1,8), true, (324997/1000000)⟩⟩, ⟨.polynomial 40, [187, 185, 9], ⟨areaIndex (2,7,9), true, (285887/1000000)⟩⟩, ⟨.polynomial 41, [176, 173, 11], ⟨areaIndex (5,1,6), true, (295007/1000000)⟩⟩, ⟨.polynomial 42, [174, 17, 11], ⟨areaIndex (5,6,9), true, (7183/25000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (5,6,9), true, (7183/25000)⟩, ⟨areaIndex (5,1,6), true, (295007/1000000)⟩, ⟨areaIndex (2,7,9), true, (285887/1000000)⟩, ⟨areaIndex (2,1,8), true, (324997/1000000)⟩, ⟨areaIndex (2,1,7), true, (312473/1000000)⟩, ⟨areaIndex (2,7,9), false, (100019/200000)⟩, ⟨areaIndex (5,6,9), false, (501569/1000000)⟩, ⟨areaIndex (2,3,1), true, (326473/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 23, [212, 5], ⟨areaIndex (0,2,9), true, (14261/100000)⟩⟩, ⟨.polynomial 24, [29], ⟨areaIndex (0,3,1), true, (193793/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [167, 185, 39, 13, 31, 188, 184], ⟨areaIndex (4,5,6), true, (1799/10000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [167, 19, 40, 210, 219, 22, 10], ⟨areaIndex (2,3,6), true, (61617/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [168, 20, 41, 211, 215, 201, 7], ⟨areaIndex (2,6,8), true, (121653/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [165, 14, 193, 1, 219, 3, 208], ⟨areaIndex (0,1,6), true, (129383/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,9, false⟩, [163, 184, 10, 23, 200, 182], ⟨areaIndex (5,7,9), true, (47227/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,1, true⟩, [163, 7, 195, 27, 203, 22], ⟨areaIndex (2,1,6), true, (110511/1000000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (2,1,6), true, (110511/1000000)⟩, ⟨areaIndex (5,7,9), true, (47227/500000)⟩, ⟨areaIndex (0,1,6), true, (129383/1000000)⟩, ⟨areaIndex (2,6,8), true, (121653/1000000)⟩, ⟨areaIndex (2,3,6), true, (61617/500000)⟩, ⟨areaIndex (4,5,6), true, (1799/10000)⟩, ⟨areaIndex (0,3,1), true, (193793/500000)⟩, ⟨areaIndex (0,2,9), true, (14261/100000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [164, 1, 10, 25, 222, 36, 211], ⟨areaIndex (0,1,7), true, (40969/200000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 2,9, false⟩, [165, 2, 11, 26, 165], ⟨areaIndex (2,7,9), false, (250037/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,5, false⟩, [0, 22, 198, 200, 27, 204], ⟨areaIndex (2,5,6), true, (79267/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,5, false⟩, [17, 23, 4, 186, 0, 205], ⟨areaIndex (2,5,7), true, (79267/500000)⟩⟩, ⟨.polynomial 26, [225, 218, 1], ⟨areaIndex (0,2,5), true, (172267/500000)⟩⟩, ⟨.polynomial 27, [220, 219, 10], ⟨areaIndex (0,4,5), true, (3659/10000)⟩⟩, ⟨.polynomial 28, [219, 5, 192], ⟨areaIndex (0,5,1), true, (78169/200000)⟩⟩, ⟨.polynomial 43, [220, 23, 8], ⟨areaIndex (0,5,9), true, (45931/125000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (0,5,9), true, (45931/125000)⟩, ⟨areaIndex (0,5,1), true, (78169/200000)⟩, ⟨areaIndex (0,4,5), true, (3659/10000)⟩, ⟨areaIndex (0,2,5), true, (172267/500000)⟩, ⟨areaIndex (2,5,7), true, (79267/500000)⟩, ⟨areaIndex (2,5,6), true, (79267/500000)⟩, ⟨areaIndex (2,7,9), false, (250037/500000)⟩, ⟨areaIndex (0,1,7), true, (40969/200000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 29, [12, 8, 199], ⟨areaIndex (2,3,1), true, (65349/200000)⟩⟩, ⟨.polynomial 30, [13, 205, 26], ⟨areaIndex (2,3,9), true, (41849/125000)⟩⟩, ⟨.polynomial 31, [174, 7, 206], ⟨areaIndex (5,6,9), false, (100291/200000)⟩⟩, ⟨.polynomial 1, [175, 7, 12], ⟨areaIndex (2,7,9), false, (500001/1000000)⟩⟩, ⟨.polynomial 32, [12, 210, 33], ⟨areaIndex (2,1,7), true, (156259/500000)⟩⟩, ⟨.polynomial 4, [217, 209, 10, 36, 177], ⟨areaIndex (2,1,6), true, (110529/1000000)⟩⟩, ⟨.polynomial 5, [10, 210, 216, 212, 2], ⟨areaIndex (2,5,6), true, (158571/1000000)⟩⟩, ⟨.polynomial 6, [6, 207, 222, 208, 175], ⟨areaIndex (2,3,4), true, (101243/1000000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (2,3,4), true, (101243/1000000)⟩, ⟨areaIndex (2,5,6), true, (158571/1000000)⟩, ⟨areaIndex (2,1,6), true, (110529/1000000)⟩, ⟨areaIndex (2,1,7), true, (156259/500000)⟩, ⟨areaIndex (2,7,9), false, (500001/1000000)⟩, ⟨areaIndex (5,6,9), false, (100291/200000)⟩, ⟨areaIndex (2,3,9), true, (41849/125000)⟩, ⟨areaIndex (2,3,1), true, (65349/200000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 34, [12, 200, 218, 202, 181], ⟨areaIndex (5,7,9), true, (94463/1000000)⟩⟩, ⟨.polynomial 35, [2, 0, 219, 200, 6], ⟨areaIndex (2,5,7), true, (7929/50000)⟩⟩, ⟨.polynomial 9, [211, 27, 209, 208, 180], ⟨areaIndex (4,1,6), true, (43113/250000)⟩⟩, ⟨.polynomial 11, [26, 203, 230, 221, 189], ⟨areaIndex (2,1,9), true, (117887/1000000)⟩⟩, ⟨.polynomial 12, [38, 235, 29, 238, 211, 14, 192], ⟨areaIndex (3,5,6), true, (200307/1000000)⟩⟩, ⟨.polynomial 36, [7, 234, 219, 14, 8, 235, 197], ⟨areaIndex (1,6,7), true, (54849/500000)⟩⟩, ⟨.polynomial 37, [220, 14, 32, 236, 218, 235, 198], ⟨areaIndex (6,7,9), true, (6287/62500)⟩⟩, ⟨.polynomial 44, [7, 25, 216, 244, 14, 238, 190], ⟨areaIndex (0,3,6), true, (47323/500000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (0,3,6), true, (47323/500000)⟩, ⟨areaIndex (6,7,9), true, (6287/62500)⟩, ⟨areaIndex (1,6,7), true, (54849/500000)⟩, ⟨areaIndex (3,5,6), true, (200307/1000000)⟩, ⟨areaIndex (2,1,9), true, (117887/1000000)⟩, ⟨areaIndex (4,1,6), true, (43113/250000)⟩, ⟨areaIndex (2,5,7), true, (7929/50000)⟩, ⟨areaIndex (5,7,9), true, (94463/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 13, [218, 4, 214, 14, 217, 226, 190], ⟨areaIndex (3,5,1), true, (45923/100000)⟩⟩, ⟨.polynomial 15, [209, 29, 5, 4, 227, 216, 190], ⟨areaIndex (3,6,9), true, (23737/200000)⟩⟩, ⟨.polynomial 38, [21, 204, 19, 36, 248, 9, 191], ⟨areaIndex (0,7,9), true, (181769/1000000)⟩⟩, ⟨.polynomial 19, [31, 13, 218], ⟨areaIndex (2,3,1), true, (326763/1000000)⟩⟩, ⟨.polynomial 20, [13, 192, 224], ⟨areaIndex (5,6,9), false, (250709/500000)⟩⟩, ⟨.polynomial 21, [11, 193, 12], ⟨areaIndex (2,7,9), false, (249973/500000)⟩⟩, ⟨.polynomial 39, [16, 228, 8], ⟨areaIndex (2,1,7), true, (313227/1000000)⟩⟩, ⟨.polynomial 22, [17, 34, 210], ⟨areaIndex (2,1,8), true, (162591/500000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (2,1,8), true, (162591/500000)⟩, ⟨areaIndex (2,1,7), true, (313227/1000000)⟩, ⟨areaIndex (2,7,9), false, (249973/500000)⟩, ⟨areaIndex (5,6,9), false, (250709/500000)⟩, ⟨areaIndex (2,3,1), true, (326763/1000000)⟩, ⟨areaIndex (0,7,9), true, (181769/1000000)⟩, ⟨areaIndex (3,6,9), true, (23737/200000)⟩, ⟨areaIndex (3,5,1), true, (45923/100000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 40, [230, 228, 9], ⟨areaIndex (2,7,9), true, (4478/15625)⟩⟩, ⟨.polynomial 41, [219, 216, 11], ⟨areaIndex (5,1,6), true, (147849/500000)⟩⟩, ⟨.polynomial 42, [217, 17, 11], ⟨areaIndex (5,6,9), true, (57611/200000)⟩⟩, ⟨.polynomial 23, [255, 5], ⟨areaIndex (0,2,9), true, (142651/1000000)⟩⟩, ⟨.polynomial 24, [29], ⟨areaIndex (0,3,1), true, (78169/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [210, 228, 39, 13, 31, 231, 227], ⟨areaIndex (4,5,6), true, (4499/25000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [210, 19, 40, 253, 262, 22, 10], ⟨areaIndex (2,3,6), true, (123287/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [211, 20, 41, 254, 258, 244, 7], ⟨areaIndex (2,6,8), true, (30419/250000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (2,6,8), true, (30419/250000)⟩, ⟨areaIndex (2,3,6), true, (123287/1000000)⟩, ⟨areaIndex (4,5,6), true, (4499/25000)⟩, ⟨areaIndex (0,3,1), true, (78169/200000)⟩, ⟨areaIndex (0,2,9), true, (142651/1000000)⟩, ⟨areaIndex (5,6,9), true, (57611/200000)⟩, ⟨areaIndex (5,1,6), true, (147849/500000)⟩, ⟨areaIndex (2,7,9), true, (4478/15625)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [208, 14, 236, 1, 262, 3, 251], ⟨areaIndex (0,1,6), true, (64893/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,9, false⟩, [206, 227, 10, 23, 243, 225], ⟨areaIndex (5,7,9), true, (23617/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,1, true⟩, [206, 7, 238, 27, 246, 22], ⟨areaIndex (2,1,6), true, (5527/50000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [207, 1, 10, 25, 265, 36, 254], ⟨areaIndex (0,1,7), true, (206361/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 2,9, false⟩, [208, 2, 11, 26, 208], ⟨areaIndex (2,7,9), false, (499941/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,5, false⟩, [0, 22, 241, 243, 27, 247], ⟨areaIndex (2,5,6), true, (79299/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,5, false⟩, [17, 23, 4, 229, 0, 248], ⟨areaIndex (2,5,7), true, (158599/1000000)⟩⟩, ⟨.polynomial 26, [268, 261, 1], ⟨areaIndex (0,2,5), true, (172299/500000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (0,2,5), true, (172299/500000)⟩, ⟨areaIndex (2,5,7), true, (158599/1000000)⟩, ⟨areaIndex (2,5,6), true, (79299/500000)⟩, ⟨areaIndex (2,7,9), false, (499941/1000000)⟩, ⟨areaIndex (0,1,7), true, (206361/1000000)⟩, ⟨areaIndex (2,1,6), true, (5527/50000)⟩, ⟨areaIndex (5,7,9), true, (23617/250000)⟩, ⟨areaIndex (0,1,6), true, (64893/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 27, [263, 262, 10], ⟨areaIndex (0,4,5), true, (9149/25000)⟩⟩, ⟨.polynomial 28, [262, 5, 235], ⟨areaIndex (0,5,1), true, (392361/1000000)⟩⟩, ⟨.polynomial 43, [263, 23, 8], ⟨areaIndex (0,5,9), true, (369237/1000000)⟩⟩, ⟨.polynomial 29, [12, 8, 242], ⟨areaIndex (2,3,1), true, (326827/1000000)⟩⟩, ⟨.polynomial 30, [13, 248, 26], ⟨areaIndex (2,3,9), true, (83743/250000)⟩⟩, ⟨.polynomial 31, [217, 7, 249], ⟨areaIndex (5,6,9), false, (501391/1000000)⟩⟩, ⟨.polynomial 1, [218, 7, 12], ⟨areaIndex (2,7,9), false, (249961/500000)⟩⟩, ⟨.polynomial 32, [12, 253, 33], ⟨areaIndex (2,1,7), true, (156619/500000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (2,1,7), true, (156619/500000)⟩, ⟨areaIndex (2,7,9), false, (249961/500000)⟩, ⟨areaIndex (5,6,9), false, (501391/1000000)⟩, ⟨areaIndex (2,3,9), true, (83743/250000)⟩, ⟨areaIndex (2,3,1), true, (326827/1000000)⟩, ⟨areaIndex (0,5,9), true, (369237/1000000)⟩, ⟨areaIndex (0,5,1), true, (392361/1000000)⟩, ⟨areaIndex (0,4,5), true, (9149/25000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 4, [260, 252, 10, 36, 220], ⟨areaIndex (2,1,6), true, (6909/62500)⟩⟩, ⟨.polynomial 5, [10, 253, 259, 255, 2], ⟨areaIndex (2,5,6), true, (9913/62500)⟩⟩, ⟨.polynomial 6, [6, 250, 265, 251, 218], ⟨areaIndex (2,3,4), true, (50627/500000)⟩⟩, ⟨.polynomial 34, [12, 243, 261, 245, 224], ⟨areaIndex (5,7,9), true, (9447/100000)⟩⟩, ⟨.polynomial 35, [2, 0, 262, 243, 6], ⟨areaIndex (2,5,7), true, (15861/100000)⟩⟩, ⟨.polynomial 9, [254, 27, 252, 251, 223], ⟨areaIndex (4,1,6), true, (86393/500000)⟩⟩, ⟨.polynomial 11, [26, 246, 273, 264, 232], ⟨areaIndex (2,1,9), true, (117893/1000000)⟩⟩, ⟨.polynomial 12, [38, 278, 29, 281, 254, 14, 235], ⟨areaIndex (3,5,6), true, (20057/100000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (3,5,6), true, (20057/100000)⟩, ⟨areaIndex (2,1,9), true, (117893/1000000)⟩, ⟨areaIndex (4,1,6), true, (86393/500000)⟩, ⟨areaIndex (2,5,7), true, (15861/100000)⟩, ⟨areaIndex (5,7,9), true, (9447/100000)⟩, ⟨areaIndex (2,3,4), true, (50627/500000)⟩, ⟨areaIndex (2,5,6), true, (9913/62500)⟩, ⟨areaIndex (2,1,6), true, (6909/62500)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 36, [7, 277, 262, 14, 8, 278, 240], ⟨areaIndex (1,6,7), true, (110001/1000000)⟩⟩, ⟨.polynomial 37, [263, 14, 32, 279, 261, 278, 241], ⟨areaIndex (6,7,9), true, (100929/1000000)⟩⟩, ⟨.polynomial 44, [7, 25, 259, 287, 14, 281, 233], ⟨areaIndex (0,3,6), true, (94703/1000000)⟩⟩, ⟨.polynomial 13, [261, 4, 257, 14, 260, 269, 233], ⟨areaIndex (3,5,1), true, (57411/125000)⟩⟩, ⟨.polynomial 15, [252, 29, 5, 4, 270, 259, 233], ⟨areaIndex (3,6,9), true, (118729/1000000)⟩⟩, ⟨.polynomial 38, [21, 247, 19, 36, 291, 9, 234], ⟨areaIndex (0,7,9), true, (91311/500000)⟩⟩, ⟨.polynomial 19, [31, 13, 261], ⟨areaIndex (2,3,1), true, (326831/1000000)⟩⟩, ⟨.polynomial 20, [13, 235, 267], ⟨areaIndex (5,6,9), false, (501381/1000000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (5,6,9), false, (501381/1000000)⟩, ⟨areaIndex (2,3,1), true, (326831/1000000)⟩, ⟨areaIndex (0,7,9), true, (91311/500000)⟩, ⟨areaIndex (3,6,9), true, (118729/1000000)⟩, ⟨areaIndex (3,5,1), true, (57411/125000)⟩, ⟨areaIndex (0,3,6), true, (94703/1000000)⟩, ⟨areaIndex (6,7,9), true, (100929/1000000)⟩, ⟨areaIndex (1,6,7), true, (110001/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 21, [11, 236, 12], ⟨areaIndex (2,7,9), false, (499909/1000000)⟩⟩, ⟨.polynomial 39, [16, 271, 8], ⟨areaIndex (2,1,7), true, (62709/200000)⟩⟩, ⟨.polynomial 22, [17, 34, 253], ⟨areaIndex (2,1,8), true, (16261/50000)⟩⟩, ⟨.polynomial 40, [273, 271, 9], ⟨areaIndex (2,7,9), true, (286929/1000000)⟩⟩, ⟨.polynomial 41, [262, 259, 11], ⟨areaIndex (5,1,6), true, (296001/1000000)⟩⟩, ⟨.polynomial 42, [260, 17, 11], ⟨areaIndex (5,6,9), true, (288399/1000000)⟩⟩, ⟨.polynomial 23, [298, 5], ⟨areaIndex (0,2,9), true, (142661/1000000)⟩⟩, ⟨.polynomial 24, [29], ⟨areaIndex (0,3,1), true, (392361/1000000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (0,3,1), true, (392361/1000000)⟩, ⟨areaIndex (0,2,9), true, (142661/1000000)⟩, ⟨areaIndex (5,6,9), true, (288399/1000000)⟩, ⟨areaIndex (5,1,6), true, (296001/1000000)⟩, ⟨areaIndex (2,7,9), true, (286929/1000000)⟩, ⟨areaIndex (2,1,8), true, (16261/50000)⟩, ⟨areaIndex (2,1,7), true, (62709/200000)⟩, ⟨areaIndex (2,7,9), false, (499909/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [209, 278, 290, 301, 291, 17, 258], ⟨areaIndex (1,6,9), true, (97159/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [254, 272, 40, 14, 32, 275, 271], ⟨areaIndex (4,5,6), true, (89991/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [254, 20, 41, 297, 306, 23, 11], ⟨areaIndex (2,3,6), true, (61651/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [255, 21, 42, 298, 302, 288, 8], ⟨areaIndex (2,6,8), true, (121681/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [252, 15, 280, 1, 306, 4, 295], ⟨areaIndex (0,1,6), true, (129973/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,9, false⟩, [250, 271, 11, 24, 287, 269], ⟨areaIndex (5,7,9), true, (94471/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,1, true⟩, [250, 8, 282, 28, 290, 23], ⟨areaIndex (2,1,6), true, (110547/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [251, 1, 11, 26, 309, 37, 298], ⟨areaIndex (0,1,7), true, (6471/31250)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (0,1,7), true, (6471/31250)⟩, ⟨areaIndex (2,1,6), true, (110547/1000000)⟩, ⟨areaIndex (5,7,9), true, (94471/1000000)⟩, ⟨areaIndex (0,1,6), true, (129973/1000000)⟩, ⟨areaIndex (2,6,8), true, (121681/1000000)⟩, ⟨areaIndex (2,3,6), true, (61651/500000)⟩, ⟨areaIndex (4,5,6), true, (89991/500000)⟩, ⟨areaIndex (1,6,9), true, (97159/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(2,5,9), 7, 2,9, false⟩, [252, 2, 12, 27, 252], ⟨areaIndex (2,7,9), false, (124977/250000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,5, false⟩, [0, 23, 285, 287, 28, 291], ⟨areaIndex (2,5,6), true, (79307/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,5, false⟩, [18, 24, 4, 273, 0, 292], ⟨areaIndex (2,5,7), true, (79307/500000)⟩⟩, ⟨.polynomial 26, [312, 305, 1], ⟨areaIndex (0,2,5), true, (172307/500000)⟩⟩, ⟨.polynomial 27, [307, 306, 10], ⟨areaIndex (0,4,5), true, (182991/500000)⟩⟩, ⟨.polynomial 28, [306, 5, 279], ⟨areaIndex (0,5,1), true, (24567/62500)⟩⟩, ⟨.polynomial 43, [307, 24, 8], ⟨areaIndex (0,5,9), true, (370093/1000000)⟩⟩, ⟨.polynomial 29, [12, 8, 286], ⟨areaIndex (2,3,1), true, (326849/1000000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (2,3,1), true, (326849/1000000)⟩, ⟨areaIndex (0,5,9), true, (370093/1000000)⟩, ⟨areaIndex (0,5,1), true, (24567/62500)⟩, ⟨areaIndex (0,4,5), true, (182991/500000)⟩, ⟨areaIndex (0,2,5), true, (172307/500000)⟩, ⟨areaIndex (2,5,7), true, (79307/500000)⟩, ⟨areaIndex (2,5,6), true, (79307/500000)⟩, ⟨areaIndex (2,7,9), false, (124977/250000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 30, [13, 292, 27], ⟨areaIndex (2,3,9), true, (335031/1000000)⟩⟩, ⟨.polynomial 31, [261, 7, 293], ⟨areaIndex (5,6,9), false, (4011/8000)⟩⟩, ⟨.polynomial 1, [262, 7, 12], ⟨areaIndex (2,7,9), false, (7811/15625)⟩⟩, ⟨.polynomial 32, [12, 297, 34], ⟨areaIndex (2,1,7), true, (78387/250000)⟩⟩, ⟨.polynomial 4, [304, 296, 10, 37, 264], ⟨areaIndex (2,1,6), true, (27637/250000)⟩⟩, ⟨.polynomial 5, [10, 297, 303, 299, 2], ⟨areaIndex (2,5,6), true, (19827/125000)⟩⟩, ⟨.polynomial 6, [6, 294, 309, 295, 262], ⟨areaIndex (2,3,4), true, (101257/1000000)⟩⟩, ⟨.polynomial 35, [1, 17, 305, 286, 5], ⟨areaIndex (2,5,7), true, (158617/1000000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (2,5,7), true, (158617/1000000)⟩, ⟨areaIndex (2,3,4), true, (101257/1000000)⟩, ⟨areaIndex (2,5,6), true, (19827/125000)⟩, ⟨areaIndex (2,1,6), true, (27637/250000)⟩, ⟨areaIndex (2,1,7), true, (78387/250000)⟩, ⟨areaIndex (2,7,9), false, (7811/15625)⟩, ⟨areaIndex (5,6,9), false, (4011/8000)⟩, ⟨areaIndex (2,3,9), true, (335031/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 9, [297, 27, 295, 294, 266], ⟨areaIndex (4,1,6), true, (172933/1000000)⟩⟩, ⟨.polynomial 11, [26, 289, 316, 307, 275], ⟨areaIndex (2,1,9), true, (23579/200000)⟩⟩, ⟨.polynomial 12, [38, 321, 29, 324, 297, 13, 278], ⟨areaIndex (3,5,6), true, (200681/1000000)⟩⟩, ⟨.polynomial 36, [6, 320, 305, 13, 7, 321, 283], ⟨areaIndex (1,6,7), true, (5507/50000)⟩⟩, ⟨.polynomial 37, [306, 13, 32, 322, 304, 321, 284], ⟨areaIndex (6,7,9), true, (101089/1000000)⟩⟩, ⟨.polynomial 44, [6, 24, 302, 330, 13, 324, 276], ⟨areaIndex (0,3,6), true, (94727/1000000)⟩⟩, ⟨.polynomial 13, [304, 4, 300, 13, 303, 312, 276], ⟨areaIndex (3,5,1), true, (459307/1000000)⟩⟩, ⟨.polynomial 15, [295, 28, 5, 4, 313, 302, 276], ⟨areaIndex (3,6,9), true, (118747/1000000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (3,6,9), true, (118747/1000000)⟩, ⟨areaIndex (3,5,1), true, (459307/1000000)⟩, ⟨areaIndex (0,3,6), true, (94727/1000000)⟩, ⟨areaIndex (6,7,9), true, (101089/1000000)⟩, ⟨areaIndex (1,6,7), true, (5507/50000)⟩, ⟨areaIndex (3,5,6), true, (200681/1000000)⟩, ⟨areaIndex (2,1,9), true, (23579/200000)⟩, ⟨areaIndex (4,1,6), true, (172933/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 38, [20, 290, 18, 36, 334, 26, 277], ⟨areaIndex (0,7,9), true, (7321/40000)⟩⟩, ⟨.polynomial 19, [30, 12, 304], ⟨areaIndex (2,3,1), true, (6537/20000)⟩⟩, ⟨.polynomial 20, [12, 278, 310], ⟨areaIndex (5,6,9), false, (501373/1000000)⟩⟩, ⟨.polynomial 39, [14, 313, 7], ⟨areaIndex (2,1,7), true, (39211/125000)⟩⟩, ⟨.polynomial 22, [15, 32, 295], ⟨areaIndex (2,1,8), true, (325229/1000000)⟩⟩, ⟨.polynomial 40, [315, 313, 8], ⟨areaIndex (2,7,9), true, (287089/1000000)⟩⟩, ⟨.polynomial 41, [304, 301, 10], ⟨areaIndex (5,1,6), true, (14807/50000)⟩⟩, ⟨.polynomial 24, [25], ⟨areaIndex (0,3,1), true, (24567/62500)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (0,3,1), true, (24567/62500)⟩, ⟨areaIndex (5,1,6), true, (14807/50000)⟩, ⟨areaIndex (2,7,9), true, (287089/1000000)⟩, ⟨areaIndex (2,1,8), true, (325229/1000000)⟩, ⟨areaIndex (2,1,7), true, (39211/125000)⟩, ⟨areaIndex (5,6,9), false, (501373/1000000)⟩, ⟨areaIndex (2,3,1), true, (6537/20000)⟩, ⟨areaIndex (0,7,9), true, (7321/40000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [293, 311, 35, 10, 27, 314, 310], ⟨areaIndex (4,5,6), true, (179991/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [293, 16, 36, 336, 345, 18, 7], ⟨areaIndex (2,3,6), true, (123307/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [294, 17, 37, 337, 341, 327, 5], ⟨areaIndex (2,6,8), true, (60841/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [291, 11, 319, 1, 345, 3, 334], ⟨areaIndex (0,1,6), true, (130061/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,9, false⟩, [289, 310, 8, 20, 326, 308], ⟨areaIndex (5,7,9), true, (11809/125000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [289, 0, 7, 21, 347, 31, 336], ⟨areaIndex (0,1,7), true, (207407/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 2,9, false⟩, [290, 1, 8, 22, 290], ⟨areaIndex (2,7,9), false, (4999/10000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,5, false⟩, [0, 18, 323, 325, 23, 329], ⟨areaIndex (2,5,6), true, (79309/500000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (2,5,6), true, (79309/500000)⟩, ⟨areaIndex (2,7,9), false, (4999/10000)⟩, ⟨areaIndex (0,1,7), true, (207407/1000000)⟩, ⟨areaIndex (5,7,9), true, (11809/125000)⟩, ⟨areaIndex (0,1,6), true, (130061/1000000)⟩, ⟨areaIndex (2,6,8), true, (60841/500000)⟩, ⟨areaIndex (2,3,6), true, (123307/1000000)⟩, ⟨areaIndex (4,5,6), true, (179991/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(5,9,6), 7, 2,5, false⟩, [13, 19, 3, 311, 0, 330], ⟨areaIndex (2,5,7), true, (79309/500000)⟩⟩, ⟨.polynomial 26, [350, 343, 1], ⟨areaIndex (0,2,5), true, (172309/500000)⟩⟩, ⟨.polynomial 27, [345, 344, 9], ⟨areaIndex (0,4,5), true, (365991/1000000)⟩⟩, ⟨.polynomial 28, [344, 5, 317], ⟨areaIndex (0,5,1), true, (393407/1000000)⟩⟩, ⟨.polynomial 43, [345, 19, 7], ⟨areaIndex (0,5,9), true, (370497/1000000)⟩⟩, ⟨.polynomial 29, [11, 32, 324], ⟨areaIndex (2,3,1), true, (65371/200000)⟩⟩, ⟨.polynomial 30, [12, 330, 22], ⟨areaIndex (2,3,9), true, (167527/500000)⟩⟩, ⟨.polynomial 31, [299, 7, 331], ⟨areaIndex (5,6,9), false, (501371/1000000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (5,6,9), false, (501371/1000000)⟩, ⟨areaIndex (2,3,9), true, (167527/500000)⟩, ⟨areaIndex (2,3,1), true, (65371/200000)⟩, ⟨areaIndex (0,5,9), true, (370497/1000000)⟩, ⟨areaIndex (0,5,1), true, (393407/1000000)⟩, ⟨areaIndex (0,4,5), true, (365991/1000000)⟩, ⟨areaIndex (0,2,5), true, (172309/500000)⟩, ⟨areaIndex (2,5,7), true, (79309/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 45, [35, 13, 315], ⟨areaIndex (2,1,8), true, (32523/100000)⟩⟩, ⟨.polynomial 4, [341, 333, 9, 31, 301], ⟨areaIndex (2,1,6), true, (110549/1000000)⟩⟩, ⟨.polynomial 6, [4, 330, 345, 331, 298], ⟨areaIndex (2,3,4), true, (50629/500000)⟩⟩, ⟨.polynomial 9, [332, 20, 330, 329, 301], ⟨areaIndex (4,1,6), true, (173/1000)⟩⟩, ⟨.polynomial 12, [29, 355, 21, 358, 331, 9, 312], ⟨areaIndex (3,5,6), true, (200731/1000000)⟩⟩, ⟨.polynomial 36, [3, 354, 339, 9, 25, 355, 317], ⟨areaIndex (1,6,7), true, (27551/250000)⟩⟩, ⟨.polynomial 37, [340, 9, 24, 356, 338, 355, 318], ⟨areaIndex (6,7,9), true, (20233/200000)⟩⟩, ⟨.polynomial 44, [4, 19, 336, 364, 9, 358, 310], ⟨areaIndex (0,3,6), true, (47369/500000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (0,3,6), true, (47369/500000)⟩, ⟨areaIndex (6,7,9), true, (20233/200000)⟩, ⟨areaIndex (1,6,7), true, (27551/250000)⟩, ⟨areaIndex (3,5,6), true, (200731/1000000)⟩, ⟨areaIndex (4,1,6), true, (173/1000)⟩, ⟨areaIndex (2,3,4), true, (50629/500000)⟩, ⟨areaIndex (2,1,6), true, (110549/1000000)⟩, ⟨areaIndex (2,1,8), true, (32523/100000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 13, [338, 38, 334, 9, 337, 346, 310], ⟨areaIndex (3,5,1), true, (91863/200000)⟩⟩, ⟨.polynomial 46, [349, 337, 330, 6, 8, 339, 278], ⟨areaIndex (2,5,8), true, (184411/1000000)⟩⟩, ⟨.polynomial 15, [330, 24, 40, 5, 348, 337, 311], ⟨areaIndex (3,6,9), true, (23751/200000)⟩⟩, ⟨.polynomial 38, [17, 325, 15, 29, 369, 22, 312], ⟨areaIndex (0,7,9), true, (36643/200000)⟩⟩, ⟨.polynomial 47, [361, 0, 23], ⟨areaIndex (0,5,9), true, (370687/1000000)⟩⟩, ⟨.polynomial 19, [27, 11, 340], ⟨areaIndex (2,3,1), true, (40857/125000)⟩⟩, ⟨.polynomial 39, [12, 348, 8], ⟨areaIndex (2,1,7), true, (313753/1000000)⟩⟩, ⟨.polynomial 40, [349, 347, 8], ⟨areaIndex (2,7,9), true, (57433/200000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (2,7,9), true, (57433/200000)⟩, ⟨areaIndex (2,1,7), true, (313753/1000000)⟩, ⟨areaIndex (2,3,1), true, (40857/125000)⟩, ⟨areaIndex (0,5,9), true, (370687/1000000)⟩, ⟨areaIndex (0,7,9), true, (36643/200000)⟩, ⟨areaIndex (3,6,9), true, (23751/200000)⟩, ⟨areaIndex (2,5,8), true, (184411/1000000)⟩, ⟨areaIndex (3,5,1), true, (91863/200000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 41, [338, 335, 10], ⟨areaIndex (5,1,6), true, (74051/250000)⟩⟩, ⟨.polynomial 24, [21], ⟨areaIndex (0,3,1), true, (393407/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [327, 345, 30, 10, 23, 348, 344], ⟨areaIndex (4,5,6), true, (35999/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [327, 15, 31, 370, 379, 16, 5], ⟨areaIndex (2,3,6), true, (123309/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [324, 9, 352, 0, 378, 2, 367], ⟨areaIndex (0,1,6), true, (65051/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [321, 32, 5, 28, 379, 25, 368], ⟨areaIndex (0,1,7), true, (41513/200000)⟩⟩, ⟨.polynomial 27, [373, 372, 3], ⟨areaIndex (0,4,5), true, (73199/200000)⟩⟩, ⟨.polynomial 28, [372, 1, 345], ⟨areaIndex (0,5,1), true, (78713/200000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (0,5,1), true, (78713/200000)⟩, ⟨areaIndex (0,4,5), true, (73199/200000)⟩, ⟨areaIndex (0,1,7), true, (41513/200000)⟩, ⟨areaIndex (0,1,6), true, (65051/500000)⟩, ⟨areaIndex (2,3,6), true, (123309/1000000)⟩, ⟨areaIndex (4,5,6), true, (35999/200000)⟩, ⟨areaIndex (0,3,1), true, (393407/1000000)⟩, ⟨areaIndex (5,1,6), true, (74051/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 29, [4, 22, 351], ⟨areaIndex (2,3,1), true, (163429/500000)⟩⟩, ⟨.polynomial 30, [5, 357, 14], ⟨areaIndex (2,3,9), true, (41883/125000)⟩⟩, ⟨.polynomial 9, [355, 9, 353, 352, 324], ⟨areaIndex (4,1,6), true, (173031/1000000)⟩⟩, ⟨.polynomial 12, [18, 378, 10, 381, 354, 4, 335], ⟨areaIndex (3,5,6), true, (100377/500000)⟩⟩, ⟨.polynomial 36, [26, 377, 362, 4, 13, 378, 340], ⟨areaIndex (1,6,7), true, (55117/500000)⟩⟩, ⟨.polynomial 37, [363, 16, 13, 379, 361, 378, 341], ⟨areaIndex (6,7,9), true, (101201/1000000)⟩⟩, ⟨.polynomial 44, [27, 9, 359, 387, 5, 381, 333], ⟨areaIndex (0,3,6), true, (11843/125000)⟩⟩, ⟨.polynomial 13, [361, 61, 357, 5, 360, 369, 333], ⟨areaIndex (3,5,1), true, (229659/500000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (3,5,1), true, (229659/500000)⟩, ⟨areaIndex (0,3,6), true, (11843/125000)⟩, ⟨areaIndex (6,7,9), true, (101201/1000000)⟩, ⟨areaIndex (1,6,7), true, (55117/500000)⟩, ⟨areaIndex (3,5,6), true, (100377/500000)⟩, ⟨areaIndex (4,1,6), true, (173031/1000000)⟩, ⟨areaIndex (2,3,9), true, (41883/125000)⟩, ⟨areaIndex (2,3,1), true, (163429/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 15, [352, 12, 62, 4, 370, 359, 333], ⟨areaIndex (3,6,9), true, (59379/500000)⟩⟩, ⟨.polynomial 38, [39, 347, 9, 17, 391, 44, 334], ⟨areaIndex (0,7,9), true, (36661/200000)⟩⟩, ⟨.polynomial 47, [383, 0, 45], ⟨areaIndex (0,5,9), true, (370777/1000000)⟩⟩, ⟨.polynomial 39, [33, 369, 6], ⟨areaIndex (2,1,7), true, (313783/1000000)⟩⟩, ⟨.polynomial 40, [370, 368, 6], ⟨areaIndex (2,7,9), true, (287201/1000000)⟩⟩, ⟨.polynomial 41, [359, 356, 8], ⟨areaIndex (5,1,6), true, (148117/500000)⟩⟩, ⟨.polynomial 42, [357, 49, 8], ⟨areaIndex (5,6,9), true, (288673/1000000)⟩⟩, ⟨.polynomial 24, [15], ⟨areaIndex (0,3,1), true, (78713/200000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (0,3,1), true, (78713/200000)⟩, ⟨areaIndex (5,6,9), true, (288673/1000000)⟩, ⟨areaIndex (5,1,6), true, (148117/500000)⟩, ⟨areaIndex (2,7,9), true, (287201/1000000)⟩, ⟨areaIndex (2,1,7), true, (313783/1000000)⟩, ⟨areaIndex (0,5,9), true, (370777/1000000)⟩, ⟨areaIndex (0,7,9), true, (36661/200000)⟩, ⟨areaIndex (3,6,9), true, (59379/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [349, 367, 19, 9, 17, 370, 366], ⟨areaIndex (4,5,6), true, (179997/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [349, 14, 20, 392, 401, 38, 16], ⟨areaIndex (2,3,6), true, (12331/100000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [346, 9, 374, 0, 400, 2, 389], ⟨areaIndex (0,1,6), true, (65061/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [343, 54, 6, 50, 401, 19, 390], ⟨areaIndex (0,1,7), true, (5191/25000)⟩⟩, ⟨.polynomial 27, [395, 394, 3], ⟨areaIndex (0,4,5), true, (365997/1000000)⟩⟩, ⟨.polynomial 28, [394, 1, 367], ⟨areaIndex (0,5,1), true, (9841/25000)⟩⟩, ⟨.polynomial 29, [4, 44, 373], ⟨areaIndex (2,3,1), true, (326859/1000000)⟩⟩, ⟨.polynomial 48, [0, 37, 390, 387, 346], ⟨areaIndex (2,3,5), true, (18589/125000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (2,3,5), true, (18589/125000)⟩, ⟨areaIndex (2,3,1), true, (326859/1000000)⟩, ⟨areaIndex (0,5,1), true, (9841/25000)⟩, ⟨areaIndex (0,4,5), true, (365997/1000000)⟩, ⟨areaIndex (0,1,7), true, (5191/25000)⟩, ⟨areaIndex (0,1,6), true, (65061/500000)⟩, ⟨areaIndex (2,3,6), true, (12331/100000)⟩, ⟨areaIndex (4,5,6), true, (179997/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 12, [16, 399, 10, 402, 375, 3, 356], ⟨areaIndex (3,5,6), true, (40153/200000)⟩⟩, ⟨.polynomial 36, [47, 398, 383, 3, 13, 399, 361], ⟨areaIndex (1,6,7), true, (13781/125000)⟩⟩, ⟨.polynomial 37, [384, 15, 13, 400, 382, 399, 362], ⟨areaIndex (6,7,9), true, (50609/500000)⟩⟩, ⟨.polynomial 49, [371, 408, 81, 401, 389, 8, 352], ⟨areaIndex (0,6,9), true, (130959/1000000)⟩⟩, ⟨.polynomial 15, [372, 10, 82, 3, 390, 379, 353], ⟨areaIndex (3,6,9), true, (2969/25000)⟩⟩, ⟨.polynomial 50, [383, 108, 379, 0, 382, 14, 351], ⟨areaIndex (4,6,9), true, (7651/40000)⟩⟩, ⟨.polynomial 38, [60, 368, 8, 17, 412, 65, 355], ⟨areaIndex (0,7,9), true, (183347/1000000)⟩⟩, ⟨.polynomial 51, [406, 3, 1], ⟨areaIndex (0,4,9), true, (207617/500000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (0,4,9), true, (207617/500000)⟩, ⟨areaIndex (0,7,9), true, (183347/1000000)⟩, ⟨areaIndex (4,6,9), true, (7651/40000)⟩, ⟨areaIndex (3,6,9), true, (2969/25000)⟩, ⟨areaIndex (0,6,9), true, (130959/1000000)⟩, ⟨areaIndex (6,7,9), true, (50609/500000)⟩, ⟨areaIndex (1,6,7), true, (13781/125000)⟩, ⟨areaIndex (3,5,6), true, (40153/200000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 47, [405, 1, 67], ⟨areaIndex (0,5,9), true, (370819/1000000)⟩⟩, ⟨.polynomial 52, [15, 389, 4], ⟨areaIndex (2,3,9), true, (33507/100000)⟩⟩, ⟨.polynomial 39, [56, 392, 8], ⟨areaIndex (2,1,7), true, (313797/1000000)⟩⟩, ⟨.polynomial 40, [393, 391, 8], ⟨areaIndex (2,7,9), true, (143609/500000)⟩⟩, ⟨.polynomial 42, [379, 60, 9], ⟨areaIndex (5,7,9), false, (307153/1000000)⟩⟩, ⟨.polynomial 42, [380, 72, 10], ⟨areaIndex (5,6,9), true, (28869/100000)⟩⟩, ⟨.polynomial 24, [16], ⟨areaIndex (0,3,1), true, (9841/25000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [367, 10, 395, 21, 421, 0, 410], ⟨areaIndex (0,1,6), true, (130131/1000000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (0,1,6), true, (130131/1000000)⟩, ⟨areaIndex (0,3,1), true, (9841/25000)⟩, ⟨areaIndex (5,6,9), true, (28869/100000)⟩, ⟨areaIndex (5,7,9), false, (307153/1000000)⟩, ⟨areaIndex (2,7,9), true, (143609/500000)⟩, ⟨areaIndex (2,1,7), true, (313797/1000000)⟩, ⟨areaIndex (2,3,9), true, (33507/100000)⟩, ⟨areaIndex (0,5,9), true, (370819/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [364, 75, 4, 71, 422, 18, 411], ⟨areaIndex (0,1,7), true, (8307/40000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 3,5, true⟩, [365, 76, 5, 72, 370, 362], ⟨areaIndex (3,5,7), false, (465771/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,3, false⟩, [66, 15, 77, 385, 18, 24, 8], ⟨areaIndex (2,3,7), true, (167717/1000000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (2,3,7), true, (167717/1000000)⟩, ⟨areaIndex (3,5,7), false, (465771/1000000)⟩, ⟨areaIndex (0,1,7), true, (8307/40000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-9841/25000),[])]
def factor1 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-207617/500000),[])]
def factor2 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-370819/1000000),[])]
def factor3 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-33507/100000),[])]
def factor4 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-326859/1000000),[])]
def factor5 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-347/500),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((721/1000),[])]
def factor8 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), ((721/1000),[])]
def factor9 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-12331/100000),[])]
def factor10 : Polynomial := [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), ((820003/1000000),[]), (1,[3, 6])]
def factor11 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-28869/100000),[])]
def factor12 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-130131/1000000),[])]
def factor13 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1]), ((-79309/500000),[])]
def factor15 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-167717/1000000),[])]
def factor16 : Polynomial := [(1,[8, 13]), (-1,[8]), (-1,[4, 13]), (-1,[9, 12]), (1,[4, 9]), (1,[12]), ((307153/1000000),[])]
def factor17 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-8307/40000),[])]
def factor18 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-79309/500000),[])]
def factor19 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-313797/1000000),[])]
def factor23 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-143609/500000),[])]
def factor25 : Polynomial := [(1,[2]),(-1,[4])]
def factor26 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
namespace CoordinateRelation31
def rel : Relation := Relation.quad (4,5,9,1) [7] false
end CoordinateRelation31
def factor31 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[12]), ((551/1000),[]), (1,[5, 12]), (-1,[5])]
namespace CoordinateRelation32
def terms : SignedPoly := earSupportTerms (5,7,0,2,3) true (323761/250000)
end CoordinateRelation32
def factor32 : Polynomial := [((-829273/1000000),[2]), ((829273/1000000),[1]), ((323761/250000),[2, 9]), ((-323761/250000),[1, 9])]
namespace CoordinateRelation33
def terms : SignedPoly := earSupportTerms (3,8,4,5,0) true (147549609/100000000)
end CoordinateRelation33
def factor33 : Polynomial := [((220/251),[2, 11]), ((15034951859/25100000000),[0, 2]), ((-15034951859/25100000000),[0, 10]), ((-147549609/100000000),[4, 11]), ((147549609/100000000),[10]), ((-147549609/100000000),[2])]
def factor34 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor36 : Polynomial := [((634003/1000000),[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])]
def factor37 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor39 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-11809/125000),[])]
def factor40 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-93/1000),[])]
def factor41 : Polynomial := [(-1,[6, 9]), (1,[1, 9]), (1,[7, 8]), (-1,[1, 7]), ((-93/1000),[])]
def factor42 : Polynomial := [(1,[5]),(-1,[3])]
def factor43 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor44 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor45 : Polynomial := [(1,[1]), (-1,[0, 1]), (1,[0, 4]), ((-172309/500000),[])]
def factor46 : Polynomial := [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), ((907/1000),[]), (1,[3, 10])]
def factor47 : Polynomial := [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8]), ((-279/1000),[])]
def factor48 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-93/1000),[])]
def factor49 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-110549/1000000),[])]
def factor50 : Polynomial := [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44, factor45, factor46, factor47, factor48, factor49, factor50]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state45, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨areaIndex (0,3,1), true, (9841/25000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((9841/25000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,9), true, (207617/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((207617/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,5,9), true, (370819/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((370819/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,9), true, (33507/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((33507/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,1), true, (326859/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((326859/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,9), true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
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
  · have he := hb (⟨areaIndex (3,4,1), false, (721/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((721/1000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,5,1), true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,1)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,6), true, (12331/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((12331/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,5,6), true, (179997/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)
    change (((179997/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,6,9), true, (28869/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((28869/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,6), true, (130131/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((130131/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,1,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,6), true, (79309/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)
    change (((79309/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,7), true, (167717/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((167717/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,7,9), false, (307153/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (5,7,9)) ≤ (((307153/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,7), true, (8307/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((8307/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,7), true, (79309/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((79309/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,6,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,1,7), true, (313797/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((313797/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,5,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,7,9), true, (143609/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((143609/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (4,5,9,1) [7] false (by decide +kernel)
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
  · have hr := ear_support_clause hs 5 7 0 2 3 true (3049/10000) (2641/5000) (3049/10000) (323761/250000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (5,7,0) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (5,7,0), true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (7,0,2) true (2641/5000) (279/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (7,0,2), true, (279/1000)⟩) (by decide +kernel)))
      (square_floor hs (0,2,3) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (0,2,3), true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation32.terms) hs (by decide +kernel) hr
    have hU := hb (⟨areaIndex (3,5,7), false, (465771/1000000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,7)) ≤ (((465771/1000000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (2,3,5)) :=
      Bracket.read_sound (b := (2,3,5)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (2,3,5)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor32
    norm_num [CoordinateRelation32.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have hr := ear_support_clause hs 3 8 4 5 0 true (3049/10000) (3049/10000) (6049/10000) (147549609/100000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (3,8,4) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (3,8,4), true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (8,4,5) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (8,4,5), true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (4,5,0) true (6049/10000) (365997/1000000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (4,5,0), true, (365997/1000000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation33.terms) hs (by decide +kernel) hr
    have hU := hb (⟨areaIndex (0,3,5), false, (220/251)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,3,5)) ≤ (((220/251):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (0,3,8)) :=
      Bracket.read_sound (b := (0,3,8)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (0,3,8)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor33
    norm_num [CoordinateRelation33.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := hb (⟨areaIndex (0,2,3), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,2,1), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,5), true, (365997/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)
    change (((365997/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,5)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,7,9), true, (11809/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((11809/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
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
  · have he := hb (⟨areaIndex (2,6,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor43
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor44
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,2,5), true, (172309/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)
    change (((172309/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,5)) at he
    rw [← hsg] at he
    unfold factor45
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,5,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,8)) at he
    rw [← hsg] at he
    unfold factor46
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,2,7), true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,7)) at he
    rw [← hsg] at he
    unfold factor47
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,6,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor48
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,1,6), true, (110549/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((110549/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor49
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,5,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor50
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((37417/250000),(42441/200000)), ((224051/1000000),(395399/1000000)), ((165813/200000),(67/80)), ((346867/500000),(715059/1000000)), ((165813/200000),(67/80)), ((151129/200000),(776391/1000000)), ((54643/200000),(194751/500000)), ((68371/200000),(480391/1000000)), ((436677/1000000),(291557/500000)), ((389287/500000),(209559/250000)), ((982347/1000000),1), ((37417/250000),(177909/1000000)), ((69557/500000),(153471/1000000)), ((39147/40000),1)]

def box0 : Box := [((31/251),(427387/1000000)), ((31/251),(21657/40000)), ((52277/100000),(220/251)), ((23343/55000),(220/251)), ((34161/62500),(220/251)), ((572613/1000000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((23343/44000),1), ((31/251),(31657/55000)), ((31/251),(28339/62500)), ((335041/500000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(427387/1000000)⟩, ⟨0,2,true,(52277/100000)⟩, ⟨0,5,true,(572613/1000000)⟩, ⟨1,13,true,(17997/31250)⟩, ⟨2,4,true,(34161/62500)⟩, ⟨2,12,false,(28339/62500)⟩, ⟨2,13,true,(335041/500000)⟩, ⟨3,1,false,(21657/40000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(427387/1000000)), ((31/251),(251789/500000)), ((52277/100000),(220/251)), ((23343/55000),(377063/500000)), ((163501/200000),(220/251)), ((572613/1000000),(220/251)), ((31/251),(220/251)), ((2047/12500),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((17403/25000),1), ((31/251),(31657/55000)), ((31/251),(36499/200000)), ((841819/1000000),1)]
def cutGroup1 : List Cut := [⟨4,1,false,(251789/500000)⟩, ⟨5,4,true,(163501/200000)⟩, ⟨5,12,false,(36499/200000)⟩, ⟨5,13,true,(841819/1000000)⟩, ⟨6,10,true,(17403/25000)⟩, ⟨7,3,false,(856461/1000000)⟩, ⟨8,3,false,(377063/500000)⟩, ⟨9,7,true,(2047/12500)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(427387/1000000)), ((31/251),(251789/500000)), ((52277/100000),(220/251)), ((23343/55000),(377063/500000)), ((163501/200000),(220/251)), ((572613/1000000),(220/251)), ((172819/1000000),(141951/250000)), ((2047/12500),(597571/1000000)), ((31/251),(220/251)), ((171713/500000),(220/251)), ((17403/25000),1), ((31/251),(31657/55000)), ((31/251),(36499/200000)), ((841819/1000000),1)]
def cutGroup2 : List Cut := [⟨10,6,false,(769923/1000000)⟩, ⟨11,7,false,(19269/31250)⟩, ⟨12,6,true,(172819/1000000)⟩, ⟨13,6,false,(60663/100000)⟩, ⟨13,7,false,(597571/1000000)⟩, ⟨14,6,false,(141951/250000)⟩, ⟨15,9,true,(44547/200000)⟩, ⟨16,9,true,(171713/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(427387/1000000)), ((31/251),(251789/500000)), ((52277/100000),(220/251)), ((23343/55000),(377063/500000)), ((163501/200000),(220/251)), ((572613/1000000),(220/251)), ((43301/200000),(141951/250000)), ((268509/1000000),(597571/1000000)), ((410723/1000000),(161721/250000)), ((141513/250000),(220/251)), ((17403/25000),1), ((31/251),(31657/55000)), ((31/251),(36499/200000)), ((841819/1000000),1)]
def cutGroup3 : List Cut := [⟨17,8,true,(275801/1000000)⟩, ⟨18,8,false,(671819/1000000)⟩, ⟨19,9,true,(141513/250000)⟩, ⟨20,7,true,(268509/1000000)⟩, ⟨21,6,true,(43301/200000)⟩, ⟨22,8,true,(70191/250000)⟩, ⟨23,8,false,(161721/250000)⟩, ⟨24,8,true,(410723/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(362829/1000000)), ((31/251),(251789/500000)), ((163501/200000),(852527/1000000)), ((158277/250000),(377063/500000)), ((163501/200000),(852527/1000000)), ((158277/250000),(54527/62500)), ((43301/200000),(141951/250000)), ((268509/1000000),(597571/1000000)), ((410723/1000000),(161721/250000)), ((141513/250000),(220/251)), ((17403/25000),1), ((31/251),(244523/1000000)), ((31/251),(36499/200000)), ((841819/1000000),1)]
def cutGroup4 : List Cut := [⟨25,2,true,(163501/200000)⟩, ⟨26,2,false,(852527/1000000)⟩, ⟨26,3,true,(158277/250000)⟩, ⟨26,11,false,(244523/1000000)⟩, ⟨27,4,false,(852527/1000000)⟩, ⟨28,5,false,(54527/62500)⟩, ⟨29,0,false,(362829/1000000)⟩, ⟨29,5,true,(158277/250000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((25537/200000),(362829/1000000)), ((25949/200000),(251789/500000)), ((163501/200000),(852527/1000000)), ((158277/250000),(747031/1000000)), ((163501/200000),(852527/1000000)), ((158277/250000),(844473/1000000)), ((43301/200000),(141951/250000)), ((268509/1000000),(597571/1000000)), ((410723/1000000),(161721/250000)), ((640343/1000000),(220/251)), ((860657/1000000),1), ((31/251),(244523/1000000)), ((124177/1000000),(36499/200000)), ((841819/1000000),1)]
def cutGroup5 : List Cut := [⟨29,12,true,(124177/1000000)⟩, ⟨30,1,true,(124177/1000000)⟩, ⟨31,5,false,(844473/1000000)⟩, ⟨32,9,true,(640343/1000000)⟩, ⟨33,10,true,(860657/1000000)⟩, ⟨34,0,true,(25537/200000)⟩, ⟨35,1,true,(25949/200000)⟩, ⟨36,3,false,(747031/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((25537/200000),(33487/100000)), ((25949/200000),(465471/1000000)), ((163501/200000),(852527/1000000)), ((158277/250000),(747031/1000000)), ((164749/200000),(852527/1000000)), ((79661/125000),(844473/1000000)), ((43301/200000),(141951/250000)), ((268509/1000000),(597571/1000000)), ((410723/1000000),(161721/250000)), ((640343/1000000),(220/251)), ((860657/1000000),1), ((128669/1000000),(244523/1000000)), ((25949/200000),(158527/1000000)), ((841819/1000000),1)]
def cutGroup6 : List Cut := [⟨37,0,false,(33487/100000)⟩, ⟨37,5,true,(79661/125000)⟩, ⟨37,12,true,(25949/200000)⟩, ⟨38,1,false,(94439/200000)⟩, ⟨38,11,true,(128669/1000000)⟩, ⟨4,1,false,(465471/1000000)⟩, ⟨5,4,true,(164749/200000)⟩, ⟨5,12,false,(158527/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((25537/200000),(33487/100000)), ((25949/200000),(465471/1000000)), ((163501/200000),(849603/1000000)), ((9973/15625),(23091/31250)), ((164749/200000),(852527/1000000)), ((79661/125000),(844473/1000000)), ((43301/200000),(58667/125000)), ((268509/1000000),(597571/1000000)), ((410723/1000000),(161721/250000)), ((640343/1000000),(220/251)), ((97343/100000),1), ((128669/1000000),(59357/250000)), ((25949/200000),(158527/1000000)), ((462819/500000),1)]
def cutGroup7 : List Cut := [⟨5,13,true,(462819/500000)⟩, ⟨6,2,false,(849603/1000000)⟩, ⟨6,3,true,(9973/15625)⟩, ⟨6,10,true,(97343/100000)⟩, ⟨6,11,false,(59357/250000)⟩, ⟨7,3,false,(92461/125000)⟩, ⟨8,3,false,(23091/31250)⟩, ⟨13,6,false,(58667/125000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((25537/200000),(33487/100000)), ((25949/200000),(465471/1000000)), ((163501/200000),(849603/1000000)), ((9973/15625),(23091/31250)), ((164749/200000),(852527/1000000)), ((79661/125000),(844473/1000000)), ((44549/200000),(14411/31250)), ((331229/1000000),(519813/1000000)), ((410723/1000000),(637287/1000000)), ((182673/250000),(853709/1000000)), ((97343/100000),1), ((128669/1000000),(59357/250000)), ((25949/200000),(158527/1000000)), ((462819/500000),1)]
def cutGroup8 : List Cut := [⟨13,7,false,(519813/1000000)⟩, ⟨39,9,false,(434647/500000)⟩, ⟨40,9,false,(853709/1000000)⟩, ⟨18,8,false,(637287/1000000)⟩, ⟨41,6,false,(14411/31250)⟩, ⟨19,9,true,(182673/250000)⟩, ⟨20,7,true,(331229/1000000)⟩, ⟨21,6,true,(44549/200000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((16149/125000),(33487/100000)), ((25949/200000),(228953/500000)), ((164749/200000),(849603/1000000)), ((9973/15625),(23091/31250)), ((164749/200000),(849603/1000000)), ((9973/15625),(844473/1000000)), ((44549/200000),(14411/31250)), ((331229/1000000),(519813/1000000)), ((416963/1000000),(301471/500000)), ((182673/250000),(853709/1000000)), ((97343/100000),1), ((16149/125000),(59357/250000)), ((25949/200000),(158527/1000000)), ((462819/500000),1)]
def cutGroup9 : List Cut := [⟨23,8,false,(301471/500000)⟩, ⟨24,8,true,(416963/1000000)⟩, ⟨42,5,true,(9973/15625)⟩, ⟨25,2,true,(164749/200000)⟩, ⟨25,4,false,(849603/1000000)⟩, ⟨43,0,true,(16149/125000)⟩, ⟨44,1,false,(228953/500000)⟩, ⟨44,11,true,(16149/125000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((16149/125000),(257823/1000000)), ((65009/500000),(228953/500000)), ((164749/200000),(847471/1000000)), ((164209/250000),(23091/31250)), ((164749/200000),(847471/1000000)), ((357921/500000),(844473/1000000)), ((44549/200000),(14411/31250)), ((331229/1000000),(519813/1000000)), ((416963/1000000),(301471/500000)), ((182673/250000),(853709/1000000)), ((97343/100000),1), ((16149/125000),(52817/250000)), ((65009/500000),(158527/1000000)), ((462819/500000),1)]
def cutGroup10 : List Cut := [⟨26,2,false,(847471/1000000)⟩, ⟨26,3,true,(164209/250000)⟩, ⟨26,11,false,(52817/250000)⟩, ⟨27,4,false,(847471/1000000)⟩, ⟨29,0,false,(257823/1000000)⟩, ⟨29,5,true,(357921/500000)⟩, ⟨29,12,true,(65009/500000)⟩, ⟨30,1,true,(65009/500000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((1037/8000),(57883/250000)), ((169933/1000000),(50909/125000)), ((164749/200000),(847471/1000000)), ((164209/250000),(23091/31250)), ((164749/200000),(847471/1000000)), ((28651/40000),(409091/500000)), ((44549/200000),(14411/31250)), ((331229/1000000),(519813/1000000)), ((416963/1000000),(301471/500000)), ((182673/250000),(853709/1000000)), ((97343/100000),1), ((137261/1000000),(52817/250000)), ((27013/200000),(158527/1000000)), ((462819/500000),1)]
def cutGroup11 : List Cut := [⟨31,5,false,(409091/500000)⟩, ⟨34,0,true,(1037/8000)⟩, ⟨45,1,true,(169933/1000000)⟩, ⟨37,0,false,(57883/250000)⟩, ⟨37,5,true,(28651/40000)⟩, ⟨37,12,true,(27013/200000)⟩, ⟨38,1,false,(50909/125000)⟩, ⟨38,11,true,(137261/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((1037/8000),(57883/250000)), ((169933/1000000),(50909/125000)), ((164749/200000),(422713/500000)), ((132981/200000),(722011/1000000)), ((165813/200000),(847471/1000000)), ((28651/40000),(409091/500000)), ((44549/200000),(14411/31250)), ((331229/1000000),(519813/1000000)), ((416963/1000000),(301471/500000)), ((182673/250000),(853709/1000000)), ((982347/1000000),1), ((137261/1000000),(103327/500000)), ((27013/200000),(153471/1000000)), ((958187/1000000),1)]
def cutGroup12 : List Cut := [⟨5,4,true,(165813/200000)⟩, ⟨5,12,false,(153471/1000000)⟩, ⟨5,13,true,(958187/1000000)⟩, ⟨6,2,false,(422713/500000)⟩, ⟨6,3,true,(132981/200000)⟩, ⟨6,10,true,(982347/1000000)⟩, ⟨7,3,false,(722011/1000000)⟩, ⟨46,11,false,(103327/500000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def box13 : Box := [((1037/8000),(57883/250000)), ((224051/1000000),(50909/125000)), ((164749/200000),(422713/500000)), ((132981/200000),(28879/40000)), ((165813/200000),(847471/1000000)), ((28651/40000),(409091/500000)), ((44549/200000),(194751/500000)), ((68371/200000),(123153/250000)), ((416963/1000000),(149409/250000)), ((389287/500000),(209559/250000)), ((982347/1000000),1), ((137261/1000000),(103327/500000)), ((27013/200000),(153471/1000000)), ((958187/1000000),1)]
def cutGroup13 : List Cut := [⟨8,3,false,(28879/40000)⟩, ⟨13,6,false,(194751/500000)⟩, ⟨13,7,false,(123153/250000)⟩, ⟨47,1,true,(224051/1000000)⟩, ⟨40,9,false,(209559/250000)⟩, ⟨48,8,false,(149409/250000)⟩, ⟨19,9,true,(389287/500000)⟩, ⟨20,7,true,(68371/200000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some box13 := by
  decide +kernel

def box14 : Box := [((37417/250000),(57883/250000)), ((224051/1000000),(50909/125000)), ((165813/200000),(422713/500000)), ((132981/200000),(28879/40000)), ((165813/200000),(422713/500000)), ((28651/40000),(409091/500000)), ((54643/200000),(194751/500000)), ((68371/200000),(480391/1000000)), ((436677/1000000),(291557/500000)), ((389287/500000),(209559/250000)), ((982347/1000000),1), ((137261/1000000),(103327/500000)), ((27013/200000),(153471/1000000)), ((958187/1000000),1)]
def cutGroup14 : List Cut := [⟨49,6,true,(224269/1000000)⟩, ⟨21,6,true,(54643/200000)⟩, ⟨23,8,false,(291557/500000)⟩, ⟨50,7,false,(480391/1000000)⟩, ⟨24,8,true,(436677/1000000)⟩, ⟨25,2,true,(165813/200000)⟩, ⟨25,4,false,(422713/500000)⟩, ⟨43,0,true,(37417/250000)⟩]
theorem cutCheck14 : refineBox coordinateFactors box13 cutGroup14 = some box14 := by
  decide +kernel

def box15 : Box := [((37417/250000),(42441/200000)), ((224051/1000000),(395399/1000000)), ((165813/200000),(67/80)), ((346867/500000),(28879/40000)), ((165813/200000),(67/80)), ((151129/200000),(409091/500000)), ((54643/200000),(194751/500000)), ((68371/200000),(480391/1000000)), ((436677/1000000),(291557/500000)), ((389287/500000),(209559/250000)), ((982347/1000000),1), ((37417/250000),(177909/1000000)), ((27013/200000),(153471/1000000)), ((958187/1000000),1)]
def cutGroup15 : List Cut := [⟨44,1,false,(395399/1000000)⟩, ⟨44,11,true,(37417/250000)⟩, ⟨26,2,false,(67/80)⟩, ⟨26,3,true,(346867/500000)⟩, ⟨26,11,false,(177909/1000000)⟩, ⟨27,4,false,(67/80)⟩, ⟨29,0,false,(42441/200000)⟩, ⟨29,5,true,(151129/200000)⟩]
theorem cutCheck15 : refineBox coordinateFactors box14 cutGroup15 = some box15 := by
  decide +kernel

def cutGroup16 : List Cut := [⟨29,12,true,(69557/500000)⟩, ⟨31,3,false,(715059/1000000)⟩, ⟨31,5,false,(776391/1000000)⟩, ⟨31,13,true,(39147/40000)⟩]
theorem cutCheck16 : refineBox coordinateFactors box15 cutGroup16 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state45, e.Holds (areaVars W)) :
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
  have hbox := refineBox_sound hbox hf cutCheck14
  have hbox := refineBox_sound hbox hf cutCheck15
  have hbox := refineBox_sound hbox hf cutCheck16
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9))) : terminalBox.Holds (coords a h b c e f X) := by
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
  exact coordinate_bounds p hs hstate45


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (7,8,9) false, Bracket.fact (6,8,9) true, Bracket.fact (1,7,8) false, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,7,9) true, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (2,4,6) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,8) false, Bracket.fact (0,5,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-56222175777/100000000000))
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
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((-68286948161/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,4,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,5,6) false) := by
    apply Bracket.fact_intro (0,5,6) false
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 6 true
            [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6])] ((558213189/12500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,5,6) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,5,7) true) := by
    apply Bracket.fact_intro (0,5,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 7 false
            [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8])] ((-2036484271/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,5,7) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (0,6,8) false) := by
    apply Bracket.fact_intro (0,6,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 8 true
            [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10])] ((-13673147019/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,6,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-114269432487/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (0,7,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-73477409393/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,4,6) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-336499318789/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,4,7) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-83777514261/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,1,7) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-1574482037/7812500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,6,8) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-423586264217/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (2,7,8) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-114378298661/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (2,7,9) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-439563/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (3,5,6) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((-12342883523/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb14 := (Bracket.fact (3,6,9) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (3,7,9) true) := by
    apply Bracket.fact_intro (3,7,9) true
    have hl := p.domain.abs_clearance (a := 3) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 7 9 false
            [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9])] ((-65872097323/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (3,7,9) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-125569770839/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (4,1,6) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-70911389413/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb17 := (Bracket.fact (4,6,9) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((2805917523/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb18 := (Bracket.fact (4,7,9) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-441007492971/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-226989612989/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((-8591421921/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 7 8 true
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((-52697557563/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-3321814179/15625000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 7 8 9 true
            [(1,[10, 13]), (-1,[9, 10]), (-1,[8, 13]), (-1,[11, 12]), (1,[8, 11]), (1,[9, 12])] ((-2836098337/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb24 := (Bracket.fact (7,8,9) false) :: tb23
  have ht24 : AllHold (SFact.Holds W) tb24 :=
    List.forall_mem_cons.mpr ⟨hf23,ht23⟩
  exact ht24

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9))) : False := by
  have hs := signs_hold p hc hbox hEHQ hACP hAEP hBHP hBPS
  have hm := p.domain.triangle_checked (t := (4,9,1)) (sg := true)
    (ps := [7]) hs (by decide +kernel)
  have hcap := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 9 1 true
      [(1,[5, 12]), (-1,[3, 12]), (-1,[5]), (1,[13])] ((253856543081/1000000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ,sgArea,Bracket.eval,
    vertices,sixConfig,nConfig] at hm hcap
  linarith only [hm,hcap]


end Stage1

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9))) : False := by
  have hbox := Stage0.phaseOne_box p hc hEHQ hACP hAEP hBHP hBPS
  exact Stage1.excluded p hc hbox hEHQ hACP hAEP hBHP hBPS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_FS.Rmppmp
