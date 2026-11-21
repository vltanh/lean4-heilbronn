module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABFS
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal

/-! The scalar contradiction of the AB/FS route rmpppp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_FS.Rmpppp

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

def facts : List SFact := [Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (6,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (6,9,2) false, Bracket.fact (7,8,1) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,2) false, Bracket.fact (6,8,0) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,5) true, Bracket.fact (7,2,4) true, Bracket.fact (4,6,1) false, Bracket.fact (7,2,1) false, Bracket.fact (7,2,9) false, Bracket.fact (3,6,5) false, Bracket.fact (7,0,4) true, Bracket.fact (7,0,3) true, Bracket.fact (2,6,4) false, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) true, Bracket.fact (2,1,6) true, Bracket.fact (3,7,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) true :: Bracket.fact (2,1,6) true :: Bracket.fact (3,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) true hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, base_holds p hc⟩⟩⟩⟩⟩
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
  have hf4 : SFact.Holds W (Bracket.fact (7,2,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 7) (W 2) (W 3) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        ((hQ 6)) (p.vertex_edge_nonneg 6 1) (p.vertex_edge_nonneg 6 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 2 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,9)) (sg := true) ht4 (by decide)) (Bracket.read_sound (b := (3,7,9)) (sg := true) ht4 (by decide))
    apply Bracket.fact_intro (7,2,9) false
    exact h
  let tb5 := (Bracket.fact (7,2,9) false) :: tb4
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
  have hf6 : SFact.Holds W (Bracket.fact (4,6,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 4) (W 6) (W 2) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 7 (j := 1) (k := 5) (by decide) (by decide)) ((hP 7).le) (p.vertex_edge_nonneg 7 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 4 6 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,1)) (sg := true) ht6 (by decide)) (Bracket.read_sound (b := (2,4,1)) (sg := true) ht6 (by decide))
    apply Bracket.fact_intro (4,6,1) false
    exact h
  let tb7 := (Bracket.fact (4,6,1) false) :: tb6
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
  have hf11 : SFact.Holds W (Bracket.fact (6,8,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 6) (W 8) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        ((hP 0)) (p.vertex_edge_nonneg 0 3) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 8 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,0)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (4,6,0)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (6,8,0) false
    exact h
  let tb12 := (Bracket.fact (6,8,0) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (6,8,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 6) (W 8) (W 4) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hP 1)) (p.vertex_edge_nonneg 1 3) (p.vertex_edge_nonneg 1 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 8 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,2)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (4,6,2)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (6,8,2) false
    exact h
  let tb13 := (Bracket.fact (6,8,2) false) :: tb12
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
  have hf15 : SFact.Holds W (Bracket.fact (7,8,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hQ 7)) (p.vertex_edge_nonneg 7 3) (p.vertex_edge_nonneg 7 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,1)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (4,7,1)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (7,8,1) false
    exact h
  let tb16 := (Bracket.fact (7,8,1) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (6,9,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 6) (W 9) (W 1) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hP 1)) (p.vertex_edge_nonneg 1 6) (p.vertex_edge_nonneg 1 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,2)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (1,6,2)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (6,9,2) false
    exact h
  let tb17 := (Bracket.fact (6,9,2) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (6,9,3) false) := by
    have hout : ¬ InTriangle (W 3) (W 6) (W 9) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        ((hP 2)) (p.vertex_edge_nonneg 2 6) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,3)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (1,6,3)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (6,9,3) false
    exact h
  let tb18 := (Bracket.fact (6,9,3) false) :: tb17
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
  have hf20 : SFact.Holds W (Bracket.fact (0,5,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 5) (V 0) (V 1) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 5) (j := 0) (k := 1) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [← sarea_cycle (V 5) (V 0) (V 1)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (2,5,7)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (0,5,7) true
    change 0 < sarea (W 0) (W 5) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb21 := (Bracket.fact (0,5,7) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (0,5,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 0) (V 5) (V 6) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 6 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 5 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hfar hnear
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 5 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,9,6)) (sg := true) ht21 (by decide)) (Bracket.read_sound (b := (9,0,6)) (sg := true) ht21 (by decide))
    apply Bracket.fact_intro (0,5,6) false
    exact h
  let tb22 := (Bracket.fact (0,5,6) false) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  exact ht22

def seeds : List Endpoint := [⟨areaIndex (4,5,1), false, (31657/55000)⟩, ⟨areaIndex (3,5,9), false, (189/251)⟩, ⟨areaIndex (3,5,1), false, (220/251)⟩, ⟨areaIndex (2,5,1), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,5,1), false, (41580/63001)⟩, ⟨areaIndex (0,4,1), false, (189/251)⟩, ⟨areaIndex (0,4,5), false, (69/100)⟩, ⟨areaIndex (0,3,7), false, (48400/63001)⟩, ⟨areaIndex (0,3,1), false, (41580/63001)⟩, ⟨areaIndex (0,2,7), false, (514555822101/759275000000)⟩, ⟨areaIndex (0,2,1), false, (5983173/13805000)⟩, ⟨areaIndex (0,2,5), false, (69/100)⟩, ⟨areaIndex (0,2,4), false, (69/100)⟩, ⟨areaIndex (1,7,9), true, (93/1000)⟩, ⟨areaIndex (5,7,9), true, (93/1000)⟩, ⟨areaIndex (5,6,7), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (5,1,7), true, (93/1000)⟩, ⟨areaIndex (5,1,6), true, (279/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,1), true, (279/1000)⟩, ⟨areaIndex (3,7,9), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (23343/55000)⟩, ⟨areaIndex (2,7,9), true, (93/1000)⟩, ⟨areaIndex (2,1,6), true, (93/1000)⟩, ⟨areaIndex (2,5,1), true, (279/1000)⟩, ⟨areaIndex (2,4,8), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (23343/55000)⟩, ⟨areaIndex (2,4,5), true, (556731883/3465055000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,7), true, (93/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (2,3,4), true, (93/1000)⟩, ⟨areaIndex (0,6,7), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,1,6), true, (93/1000)⟩, ⟨areaIndex (0,5,7), true, (93/1000)⟩, ⟨areaIndex (0,5,6), true, (93/1000)⟩, ⟨areaIndex (0,5,1), true, (279/1000)⟩, ⟨areaIndex (0,4,7), true, (279/1000)⟩, ⟨areaIndex (0,4,6), true, (93/1000)⟩, ⟨areaIndex (0,4,1), true, (279/1000)⟩, ⟨areaIndex (0,4,5), true, (279/1000)⟩, ⟨areaIndex (0,3,7), true, (279/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,1), true, (279/1000)⟩, ⟨areaIndex (0,3,5), true, (23343/55000)⟩, ⟨areaIndex (0,3,4), true, (190743992899/759275000000)⟩, ⟨areaIndex (0,2,7), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (279/1000)⟩, ⟨areaIndex (0,2,4), true, (556731883/3465055000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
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
    cap_seed hs (2,5,1) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((2908323117/3465055000))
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
    cap_seed hs (0,3,7) true (48400/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((48400/63001))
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
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-23343/55000))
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
    floor_seed hs (2,4,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨1,2,4,5,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C6

namespace C7
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C7

namespace C8
def rel : Relation := Relation.six 2 1 0 4 5 6
def clause : Clause := [(rel.index facts false).getD []]
end C8

namespace C9
def rel : Relation := Relation.six 2 1 0 4 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C9

namespace C10
def rel : Relation := Relation.six 2 6 0 3 4 1
def clause : Clause := [(rel.index facts true).getD []]
end C10

namespace C11
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [(rel.index facts true).getD []]
end C11

namespace C12
def rel : Relation := Relation.six 3 7 0 2 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C12

namespace C13
def rel : Relation := Relation.six 5 7 2 4 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C13

namespace C14
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C14

namespace C15
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C15

namespace C16
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C16

namespace C17
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C17

namespace C18
def rel : Relation := Relation.affine (0,4,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C18

namespace C19
def rel : Relation := Relation.supportPent (2,7,9,1,0) true
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.supportPent (0,1,9,7,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def terms : SignedPoly := [((249/1000),[]), (-1,[(4,5,9)])]
def clause : Clause := [(terms.index facts).getD []]
end C21

namespace C22
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def rel : Relation := Relation.plucker ⟨5,0,4,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C28

namespace C29
def rel : Relation := Relation.six 5 7 3 4 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C29

namespace C30
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def rel : Relation := Relation.quad (4,5,9,1) [7] false
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.supportPent (4,3,2,6,1) false
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C33

namespace C34
def rel : Relation := Relation.fan (0,2,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.plucker ⟨0,4,5,1,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C35

namespace C36
def rel : Relation := Relation.six 0 4 2 5 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C36

namespace C37
def rel : Relation := Relation.plucker ⟨0,2,3,4,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C37

namespace C38
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C38

namespace C39
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [(rel.index facts false).getD []]
end C39

namespace C40
def rel : Relation := Relation.affine (0,2,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C41

namespace C42
def rel : Relation := Relation.affine (0,4,5,9)
def clause : Clause := [(rel.index facts false).getD []]
end C42

namespace C43
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C43

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel true (by decide) (by decide +kernel),
    equation_clause hs C2.rel false (by decide) (by decide +kernel),
    equation_clause hs C3.rel false (by decide) (by decide +kernel),
    equation_clause hs C4.rel true (by decide) (by decide +kernel),
    equation_clause hs C5.rel true (by decide) (by decide +kernel),
    equation_clause hs C6.rel true (by decide) (by decide +kernel),
    equation_clause hs C7.rel true (by decide) (by decide +kernel),
    equation_clause hs C8.rel false (by decide) (by decide +kernel),
    equation_clause hs C9.rel true (by decide) (by decide +kernel),
    equation_clause hs C10.rel true (by decide) (by decide +kernel),
    equation_clause hs C11.rel true (by decide) (by decide +kernel),
    equation_clause hs C12.rel true (by decide) (by decide +kernel),
    equation_clause hs C13.rel false (by decide) (by decide +kernel),
    equation_clause hs C14.rel true (by decide) (by decide +kernel),
    equation_clause hs C15.rel false (by decide) (by decide +kernel),
    equation_clause hs C16.rel true (by decide) (by decide +kernel),
    equation_clause hs C17.rel true (by decide) (by decide +kernel),
    equation_clause hs C18.rel false (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (2,7,9,1,0) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,7,2) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C21.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 4) (by decide) hO
      change sarea (W 4) (W 5) (W 9) < 249/1000 at hcap
      norm_num [C21.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    equation_clause hs C22.rel true (by decide) (by decide +kernel),
    equation_clause hs C23.rel true (by decide) (by decide +kernel),
    equation_clause hs C24.rel true (by decide) (by decide +kernel),
    equation_clause hs C25.rel true (by decide) (by decide +kernel),
    equation_clause hs C26.rel true (by decide) (by decide +kernel),
    equation_clause hs C27.rel true (by decide) (by decide +kernel),
    equation_clause hs C28.rel false (by decide) (by decide +kernel),
    equation_clause hs C29.rel false (by decide) (by decide +kernel),
    equation_clause hs C30.rel true (by decide) (by decide +kernel),
    quad_cost_clause p.domain hs (4,5,9,1) [7] false (by decide +kernel),
    support_pent_clause p.domain hs (4,3,2,6,1) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C33.terms (by simpa [C33.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    equation_clause hs C34.rel true (by decide) (by decide +kernel),
    equation_clause hs C35.rel false (by decide) (by decide +kernel),
    equation_clause hs C36.rel false (by decide) (by decide +kernel),
    equation_clause hs C37.rel false (by decide) (by decide +kernel),
    equation_clause hs C38.rel false (by decide) (by decide +kernel),
    equation_clause hs C39.rel false (by decide) (by decide +kernel),
    equation_clause hs C40.rel true (by decide) (by decide +kernel),
    equation_clause hs C41.rel false (by decide) (by decide +kernel),
    equation_clause hs C42.rel false (by decide) (by decide +kernel),
    signed_clause hs C43.terms (by
      have h := p.upper_area.1
      norm_num [C43.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [5, 43, 38], ⟨areaIndex (4,1,6), false, (566989/1000000)⟩⟩, ⟨.polynomial 1, [56, 31, 54, 36, 13], ⟨areaIndex (2,3,1), true, (11851/125000)⟩⟩, ⟨.polynomial 2, [51, 19, 41, 25, 6], ⟨areaIndex (3,5,7), true, (11961/100000)⟩⟩, ⟨.polynomial 3, [51, 19, 40, 26, 7], ⟨areaIndex (3,1,9), true, (99119/1000000)⟩⟩, ⟨.polynomial 4, [34, 22, 31, 25, 7], ⟨areaIndex (4,1,6), true, (85997/500000)⟩⟩, ⟨.polynomial 5, [35, 22, 33, 24, 5], ⟨areaIndex (2,1,7), true, (22731/200000)⟩⟩, ⟨.polynomial 6, [31, 23, 29, 25, 6], ⟨areaIndex (3,1,7), true, (137151/1000000)⟩⟩, ⟨.polynomial 7, [5, 47, 34, 56, 41, 48, 18], ⟨areaIndex (3,1,6), true, (107587/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (3,1,6), true, (107587/1000000)⟩, ⟨areaIndex (3,1,7), true, (137151/1000000)⟩, ⟨areaIndex (2,1,7), true, (22731/200000)⟩, ⟨areaIndex (4,1,6), true, (85997/500000)⟩, ⟨areaIndex (3,1,9), true, (99119/1000000)⟩, ⟨areaIndex (3,5,7), true, (11961/100000)⟩, ⟨areaIndex (2,3,1), true, (11851/125000)⟩, ⟨areaIndex (4,1,6), false, (566989/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [53, 35, 48, 38, 51, 36, 18], ⟨areaIndex (4,5,6), true, (105403/500000)⟩⟩, ⟨.polynomial 9, [52, 3, 45, 39, 51, 36, 19], ⟨areaIndex (4,6,7), true, (87663/500000)⟩⟩, ⟨.polynomial 10, [60, 37, 35, 62, 54, 44, 18], ⟨areaIndex (2,4,6), true, (134519/1000000)⟩⟩, ⟨.polynomial 11, [60, 38, 34, 63, 52, 45, 19], ⟨areaIndex (2,5,6), true, (39731/250000)⟩⟩, ⟨.polynomial 12, [39, 58, 50, 45, 64, 5, 22], ⟨areaIndex (3,6,7), true, (109253/1000000)⟩⟩, ⟨.polynomial 13, [43, 28, 40, 33, 2, 30, 12], ⟨areaIndex (2,5,7), true, (106933/1000000)⟩⟩, ⟨.polynomial 14, [61, 52, 6], ⟨areaIndex (0,3,1), true, (293587/1000000)⟩⟩, ⟨.polynomial 15, [62, 51, 2], ⟨areaIndex (0,3,7), true, (295253/1000000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (0,3,7), true, (295253/1000000)⟩, ⟨areaIndex (0,3,1), true, (293587/1000000)⟩, ⟨areaIndex (2,5,7), true, (106933/1000000)⟩, ⟨areaIndex (3,6,7), true, (109253/1000000)⟩, ⟨areaIndex (2,5,6), true, (39731/250000)⟩, ⟨areaIndex (2,4,6), true, (134519/1000000)⟩, ⟨areaIndex (4,6,7), true, (87663/500000)⟩, ⟨areaIndex (4,5,6), true, (105403/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [59, 56, 7], ⟨areaIndex (0,4,5), true, (198403/500000)⟩⟩, ⟨.polynomial 17, [60, 55, 12], ⟨areaIndex (0,4,1), true, (178997/500000)⟩⟩, ⟨.polynomial 18, [61, 54, 8], ⟨areaIndex (0,4,7), true, (180663/500000)⟩⟩, ⟨.polynomial 19, [70, 29], ⟨areaIndex (2,1,7), true, (80399/500000)⟩⟩, ⟨.polynomial 20, [73, 29], ⟨areaIndex (0,1,7), true, (47087/500000)⟩⟩, ⟨.polynomial 21, [], ⟨areaIndex (4,5,9), false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [32, 49, 60, 74, 72, 57, 47], ⟨areaIndex (3,4,6), true, (39613/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [33, 50, 61, 75, 7, 56, 16], ⟨areaIndex (3,6,7), true, (145873/1000000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (3,6,7), true, (145873/1000000)⟩, ⟨areaIndex (3,4,6), true, (39613/200000)⟩, ⟨areaIndex (4,5,9), false, (249/1000)⟩, ⟨areaIndex (0,1,7), true, (47087/500000)⟩, ⟨areaIndex (2,1,7), true, (80399/500000)⟩, ⟨areaIndex (0,4,7), true, (180663/500000)⟩, ⟨areaIndex (0,4,1), true, (178997/500000)⟩, ⟨areaIndex (0,4,5), true, (198403/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 4,5, false⟩, [34, 51, 62, 76, 7, 55, 45], ⟨areaIndex (4,5,6), true, (236731/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [32, 1, 61, 72, 62, 21, 38], ⟨areaIndex (1,6,9), true, (4687/50000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 4,1, true⟩, [32, 1, 66, 69, 31, 47], ⟨areaIndex (4,1,6), false, (102481/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [32, 22, 65, 70, 82, 62, 25], ⟨areaIndex (2,3,6), true, (93223/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [32, 45, 7, 67, 11, 49], ⟨areaIndex (4,5,7), true, (23807/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [30, 43, 51, 26, 14, 70, 66], ⟨areaIndex (0,1,7), true, (70373/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [31, 44, 52, 27, 22, 48, 4], ⟨areaIndex (1,6,7), true, (118331/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,4, true⟩, [31, 48, 50, 2, 37, 36], ⟨areaIndex (0,4,7), false, (621147/1000000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (0,4,7), false, (621147/1000000)⟩, ⟨areaIndex (1,6,7), true, (118331/1000000)⟩, ⟨areaIndex (0,1,7), true, (70373/500000)⟩, ⟨areaIndex (4,5,7), true, (23807/250000)⟩, ⟨areaIndex (2,3,6), true, (93223/1000000)⟩, ⟨areaIndex (4,1,6), false, (102481/200000)⟩, ⟨areaIndex (1,6,9), true, (4687/50000)⟩, ⟨areaIndex (4,5,6), true, (236731/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,6, true⟩, [32, 49, 51, 3, 21, 20, 59], ⟨areaIndex (2,6,7), true, (2759/25000)⟩⟩, ⟨.polynomial 22, [85, 69, 0], ⟨areaIndex (0,2,7), true, (7409/25000)⟩⟩, ⟨.polynomial 23, [77, 74, 9], ⟨areaIndex (0,4,5), true, (422731/1000000)⟩⟩, ⟨.polynomial 24, [74, 5, 52], ⟨areaIndex (0,5,1), true, (163373/500000)⟩⟩, ⟨.polynomial 25, [22, 16, 53], ⟨areaIndex (2,5,1), true, (360731/1000000)⟩⟩, ⟨.polynomial 26, [8, 56, 54], ⟨areaIndex (4,5,1), true, (70307/250000)⟩⟩, ⟨.polynomial 27, [55, 53, 7], ⟨areaIndex (5,1,6), true, (304331/1000000)⟩⟩, ⟨.polynomial 28, [4, 56, 78, 1, 43], ⟨areaIndex (4,5,7), true, (19839/200000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (4,5,7), true, (19839/200000)⟩, ⟨areaIndex (5,1,6), true, (304331/1000000)⟩, ⟨areaIndex (4,5,1), true, (70307/250000)⟩, ⟨areaIndex (2,5,1), true, (360731/1000000)⟩, ⟨areaIndex (0,5,1), true, (163373/500000)⟩, ⟨areaIndex (0,4,5), true, (422731/1000000)⟩, ⟨areaIndex (0,2,7), true, (7409/25000)⟩, ⟨areaIndex (2,6,7), true, (2759/25000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 4, [70, 1, 67, 2, 43], ⟨areaIndex (4,1,6), true, (185049/1000000)⟩⟩, ⟨.polynomial 7, [39, 81, 68, 90, 13, 5, 52], ⟨areaIndex (3,1,6), true, (114127/1000000)⟩⟩, ⟨.polynomial 8, [7, 69, 82, 72, 85, 5, 52], ⟨areaIndex (4,5,6), true, (129593/500000)⟩⟩, ⟨.polynomial 9, [86, 23, 79, 73, 24, 70, 53], ⟨areaIndex (4,6,7), true, (50777/250000)⟩⟩, ⟨.polynomial 10, [94, 71, 69, 96, 26, 16, 52], ⟨areaIndex (2,4,6), true, (145771/1000000)⟩⟩, ⟨.polynomial 11, [94, 72, 68, 97, 9, 17, 53], ⟨areaIndex (2,5,6), true, (165763/1000000)⟩⟩, ⟨.polynomial 13, [76, 61, 73, 6, 1, 63, 19], ⟨areaIndex (2,5,7), true, (121491/1000000)⟩⟩, ⟨.polynomial 29, [72, 62, 5, 7, 24, 64, 20], ⟨areaIndex (3,5,7), true, (4221/31250)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (3,5,7), true, (4221/31250)⟩, ⟨areaIndex (2,5,7), true, (121491/1000000)⟩, ⟨areaIndex (2,5,6), true, (165763/1000000)⟩, ⟨areaIndex (2,4,6), true, (145771/1000000)⟩, ⟨areaIndex (4,6,7), true, (50777/250000)⟩, ⟨areaIndex (4,5,6), true, (129593/500000)⟩, ⟨areaIndex (3,1,6), true, (114127/1000000)⟩, ⟨areaIndex (4,1,6), true, (185049/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 16, [91, 88, 5], ⟨areaIndex (0,4,5), true, (222593/500000)⟩⟩, ⟨.polynomial 17, [92, 87, 8], ⟨areaIndex (0,4,1), true, (371049/1000000)⟩⟩, ⟨.polynomial 18, [93, 86, 6], ⟨areaIndex (0,4,7), true, (97277/250000)⟩⟩, ⟨.polynomial 30, [11, 70, 68], ⟨areaIndex (4,5,1), true, (57039/200000)⟩⟩, ⟨.polynomial 31, [30], ⟨areaIndex (4,1,9), true, (1/5)⟩⟩, ⟨.polynomial 19, [19, 63], ⟨areaIndex (2,1,7), true, (170803/1000000)⟩⟩, ⟨.polynomial 32, [79, 27], ⟨areaIndex (3,4,6), true, (211833/1000000)⟩⟩, ⟨.polynomial 33, [19], ⟨areaIndex (0,3,1), true, (163373/500000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (0,3,1), true, (163373/500000)⟩, ⟨areaIndex (3,4,6), true, (211833/1000000)⟩, ⟨areaIndex (2,1,7), true, (170803/1000000)⟩, ⟨areaIndex (4,1,9), true, (1/5)⟩, ⟨areaIndex (4,5,1), true, (57039/200000)⟩, ⟨areaIndex (0,4,7), true, (97277/250000)⟩, ⟨areaIndex (0,4,1), true, (371049/1000000)⟩, ⟨areaIndex (0,4,5), true, (222593/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,1, true⟩, [62, 13, 96, 99, 6, 20], ⟨areaIndex (0,1,6), true, (1881/20000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 4,1, true⟩, [63, 14, 97, 100, 62, 5], ⟨areaIndex (4,1,6), false, (51157/100000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 1,9, true⟩, [26, 14, 94, 101, 95, 5, 71], ⟨areaIndex (1,6,9), true, (5451/50000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [63, 76, 29, 98, 10, 7], ⟨areaIndex (4,5,7), true, (51459/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [61, 74, 82, 12, 4, 24, 97], ⟨areaIndex (0,1,7), true, (75369/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [62, 75, 83, 13, 19, 22, 2], ⟨areaIndex (1,6,7), true, (133773/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, true⟩, [62, 79, 81, 2, 17, 16, 89], ⟨areaIndex (2,6,7), true, (113283/1000000)⟩⟩, ⟨.polynomial 34, [115, 6, 90], ⟨areaIndex (0,2,1), true, (5601/20000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (0,2,1), true, (5601/20000)⟩, ⟨areaIndex (2,6,7), true, (113283/1000000)⟩, ⟨areaIndex (1,6,7), true, (133773/1000000)⟩, ⟨areaIndex (0,1,7), true, (75369/500000)⟩, ⟨areaIndex (4,5,7), true, (51459/500000)⟩, ⟨areaIndex (1,6,9), true, (5451/50000)⟩, ⟨areaIndex (4,1,6), false, (51157/100000)⟩, ⟨areaIndex (0,1,6), true, (1881/20000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 22, [116, 100, 1], ⟨areaIndex (0,2,7), true, (299283/1000000)⟩⟩, ⟨.polynomial 0, [108, 8, 24], ⟨areaIndex (0,4,1), true, (372099/1000000)⟩⟩, ⟨.polynomial 24, [105, 5, 83], ⟨areaIndex (0,5,1), true, (168369/500000)⟩⟩, ⟨.polynomial 25, [20, 13, 84], ⟨areaIndex (2,5,1), true, (192647/500000)⟩⟩, ⟨.polynomial 26, [8, 87, 85], ⟨areaIndex (4,5,1), true, (144459/500000)⟩⟩, ⟨.polynomial 27, [86, 84, 7], ⟨areaIndex (5,1,6), true, (319773/1000000)⟩⟩, ⟨.polynomial 35, [4, 110, 113, 3, 76], ⟨areaIndex (0,1,6), true, (47769/500000)⟩⟩, ⟨.polynomial 1, [126, 101, 7, 106, 83], ⟨areaIndex (2,3,1), true, (1899/20000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (2,3,1), true, (1899/20000)⟩, ⟨areaIndex (0,1,6), true, (47769/500000)⟩, ⟨areaIndex (5,1,6), true, (319773/1000000)⟩, ⟨areaIndex (4,5,1), true, (144459/500000)⟩, ⟨areaIndex (2,5,1), true, (192647/500000)⟩, ⟨areaIndex (0,5,1), true, (168369/500000)⟩, ⟨areaIndex (0,4,1), true, (372099/1000000)⟩, ⟨areaIndex (0,2,7), true, (299283/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 28, [23, 89, 111, 3, 76], ⟨areaIndex (4,5,7), true, (103443/1000000)⟩⟩, ⟨.polynomial 4, [103, 3, 100, 4, 76], ⟨areaIndex (4,1,6), true, (19371/100000)⟩⟩, ⟨.polynomial 36, [6, 117, 4, 128, 101, 25, 79], ⟨areaIndex (2,5,6), true, (170803/1000000)⟩⟩, ⟨.polynomial 7, [3, 115, 102, 124, 47, 8, 86], ⟨areaIndex (3,1,6), true, (115497/1000000)⟩⟩, ⟨.polynomial 8, [27, 103, 116, 106, 119, 8, 86], ⟨areaIndex (4,5,6), true, (10771/40000)⟩⟩, ⟨.polynomial 9, [120, 23, 113, 107, 26, 104, 87], ⟨areaIndex (4,6,7), true, (13201/62500)⟩⟩, ⟨.polynomial 10, [128, 105, 103, 130, 12, 50, 86], ⟨areaIndex (2,4,6), true, (147763/1000000)⟩⟩, ⟨.polynomial 13, [109, 94, 106, 6, 0, 96, 21], ⟨areaIndex (2,5,7), true, (122823/1000000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (2,5,7), true, (122823/1000000)⟩, ⟨areaIndex (2,4,6), true, (147763/1000000)⟩, ⟨areaIndex (4,6,7), true, (13201/62500)⟩, ⟨areaIndex (4,5,6), true, (10771/40000)⟩, ⟨areaIndex (3,1,6), true, (115497/1000000)⟩, ⟨areaIndex (2,5,6), true, (170803/1000000)⟩, ⟨areaIndex (4,1,6), true, (19371/100000)⟩, ⟨areaIndex (4,5,7), true, (103443/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 29, [105, 95, 4, 7, 25, 97, 22], ⟨areaIndex (3,5,7), true, (6951/50000)⟩⟩, ⟨.polynomial 16, [124, 121, 4], ⟨areaIndex (0,4,5), true, (18211/40000)⟩⟩, ⟨.polynomial 17, [125, 11, 8], ⟨areaIndex (0,4,1), true, (47781/125000)⟩⟩, ⟨.polynomial 18, [126, 119, 5], ⟨areaIndex (0,4,7), true, (12413/31250)⟩⟩, ⟨.polynomial 30, [11, 103, 101], ⟨areaIndex (4,5,1), true, (289443/1000000)⟩⟩, ⟨.polynomial 19, [20, 95], ⟨areaIndex (2,1,7), true, (21561/125000)⟩⟩, ⟨.polynomial 32, [111, 28], ⟨areaIndex (3,4,6), true, (10609/50000)⟩⟩, ⟨.polynomial 33, [20], ⟨areaIndex (0,3,1), true, (168369/500000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (0,3,1), true, (168369/500000)⟩, ⟨areaIndex (3,4,6), true, (10609/50000)⟩, ⟨areaIndex (2,1,7), true, (21561/125000)⟩, ⟨areaIndex (4,5,1), true, (289443/1000000)⟩, ⟨areaIndex (0,4,7), true, (12413/31250)⟩, ⟨areaIndex (0,4,1), true, (47781/125000)⟩, ⟨areaIndex (0,4,5), true, (18211/40000)⟩, ⟨areaIndex (3,5,7), true, (6951/50000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,1, true⟩, [94, 11, 128, 131, 5, 21], ⟨areaIndex (0,1,6), true, (48453/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 4,1, true⟩, [95, 12, 129, 132, 94, 4], ⟨areaIndex (4,1,6), false, (510997/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [95, 16, 1, 133, 145, 125, 18], ⟨areaIndex (2,3,6), true, (2331/25000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [95, 108, 30, 130, 9, 6], ⟨areaIndex (4,5,7), true, (104939/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [93, 106, 114, 11, 4, 25, 129], ⟨areaIndex (0,1,7), true, (153207/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [94, 107, 115, 12, 17, 23, 34], ⟨areaIndex (1,6,7), true, (135849/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, true⟩, [94, 111, 113, 2, 15, 19, 121], ⟨areaIndex (2,6,7), true, (114419/1000000)⟩⟩, ⟨.polynomial 34, [147, 6, 122], ⟨areaIndex (0,2,1), true, (141453/500000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (0,2,1), true, (141453/500000)⟩, ⟨areaIndex (2,6,7), true, (114419/1000000)⟩, ⟨areaIndex (1,6,7), true, (135849/1000000)⟩, ⟨areaIndex (0,1,7), true, (153207/1000000)⟩, ⟨areaIndex (4,5,7), true, (104939/1000000)⟩, ⟨areaIndex (2,3,6), true, (2331/25000)⟩, ⟨areaIndex (4,1,6), false, (510997/1000000)⟩, ⟨areaIndex (0,1,6), true, (48453/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 22, [148, 132, 1], ⟨areaIndex (0,2,7), true, (300419/1000000)⟩⟩, ⟨.polynomial 0, [140, 8, 23], ⟨areaIndex (0,4,1), true, (5994/15625)⟩⟩, ⟨.polynomial 24, [137, 5, 115], ⟨areaIndex (0,5,1), true, (339207/1000000)⟩⟩, ⟨.polynomial 25, [19, 13, 116], ⟨areaIndex (2,5,1), true, (388311/1000000)⟩⟩, ⟨.polynomial 26, [8, 119, 117], ⟨areaIndex (4,5,1), true, (290939/1000000)⟩⟩, ⟨.polynomial 27, [118, 116, 7], ⟨areaIndex (5,1,6), true, (321849/1000000)⟩⟩, ⟨.polynomial 37, [157, 4, 6, 152, 110], ⟨areaIndex (0,2,4), true, (161741/1000000)⟩⟩, ⟨.polynomial 35, [5, 143, 146, 4, 109], ⟨areaIndex (0,1,6), true, (97423/1000000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (0,1,6), true, (97423/1000000)⟩, ⟨areaIndex (0,2,4), true, (161741/1000000)⟩, ⟨areaIndex (5,1,6), true, (321849/1000000)⟩, ⟨areaIndex (4,5,1), true, (290939/1000000)⟩, ⟨areaIndex (2,5,1), true, (388311/1000000)⟩, ⟨areaIndex (0,5,1), true, (339207/1000000)⟩, ⟨areaIndex (0,4,1), true, (5994/15625)⟩, ⟨areaIndex (0,2,7), true, (300419/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 1, [159, 134, 8, 139, 116], ⟨areaIndex (2,3,1), true, (47667/500000)⟩⟩, ⟨.polynomial 28, [23, 122, 144, 4, 109], ⟨areaIndex (4,5,7), true, (2103/20000)⟩⟩, ⟨.polynomial 4, [136, 4, 133, 5, 109], ⟨areaIndex (4,1,6), true, (24373/125000)⟩⟩, ⟨.polynomial 36, [7, 150, 5, 4, 134, 25, 112], ⟨areaIndex (2,5,6), true, (86661/500000)⟩⟩, ⟨.polynomial 7, [3, 148, 135, 157, 17, 9, 119], ⟨areaIndex (3,1,6), true, (11589/100000)⟩⟩, ⟨.polynomial 8, [27, 136, 149, 139, 152, 9, 119], ⟨areaIndex (4,5,6), true, (272087/1000000)⟩⟩, ⟨.polynomial 9, [153, 24, 146, 140, 26, 137, 120], ⟨areaIndex (4,6,7), true, (106659/500000)⟩⟩, ⟨.polynomial 10, [161, 138, 136, 163, 13, 20, 119], ⟨areaIndex (2,4,6), true, (747/5000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (2,4,6), true, (747/5000)⟩, ⟨areaIndex (4,6,7), true, (106659/500000)⟩, ⟨areaIndex (4,5,6), true, (272087/1000000)⟩, ⟨areaIndex (3,1,6), true, (11589/100000)⟩, ⟨areaIndex (2,5,6), true, (86661/500000)⟩, ⟨areaIndex (4,1,6), true, (24373/125000)⟩, ⟨areaIndex (4,5,7), true, (2103/20000)⟩, ⟨areaIndex (2,3,1), true, (47667/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 13, [142, 127, 139, 6, 0, 129, 22], ⟨areaIndex (2,5,7), true, (12357/100000)⟩⟩, ⟨.polynomial 29, [138, 128, 4, 7, 26, 130, 23], ⟨areaIndex (3,5,7), true, (69853/500000)⟩⟩, ⟨.polynomial 16, [157, 154, 4], ⟨areaIndex (0,4,5), true, (458087/1000000)⟩⟩, ⟨.polynomial 17, [158, 11, 8], ⟨areaIndex (0,4,1), true, (385407/1000000)⟩⟩, ⟨.polynomial 18, [159, 152, 5], ⟨areaIndex (0,4,7), true, (199659/500000)⟩⟩, ⟨.polynomial 30, [11, 136, 134], ⟨areaIndex (4,5,1), true, (5823/20000)⟩⟩, ⟨.polynomial 19, [21, 128], ⟨areaIndex (2,1,7), true, (86571/500000)⟩⟩, ⟨.polynomial 32, [144, 29], ⟨areaIndex (3,4,6), true, (212417/1000000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (3,4,6), true, (212417/1000000)⟩, ⟨areaIndex (2,1,7), true, (86571/500000)⟩, ⟨areaIndex (4,5,1), true, (5823/20000)⟩, ⟨areaIndex (0,4,7), true, (199659/500000)⟩, ⟨areaIndex (0,4,1), true, (385407/1000000)⟩, ⟨areaIndex (0,4,5), true, (458087/1000000)⟩, ⟨areaIndex (3,5,7), true, (69853/500000)⟩, ⟨areaIndex (2,5,7), true, (12357/100000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 33, [21], ⟨areaIndex (0,3,1), true, (339207/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,1, true⟩, [127, 11, 161, 164, 5, 22], ⟨areaIndex (0,1,6), true, (19533/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 4,1, true⟩, [128, 12, 162, 165, 127, 4], ⟨areaIndex (4,1,6), false, (510767/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [128, 16, 1, 166, 178, 158, 18], ⟨areaIndex (2,3,6), true, (11661/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [128, 141, 31, 163, 9, 6], ⟨areaIndex (4,5,7), true, (4223/40000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [126, 139, 147, 11, 4, 26, 162], ⟨areaIndex (0,1,7), true, (153817/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [127, 140, 148, 12, 17, 24, 67], ⟨areaIndex (1,6,7), true, (68077/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, true⟩, [127, 144, 146, 2, 15, 19, 154], ⟨areaIndex (2,6,7), true, (11509/100000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (2,6,7), true, (11509/100000)⟩, ⟨areaIndex (1,6,7), true, (68077/500000)⟩, ⟨areaIndex (0,1,7), true, (153817/1000000)⟩, ⟨areaIndex (4,5,7), true, (4223/40000)⟩, ⟨areaIndex (2,3,6), true, (11661/125000)⟩, ⟨areaIndex (4,1,6), false, (510767/1000000)⟩, ⟨areaIndex (0,1,6), true, (19533/200000)⟩, ⟨areaIndex (0,3,1), true, (339207/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 34, [180, 6, 155], ⟨areaIndex (0,2,1), true, (56733/200000)⟩⟩, ⟨.polynomial 22, [181, 165, 1], ⟨areaIndex (0,2,7), true, (30109/100000)⟩⟩, ⟨.polynomial 0, [173, 8, 23], ⟨areaIndex (0,4,1), true, (385649/1000000)⟩⟩, ⟨.polynomial 24, [170, 5, 148], ⟨areaIndex (0,5,1), true, (339817/1000000)⟩⟩, ⟨.polynomial 25, [19, 13, 149], ⟨areaIndex (2,5,1), true, (24357/62500)⟩⟩, ⟨.polynomial 26, [8, 152, 150], ⟨areaIndex (4,5,1), true, (11663/40000)⟩⟩, ⟨.polynomial 27, [151, 149, 7], ⟨areaIndex (5,1,6), true, (161077/500000)⟩⟩, ⟨.polynomial 37, [190, 4, 6, 185, 143], ⟨areaIndex (0,2,4), true, (40579/250000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (0,2,4), true, (40579/250000)⟩, ⟨areaIndex (5,1,6), true, (161077/500000)⟩, ⟨areaIndex (4,5,1), true, (11663/40000)⟩, ⟨areaIndex (2,5,1), true, (24357/62500)⟩, ⟨areaIndex (0,5,1), true, (339817/1000000)⟩, ⟨areaIndex (0,4,1), true, (385649/1000000)⟩, ⟨areaIndex (0,2,7), true, (30109/100000)⟩, ⟨areaIndex (0,2,1), true, (56733/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 35, [5, 176, 179, 4, 142], ⟨areaIndex (0,1,6), true, (4889/50000)⟩⟩, ⟨.polynomial 1, [192, 167, 8, 172, 149], ⟨areaIndex (2,3,1), true, (95437/1000000)⟩⟩, ⟨.polynomial 28, [23, 155, 177, 4, 142], ⟨areaIndex (4,5,7), true, (21127/200000)⟩⟩, ⟨.polynomial 4, [169, 4, 166, 5, 142], ⟨areaIndex (4,1,6), true, (24401/125000)⟩⟩, ⟨.polynomial 36, [7, 183, 5, 4, 167, 25, 145], ⟨areaIndex (2,5,6), true, (87077/500000)⟩⟩, ⟨.polynomial 7, [3, 181, 168, 190, 17, 9, 152], ⟨areaIndex (3,1,6), true, (11601/100000)⟩⟩, ⟨.polynomial 8, [27, 169, 182, 172, 185, 9, 152], ⟨areaIndex (4,5,6), true, (272991/1000000)⟩⟩, ⟨.polynomial 9, [186, 24, 179, 173, 26, 170, 153], ⟨areaIndex (4,6,7), true, (213909/1000000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (4,6,7), true, (213909/1000000)⟩, ⟨areaIndex (4,5,6), true, (272991/1000000)⟩, ⟨areaIndex (3,1,6), true, (11601/100000)⟩, ⟨areaIndex (2,5,6), true, (87077/500000)⟩, ⟨areaIndex (4,1,6), true, (24401/125000)⟩, ⟨areaIndex (4,5,7), true, (21127/200000)⟩, ⟨areaIndex (2,3,1), true, (95437/1000000)⟩, ⟨areaIndex (0,1,6), true, (4889/50000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 10, [194, 171, 169, 196, 13, 20, 152], ⟨areaIndex (2,4,6), true, (29943/200000)⟩⟩, ⟨.polynomial 13, [175, 160, 172, 6, 0, 162, 22], ⟨areaIndex (2,5,7), true, (123771/1000000)⟩⟩, ⟨.polynomial 29, [171, 161, 4, 7, 26, 163, 23], ⟨areaIndex (3,5,7), true, (139947/1000000)⟩⟩, ⟨.polynomial 16, [190, 187, 4], ⟨areaIndex (0,4,5), true, (458991/1000000)⟩⟩, ⟨.polynomial 17, [191, 11, 8], ⟨areaIndex (0,4,1), true, (96497/250000)⟩⟩, ⟨.polynomial 18, [192, 185, 5], ⟨areaIndex (0,4,7), true, (399909/1000000)⟩⟩, ⟨.polynomial 30, [11, 169, 167], ⟨areaIndex (4,5,1), true, (58327/200000)⟩⟩, ⟨.polynomial 19, [21, 161], ⟨areaIndex (2,1,7), true, (173529/1000000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (2,1,7), true, (173529/1000000)⟩, ⟨areaIndex (4,5,1), true, (58327/200000)⟩, ⟨areaIndex (0,4,7), true, (399909/1000000)⟩, ⟨areaIndex (0,4,1), true, (96497/250000)⟩, ⟨areaIndex (0,4,5), true, (458991/1000000)⟩, ⟨areaIndex (3,5,7), true, (139947/1000000)⟩, ⟨areaIndex (2,5,7), true, (123771/1000000)⟩, ⟨areaIndex (2,4,6), true, (29943/200000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 32, [177, 29], ⟨areaIndex (3,4,6), true, (212513/1000000)⟩⟩, ⟨.polynomial 33, [21], ⟨areaIndex (0,3,1), true, (339817/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,1, true⟩, [160, 11, 194, 197, 5, 22], ⟨areaIndex (0,1,6), true, (3913/40000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 4,1, true⟩, [161, 12, 195, 198, 160, 4], ⟨areaIndex (4,1,6), false, (255351/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [161, 16, 1, 199, 211, 191, 18], ⟨areaIndex (2,3,6), true, (933/10000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [161, 174, 31, 196, 9, 6], ⟨areaIndex (4,5,7), true, (105771/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [159, 172, 180, 11, 4, 26, 195], ⟨areaIndex (0,1,7), true, (153967/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [160, 173, 181, 12, 17, 24, 100], ⟨areaIndex (1,6,7), true, (136207/1000000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (1,6,7), true, (136207/1000000)⟩, ⟨areaIndex (0,1,7), true, (153967/1000000)⟩, ⟨areaIndex (4,5,7), true, (105771/1000000)⟩, ⟨areaIndex (2,3,6), true, (933/10000)⟩, ⟨areaIndex (4,1,6), false, (255351/500000)⟩, ⟨areaIndex (0,1,6), true, (3913/40000)⟩, ⟨areaIndex (0,3,1), true, (339817/1000000)⟩, ⟨areaIndex (3,4,6), true, (212513/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,6, true⟩, [160, 177, 179, 2, 15, 19, 187], ⟨areaIndex (2,6,7), true, (28819/250000)⟩⟩, ⟨.polynomial 34, [213, 6, 188], ⟨areaIndex (0,2,1), true, (11353/40000)⟩⟩, ⟨.polynomial 22, [214, 198, 1], ⟨areaIndex (0,2,7), true, (75319/250000)⟩⟩, ⟨.polynomial 0, [206, 8, 23], ⟨areaIndex (0,4,1), true, (386033/1000000)⟩⟩, ⟨.polynomial 24, [203, 5, 181], ⟨areaIndex (0,5,1), true, (339967/1000000)⟩⟩, ⟨.polynomial 25, [19, 13, 182], ⟨areaIndex (2,5,1), true, (3903/10000)⟩⟩, ⟨.polynomial 26, [8, 185, 183], ⟨areaIndex (4,5,1), true, (291771/1000000)⟩⟩, ⟨.polynomial 27, [184, 182, 7], ⟨areaIndex (5,1,6), true, (322207/1000000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (5,1,6), true, (322207/1000000)⟩, ⟨areaIndex (4,5,1), true, (291771/1000000)⟩, ⟨areaIndex (2,5,1), true, (3903/10000)⟩, ⟨areaIndex (0,5,1), true, (339967/1000000)⟩, ⟨areaIndex (0,4,1), true, (386033/1000000)⟩, ⟨areaIndex (0,2,7), true, (75319/250000)⟩, ⟨areaIndex (0,2,1), true, (11353/40000)⟩, ⟨areaIndex (2,6,7), true, (28819/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 37, [223, 4, 6, 218, 176], ⟨areaIndex (0,2,4), true, (162431/1000000)⟩⟩, ⟨.polynomial 35, [5, 209, 212, 4, 175], ⟨areaIndex (0,1,6), true, (24463/250000)⟩⟩, ⟨.polynomial 1, [225, 200, 8, 205, 182], ⟨areaIndex (2,3,1), true, (47729/500000)⟩⟩, ⟨.polynomial 28, [23, 188, 210, 4, 175], ⟨areaIndex (4,5,7), true, (10579/100000)⟩⟩, ⟨.polynomial 4, [202, 4, 199, 5, 175], ⟨areaIndex (4,1,6), true, (195257/1000000)⟩⟩, ⟨.polynomial 36, [7, 216, 5, 4, 200, 25, 178], ⟨areaIndex (2,5,6), true, (174399/1000000)⟩⟩, ⟨.polynomial 7, [3, 214, 201, 223, 17, 9, 185], ⟨areaIndex (3,1,6), true, (116039/1000000)⟩⟩, ⟨.polynomial 8, [27, 202, 215, 205, 218, 9, 185], ⟨areaIndex (4,5,6), true, (273311/1000000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (4,5,6), true, (273311/1000000)⟩, ⟨areaIndex (3,1,6), true, (116039/1000000)⟩, ⟨areaIndex (2,5,6), true, (174399/1000000)⟩, ⟨areaIndex (4,1,6), true, (195257/1000000)⟩, ⟨areaIndex (4,5,7), true, (10579/100000)⟩, ⟨areaIndex (2,3,1), true, (47729/500000)⟩, ⟨areaIndex (0,1,6), true, (24463/250000)⟩, ⟨areaIndex (0,2,4), true, (162431/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 9, [219, 24, 212, 206, 26, 203, 186], ⟨areaIndex (4,6,7), true, (214119/1000000)⟩⟩, ⟨.polynomial 10, [227, 204, 202, 229, 13, 20, 185], ⟨areaIndex (2,4,6), true, (9361/62500)⟩⟩, ⟨.polynomial 13, [208, 193, 205, 6, 0, 195, 22], ⟨areaIndex (2,5,7), true, (61913/500000)⟩⟩, ⟨.polynomial 29, [204, 194, 4, 7, 26, 196, 23], ⟨areaIndex (3,5,7), true, (140023/1000000)⟩⟩, ⟨.polynomial 16, [223, 220, 4], ⟨areaIndex (0,4,5), true, (459311/1000000)⟩⟩, ⟨.polynomial 17, [224, 11, 8], ⟨areaIndex (0,4,1), true, (386109/1000000)⟩⟩, ⟨.polynomial 18, [225, 218, 5], ⟨areaIndex (0,4,7), true, (400119/1000000)⟩⟩, ⟨.polynomial 30, [11, 202, 200], ⟨areaIndex (4,5,1), true, (29179/100000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (4,5,1), true, (29179/100000)⟩, ⟨areaIndex (0,4,7), true, (400119/1000000)⟩, ⟨areaIndex (0,4,1), true, (386109/1000000)⟩, ⟨areaIndex (0,4,5), true, (459311/1000000)⟩, ⟨areaIndex (3,5,7), true, (140023/1000000)⟩, ⟨areaIndex (2,5,7), true, (61913/500000)⟩, ⟨areaIndex (2,4,6), true, (9361/62500)⟩, ⟨areaIndex (4,6,7), true, (214119/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 19, [21, 194], ⟨areaIndex (2,1,7), true, (43409/250000)⟩⟩, ⟨.polynomial 32, [210, 29], ⟨areaIndex (3,4,6), true, (10627/50000)⟩⟩, ⟨.polynomial 33, [21], ⟨areaIndex (0,3,1), true, (339967/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,1, true⟩, [193, 11, 227, 230, 5, 22], ⟨areaIndex (0,1,6), true, (48931/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 4,1, true⟩, [194, 12, 228, 231, 193, 4], ⟨areaIndex (4,1,6), false, (510681/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [194, 16, 1, 232, 244, 224, 18], ⟨areaIndex (2,3,6), true, (93303/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [194, 207, 31, 229, 9, 6], ⟨areaIndex (4,5,7), true, (52919/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [192, 205, 213, 11, 4, 26, 228], ⟨areaIndex (0,1,7), true, (38501/250000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (0,1,7), true, (38501/250000)⟩, ⟨areaIndex (4,5,7), true, (52919/500000)⟩, ⟨areaIndex (2,3,6), true, (93303/1000000)⟩, ⟨areaIndex (4,1,6), false, (510681/1000000)⟩, ⟨areaIndex (0,1,6), true, (48931/500000)⟩, ⟨areaIndex (0,3,1), true, (339967/1000000)⟩, ⟨areaIndex (3,4,6), true, (10627/50000)⟩, ⟨areaIndex (2,1,7), true, (43409/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [193, 206, 214, 12, 17, 24, 133], ⟨areaIndex (1,6,7), true, (136217/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, true⟩, [193, 210, 212, 2, 15, 19, 220], ⟨areaIndex (2,6,7), true, (4613/40000)⟩⟩, ⟨.polynomial 34, [246, 6, 221], ⟨areaIndex (0,2,1), true, (141931/500000)⟩⟩, ⟨.polynomial 22, [247, 231, 1], ⟨areaIndex (0,2,7), true, (12053/40000)⟩⟩, ⟨.polynomial 0, [239, 8, 23], ⟨areaIndex (0,4,1), true, (386119/1000000)⟩⟩, ⟨.polynomial 24, [236, 5, 214], ⟨areaIndex (0,5,1), true, (85001/250000)⟩⟩, ⟨.polynomial 25, [19, 13, 215], ⟨areaIndex (2,5,1), true, (195231/500000)⟩⟩, ⟨.polynomial 26, [8, 218, 216], ⟨areaIndex (4,5,1), true, (145919/500000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (4,5,1), true, (145919/500000)⟩, ⟨areaIndex (2,5,1), true, (195231/500000)⟩, ⟨areaIndex (0,5,1), true, (85001/250000)⟩, ⟨areaIndex (0,4,1), true, (386119/1000000)⟩, ⟨areaIndex (0,2,7), true, (12053/40000)⟩, ⟨areaIndex (0,2,1), true, (141931/500000)⟩, ⟨areaIndex (2,6,7), true, (4613/40000)⟩, ⟨areaIndex (1,6,7), true, (136217/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 27, [217, 215, 7], ⟨areaIndex (5,1,6), true, (322217/1000000)⟩⟩, ⟨.polynomial 37, [256, 4, 6, 251, 209], ⟨areaIndex (0,2,4), true, (162457/1000000)⟩⟩, ⟨.polynomial 35, [5, 242, 245, 4, 208], ⟨areaIndex (0,1,6), true, (24467/250000)⟩⟩, ⟨.polynomial 1, [258, 233, 8, 238, 215], ⟨areaIndex (2,3,1), true, (95463/1000000)⟩⟩, ⟨.polynomial 28, [23, 221, 243, 4, 208], ⟨areaIndex (4,5,7), true, (21169/200000)⟩⟩, ⟨.polynomial 4, [235, 4, 232, 5, 208], ⟨areaIndex (4,1,6), true, (195269/1000000)⟩⟩, ⟨.polynomial 36, [7, 249, 5, 4, 233, 25, 211], ⟨areaIndex (2,5,6), true, (174471/1000000)⟩⟩, ⟨.polynomial 7, [3, 247, 234, 256, 17, 9, 218], ⟨areaIndex (3,1,6), true, (58023/500000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (3,1,6), true, (58023/500000)⟩, ⟨areaIndex (2,5,6), true, (174471/1000000)⟩, ⟨areaIndex (4,1,6), true, (195269/1000000)⟩, ⟨areaIndex (4,5,7), true, (21169/200000)⟩, ⟨areaIndex (2,3,1), true, (95463/1000000)⟩, ⟨areaIndex (0,1,6), true, (24467/250000)⟩, ⟨areaIndex (0,2,4), true, (162457/1000000)⟩, ⟨areaIndex (5,1,6), true, (322217/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 8, [27, 235, 248, 238, 251, 9, 218], ⟨areaIndex (4,5,6), true, (54683/200000)⟩⟩, ⟨.polynomial 9, [252, 24, 245, 239, 26, 236, 219], ⟨areaIndex (4,6,7), true, (214187/1000000)⟩⟩, ⟨.polynomial 10, [260, 237, 235, 262, 13, 20, 218], ⟨areaIndex (2,4,6), true, (14979/100000)⟩⟩, ⟨.polynomial 13, [241, 226, 238, 6, 0, 228, 22], ⟨areaIndex (2,5,7), true, (30961/250000)⟩⟩, ⟨.polynomial 29, [237, 227, 4, 7, 26, 229, 23], ⟨areaIndex (3,5,7), true, (8753/62500)⟩⟩, ⟨.polynomial 16, [256, 253, 4], ⟨areaIndex (0,4,5), true, (91883/200000)⟩⟩, ⟨.polynomial 17, [257, 11, 8], ⟨areaIndex (0,4,1), true, (386137/1000000)⟩⟩, ⟨.polynomial 18, [258, 251, 5], ⟨areaIndex (0,4,7), true, (400187/1000000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (0,4,7), true, (400187/1000000)⟩, ⟨areaIndex (0,4,1), true, (386137/1000000)⟩, ⟨areaIndex (0,4,5), true, (91883/200000)⟩, ⟨areaIndex (3,5,7), true, (8753/62500)⟩, ⟨areaIndex (2,5,7), true, (30961/250000)⟩, ⟨areaIndex (2,4,6), true, (14979/100000)⟩, ⟨areaIndex (4,6,7), true, (214187/1000000)⟩, ⟨areaIndex (4,5,6), true, (54683/200000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 30, [11, 235, 233], ⟨areaIndex (4,5,1), true, (58369/200000)⟩⟩, ⟨.polynomial 19, [21, 227], ⟨areaIndex (2,1,7), true, (34733/200000)⟩⟩, ⟨.polynomial 32, [243, 29], ⟨areaIndex (3,4,6), true, (53137/250000)⟩⟩, ⟨.polynomial 33, [21], ⟨areaIndex (0,3,1), true, (85001/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,1, true⟩, [226, 11, 260, 263, 5, 22], ⟨areaIndex (0,1,6), true, (97871/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 4,1, true⟩, [227, 12, 261, 264, 226, 4], ⟨areaIndex (4,1,6), false, (255337/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [227, 16, 1, 265, 277, 257, 18], ⟨areaIndex (2,3,6), true, (11663/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [227, 240, 31, 262, 9, 6], ⟨areaIndex (4,5,7), true, (105861/1000000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (4,5,7), true, (105861/1000000)⟩, ⟨areaIndex (2,3,6), true, (11663/125000)⟩, ⟨areaIndex (4,1,6), false, (255337/500000)⟩, ⟨areaIndex (0,1,6), true, (97871/1000000)⟩, ⟨areaIndex (0,3,1), true, (85001/250000)⟩, ⟨areaIndex (3,4,6), true, (53137/250000)⟩, ⟨areaIndex (2,1,7), true, (34733/200000)⟩, ⟨areaIndex (4,5,1), true, (58369/200000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [225, 238, 246, 11, 4, 26, 261], ⟨areaIndex (0,1,7), true, (154013/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [226, 239, 247, 12, 17, 24, 166], ⟨areaIndex (1,6,7), true, (136219/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, true⟩, [226, 243, 245, 2, 15, 19, 253], ⟨areaIndex (2,6,7), true, (115339/1000000)⟩⟩, ⟨.polynomial 34, [279, 6, 254], ⟨areaIndex (0,2,1), true, (283871/1000000)⟩⟩, ⟨.polynomial 22, [280, 264, 1], ⟨areaIndex (0,2,7), true, (301339/1000000)⟩⟩, ⟨.polynomial 0, [272, 8, 23], ⟨areaIndex (0,4,1), true, (19307/50000)⟩⟩, ⟨.polynomial 24, [269, 5, 247], ⟨areaIndex (0,5,1), true, (340013/1000000)⟩⟩, ⟨.polynomial 25, [19, 13, 248], ⟨areaIndex (2,5,1), true, (390509/1000000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (2,5,1), true, (390509/1000000)⟩, ⟨areaIndex (0,5,1), true, (340013/1000000)⟩, ⟨areaIndex (0,4,1), true, (19307/50000)⟩, ⟨areaIndex (0,2,7), true, (301339/1000000)⟩, ⟨areaIndex (0,2,1), true, (283871/1000000)⟩, ⟨areaIndex (2,6,7), true, (115339/1000000)⟩, ⟨areaIndex (1,6,7), true, (136219/1000000)⟩, ⟨areaIndex (0,1,7), true, (154013/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 26, [8, 251, 249], ⟨areaIndex (4,5,1), true, (291861/1000000)⟩⟩, ⟨.polynomial 27, [250, 248, 7], ⟨areaIndex (5,1,6), true, (322219/1000000)⟩⟩, ⟨.polynomial 37, [289, 4, 6, 284, 242], ⟨areaIndex (0,2,4), true, (5077/31250)⟩⟩, ⟨.polynomial 35, [5, 275, 278, 4, 241], ⟨areaIndex (0,1,6), true, (6117/62500)⟩⟩, ⟨.polynomial 1, [291, 266, 8, 271, 248], ⟨areaIndex (2,3,1), true, (19093/200000)⟩⟩, ⟨.polynomial 28, [23, 254, 276, 4, 241], ⟨areaIndex (4,5,7), true, (105863/1000000)⟩⟩, ⟨.polynomial 4, [268, 4, 265, 5, 241], ⟨areaIndex (4,1,6), true, (195273/1000000)⟩⟩, ⟨.polynomial 36, [7, 282, 5, 4, 266, 25, 244], ⟨areaIndex (2,5,6), true, (87247/500000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (2,5,6), true, (87247/500000)⟩, ⟨areaIndex (4,1,6), true, (195273/1000000)⟩, ⟨areaIndex (4,5,7), true, (105863/1000000)⟩, ⟨areaIndex (2,3,1), true, (19093/200000)⟩, ⟨areaIndex (0,1,6), true, (6117/62500)⟩, ⟨areaIndex (0,2,4), true, (5077/31250)⟩, ⟨areaIndex (5,1,6), true, (322219/1000000)⟩, ⟨areaIndex (4,5,1), true, (291861/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 7, [3, 280, 267, 289, 17, 9, 251], ⟨areaIndex (3,1,6), true, (7253/62500)⟩⟩, ⟨.polynomial 8, [27, 268, 281, 271, 284, 9, 251], ⟨areaIndex (4,5,6), true, (273447/1000000)⟩⟩, ⟨.polynomial 9, [285, 24, 278, 272, 26, 269, 252], ⟨areaIndex (4,6,7), true, (3347/15625)⟩⟩, ⟨.polynomial 10, [293, 270, 268, 295, 13, 20, 251], ⟨areaIndex (2,4,6), true, (74897/500000)⟩⟩, ⟨.polynomial 13, [274, 259, 271, 6, 0, 261, 22], ⟨areaIndex (2,5,7), true, (2477/20000)⟩⟩, ⟨.polynomial 29, [270, 260, 4, 7, 26, 262, 23], ⟨areaIndex (3,5,7), true, (17507/125000)⟩⟩, ⟨.polynomial 38, [295, 259, 15, 268, 26, 260, 248], ⟨areaIndex (0,7,9), true, (23437/200000)⟩⟩, ⟨.polynomial 16, [290, 287, 5], ⟨areaIndex (0,4,5), true, (459447/1000000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (0,4,5), true, (459447/1000000)⟩, ⟨areaIndex (0,7,9), true, (23437/200000)⟩, ⟨areaIndex (3,5,7), true, (17507/125000)⟩, ⟨areaIndex (2,5,7), true, (2477/20000)⟩, ⟨areaIndex (2,4,6), true, (74897/500000)⟩, ⟨areaIndex (4,6,7), true, (3347/15625)⟩, ⟨areaIndex (4,5,6), true, (273447/1000000)⟩, ⟨areaIndex (3,1,6), true, (7253/62500)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 17, [291, 12, 9], ⟨areaIndex (0,4,1), true, (77229/200000)⟩⟩, ⟨.polynomial 18, [292, 285, 6], ⟨areaIndex (0,4,7), true, (25013/62500)⟩⟩, ⟨.polynomial 30, [12, 269, 267], ⟨areaIndex (4,5,1), true, (291863/1000000)⟩⟩, ⟨.polynomial 19, [22, 261], ⟨areaIndex (2,1,7), true, (173673/1000000)⟩⟩, ⟨.polynomial 33, [21], ⟨areaIndex (0,3,1), true, (340013/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [263, 280, 17, 305, 6, 279, 266], ⟨areaIndex (6,7,9), true, (98189/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,1, true⟩, [260, 12, 294, 297, 5, 23], ⟨areaIndex (0,1,6), true, (97873/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 4,1, true⟩, [261, 13, 295, 298, 260, 4], ⟨areaIndex (4,1,6), false, (510671/1000000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (4,1,6), false, (510671/1000000)⟩, ⟨areaIndex (0,1,6), true, (97873/1000000)⟩, ⟨areaIndex (6,7,9), true, (98189/1000000)⟩, ⟨areaIndex (0,3,1), true, (340013/1000000)⟩, ⟨areaIndex (2,1,7), true, (173673/1000000)⟩, ⟨areaIndex (4,5,1), true, (291863/1000000)⟩, ⟨areaIndex (0,4,7), true, (25013/62500)⟩, ⟨areaIndex (0,4,1), true, (77229/200000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [260, 273, 31, 295, 8, 5], ⟨areaIndex (4,5,7), true, (26467/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [258, 271, 279, 11, 4, 26, 294], ⟨areaIndex (0,1,7), true, (4813/31250)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, true⟩, [258, 275, 277, 1, 14, 18, 285], ⟨areaIndex (2,6,7), true, (115343/1000000)⟩⟩, ⟨.polynomial 34, [311, 4, 286], ⟨areaIndex (0,2,1), true, (283873/1000000)⟩⟩, ⟨.polynomial 22, [312, 296, 1], ⟨areaIndex (0,2,7), true, (301343/1000000)⟩⟩, ⟨.polynomial 0, [304, 6, 22], ⟨areaIndex (0,4,1), true, (193073/500000)⟩⟩, ⟨.polynomial 24, [301, 4, 279], ⟨areaIndex (0,5,1), true, (21251/62500)⟩⟩, ⟨.polynomial 25, [18, 11, 280], ⟨areaIndex (2,5,1), true, (390523/1000000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (2,5,1), true, (390523/1000000)⟩, ⟨areaIndex (0,5,1), true, (21251/62500)⟩, ⟨areaIndex (0,4,1), true, (193073/500000)⟩, ⟨areaIndex (0,2,7), true, (301343/1000000)⟩, ⟨areaIndex (0,2,1), true, (283873/1000000)⟩, ⟨areaIndex (2,6,7), true, (115343/1000000)⟩, ⟨areaIndex (0,1,7), true, (4813/31250)⟩, ⟨areaIndex (4,5,7), true, (26467/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 26, [7, 283, 281], ⟨areaIndex (4,5,1), true, (72967/250000)⟩⟩, ⟨.polynomial 39, [280, 279, 11], ⟨areaIndex (5,6,9), true, (284189/1000000)⟩⟩, ⟨.polynomial 37, [321, 4, 6, 316, 274], ⟨areaIndex (0,2,4), true, (32493/200000)⟩⟩, ⟨.polynomial 35, [5, 307, 310, 4, 273], ⟨areaIndex (0,1,6), true, (48937/500000)⟩⟩, ⟨.polynomial 36, [4, 311, 34, 1, 295, 20, 273], ⟨areaIndex (2,5,6), true, (349/2000)⟩⟩, ⟨.polynomial 7, [32, 309, 296, 318, 46, 6, 280], ⟨areaIndex (3,1,6), true, (116049/1000000)⟩⟩, ⟨.polynomial 8, [22, 297, 310, 300, 313, 6, 280], ⟨areaIndex (4,5,6), true, (273457/1000000)⟩⟩, ⟨.polynomial 9, [314, 19, 307, 301, 21, 298, 281], ⟨areaIndex (4,6,7), true, (107107/500000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (4,6,7), true, (107107/500000)⟩, ⟨areaIndex (4,5,6), true, (273457/1000000)⟩, ⟨areaIndex (3,1,6), true, (116049/1000000)⟩, ⟨areaIndex (2,5,6), true, (349/2000)⟩, ⟨areaIndex (0,1,6), true, (48937/500000)⟩, ⟨areaIndex (0,2,4), true, (32493/200000)⟩, ⟨areaIndex (5,6,9), true, (284189/1000000)⟩, ⟨areaIndex (4,5,1), true, (72967/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 10, [322, 299, 297, 324, 10, 49, 280], ⟨areaIndex (2,4,6), true, (29959/200000)⟩⟩, ⟨.polynomial 13, [303, 288, 300, 16, 0, 290, 17], ⟨areaIndex (2,5,7), true, (123851/1000000)⟩⟩, ⟨.polynomial 38, [323, 287, 11, 296, 21, 288, 276], ⟨areaIndex (0,7,9), true, (58593/500000)⟩⟩, ⟨.polynomial 40, [327, 7, 302], ⟨areaIndex (0,2,1), true, (141937/500000)⟩⟩, ⟨.polynomial 16, [319, 316, 5], ⟨areaIndex (0,4,5), true, (459457/1000000)⟩⟩, ⟨.polynomial 18, [320, 313, 5], ⟨areaIndex (0,4,7), true, (200107/500000)⟩⟩, ⟨.polynomial 41, [317, 3, 292], ⟨areaIndex (0,5,9), true, (151593/500000)⟩⟩, ⟨.polynomial 19, [18, 289], ⟨areaIndex (2,1,7), true, (6947/40000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (2,1,7), true, (6947/40000)⟩, ⟨areaIndex (0,5,9), true, (151593/500000)⟩, ⟨areaIndex (0,4,7), true, (200107/500000)⟩, ⟨areaIndex (0,4,5), true, (459457/1000000)⟩, ⟨areaIndex (0,2,1), true, (141937/500000)⟩, ⟨areaIndex (0,7,9), true, (58593/500000)⟩, ⟨areaIndex (2,5,7), true, (123851/1000000)⟩, ⟨areaIndex (2,4,6), true, (29959/200000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 33, [17], ⟨areaIndex (0,3,1), true, (21251/62500)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 4,1, true⟩, [287, 10, 321, 324, 286, 16], ⟨areaIndex (4,1,6), false, (51067/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [286, 299, 24, 321, 5, 17], ⟨areaIndex (4,5,7), true, (10587/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, true⟩, [283, 300, 302, 0, 10, 14, 310], ⟨areaIndex (2,6,7), true, (23069/200000)⟩⟩, ⟨.polynomial 22, [336, 320, 0], ⟨areaIndex (0,2,7), true, (60269/200000)⟩⟩, ⟨.polynomial 25, [11, 5, 302], ⟨areaIndex (2,5,1), true, (195263/500000)⟩⟩, ⟨.polynomial 26, [3, 305, 303], ⟨areaIndex (4,5,1), true, (29187/100000)⟩⟩, ⟨.polynomial 8, [10, 314, 327, 317, 330, 1, 297], ⟨areaIndex (4,5,6), true, (13673/50000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (4,5,6), true, (13673/50000)⟩, ⟨areaIndex (4,5,1), true, (29187/100000)⟩, ⟨areaIndex (2,5,1), true, (195263/500000)⟩, ⟨areaIndex (0,2,7), true, (60269/200000)⟩, ⟨areaIndex (2,6,7), true, (23069/200000)⟩, ⟨areaIndex (4,5,7), true, (10587/100000)⟩, ⟨areaIndex (4,1,6), false, (51067/100000)⟩, ⟨areaIndex (0,3,1), true, (21251/62500)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 9, [331, 8, 324, 318, 10, 315, 298], ⟨areaIndex (4,6,7), true, (26777/125000)⟩⟩, ⟨.polynomial 13, [319, 304, 316, 6, 16, 306, 7], ⟨areaIndex (2,5,7), true, (30963/250000)⟩⟩, ⟨.polynomial 38, [339, 303, 27, 312, 9, 304, 292], ⟨areaIndex (0,7,9), true, (117187/1000000)⟩⟩, ⟨.polynomial 16, [334, 331, 3], ⟨areaIndex (0,4,5), true, (22973/50000)⟩⟩, ⟨.polynomial 42, [0, 13, 270], ⟨areaIndex (0,4,9), true, (256823/500000)⟩⟩, ⟨.polynomial 18, [336, 329, 4], ⟨areaIndex (0,4,7), true, (50027/125000)⟩⟩, ⟨.polynomial 41, [333, 3, 308], ⟨areaIndex (0,5,9), true, (303187/1000000)⟩⟩, ⟨.polynomial 43, [8], ⟨areaIndex (3,4,1), false, (70813/100000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (3,4,1), false, (70813/100000)⟩, ⟨areaIndex (0,5,9), true, (303187/1000000)⟩, ⟨areaIndex (0,4,7), true, (50027/125000)⟩, ⟨areaIndex (0,4,9), true, (256823/500000)⟩, ⟨areaIndex (0,4,5), true, (22973/50000)⟩, ⟨areaIndex (0,7,9), true, (117187/1000000)⟩, ⟨areaIndex (2,5,7), true, (30963/250000)⟩, ⟨areaIndex (4,6,7), true, (26777/125000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [306, 323, 28, 348, 5, 322, 309], ⟨areaIndex (6,7,9), true, (9819/100000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (6,7,9), true, (9819/100000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-141937/500000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-21251/62500),[])]
def factor2 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-256823/500000),[])]
def factor3 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-303187/1000000),[])]
def factor4 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((70813/100000),[])]
def factor8 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-1/5),[])]
def factor9 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-11663/125000),[])]
def factor11 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-284189/1000000),[])]
def factor12 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-48937/500000),[])]
def factor13 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-116049/1000000),[])]
def factor14 : Polynomial := [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8]), ((-60269/200000),[])]
def factor15 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-4813/31250),[])]
def factor16 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-30963/250000),[])]
def factor17 : Polynomial := [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6]), ((-322219/1000000),[])]
def factor18 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6]), ((-93/1000),[])]
def factor21 : Polynomial := [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-50027/125000),[])]
def factor23 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[2]),(-1,[4])]
def factor25 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation32
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation32
def factor32 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation33
def rel : Relation := Relation.quad (0,4,5,9) [6, 7] false
end CoordinateRelation33
def factor33 : Polynomial := [((32/125),[]), (-1,[0]), (-1,[3, 4]), (1,[4, 13]), (-1,[12]), (1,[0, 12])]
namespace CoordinateRelation34
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation34
def factor34 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
def factor35 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[1, 7]), (-1,[0, 1]), (1,[0, 6]), ((-93/1000),[])]
def factor38 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor39 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-9819/100000),[])]
def factor40 : Polynomial := [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6]), ((-93/1000),[])]
def factor41 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation42
def rel : Relation := Relation.quad (0,6,5,9) [7] false
end CoordinateRelation42
def factor42 : Polynomial := [(-1,[4, 7]), (1,[6]), (-1,[0, 6]), (1,[4, 13]), (-1,[12]), (1,[0, 12]), ((-449/1000),[])]
namespace CoordinateRelation43
def rel : Relation := Relation.quad (4,5,9,1) [7] false
end CoordinateRelation43
def factor43 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[12]), ((551/1000),[]), (1,[5, 12]), (-1,[5])]
namespace CoordinateRelation44
def rel : Relation := Relation.quad (5,9,1,6) [7] false
end CoordinateRelation44
def factor44 : Polynomial := [(-1,[4, 7]), (-1,[5, 6]), (1,[6]), (1,[4, 13]), (1,[5, 12]), (-1,[12]), ((-449/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state37, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨areaIndex (0,2,1), true, (141937/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((141937/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,3,1), true, (21251/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((21251/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,9), true, (256823/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((256823/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,5,9), true, (303187/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((303187/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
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
  · have he := hb (⟨areaIndex (2,4,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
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
  · have he := hb (⟨areaIndex (3,4,1), false, (70813/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((70813/100000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,9), true, (1/5)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((1/5):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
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
  · have he := hb (⟨areaIndex (2,3,6), true, (11663/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((11663/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,6,9), true, (284189/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((284189/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,6), true, (48937/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((48937/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,1,6), true, (116049/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((116049/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,2,7), true, (60269/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)
    change (((60269/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,7), true, (4813/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((4813/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,7), true, (30963/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((30963/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,1,6), true, (322219/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change (((322219/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,6,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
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
  · have he := hb (⟨areaIndex (2,1,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,7), true, (50027/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((50027/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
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
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (0,4,5,9) [6, 7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation33.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation33.rel.index facts true).getD [] = (CoordinateRelation33.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation33.rel.terms) hs (by decide +kernel) hr
    unfold factor33
    norm_num [CoordinateRelation33.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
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
  · have he := hb (⟨areaIndex (0,2,3), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,2,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,6)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,7,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (6,7,9), true, (9819/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((9819/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,5,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,6,5,9) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation42.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation42.rel.index facts true).getD [] = (CoordinateRelation42.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation42.rel.terms) hs (by decide +kernel) hr
    unfold factor42
    norm_num [CoordinateRelation42.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (4,5,9,1) [7] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (5,9,1,6) [7] false (by decide +kernel)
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

def terminalBox : Box := [((244941/1000000),(332253/1000000)), ((84977/200000),(94061/200000)), ((88099/125000),(100571/125000)), ((646827/1000000),(70229/100000)), ((41739/62500),(100571/125000)), ((36891/50000),(12597/15625)), ((77459/500000),(51799/250000)), ((2803/8000),(82187/200000)), ((68207/250000),(588919/1000000)), ((74341/100000),(868183/1000000)), ((844619/1000000),1), ((226423/1000000),(193629/500000)), ((29871/200000),(317519/1000000)), ((185539/200000),1)]

def box0 : Box := [((31/251),(3833/10000)), ((94249/250000),(31657/55000)), ((538571/1000000),(220/251)), ((23343/55000),(220/251)), ((234707/500000),(220/251)), ((6167/10000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((23343/44000),1), ((31/251),(31657/55000)), ((31/251),(265293/500000)), ((168579/250000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(3833/10000)⟩, ⟨0,1,true,(94249/250000)⟩, ⟨0,5,true,(6167/10000)⟩, ⟨1,2,true,(90311/200000)⟩, ⟨2,13,true,(168579/250000)⟩, ⟨3,4,true,(234707/500000)⟩, ⟨3,12,false,(265293/500000)⟩, ⟨4,2,true,(538571/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(3833/10000)), ((94249/250000),(31657/55000)), ((538571/1000000),(432639/500000)), ((23343/55000),(157293/200000)), ((234707/500000),(220/251)), ((6167/10000),(220/251)), ((31/251),(220/251)), ((95543/500000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((185673/250000),1), ((93093/500000),(31657/55000)), ((31/251),(265293/500000)), ((155363/200000),1)]
def cutGroup1 : List Cut := [⟨4,11,true,(93093/500000)⟩, ⟨5,10,true,(615439/1000000)⟩, ⟨6,2,false,(432639/500000)⟩, ⟨6,10,true,(185673/250000)⟩, ⟨7,3,false,(157293/200000)⟩, ⟨8,13,true,(714677/1000000)⟩, ⟨9,13,true,(155363/200000)⟩, ⟨10,7,true,(95543/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(3833/10000)), ((94249/250000),(31657/55000)), ((538571/1000000),(432639/500000)), ((23343/55000),(157293/200000)), ((234707/500000),(220/251)), ((6167/10000),(220/251)), ((6499/50000),(136059/250000)), ((95543/500000),(76339/125000)), ((204539/1000000),(357739/500000)), ((291481/1000000),(220/251)), ((185673/250000),1), ((93093/500000),(31657/55000)), ((31/251),(525173/1000000)), ((155363/200000),1)]
def cutGroup2 : List Cut := [⟨11,7,false,(124517/200000)⟩, ⟨11,12,false,(525173/1000000)⟩, ⟨12,6,true,(6499/50000)⟩, ⟨13,6,false,(136059/250000)⟩, ⟨13,7,false,(76339/125000)⟩, ⟨14,9,true,(291481/1000000)⟩, ⟨15,8,true,(204539/1000000)⟩, ⟨16,8,false,(357739/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(3833/10000)), ((94249/250000),(31657/55000)), ((538571/1000000),(432639/500000)), ((23343/55000),(157293/200000)), ((234707/500000),(220/251)), ((6167/10000),(220/251)), ((6499/50000),(301617/1000000)), ((127809/500000),(258493/500000)), ((204539/1000000),(161721/250000)), ((58527/100000),(220/251)), ((185673/250000),1), ((93093/500000),(31657/55000)), ((31/251),(525173/1000000)), ((155363/200000),1)]
def cutGroup3 : List Cut := [⟨17,7,false,(14639/25000)⟩, ⟨18,8,false,(177699/250000)⟩, ⟨19,9,true,(286513/500000)⟩, ⟨20,7,true,(127809/500000)⟩, ⟨21,6,false,(301617/1000000)⟩, ⟨21,7,false,(258493/500000)⟩, ⟨22,9,true,(58527/100000)⟩, ⟨23,8,false,(161721/250000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((190463/1000000),(3833/10000)), ((94249/250000),(31657/55000)), ((4957/8000),(843961/1000000)), ((217479/500000),(157293/200000)), ((234707/500000),(843961/1000000)), ((6167/10000),(220/251)), ((6499/50000),(301617/1000000)), ((127809/500000),(258493/500000)), ((204539/1000000),(161721/250000)), ((58527/100000),(220/251)), ((185673/250000),1), ((190463/1000000),(54197/100000)), ((31/251),(525173/1000000)), ((155363/200000),1)]
def cutGroup4 : List Cut := [⟨24,4,false,(432639/500000)⟩, ⟨25,0,true,(190463/1000000)⟩, ⟨25,2,true,(4957/8000)⟩, ⟨26,11,true,(190463/1000000)⟩, ⟨27,2,false,(843961/1000000)⟩, ⟨27,3,true,(217479/500000)⟩, ⟨27,11,false,(54197/100000)⟩, ⟨28,4,false,(843961/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((99579/500000),(3833/10000)), ((94249/250000),(263499/500000)), ((4957/8000),(843961/1000000)), ((298553/500000),(157293/200000)), ((576431/1000000),(843961/1000000)), ((308547/500000),(174183/200000)), ((6499/50000),(301617/1000000)), ((127809/500000),(258493/500000)), ((204539/1000000),(161721/250000)), ((58527/100000),(220/251)), ((185673/250000),1), ((190463/1000000),(54197/100000)), ((136673/1000000),(500983/1000000)), ((155363/200000),1)]
def cutGroup5 : List Cut := [⟨29,5,false,(174183/200000)⟩, ⟨30,12,true,(136673/1000000)⟩, ⟨31,1,false,(263499/500000)⟩, ⟨31,3,true,(298553/500000)⟩, ⟨32,5,true,(308547/500000)⟩, ⟨33,12,false,(500983/1000000)⟩, ⟨34,4,true,(576431/1000000)⟩, ⟨35,0,true,(99579/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((99579/500000),(332253/1000000)), ((52823/125000),(263499/500000)), ((4957/8000),(41781/50000)), ((298553/500000),(157293/200000)), ((576431/1000000),(843961/1000000)), ((36891/50000),(174183/200000)), ((6499/50000),(301617/1000000)), ((127809/500000),(258493/500000)), ((204539/1000000),(161721/250000)), ((58527/100000),(220/251)), ((844619/1000000),1), ((6897/31250),(54197/100000)), ((69221/500000),(14543/31250)), ((155363/200000),1)]
def cutGroup6 : List Cut := [⟨0,0,false,(332253/1000000)⟩, ⟨0,1,true,(52823/125000)⟩, ⟨0,5,true,(36891/50000)⟩, ⟨3,12,false,(14543/31250)⟩, ⟨36,12,true,(69221/500000)⟩, ⟨4,11,true,(6897/31250)⟩, ⟨6,2,false,(41781/50000)⟩, ⟨6,10,true,(844619/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((99579/500000),(332253/1000000)), ((52823/125000),(263499/500000)), ((4957/8000),(41781/50000)), ((298553/500000),(70229/100000)), ((576431/1000000),(843961/1000000)), ((36891/50000),(868183/1000000)), ((146293/1000000),(301617/1000000)), ((52329/200000),(258493/500000)), ((204539/1000000),(161721/250000)), ((58527/100000),(868183/1000000)), ((844619/1000000),1), ((6897/31250),(54197/100000)), ((69221/500000),(459067/1000000)), ((445511/500000),1)]
def cutGroup7 : List Cut := [⟨7,3,false,(70229/100000)⟩, ⟨8,13,true,(174467/200000)⟩, ⟨9,5,false,(868183/1000000)⟩, ⟨9,13,true,(445511/500000)⟩, ⟨37,7,true,(52329/200000)⟩, ⟨11,12,false,(459067/1000000)⟩, ⟨12,6,true,(146293/1000000)⟩, ⟨38,9,false,(868183/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((99579/500000),(332253/1000000)), ((84977/200000),(263499/500000)), ((4957/8000),(41781/50000)), ((298553/500000),(70229/100000)), ((576431/1000000),(843961/1000000)), ((36891/50000),(868183/1000000)), ((146293/1000000),(51799/250000)), ((2803/8000),(450707/1000000)), ((68207/250000),(310591/500000)), ((74341/100000),(868183/1000000)), ((844619/1000000),1), ((6897/31250),(54197/100000)), ((69221/500000),(459067/1000000)), ((445511/500000),1)]
def cutGroup8 : List Cut := [⟨15,8,true,(230209/1000000)⟩, ⟨18,8,false,(310591/500000)⟩, ⟨39,8,true,(68207/250000)⟩, ⟨19,9,true,(74341/100000)⟩, ⟨20,7,true,(2803/8000)⟩, ⟨21,1,true,(84977/200000)⟩, ⟨21,6,false,(51799/250000)⟩, ⟨21,7,false,(450707/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((23771/100000),(332253/1000000)), ((84977/200000),(263499/500000)), ((88099/125000),(100571/125000)), ((298553/500000),(70229/100000)), ((576431/1000000),(41781/50000)), ((36891/50000),(868183/1000000)), ((77459/500000),(51799/250000)), ((2803/8000),(82187/200000)), ((68207/250000),(588919/1000000)), ((74341/100000),(868183/1000000)), ((844619/1000000),1), ((226423/1000000),(54197/100000)), ((69221/500000),(459067/1000000)), ((445511/500000),1)]
def cutGroup9 : List Cut := [⟨23,8,false,(588919/1000000)⟩, ⟨40,0,true,(23771/100000)⟩, ⟨40,6,true,(77459/500000)⟩, ⟨40,7,false,(82187/200000)⟩, ⟨24,4,false,(41781/50000)⟩, ⟨25,2,true,(88099/125000)⟩, ⟨26,11,true,(226423/1000000)⟩, ⟨27,2,false,(100571/125000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((23771/100000),(332253/1000000)), ((84977/200000),(94061/200000)), ((88099/125000),(100571/125000)), ((646827/1000000),(70229/100000)), ((298553/500000),(100571/125000)), ((36891/50000),(860387/1000000)), ((77459/500000),(51799/250000)), ((2803/8000),(82187/200000)), ((68207/250000),(588919/1000000)), ((74341/100000),(868183/1000000)), ((844619/1000000),1), ((226423/1000000),(193629/500000)), ((29871/200000),(8997/20000)), ((445511/500000),1)]
def cutGroup10 : List Cut := [⟨27,11,false,(193629/500000)⟩, ⟨28,4,false,(100571/125000)⟩, ⟨29,5,false,(860387/1000000)⟩, ⟨29,12,false,(8997/20000)⟩, ⟨30,12,true,(29871/200000)⟩, ⟨41,4,true,(298553/500000)⟩, ⟨31,1,false,(94061/200000)⟩, ⟨31,3,true,(646827/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((23771/100000),(332253/1000000)), ((84977/200000),(94061/200000)), ((88099/125000),(100571/125000)), ((646827/1000000),(70229/100000)), ((41739/62500),(100571/125000)), ((36891/50000),(12597/15625)), ((77459/500000),(51799/250000)), ((2803/8000),(82187/200000)), ((68207/250000),(588919/1000000)), ((74341/100000),(868183/1000000)), ((844619/1000000),1), ((226423/1000000),(193629/500000)), ((29871/200000),(317519/1000000)), ((185539/200000),1)]
def cutGroup11 : List Cut := [⟨33,12,false,(79351/200000)⟩, ⟨34,4,true,(38523/62500)⟩, ⟨42,4,true,(124659/200000)⟩, ⟨42,12,false,(317519/1000000)⟩, ⟨43,4,true,(12797/20000)⟩, ⟨43,5,false,(12597/15625)⟩, ⟨43,13,true,(185539/200000)⟩, ⟨44,4,true,(41739/62500)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨35,0,true,(244941/1000000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state37, e.Holds (areaVars W)) :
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
  exact hbox

theorem coordinate_false (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state37, e.Holds (areaVars W)) : False := by
  have hbox := coordinate_bounds p hs hb
  have hf := coordinateFactors_hold p hs hb
  exact factor0.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor0 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : False := by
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
  exact coordinate_false p hs hstate37

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_FS.Rmpppp
