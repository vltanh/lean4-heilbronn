module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCEF
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal

/-! The scalar contradiction of the BC/EF route rmppmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_EF.Rmppmm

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

open MixedSigns.BC_EF (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (2,4,6) false, Bracket.fact (6,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,9,3) true, Bracket.fact (7,9,2) true, Bracket.fact (7,9,0) true, Bracket.fact (6,9,2) true, Bracket.fact (6,9,0) true, Bracket.fact (6,5,3) false, Bracket.fact (7,8,1) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (4,6,0) false, Bracket.fact (4,6,1) false, Bracket.fact (7,2,4) true, Bracket.fact (7,2,1) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (7,0,3) true, Bracket.fact (5,6,8) true, Bracket.fact (7,0,5) false, Bracket.fact (6,0,5) false, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (3,5,7) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,6,8) false :: Bracket.fact (3,5,7) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) false hBPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, base_holds p hc⟩⟩⟩⟩⟩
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
  have hf9 : SFact.Holds W (Bracket.fact (4,6,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 4) (W 6) (W 8) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 4) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 3)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 4 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,8,0)) (sg := true) ht9 (by decide)) (Bracket.read_sound (b := (8,4,0)) (sg := true) ht9 (by decide))
    apply Bracket.fact_intro (4,6,0) false
    exact h
  let tb10 := (Bracket.fact (4,6,0) false) :: tb9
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
  have hf13 : SFact.Holds W (Bracket.fact (6,5,3) false) := by
    have hout : ¬ InTriangle (W 3) (W 6) (W 5) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        ((hP 2)) (p.vertex_edge_nonneg 2 5) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 5 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,1,3)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (1,6,3)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (6,5,3) false
    exact h
  let tb14 := (Bracket.fact (6,5,3) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (6,9,0) true) := by
    have hout : ¬ InTriangle (W 0) (W 9) (W 6) (W 5) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 6) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,5,0)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (5,9,0)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (6,9,0) true
    change 0 < sarea (W 6) (W 9) (W 0)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb15 := (Bracket.fact (6,9,0) true) :: tb14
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
  have hf16 : SFact.Holds W (Bracket.fact (7,9,0) true) := by
    have hout : ¬ InTriangle (W 0) (W 9) (W 7) (W 5) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 0).le) (p.vertex_edge_nonneg 0 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 7 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,0)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (5,9,0)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (7,9,0) true
    change 0 < sarea (W 7) (W 9) (W 0)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb17 := (Bracket.fact (7,9,0) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (7,9,2) true) := by
    have hout : ¬ InTriangle (W 2) (W 9) (W 7) (W 5) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 1 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 1).le) (p.vertex_edge_nonneg 1 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 7 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,2)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (5,9,2)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (7,9,2) true
    change 0 < sarea (W 7) (W 9) (W 2)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb18 := (Bracket.fact (7,9,2) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (7,9,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 9) (W 7) (W 5) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 2 (j := 1) (k := 4) (by decide) (by decide)) ((hQ 2).le) (p.vertex_edge_nonneg 2 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 7 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,3)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (5,9,3)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (7,9,3) true
    change 0 < sarea (W 7) (W 9) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb19 := (Bracket.fact (7,9,3) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (6,9,3) false) := by
    have hout : ¬ InTriangle (W 3) (W 6) (W 9) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        ((hP 2)) (p.vertex_edge_nonneg 2 6) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,3)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (1,6,3)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (6,9,3) false
    exact h
  let tb20 := (Bracket.fact (6,9,3) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (6,9,8) false) := by
    have hout : ¬ InTriangle (W 8) (W 6) (W 9) (W 1) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hP 3)) (p.vertex_edge_nonneg 3 6) (p.vertex_edge_nonneg 3 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,8)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (1,6,8)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (6,9,8) false
    exact h
  let tb21 := (Bracket.fact (6,9,8) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (6,9,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 6) (W 9) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        ((hP 4)) (p.vertex_edge_nonneg 4 6) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,4)) (sg := true) ht21 (by decide)) (Bracket.read_sound (b := (1,6,4)) (sg := true) ht21 (by decide))
    apply Bracket.fact_intro (6,9,4) false
    exact h
  let tb22 := (Bracket.fact (6,9,4) false) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  have hf22 : SFact.Holds W (Bracket.fact (2,4,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 1) (V 4) (V 5) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 1) (j := 4) (k := 5) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht22 (by decide)) (Bracket.read_sound (b := (5,2,6)) (sg := true) ht22 (by decide))
    apply Bracket.fact_intro (2,4,6) false
    exact h
  let tb23 := (Bracket.fact (2,4,6) false) :: tb22
  have ht23 : AllHold (SFact.Holds W) tb23 :=
    List.forall_mem_cons.mpr ⟨hf22,ht22⟩
  exact ht23

def seeds : List Endpoint := [⟨areaIndex (4,5,1), false, (31657/55000)⟩, ⟨areaIndex (3,1,9), false, (69/100)⟩, ⟨areaIndex (3,5,1), false, (220/251)⟩, ⟨areaIndex (3,4,1), false, (220/251)⟩, ⟨areaIndex (3,4,5), false, (31657/55000)⟩, ⟨areaIndex (2,1,8), false, (2908323117/3465055000)⟩, ⟨areaIndex (2,5,8), false, (2908323117/3465055000)⟩, ⟨areaIndex (2,4,8), false, (41580/63001)⟩, ⟨areaIndex (2,4,5), false, (69/100)⟩, ⟨areaIndex (2,3,1), false, (41580/63001)⟩, ⟨areaIndex (2,3,5), false, (189/251)⟩, ⟨areaIndex (2,3,4), false, (41580/63001)⟩, ⟨areaIndex (0,5,1), false, (41580/63001)⟩, ⟨areaIndex (0,3,1), false, (41580/63001)⟩, ⟨areaIndex (0,3,5), false, (220/251)⟩, ⟨areaIndex (0,3,4), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,2,8), false, (31657/55000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (4,7,8), true, (93/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,8), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,6), true, (279/1000)⟩, ⟨areaIndex (4,5,1), true, (279/1000)⟩, ⟨areaIndex (3,6,8), true, (93/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,7), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,5), true, (279/1000)⟩, ⟨areaIndex (2,6,8), true, (93/1000)⟩, ⟨areaIndex (2,5,1), true, (190743992899/759275000000)⟩, ⟨areaIndex (2,4,8), true, (279/1000)⟩, ⟨areaIndex (2,4,6), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (23343/55000)⟩, ⟨areaIndex (2,4,5), true, (279/1000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (2,3,1), true, (279/1000)⟩, ⟨areaIndex (2,3,4), true, (279/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,5,1), true, (93/1000)⟩, ⟨areaIndex (0,4,7), true, (93/1000)⟩, ⟨areaIndex (0,4,5), true, (279/1000)⟩, ⟨areaIndex (0,3,8), true, (279/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,1), true, (279/1000)⟩, ⟨areaIndex (0,3,5), true, (23343/55000)⟩, ⟨areaIndex (0,2,8), true, (279/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,5), true, (556731883/3465055000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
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
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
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
    cap_seed hs (2,4,8) false (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((41580/63001))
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
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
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
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-556731883/3465055000))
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
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,2,5,1,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,2,5,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,2,5,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,3,5,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,3,4,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,3,4,1,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [(rel.index facts false).getD []]
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C12

namespace C13
def rel : Relation := Relation.six 0 3 2 4 5 6
def clause : Clause := [(rel.index facts false).getD []]
end C13

namespace C14
def rel : Relation := Relation.six 0 3 2 4 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C14

namespace C15
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C15

namespace C16
def rel : Relation := Relation.six 2 4 3 1 6 8
def clause : Clause := [(rel.index facts true).getD []]
end C16

namespace C17
def rel : Relation := Relation.six 2 8 3 4 5 6
def clause : Clause := [(rel.index facts false).getD []]
end C17

namespace C18
def rel : Relation := Relation.six 3 1 2 4 6 8
def clause : Clause := [(rel.index facts false).getD []]
end C18

namespace C19
def rel : Relation := Relation.six 4 1 0 3 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C19

namespace C20
def rel : Relation := Relation.six 4 6 0 2 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C20

namespace C21
def rel : Relation := Relation.six 4 7 3 5 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C21

namespace C22
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C23

namespace C24
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C35

namespace C36
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C36

namespace C37
def terms : SignedPoly := earSupportTerms (8,4,5,0,2) true (23716/15625)
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C43

namespace C44
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C44

namespace C45
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C45

namespace C46
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨1,0,3,4,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.six 0 8 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C48

namespace C49
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C49

namespace C50
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C50

namespace C51
def rel : Relation := Relation.six 4 7 2 3 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C51

namespace C52
def rel : Relation := Relation.six 4 7 2 5 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C52

namespace C53
def rel : Relation := Relation.six 5 7 0 3 4 1
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C56

namespace C57
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def rel : Relation := Relation.six 0 3 2 5 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C58

namespace C59
def rel : Relation := Relation.six 2 8 3 5 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C60

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel true (by decide) (by decide +kernel),
    equation_clause hs C2.rel true (by decide) (by decide +kernel),
    equation_clause hs C3.rel true (by decide) (by decide +kernel),
    equation_clause hs C4.rel true (by decide) (by decide +kernel),
    equation_clause hs C5.rel false (by decide) (by decide +kernel),
    equation_clause hs C6.rel false (by decide) (by decide +kernel),
    equation_clause hs C7.rel false (by decide) (by decide +kernel),
    equation_clause hs C8.rel false (by decide) (by decide +kernel),
    equation_clause hs C9.rel true (by decide) (by decide +kernel),
    equation_clause hs C10.rel true (by decide) (by decide +kernel),
    equation_clause hs C11.rel false (by decide) (by decide +kernel),
    equation_clause hs C12.rel false (by decide) (by decide +kernel),
    equation_clause hs C13.rel false (by decide) (by decide +kernel),
    equation_clause hs C14.rel false (by decide) (by decide +kernel),
    equation_clause hs C15.rel true (by decide) (by decide +kernel),
    equation_clause hs C16.rel true (by decide) (by decide +kernel),
    equation_clause hs C17.rel false (by decide) (by decide +kernel),
    equation_clause hs C18.rel false (by decide) (by decide +kernel),
    equation_clause hs C19.rel false (by decide) (by decide +kernel),
    equation_clause hs C20.rel false (by decide) (by decide +kernel),
    equation_clause hs C21.rel false (by decide) (by decide +kernel),
    equation_clause hs C22.rel true (by decide) (by decide +kernel),
    equation_clause hs C23.rel false (by decide) (by decide +kernel),
    equation_clause hs C24.rel true (by decide) (by decide +kernel),
    equation_clause hs C25.rel true (by decide) (by decide +kernel),
    equation_clause hs C26.rel true (by decide) (by decide +kernel),
    equation_clause hs C27.rel true (by decide) (by decide +kernel),
    equation_clause hs C28.rel true (by decide) (by decide +kernel),
    equation_clause hs C29.rel true (by decide) (by decide +kernel),
    equation_clause hs C30.rel true (by decide) (by decide +kernel),
    equation_clause hs C31.rel true (by decide) (by decide +kernel),
    equation_clause hs C32.rel true (by decide) (by decide +kernel),
    equation_clause hs C33.rel true (by decide) (by decide +kernel),
    equation_clause hs C34.rel true (by decide) (by decide +kernel),
    signed_clause hs C35.terms (by
      have h := p.upper_area.1
      norm_num [C35.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C36.terms (by
      have h := p.upper_area.2
      norm_num [C36.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 8 4 5 0 2 true (38/125) (66/125) (2/5) (23716/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (8,4,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,0) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,0) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,0,2) true (2/5) (556731883/3465055000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (5,0,2) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 5 0 2 false
              [(1,[0, 1]), (-1,[0, 4]), (-1,[1])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]))) (by decide +kernel),
    equation_clause hs C38.rel true (by decide) (by decide +kernel),
    equation_clause hs C39.rel true (by decide) (by decide +kernel),
    equation_clause hs C40.rel true (by decide) (by decide +kernel),
    equation_clause hs C41.rel true (by decide) (by decide +kernel),
    equation_clause hs C42.rel true (by decide) (by decide +kernel),
    equation_clause hs C43.rel false (by decide) (by decide +kernel),
    equation_clause hs C44.rel false (by decide) (by decide +kernel),
    equation_clause hs C45.rel false (by decide) (by decide +kernel),
    equation_clause hs C46.rel true (by decide) (by decide +kernel),
    equation_clause hs C47.rel true (by decide) (by decide +kernel),
    equation_clause hs C48.rel false (by decide) (by decide +kernel),
    equation_clause hs C49.rel false (by decide) (by decide +kernel),
    equation_clause hs C50.rel false (by decide) (by decide +kernel),
    equation_clause hs C51.rel false (by decide) (by decide +kernel),
    equation_clause hs C52.rel false (by decide) (by decide +kernel),
    equation_clause hs C53.rel true (by decide) (by decide +kernel),
    equation_clause hs C54.rel true (by decide) (by decide +kernel),
    equation_clause hs C55.rel true (by decide) (by decide +kernel),
    signed_clause hs C56.terms (by simpa [C56.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    equation_clause hs C57.rel true (by decide) (by decide +kernel),
    equation_clause hs C58.rel false (by decide) (by decide +kernel),
    equation_clause hs C59.rel false (by decide) (by decide +kernel),
    equation_clause hs C60.rel false (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [4, 26, 21], ⟨areaIndex (3,4,7), false, (194791/500000)⟩⟩, ⟨.polynomial 1, [52, 34, 51, 36, 6], ⟨areaIndex (0,2,4), true, (85997/500000)⟩⟩, ⟨.polynomial 2, [51, 30, 48, 32, 17], ⟨areaIndex (3,5,8), true, (17471/125000)⟩⟩, ⟨.polynomial 3, [52, 28, 50, 30, 16], ⟨areaIndex (3,5,6), true, (11961/100000)⟩⟩, ⟨.polynomial 4, [52, 1, 50, 31, 18], ⟨areaIndex (3,1,8), true, (44897/250000)⟩⟩, ⟨.polynomial 5, [40, 27, 39, 28, 13], ⟨areaIndex (4,1,6), true, (3269/15625)⟩⟩, ⟨.polynomial 6, [42, 25, 41, 27, 6], ⟨areaIndex (2,4,7), true, (22731/200000)⟩⟩, ⟨.polynomial 7, [42, 27, 40, 30, 15], ⟨areaIndex (4,1,8), true, (170017/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (4,1,8), true, (170017/1000000)⟩, ⟨areaIndex (2,4,7), true, (22731/200000)⟩, ⟨areaIndex (4,1,6), true, (3269/15625)⟩, ⟨areaIndex (3,1,8), true, (44897/250000)⟩, ⟨areaIndex (3,5,6), true, (11961/100000)⟩, ⟨areaIndex (3,5,8), true, (17471/125000)⟩, ⟨areaIndex (0,2,4), true, (85997/500000)⟩, ⟨areaIndex (3,4,7), false, (194791/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [38, 27, 37, 29, 8], ⟨areaIndex (3,4,7), true, (22731/200000)⟩⟩, ⟨.polynomial 9, [58, 30, 54, 35, 13], ⟨areaIndex (0,5,7), true, (22731/200000)⟩⟩, ⟨.polynomial 10, [37, 31, 36, 33, 14], ⟨areaIndex (5,1,7), true, (22731/200000)⟩⟩, ⟨.polynomial 11, [59, 34, 54, 40, 13], ⟨areaIndex (0,4,1), true, (66921/500000)⟩⟩, ⟨.polynomial 12, [60, 29, 54, 39, 13], ⟨areaIndex (0,5,1), true, (11851/125000)⟩⟩, ⟨.polynomial 13, [49, 60, 35, 66, 47, 62, 28], ⟨areaIndex (2,5,6), true, (54427/500000)⟩⟩, ⟨.polynomial 14, [49, 61, 8, 67, 48, 62, 29], ⟨areaIndex (2,1,6), true, (50561/500000)⟩⟩, ⟨.polynomial 15, [63, 49, 40, 13, 62, 50, 26], ⟨areaIndex (0,1,6), true, (24671/200000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (0,1,6), true, (24671/200000)⟩, ⟨areaIndex (2,1,6), true, (50561/500000)⟩, ⟨areaIndex (2,5,6), true, (54427/500000)⟩, ⟨areaIndex (0,5,1), true, (11851/125000)⟩, ⟨areaIndex (0,4,1), true, (66921/500000)⟩, ⟨areaIndex (5,1,7), true, (22731/200000)⟩, ⟨areaIndex (0,5,7), true, (22731/200000)⟩, ⟨areaIndex (3,4,7), true, (22731/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [41, 49, 40, 51, 11, 50, 27], ⟨areaIndex (1,6,8), true, (4977/40000)⟩⟩, ⟨.polynomial 17, [47, 48, 39, 54, 13, 50, 23], ⟨areaIndex (3,4,6), true, (101587/1000000)⟩⟩, ⟨.polynomial 18, [52, 13, 49, 47, 51, 43, 27], ⟨areaIndex (4,6,8), true, (4977/40000)⟩⟩, ⟨.polynomial 19, [68, 11, 16, 7, 65, 42, 22], ⟨areaIndex (0,5,8), true, (96239/500000)⟩⟩, ⟨.polynomial 20, [72, 1, 0, 54, 70, 42, 26], ⟨areaIndex (0,4,6), true, (137887/1000000)⟩⟩, ⟨.polynomial 21, [48, 39, 16, 42, 18, 40, 20], ⟨areaIndex (5,1,8), true, (177551/1000000)⟩⟩, ⟨.polynomial 22, [62, 11, 57, 48, 61, 43, 25], ⟨areaIndex (2,5,7), true, (110813/1000000)⟩⟩, ⟨.polynomial 23, [53, 6, 46, 47, 50, 4, 26], ⟨areaIndex (5,6,8), true, (64729/500000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (5,6,8), true, (64729/500000)⟩, ⟨areaIndex (2,5,7), true, (110813/1000000)⟩, ⟨areaIndex (5,1,8), true, (177551/1000000)⟩, ⟨areaIndex (0,4,6), true, (137887/1000000)⟩, ⟨areaIndex (0,5,8), true, (96239/500000)⟩, ⟨areaIndex (4,6,8), true, (4977/40000)⟩, ⟨areaIndex (3,4,6), true, (101587/1000000)⟩, ⟨areaIndex (1,6,8), true, (4977/40000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [71, 3, 6], ⟨areaIndex (0,3,4), true, (166237/500000)⟩⟩, ⟨.polynomial 25, [72, 9, 50], ⟨areaIndex (0,3,1), true, (61871/200000)⟩⟩, ⟨.polynomial 26, [70, 16, 47], ⟨areaIndex (0,4,5), true, (59931/200000)⟩⟩, ⟨.polynomial 27, [65, 61, 9], ⟨areaIndex (2,3,4), true, (287587/1000000)⟩⟩, ⟨.polynomial 28, [66, 14, 24], ⟨areaIndex (2,3,5), true, (40183/125000)⟩⟩, ⟨.polynomial 29, [22, 6, 50], ⟨areaIndex (2,4,5), true, (79367/250000)⟩⟩, ⟨.polynomial 30, [64, 61, 11], ⟨areaIndex (2,4,8), true, (12417/40000)⟩⟩, ⟨.polynomial 31, [17, 62, 7], ⟨areaIndex (2,5,8), true, (20707/62500)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (2,5,8), true, (20707/62500)⟩, ⟨areaIndex (2,4,8), true, (12417/40000)⟩, ⟨areaIndex (2,4,5), true, (79367/250000)⟩, ⟨areaIndex (2,3,5), true, (40183/125000)⟩, ⟨areaIndex (2,3,4), true, (287587/1000000)⟩, ⟨areaIndex (0,4,5), true, (59931/200000)⟩, ⟨areaIndex (0,3,1), true, (61871/200000)⟩, ⟨areaIndex (0,3,4), true, (166237/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [17, 63, 15], ⟨areaIndex (2,1,8), true, (318547/1000000)⟩⟩, ⟨.polynomial 33, [24, 59, 54], ⟨areaIndex (3,4,5), true, (59931/200000)⟩⟩, ⟨.polynomial 34, [55, 53, 23], ⟨areaIndex (4,5,1), true, (59931/200000)⟩⟩, ⟨.polynomial 35, [0], ⟨areaIndex (3,4,1), false, (140069/200000)⟩⟩, ⟨.polynomial 36, [2], ⟨areaIndex (3,5,1), false, (140069/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [50, 62, 21, 84, 12, 66], ⟨areaIndex (3,4,6), true, (53327/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [49, 0, 72, 76, 90, 87, 11], ⟨areaIndex (0,5,6), true, (217419/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [50, 1, 73, 77, 90, 13, 27], ⟨areaIndex (0,1,6), true, (129241/1000000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (0,1,6), true, (129241/1000000)⟩, ⟨areaIndex (0,5,6), true, (217419/1000000)⟩, ⟨areaIndex (3,4,6), true, (53327/500000)⟩, ⟨areaIndex (3,5,1), false, (140069/200000)⟩, ⟨areaIndex (3,4,1), false, (140069/200000)⟩, ⟨areaIndex (4,5,1), true, (59931/200000)⟩, ⟨areaIndex (3,4,5), true, (59931/200000)⟩, ⟨areaIndex (2,1,8), true, (318547/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [51, 2, 74, 78, 72, 67, 5], ⟨areaIndex (5,1,6), true, (282449/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [50, 66, 26, 79, 11, 7, 6], ⟨areaIndex (4,5,6), true, (60433/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [51, 67, 27, 80, 11, 70, 34], ⟨areaIndex (4,6,8), true, (13449/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [52, 68, 28, 81, 11, 40, 21], ⟨areaIndex (5,6,8), true, (86041/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [51, 1, 75, 78, 79, 11], ⟨areaIndex (2,1,6), true, (26173/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,3, true⟩, [49, 66, 71, 36, 56, 55], ⟨areaIndex (2,3,7), false, (308149/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,4, true⟩, [50, 67, 72, 37, 18, 54], ⟨areaIndex (2,4,7), false, (420559/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [51, 68, 73, 38, 74, 12], ⟨areaIndex (5,1,7), true, (1828/15625)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (5,1,7), true, (1828/15625)⟩, ⟨areaIndex (2,4,7), false, (420559/1000000)⟩, ⟨areaIndex (2,3,7), false, (308149/500000)⟩, ⟨areaIndex (2,1,6), true, (26173/250000)⟩, ⟨areaIndex (5,6,8), true, (86041/500000)⟩, ⟨areaIndex (4,6,8), true, (13449/100000)⟩, ⟨areaIndex (4,5,6), true, (60433/200000)⟩, ⟨areaIndex (5,1,6), true, (282449/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [48, 0, 67, 69, 14, 77], ⟨areaIndex (3,4,7), true, (1828/15625)⟩⟩, ⟨.polynomial 37, [18, 65], ⟨areaIndex (0,4,8), true, (192707/1000000)⟩⟩, ⟨.polynomial 38, [97, 29, 12], ⟨areaIndex (0,3,4), true, (337541/1000000)⟩⟩, ⟨.polynomial 39, [98, 12, 47], ⟨areaIndex (0,3,5), true, (430029/1000000)⟩⟩, ⟨.polynomial 40, [99, 12, 77], ⟨areaIndex (0,3,1), true, (315241/1000000)⟩⟩, ⟨.polynomial 41, [91, 87, 15], ⟨areaIndex (2,3,4), true, (146327/500000)⟩⟩, ⟨.polynomial 42, [92, 9, 79], ⟨areaIndex (2,3,1), true, (72673/250000)⟩⟩, ⟨.polynomial 43, [89, 86, 12], ⟨areaIndex (2,4,8), true, (32049/100000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (2,4,8), true, (32049/100000)⟩, ⟨areaIndex (2,3,1), true, (72673/250000)⟩, ⟨areaIndex (2,3,4), true, (146327/500000)⟩, ⟨areaIndex (0,3,1), true, (315241/1000000)⟩, ⟨areaIndex (0,3,5), true, (430029/1000000)⟩, ⟨areaIndex (0,3,4), true, (337541/1000000)⟩, ⟨areaIndex (0,4,8), true, (192707/1000000)⟩, ⟨areaIndex (3,4,7), true, (1828/15625)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 44, [42, 87, 12], ⟨areaIndex (2,5,8), true, (23371/62500)⟩⟩, ⟨.polynomial 45, [12, 88, 40], ⟨areaIndex (2,1,8), true, (322117/1000000)⟩⟩, ⟨.polynomial 0, [9, 84, 79], ⟨areaIndex (3,4,5), true, (18937/62500)⟩⟩, ⟨.polynomial 46, [80, 78, 11], ⟨areaIndex (4,5,1), true, (18937/62500)⟩⟩, ⟨.polynomial 2, [8, 88, 106, 1, 75], ⟨areaIndex (3,5,8), true, (29673/200000)⟩⟩, ⟨.polynomial 3, [9, 86, 108, 88, 74], ⟨areaIndex (3,5,6), true, (120401/1000000)⟩⟩, ⟨.polynomial 4, [9, 1, 108, 89, 76], ⟨areaIndex (3,1,8), true, (188459/1000000)⟩⟩, ⟨.polynomial 5, [98, 21, 97, 3, 71], ⟨areaIndex (4,1,6), true, (226699/1000000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (4,1,6), true, (226699/1000000)⟩, ⟨areaIndex (3,1,8), true, (188459/1000000)⟩, ⟨areaIndex (3,5,6), true, (120401/1000000)⟩, ⟨areaIndex (3,5,8), true, (29673/200000)⟩, ⟨areaIndex (4,5,1), true, (18937/62500)⟩, ⟨areaIndex (3,4,5), true, (18937/62500)⟩, ⟨areaIndex (2,1,8), true, (322117/1000000)⟩, ⟨areaIndex (2,5,8), true, (23371/62500)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 7, [99, 84, 8, 4, 72], ⟨areaIndex (4,1,8), true, (197937/1000000)⟩⟩, ⟨.polynomial 8, [6, 84, 94, 86, 65], ⟨areaIndex (3,4,7), true, (117531/1000000)⟩⟩, ⟨.polynomial 10, [93, 87, 92, 6, 70], ⟨areaIndex (5,1,7), true, (117531/1000000)⟩⟩, ⟨.polynomial 11, [14, 7, 54, 96, 30], ⟨areaIndex (0,4,1), true, (96919/500000)⟩⟩, ⟨.polynomial 47, [15, 3, 0, 5, 32], ⟨areaIndex (0,1,8), true, (17657/125000)⟩⟩, ⟨.polynomial 12, [16, 86, 111, 96, 70], ⟨areaIndex (0,5,1), true, (99693/1000000)⟩⟩, ⟨.polynomial 14, [105, 117, 6, 123, 104, 17, 85], ⟨areaIndex (2,1,6), true, (4283/40000)⟩⟩, ⟨.polynomial 48, [12, 2, 11, 117, 98, 21, 35], ⟨areaIndex (0,5,8), true, (298599/1000000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (0,5,8), true, (298599/1000000)⟩, ⟨areaIndex (2,1,6), true, (4283/40000)⟩, ⟨areaIndex (0,5,1), true, (99693/1000000)⟩, ⟨areaIndex (0,1,8), true, (17657/125000)⟩, ⟨areaIndex (0,4,1), true, (96919/500000)⟩, ⟨areaIndex (5,1,7), true, (117531/1000000)⟩, ⟨areaIndex (3,4,7), true, (117531/1000000)⟩, ⟨areaIndex (4,1,8), true, (197937/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 49, [13, 1, 12, 110, 99, 106, 36], ⟨areaIndex (2,5,6), true, (71459/500000)⟩⟩, ⟨.polynomial 17, [14, 104, 31, 110, 11, 17, 79], ⟨areaIndex (3,4,6), true, (113027/1000000)⟩⟩, ⟨.polynomial 20, [126, 31, 2, 108, 124, 32, 80], ⟨areaIndex (0,4,6), true, (19909/125000)⟩⟩, ⟨.polynomial 50, [23, 94, 5, 9, 22, 96, 38], ⟨areaIndex (0,4,7), true, (7231/62500)⟩⟩, ⟨.polynomial 51, [47, 95, 108, 10, 21, 97, 39], ⟨areaIndex (2,4,7), true, (15431/125000)⟩⟩, ⟨.polynomial 52, [109, 95, 19, 98, 20, 96, 30], ⟨areaIndex (5,1,8), true, (104737/500000)⟩⟩, ⟨.polynomial 53, [27, 11, 10, 104, 25, 99, 42], ⟨areaIndex (0,5,7), true, (124247/1000000)⟩⟩, ⟨.polynomial 22, [25, 12, 114, 105, 24, 100, 43], ⟨areaIndex (2,5,7), true, (144073/1000000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (2,5,7), true, (144073/1000000)⟩, ⟨areaIndex (0,5,7), true, (124247/1000000)⟩, ⟨areaIndex (5,1,8), true, (104737/500000)⟩, ⟨areaIndex (2,4,7), true, (15431/125000)⟩, ⟨areaIndex (0,4,7), true, (7231/62500)⟩, ⟨areaIndex (0,4,6), true, (19909/125000)⟩, ⟨areaIndex (3,4,6), true, (113027/1000000)⟩, ⟨areaIndex (2,5,6), true, (71459/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 54, [19, 40, 8, 105, 126, 39, 94], ⟨areaIndex (1,6,8), true, (71733/500000)⟩⟩, ⟨.polynomial 23, [22, 0, 21, 105, 108, 38, 45], ⟨areaIndex (5,6,8), true, (36761/200000)⟩⟩, ⟨.polynomial 24, [129, 7, 8], ⟨areaIndex (0,3,4), true, (365299/1000000)⟩⟩, ⟨.polynomial 55, [130, 44, 21], ⟨areaIndex (0,3,5), true, (21541/50000)⟩⟩, ⟨.polynomial 26, [8, 5, 105], ⟨areaIndex (0,4,5), true, (332943/1000000)⟩⟩, ⟨.polynomial 27, [123, 119, 11], ⟨areaIndex (2,3,4), true, (299027/1000000)⟩⟩, ⟨.polynomial 29, [9, 6, 107], ⟨areaIndex (2,4,5), true, (360521/1000000)⟩⟩, ⟨.polynomial 31, [14, 118, 5], ⟨areaIndex (2,5,8), true, (419723/1000000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (2,5,8), true, (419723/1000000)⟩, ⟨areaIndex (2,4,5), true, (360521/1000000)⟩, ⟨areaIndex (2,3,4), true, (299027/1000000)⟩, ⟨areaIndex (0,4,5), true, (332943/1000000)⟩, ⟨areaIndex (0,3,5), true, (21541/50000)⟩, ⟨areaIndex (0,3,4), true, (365299/1000000)⟩, ⟨areaIndex (5,6,8), true, (36761/200000)⟩, ⟨areaIndex (1,6,8), true, (71733/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 32, [17, 119, 7], ⟨areaIndex (2,1,8), true, (343541/1000000)⟩⟩, ⟨.polynomial 33, [23, 115, 110], ⟨areaIndex (3,4,5), true, (303531/1000000)⟩⟩, ⟨.polynomial 34, [111, 109, 23], ⟨areaIndex (4,5,1), true, (303531/1000000)⟩⟩, ⟨.polynomial 56, [5], ⟨areaIndex (2,3,1), true, (299027/1000000)⟩⟩, ⟨.polynomial 35, [1], ⟨areaIndex (3,4,1), false, (696469/1000000)⟩⟩, ⟨.polynomial 36, [3], ⟨areaIndex (3,5,1), false, (696469/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [107, 119, 54, 141, 10, 121], ⟨areaIndex (3,5,6), true, (1883/15625)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [106, 21, 129, 133, 147, 11, 10], ⟨areaIndex (0,5,6), true, (55753/250000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (0,5,6), true, (55753/250000)⟩, ⟨areaIndex (3,5,6), true, (1883/15625)⟩, ⟨areaIndex (3,5,1), false, (696469/1000000)⟩, ⟨areaIndex (3,4,1), false, (696469/1000000)⟩, ⟨areaIndex (2,3,1), true, (299027/1000000)⟩, ⟨areaIndex (4,5,1), true, (303531/1000000)⟩, ⟨areaIndex (3,4,5), true, (303531/1000000)⟩, ⟨areaIndex (2,1,8), true, (343541/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [107, 22, 130, 134, 147, 43, 28], ⟨areaIndex (0,1,6), true, (5541/40000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [108, 23, 131, 135, 129, 124, 6], ⟨areaIndex (5,1,6), true, (56599/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [107, 123, 27, 136, 11, 8, 7], ⟨areaIndex (4,5,6), true, (311561/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [108, 124, 28, 137, 43, 127, 34], ⟨areaIndex (4,6,8), true, (69921/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [109, 125, 29, 138, 12, 39, 22], ⟨areaIndex (5,6,8), true, (195213/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [108, 1, 132, 135, 136, 12], ⟨areaIndex (2,1,6), true, (54107/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,4, true⟩, [106, 123, 128, 36, 16, 110], ⟨areaIndex (2,4,7), false, (418711/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [107, 124, 129, 37, 130, 12], ⟨areaIndex (5,1,7), true, (58809/500000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (5,1,7), true, (58809/500000)⟩, ⟨areaIndex (2,4,7), false, (418711/1000000)⟩, ⟨areaIndex (2,1,6), true, (54107/500000)⟩, ⟨areaIndex (5,6,8), true, (195213/1000000)⟩, ⟨areaIndex (4,6,8), true, (69921/500000)⟩, ⟨areaIndex (4,5,6), true, (311561/1000000)⟩, ⟨areaIndex (5,1,6), true, (56599/200000)⟩, ⟨areaIndex (0,1,6), true, (5541/40000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [104, 0, 123, 125, 14, 133], ⟨areaIndex (3,4,7), true, (58809/500000)⟩⟩, ⟨.polynomial 37, [49, 121], ⟨areaIndex (0,4,8), true, (39791/200000)⟩⟩, ⟨.polynomial 39, [153, 10, 11], ⟨areaIndex (0,3,5), true, (109131/250000)⟩⟩, ⟨.polynomial 40, [154, 10, 132], ⟨areaIndex (0,3,1), true, (12981/40000)⟩⟩, ⟨.polynomial 57, [146, 35, 13], ⟨areaIndex (2,3,5), true, (35643/100000)⟩⟩, ⟨.polynomial 43, [143, 140, 9], ⟨areaIndex (2,4,8), true, (162921/500000)⟩⟩, ⟨.polynomial 44, [37, 141, 9], ⟨areaIndex (2,5,8), true, (431131/1000000)⟩⟩, ⟨.polynomial 45, [9, 142, 30], ⟨areaIndex (2,1,8), true, (8617/25000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (2,1,8), true, (8617/25000)⟩, ⟨areaIndex (2,5,8), true, (431131/1000000)⟩, ⟨areaIndex (2,4,8), true, (162921/500000)⟩, ⟨areaIndex (2,3,5), true, (35643/100000)⟩, ⟨areaIndex (0,3,1), true, (12981/40000)⟩, ⟨areaIndex (0,3,5), true, (109131/250000)⟩, ⟨areaIndex (0,4,8), true, (39791/200000)⟩, ⟨areaIndex (3,4,7), true, (58809/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 0, [7, 138, 133], ⟨areaIndex (3,4,5), true, (151809/500000)⟩⟩, ⟨.polynomial 46, [134, 132, 9], ⟨areaIndex (4,5,1), true, (151809/500000)⟩⟩, ⟨.polynomial 2, [7, 142, 160, 1, 129], ⟨areaIndex (3,5,8), true, (149293/1000000)⟩⟩, ⟨.polynomial 3, [8, 140, 162, 142, 128], ⟨areaIndex (3,5,6), true, (30329/250000)⟩⟩, ⟨.polynomial 4, [8, 1, 162, 143, 130], ⟨areaIndex (3,1,8), true, (95187/500000)⟩⟩, ⟨.polynomial 7, [152, 137, 7, 3, 125], ⟨areaIndex (4,1,8), true, (200583/1000000)⟩⟩, ⟨.polynomial 8, [5, 137, 147, 139, 118], ⟨areaIndex (3,4,7), true, (1838/15625)⟩⟩, ⟨.polynomial 10, [146, 140, 145, 5, 123], ⟨areaIndex (5,1,7), true, (1838/15625)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (5,1,7), true, (1838/15625)⟩, ⟨areaIndex (3,4,7), true, (1838/15625)⟩, ⟨areaIndex (4,1,8), true, (200583/1000000)⟩, ⟨areaIndex (3,1,8), true, (95187/500000)⟩, ⟨areaIndex (3,5,6), true, (30329/250000)⟩, ⟨areaIndex (3,5,8), true, (149293/1000000)⟩, ⟨areaIndex (4,5,1), true, (151809/500000)⟩, ⟨areaIndex (3,4,5), true, (151809/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 11, [12, 6, 50, 149, 26], ⟨areaIndex (0,4,1), true, (12639/62500)⟩⟩, ⟨.polynomial 47, [13, 3, 0, 4, 28], ⟨areaIndex (0,1,8), true, (148739/1000000)⟩⟩, ⟨.polynomial 12, [14, 139, 164, 149, 123], ⟨areaIndex (0,5,1), true, (6309/62500)⟩⟩, ⟨.polynomial 58, [155, 170, 25, 176, 50, 15, 137], ⟨areaIndex (2,1,6), true, (54799/500000)⟩⟩, ⟨.polynomial 48, [11, 2, 10, 170, 151, 18, 31], ⟨areaIndex (0,5,8), true, (76927/250000)⟩⟩, ⟨.polynomial 49, [12, 1, 11, 163, 152, 159, 32], ⟨areaIndex (2,5,6), true, (144993/1000000)⟩⟩, ⟨.polynomial 17, [13, 157, 27, 163, 10, 16, 132], ⟨areaIndex (3,4,6), true, (5763/50000)⟩⟩, ⟨.polynomial 59, [154, 158, 29, 164, 152, 16, 132], ⟨areaIndex (3,5,6), true, (126153/1000000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (3,5,6), true, (126153/1000000)⟩, ⟨areaIndex (3,4,6), true, (5763/50000)⟩, ⟨areaIndex (2,5,6), true, (144993/1000000)⟩, ⟨areaIndex (0,5,8), true, (76927/250000)⟩, ⟨areaIndex (2,1,6), true, (54799/500000)⟩, ⟨areaIndex (0,5,1), true, (6309/62500)⟩, ⟨areaIndex (0,1,8), true, (148739/1000000)⟩, ⟨areaIndex (0,4,1), true, (12639/62500)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 20, [180, 28, 3, 162, 178, 29, 134], ⟨areaIndex (0,4,6), true, (164429/1000000)⟩⟩, ⟨.polynomial 50, [22, 148, 6, 10, 21, 150, 35], ⟨areaIndex (0,4,7), true, (7417/62500)⟩⟩, ⟨.polynomial 51, [21, 149, 162, 11, 38, 151, 36], ⟨areaIndex (2,4,7), true, (129953/1000000)⟩⟩, ⟨.polynomial 52, [163, 149, 19, 152, 20, 150, 28], ⟨areaIndex (5,1,8), true, (228113/1000000)⟩⟩, ⟨.polynomial 53, [49, 12, 11, 158, 24, 153, 39], ⟨areaIndex (0,5,7), true, (26407/200000)⟩⟩, ⟨.polynomial 22, [47, 13, 168, 159, 41, 154, 40], ⟨areaIndex (2,5,7), true, (147107/1000000)⟩⟩, ⟨.polynomial 54, [19, 37, 9, 159, 180, 36, 148], ⟨areaIndex (1,6,8), true, (5853/40000)⟩⟩, ⟨.polynomial 24, [182, 6, 8], ⟨areaIndex (0,3,4), true, (372689/1000000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (0,3,4), true, (372689/1000000)⟩, ⟨areaIndex (1,6,8), true, (5853/40000)⟩, ⟨areaIndex (2,5,7), true, (147107/1000000)⟩, ⟨areaIndex (0,5,7), true, (26407/200000)⟩, ⟨areaIndex (5,1,8), true, (228113/1000000)⟩, ⟨areaIndex (2,4,7), true, (129953/1000000)⟩, ⟨areaIndex (0,4,7), true, (7417/62500)⟩, ⟨areaIndex (0,4,6), true, (164429/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 55, [183, 40, 8], ⟨areaIndex (0,3,5), true, (88433/200000)⟩⟩, ⟨.polynomial 26, [7, 4, 158], ⟨areaIndex (0,4,5), true, (343707/1000000)⟩⟩, ⟨.polynomial 27, [176, 172, 11], ⟨areaIndex (2,3,4), true, (15063/50000)⟩⟩, ⟨.polynomial 28, [177, 13, 11], ⟨areaIndex (2,3,5), true, (182073/500000)⟩⟩, ⟨.polynomial 29, [9, 6, 161], ⟨areaIndex (2,4,5), true, (18503/50000)⟩⟩, ⟨.polynomial 31, [15, 172, 40], ⟨areaIndex (2,5,8), true, (216603/500000)⟩⟩, ⟨.polynomial 32, [18, 173, 7], ⟨areaIndex (2,1,8), true, (348923/1000000)⟩⟩, ⟨.polynomial 33, [24, 169, 164], ⟨areaIndex (3,4,5), true, (18977/62500)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (3,4,5), true, (18977/62500)⟩, ⟨areaIndex (2,1,8), true, (348923/1000000)⟩, ⟨areaIndex (2,5,8), true, (216603/500000)⟩, ⟨areaIndex (2,4,5), true, (18503/50000)⟩, ⟨areaIndex (2,3,5), true, (182073/500000)⟩, ⟨areaIndex (2,3,4), true, (15063/50000)⟩, ⟨areaIndex (0,4,5), true, (343707/1000000)⟩, ⟨areaIndex (0,3,5), true, (88433/200000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 34, [165, 163, 24], ⟨areaIndex (4,5,1), true, (18977/62500)⟩⟩, ⟨.polynomial 56, [6], ⟨areaIndex (2,3,1), true, (15063/50000)⟩⟩, ⟨.polynomial 35, [1], ⟨areaIndex (3,4,1), false, (43523/62500)⟩⟩, ⟨.polynomial 36, [3], ⟨areaIndex (3,5,1), false, (43523/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [159, 21, 182, 186, 200, 11, 10], ⟨areaIndex (0,5,6), true, (14133/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [160, 22, 183, 187, 200, 41, 28], ⟨areaIndex (0,1,6), true, (28203/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [161, 23, 184, 188, 182, 177, 5], ⟨areaIndex (5,1,6), true, (28301/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [160, 176, 27, 189, 10, 7, 6], ⟨areaIndex (4,5,6), true, (9781/31250)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (4,5,6), true, (9781/31250)⟩, ⟨areaIndex (5,1,6), true, (28301/100000)⟩, ⟨areaIndex (0,1,6), true, (28203/200000)⟩, ⟨areaIndex (0,5,6), true, (14133/62500)⟩, ⟨areaIndex (3,5,1), false, (43523/62500)⟩, ⟨areaIndex (3,4,1), false, (43523/62500)⟩, ⟨areaIndex (2,3,1), true, (15063/50000)⟩, ⟨areaIndex (4,5,1), true, (18977/62500)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [161, 177, 28, 190, 42, 180, 34], ⟨areaIndex (4,6,8), true, (140969/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [162, 178, 29, 191, 11, 38, 21], ⟨areaIndex (5,6,8), true, (100203/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [158, 175, 180, 35, 46, 33, 31], ⟨areaIndex (0,1,7), true, (153433/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,4, true⟩, [159, 176, 181, 36, 16, 163], ⟨areaIndex (2,4,7), false, (8367/20000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [160, 177, 182, 37, 183, 11], ⟨areaIndex (5,1,7), true, (23527/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [157, 0, 176, 178, 191, 31, 33], ⟨areaIndex (2,6,7), true, (52041/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [158, 1, 177, 179, 14, 187], ⟨areaIndex (3,4,7), true, (23527/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [159, 2, 178, 180, 32, 31, 184], ⟨areaIndex (3,6,7), true, (51453/500000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (3,6,7), true, (51453/500000)⟩, ⟨areaIndex (3,4,7), true, (23527/200000)⟩, ⟨areaIndex (2,6,7), true, (52041/500000)⟩, ⟨areaIndex (5,1,7), true, (23527/200000)⟩, ⟨areaIndex (2,4,7), false, (8367/20000)⟩, ⟨areaIndex (0,1,7), true, (153433/1000000)⟩, ⟨areaIndex (5,6,8), true, (100203/500000)⟩, ⟨areaIndex (4,6,8), true, (140969/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 37, [50, 176], ⟨areaIndex (0,4,8), true, (202277/1000000)⟩⟩, ⟨.polynomial 39, [208, 12, 33], ⟨areaIndex (0,3,5), true, (445281/1000000)⟩⟩, ⟨.polynomial 40, [209, 12, 187], ⟨areaIndex (0,3,1), true, (65403/200000)⟩⟩, ⟨.polynomial 43, [197, 194, 10], ⟨areaIndex (2,4,8), true, (326969/1000000)⟩⟩, ⟨.polynomial 44, [38, 195, 10], ⟨areaIndex (2,5,8), true, (438399/1000000)⟩⟩, ⟨.polynomial 0, [6, 191, 186], ⟨areaIndex (3,4,5), true, (60727/200000)⟩⟩, ⟨.polynomial 46, [187, 185, 9], ⟨areaIndex (4,5,1), true, (60727/200000)⟩⟩, ⟨.polynomial 2, [5, 195, 213, 1, 182], ⟨areaIndex (3,5,8), true, (150269/1000000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (3,5,8), true, (150269/1000000)⟩, ⟨areaIndex (4,5,1), true, (60727/200000)⟩, ⟨areaIndex (3,4,5), true, (60727/200000)⟩, ⟨areaIndex (2,5,8), true, (438399/1000000)⟩, ⟨areaIndex (2,4,8), true, (326969/1000000)⟩, ⟨areaIndex (0,3,1), true, (65403/200000)⟩, ⟨areaIndex (0,3,5), true, (445281/1000000)⟩, ⟨areaIndex (0,4,8), true, (202277/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 4, [5, 0, 214, 195, 182], ⟨areaIndex (3,1,8), true, (95581/500000)⟩⟩, ⟨.polynomial 7, [204, 189, 5, 2, 177], ⟨areaIndex (4,1,8), true, (201087/1000000)⟩⟩, ⟨.polynomial 11, [7, 3, 47, 199, 22], ⟨areaIndex (0,4,1), true, (204109/1000000)⟩⟩, ⟨.polynomial 47, [8, 1, 0, 2, 24], ⟨areaIndex (0,1,8), true, (150461/1000000)⟩⟩, ⟨.polynomial 12, [9, 189, 214, 199, 173], ⟨areaIndex (0,5,1), true, (633/6250)⟩⟩, ⟨.polynomial 58, [205, 220, 22, 226, 47, 10, 187], ⟨areaIndex (2,1,6), true, (5539/50000)⟩⟩, ⟨.polynomial 48, [8, 2, 7, 220, 201, 13, 27], ⟨areaIndex (0,5,8), true, (310539/1000000)⟩⟩, ⟨.polynomial 49, [9, 1, 8, 213, 202, 209, 28], ⟨areaIndex (2,5,6), true, (72767/500000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (2,5,6), true, (72767/500000)⟩, ⟨areaIndex (0,5,8), true, (310539/1000000)⟩, ⟨areaIndex (2,1,6), true, (5539/50000)⟩, ⟨areaIndex (0,5,1), true, (633/6250)⟩, ⟨areaIndex (0,1,8), true, (150461/1000000)⟩, ⟨areaIndex (0,4,1), true, (204109/1000000)⟩, ⟨areaIndex (4,1,8), true, (201087/1000000)⟩, ⟨areaIndex (3,1,8), true, (95581/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 17, [10, 207, 24, 213, 48, 12, 182], ⟨areaIndex (3,4,6), true, (29367/250000)⟩⟩, ⟨.polynomial 59, [204, 208, 26, 214, 202, 12, 182], ⟨areaIndex (3,5,6), true, (1587/12500)⟩⟩, ⟨.polynomial 20, [230, 25, 3, 212, 228, 26, 184], ⟨areaIndex (0,4,6), true, (82717/500000)⟩⟩, ⟨.polynomial 50, [17, 198, 6, 20, 16, 200, 31], ⟨areaIndex (0,4,7), true, (120249/1000000)⟩⟩, ⟨.polynomial 51, [40, 199, 212, 21, 34, 201, 32], ⟨areaIndex (2,4,7), true, (65651/500000)⟩⟩, ⟨.polynomial 52, [213, 199, 38, 202, 16, 200, 25], ⟨areaIndex (5,1,8), true, (230869/1000000)⟩⟩, ⟨.polynomial 53, [46, 25, 11, 208, 19, 203, 35], ⟨areaIndex (0,5,7), true, (2092/15625)⟩⟩, ⟨.polynomial 22, [44, 26, 218, 209, 37, 204, 36], ⟨areaIndex (2,5,7), true, (29561/200000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (2,5,7), true, (29561/200000)⟩, ⟨areaIndex (0,5,7), true, (2092/15625)⟩, ⟨areaIndex (5,1,8), true, (230869/1000000)⟩, ⟨areaIndex (2,4,7), true, (65651/500000)⟩, ⟨areaIndex (0,4,7), true, (120249/1000000)⟩, ⟨areaIndex (0,4,6), true, (82717/500000)⟩, ⟨areaIndex (3,5,6), true, (1587/12500)⟩, ⟨areaIndex (3,4,6), true, (29367/250000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 54, [16, 34, 9, 209, 230, 33, 198], ⟨areaIndex (1,6,8), true, (147211/1000000)⟩⟩, ⟨.polynomial 24, [232, 6, 8], ⟨areaIndex (0,3,4), true, (187951/500000)⟩⟩, ⟨.polynomial 55, [233, 37, 8], ⟨areaIndex (0,3,5), true, (55761/125000)⟩⟩, ⟨.polynomial 26, [7, 4, 208], ⟨areaIndex (0,4,5), true, (347137/1000000)⟩⟩, ⟨.polynomial 27, [226, 222, 11], ⟨areaIndex (2,3,4), true, (75867/250000)⟩⟩, ⟨.polynomial 28, [227, 13, 11], ⟨areaIndex (2,3,5), true, (182747/500000)⟩⟩, ⟨.polynomial 29, [9, 6, 211], ⟨areaIndex (2,4,5), true, (372107/1000000)⟩⟩, ⟨.polynomial 31, [15, 222, 37], ⟨areaIndex (2,5,8), true, (21947/50000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (2,5,8), true, (21947/50000)⟩, ⟨areaIndex (2,4,5), true, (372107/1000000)⟩, ⟨areaIndex (2,3,5), true, (182747/500000)⟩, ⟨areaIndex (2,3,4), true, (75867/250000)⟩, ⟨areaIndex (0,4,5), true, (347137/1000000)⟩, ⟨areaIndex (0,3,5), true, (55761/125000)⟩, ⟨areaIndex (0,3,4), true, (187951/500000)⟩, ⟨areaIndex (1,6,8), true, (147211/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 32, [18, 223, 7], ⟨areaIndex (2,1,8), true, (350991/1000000)⟩⟩, ⟨.polynomial 56, [4], ⟨areaIndex (2,3,1), true, (75867/250000)⟩⟩, ⟨.polynomial 35, [27], ⟨areaIndex (3,4,1), false, (139273/200000)⟩⟩, ⟨.polynomial 36, [29], ⟨areaIndex (3,5,1), false, (139273/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [207, 19, 230, 234, 248, 9, 8], ⟨areaIndex (0,5,6), true, (56791/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [206, 222, 23, 235, 6, 31, 30], ⟨areaIndex (4,5,6), true, (313283/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [207, 223, 24, 236, 34, 226, 28], ⟨areaIndex (4,6,8), true, (141199/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [208, 224, 25, 237, 7, 31, 17], ⟨areaIndex (5,6,8), true, (202303/1000000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (5,6,8), true, (202303/1000000)⟩, ⟨areaIndex (4,6,8), true, (141199/1000000)⟩, ⟨areaIndex (4,5,6), true, (313283/1000000)⟩, ⟨areaIndex (0,5,6), true, (56791/250000)⟩, ⟨areaIndex (3,5,1), false, (139273/200000)⟩, ⟨areaIndex (3,4,1), false, (139273/200000)⟩, ⟨areaIndex (2,3,1), true, (75867/250000)⟩, ⟨areaIndex (2,1,8), true, (350991/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [154, 40, 42, 238, 251, 37, 45], ⟨areaIndex (0,1,6), true, (3541/25000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [205, 222, 227, 42, 38, 30, 28], ⟨areaIndex (0,1,7), true, (154367/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,4, true⟩, [206, 223, 228, 43, 13, 210], ⟨areaIndex (2,4,7), false, (417993/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [203, 46, 222, 224, 237, 27, 29], ⟨areaIndex (2,6,7), true, (104361/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [204, 47, 223, 225, 27, 26, 229], ⟨areaIndex (3,6,7), true, (103487/1000000)⟩⟩, ⟨.polynomial 37, [41, 221], ⟨areaIndex (0,4,8), true, (202977/1000000)⟩⟩, ⟨.polynomial 39, [253, 9, 28], ⟨areaIndex (0,3,5), true, (111781/250000)⟩⟩, ⟨.polynomial 40, [254, 6, 232], ⟨areaIndex (0,3,1), true, (8191/25000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (0,3,1), true, (8191/25000)⟩, ⟨areaIndex (0,3,5), true, (111781/250000)⟩, ⟨areaIndex (0,4,8), true, (202977/1000000)⟩, ⟨areaIndex (3,6,7), true, (103487/1000000)⟩, ⟨areaIndex (2,6,7), true, (104361/1000000)⟩, ⟨areaIndex (2,4,7), false, (417993/1000000)⟩, ⟨areaIndex (0,1,7), true, (154367/1000000)⟩, ⟨areaIndex (0,1,6), true, (3541/25000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 43, [242, 239, 9], ⟨areaIndex (2,4,8), true, (327199/1000000)⟩⟩, ⟨.polynomial 44, [33, 240, 9], ⟨areaIndex (2,5,8), true, (440837/1000000)⟩⟩, ⟨.polynomial 2, [3, 238, 256, 44, 225], ⟨areaIndex (3,5,8), true, (150473/1000000)⟩⟩, ⟨.polynomial 4, [3, 0, 257, 238, 225], ⟨areaIndex (3,1,8), true, (95673/500000)⟩⟩, ⟨.polynomial 7, [247, 232, 3, 45, 220], ⟨areaIndex (4,1,8), true, (50297/250000)⟩⟩, ⟨.polynomial 11, [5, 46, 40, 242, 17], ⟨areaIndex (0,4,1), true, (51147/250000)⟩⟩, ⟨.polynomial 47, [6, 1, 0, 2, 19], ⟨areaIndex (0,1,8), true, (1207/8000)⟩⟩, ⟨.polynomial 12, [7, 232, 257, 242, 216], ⟨areaIndex (0,5,1), true, (25341/250000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (0,5,1), true, (25341/250000)⟩, ⟨areaIndex (0,1,8), true, (1207/8000)⟩, ⟨areaIndex (0,4,1), true, (51147/250000)⟩, ⟨areaIndex (4,1,8), true, (50297/250000)⟩, ⟨areaIndex (3,1,8), true, (95673/500000)⟩, ⟨areaIndex (3,5,8), true, (150473/1000000)⟩, ⟨areaIndex (2,5,8), true, (440837/1000000)⟩, ⟨areaIndex (2,4,8), true, (327199/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 58, [248, 263, 65, 269, 40, 8, 230], ⟨areaIndex (2,1,6), true, (22217/200000)⟩⟩, ⟨.polynomial 48, [51, 2, 50, 263, 244, 11, 22], ⟨areaIndex (0,5,8), true, (311147/1000000)⟩⟩, ⟨.polynomial 49, [52, 1, 51, 256, 245, 252, 23], ⟨areaIndex (2,5,6), true, (36417/250000)⟩⟩, ⟨.polynomial 17, [53, 250, 21, 256, 41, 10, 225], ⟨areaIndex (3,4,6), true, (117849/1000000)⟩⟩, ⟨.polynomial 59, [247, 251, 69, 257, 245, 10, 225], ⟨areaIndex (3,5,6), true, (12723/100000)⟩⟩, ⟨.polynomial 20, [273, 22, 3, 255, 271, 23, 227], ⟨areaIndex (0,4,6), true, (165643/1000000)⟩⟩, ⟨.polynomial 50, [15, 241, 6, 63, 14, 243, 26], ⟨areaIndex (0,4,7), true, (120593/1000000)⟩⟩, ⟨.polynomial 51, [33, 242, 255, 64, 29, 244, 27], ⟨areaIndex (2,4,7), true, (131777/1000000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (2,4,7), true, (131777/1000000)⟩, ⟨areaIndex (0,4,7), true, (120593/1000000)⟩, ⟨areaIndex (0,4,6), true, (165643/1000000)⟩, ⟨areaIndex (3,5,6), true, (12723/100000)⟩, ⟨areaIndex (3,4,6), true, (117849/1000000)⟩, ⟨areaIndex (2,5,6), true, (36417/250000)⟩, ⟨areaIndex (0,5,8), true, (311147/1000000)⟩, ⟨areaIndex (2,1,6), true, (22217/200000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 52, [256, 242, 31, 245, 14, 243, 21], ⟨areaIndex (5,1,8), true, (232069/1000000)⟩⟩, ⟨.polynomial 53, [39, 68, 11, 251, 17, 246, 30], ⟨areaIndex (0,5,7), true, (134579/1000000)⟩⟩, ⟨.polynomial 22, [37, 69, 261, 252, 32, 247, 31], ⟨areaIndex (2,5,7), true, (148473/1000000)⟩⟩, ⟨.polynomial 54, [16, 26, 9, 252, 273, 76, 241], ⟨areaIndex (1,6,8), true, (18427/125000)⟩⟩, ⟨.polynomial 24, [275, 6, 8], ⟨areaIndex (0,3,4), true, (94123/250000)⟩⟩, ⟨.polynomial 55, [276, 32, 8], ⟨areaIndex (0,3,5), true, (223697/500000)⟩⟩, ⟨.polynomial 26, [7, 4, 251], ⟨areaIndex (0,4,5), true, (87043/250000)⟩⟩, ⟨.polynomial 27, [269, 265, 11], ⟨areaIndex (2,3,4), true, (303849/1000000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (2,3,4), true, (303849/1000000)⟩, ⟨areaIndex (0,4,5), true, (87043/250000)⟩, ⟨areaIndex (0,3,5), true, (223697/500000)⟩, ⟨areaIndex (0,3,4), true, (94123/250000)⟩, ⟨areaIndex (1,6,8), true, (18427/125000)⟩, ⟨areaIndex (2,5,7), true, (148473/1000000)⟩, ⟨areaIndex (0,5,7), true, (134579/1000000)⟩, ⟨areaIndex (5,1,8), true, (232069/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 28, [270, 13, 11], ⟨areaIndex (2,3,5), true, (182949/500000)⟩⟩, ⟨.polynomial 29, [9, 6, 254], ⟨areaIndex (2,4,5), true, (1493/4000)⟩⟩, ⟨.polynomial 31, [15, 265, 34], ⟨areaIndex (2,5,8), true, (440971/1000000)⟩⟩, ⟨.polynomial 32, [18, 266, 7], ⟨areaIndex (2,1,8), true, (351501/1000000)⟩⟩, ⟨.polynomial 56, [4], ⟨areaIndex (2,3,1), true, (303849/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [248, 17, 271, 275, 289, 7, 6], ⟨areaIndex (0,5,6), true, (113747/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [247, 263, 21, 276, 4, 72, 71], ⟨areaIndex (4,5,6), true, (78361/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [248, 264, 22, 277, 30, 267, 26], ⟨areaIndex (4,6,8), true, (70623/500000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (4,6,8), true, (70623/500000)⟩, ⟨areaIndex (4,5,6), true, (78361/250000)⟩, ⟨areaIndex (0,5,6), true, (113747/500000)⟩, ⟨areaIndex (2,3,1), true, (303849/1000000)⟩, ⟨areaIndex (2,1,8), true, (351501/1000000)⟩, ⟨areaIndex (2,5,8), true, (440971/1000000)⟩, ⟨areaIndex (2,4,5), true, (1493/4000)⟩, ⟨areaIndex (2,3,5), true, (182949/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [249, 265, 23, 278, 5, 29, 15], ⟨areaIndex (5,6,8), true, (40581/200000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [195, 36, 37, 279, 292, 33, 39], ⟨areaIndex (0,1,6), true, (141993/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [246, 263, 268, 83, 34, 28, 26], ⟨areaIndex (0,1,7), true, (154603/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,4, true⟩, [247, 264, 269, 84, 11, 251], ⟨areaIndex (2,4,7), false, (104483/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [244, 87, 263, 265, 278, 25, 27], ⟨areaIndex (2,6,7), true, (104431/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [245, 88, 264, 266, 25, 24, 270], ⟨areaIndex (3,6,7), true, (103609/1000000)⟩⟩, ⟨.polynomial 37, [37, 262], ⟨areaIndex (0,4,8), true, (2539/12500)⟩⟩, ⟨.polynomial 39, [294, 9, 26], ⟨areaIndex (0,3,5), true, (111931/250000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (0,3,5), true, (111931/250000)⟩, ⟨areaIndex (0,4,8), true, (2539/12500)⟩, ⟨areaIndex (3,6,7), true, (103609/1000000)⟩, ⟨areaIndex (2,6,7), true, (104431/1000000)⟩, ⟨areaIndex (2,4,7), false, (104483/250000)⟩, ⟨areaIndex (0,1,7), true, (154603/1000000)⟩, ⟨areaIndex (0,1,6), true, (141993/1000000)⟩, ⟨areaIndex (5,6,8), true, (40581/200000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 40, [295, 6, 273], ⟨areaIndex (0,3,1), true, (327993/1000000)⟩⟩, ⟨.polynomial 43, [283, 280, 9], ⟨areaIndex (2,4,8), true, (163623/500000)⟩⟩, ⟨.polynomial 44, [31, 281, 9], ⟨areaIndex (2,5,8), true, (441573/1000000)⟩⟩, ⟨.polynomial 2, [3, 279, 297, 85, 266], ⟨areaIndex (3,5,8), true, (150539/1000000)⟩⟩, ⟨.polynomial 4, [3, 0, 298, 279, 266], ⟨areaIndex (3,1,8), true, (191431/1000000)⟩⟩, ⟨.polynomial 7, [288, 273, 3, 86, 261], ⟨areaIndex (4,1,8), true, (201209/1000000)⟩⟩, ⟨.polynomial 11, [5, 87, 38, 283, 58], ⟨areaIndex (0,4,1), true, (204793/1000000)⟩⟩, ⟨.polynomial 47, [6, 1, 0, 2, 60], ⟨areaIndex (0,1,8), true, (37767/250000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (0,1,8), true, (37767/250000)⟩, ⟨areaIndex (0,4,1), true, (204793/1000000)⟩, ⟨areaIndex (4,1,8), true, (201209/1000000)⟩, ⟨areaIndex (3,1,8), true, (191431/1000000)⟩, ⟨areaIndex (3,5,8), true, (150539/1000000)⟩, ⟨areaIndex (2,5,8), true, (441573/1000000)⟩, ⟨areaIndex (2,4,8), true, (163623/500000)⟩, ⟨areaIndex (0,3,1), true, (327993/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 12, [7, 273, 298, 283, 257], ⟨areaIndex (0,5,1), true, (101411/1000000)⟩⟩, ⟨.polynomial 58, [289, 304, 106, 310, 38, 8, 271], ⟨areaIndex (2,1,6), true, (55597/500000)⟩⟩, ⟨.polynomial 48, [92, 2, 91, 304, 285, 11, 63], ⟨areaIndex (0,5,8), true, (155659/500000)⟩⟩, ⟨.polynomial 49, [93, 1, 92, 297, 286, 293, 64], ⟨areaIndex (2,5,6), true, (29143/200000)⟩⟩, ⟨.polynomial 17, [94, 291, 21, 297, 39, 10, 266], ⟨areaIndex (3,4,6), true, (117979/1000000)⟩⟩, ⟨.polynomial 59, [288, 292, 110, 298, 286, 10, 266], ⟨areaIndex (3,5,6), true, (7957/62500)⟩⟩, ⟨.polynomial 20, [314, 22, 3, 296, 312, 23, 268], ⟨areaIndex (0,4,6), true, (41431/250000)⟩⟩, ⟨.polynomial 50, [15, 282, 6, 104, 14, 284, 67], ⟨areaIndex (0,4,7), true, (15091/125000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (0,4,7), true, (15091/125000)⟩, ⟨areaIndex (0,4,6), true, (41431/250000)⟩, ⟨areaIndex (3,5,6), true, (7957/62500)⟩, ⟨areaIndex (3,4,6), true, (117979/1000000)⟩, ⟨areaIndex (2,5,6), true, (29143/200000)⟩, ⟨areaIndex (0,5,8), true, (155659/500000)⟩, ⟨areaIndex (2,1,6), true, (55597/500000)⟩, ⟨areaIndex (0,5,1), true, (101411/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 51, [31, 283, 296, 105, 27, 285, 68], ⟨areaIndex (2,4,7), true, (65941/500000)⟩⟩, ⟨.polynomial 52, [297, 283, 29, 286, 14, 284, 21], ⟨areaIndex (5,1,8), true, (11619/50000)⟩⟩, ⟨.polynomial 53, [37, 109, 11, 292, 17, 287, 71], ⟨areaIndex (0,5,7), true, (134753/1000000)⟩⟩, ⟨.polynomial 22, [35, 110, 302, 293, 30, 288, 72], ⟨areaIndex (2,5,7), true, (37147/250000)⟩⟩, ⟨.polynomial 54, [16, 26, 9, 293, 314, 117, 282], ⟨areaIndex (1,6,8), true, (29501/200000)⟩⟩, ⟨.polynomial 24, [316, 6, 8], ⟨areaIndex (0,3,4), true, (376703/1000000)⟩⟩, ⟨.polynomial 55, [317, 32, 8], ⟨areaIndex (0,3,5), true, (223903/500000)⟩⟩, ⟨.polynomial 26, [7, 4, 292], ⟨areaIndex (0,4,5), true, (348481/1000000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (0,4,5), true, (348481/1000000)⟩, ⟨areaIndex (0,3,5), true, (223903/500000)⟩, ⟨areaIndex (0,3,4), true, (376703/1000000)⟩, ⟨areaIndex (1,6,8), true, (29501/200000)⟩, ⟨areaIndex (2,5,7), true, (37147/250000)⟩, ⟨areaIndex (0,5,7), true, (134753/1000000)⟩, ⟨areaIndex (5,1,8), true, (11619/50000)⟩, ⟨areaIndex (2,4,7), true, (65941/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 27, [310, 306, 11], ⟨areaIndex (2,3,4), true, (303979/1000000)⟩⟩, ⟨.polynomial 28, [311, 13, 11], ⟨areaIndex (2,3,5), true, (366027/1000000)⟩⟩, ⟨.polynomial 29, [9, 6, 295], ⟨areaIndex (2,4,5), true, (37347/100000)⟩⟩, ⟨.polynomial 31, [15, 306, 34], ⟨areaIndex (2,5,8), true, (22081/50000)⟩⟩, ⟨.polynomial 32, [18, 307, 7], ⟨areaIndex (2,1,8), true, (351699/1000000)⟩⟩, ⟨.polynomial 56, [4], ⟨areaIndex (2,3,1), true, (303979/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [289, 17, 312, 316, 330, 7, 6], ⟨areaIndex (0,5,6), true, (45519/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [288, 304, 21, 317, 4, 113, 112], ⟨areaIndex (4,5,6), true, (12539/40000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (4,5,6), true, (12539/40000)⟩, ⟨areaIndex (0,5,6), true, (45519/200000)⟩, ⟨areaIndex (2,3,1), true, (303979/1000000)⟩, ⟨areaIndex (2,1,8), true, (351699/1000000)⟩, ⟨areaIndex (2,5,8), true, (22081/50000)⟩, ⟨areaIndex (2,4,5), true, (37347/100000)⟩, ⟨areaIndex (2,3,5), true, (366027/1000000)⟩, ⟨areaIndex (2,3,4), true, (303979/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [289, 305, 22, 318, 30, 308, 26], ⟨areaIndex (4,6,8), true, (28251/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [290, 306, 23, 319, 5, 29, 15], ⟨areaIndex (5,6,8), true, (203087/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [236, 36, 37, 320, 333, 33, 39], ⟨areaIndex (0,1,6), true, (28423/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [287, 304, 309, 124, 34, 28, 26], ⟨areaIndex (0,1,7), true, (6189/40000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,4, true⟩, [288, 305, 310, 125, 11, 292], ⟨areaIndex (2,4,7), false, (417911/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [285, 128, 304, 306, 319, 25, 27], ⟨areaIndex (2,6,7), true, (104457/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [286, 129, 305, 307, 25, 24, 311], ⟨areaIndex (3,6,7), true, (103649/1000000)⟩⟩, ⟨.polynomial 37, [37, 303], ⟨areaIndex (0,4,8), true, (203149/1000000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (0,4,8), true, (203149/1000000)⟩, ⟨areaIndex (3,6,7), true, (103649/1000000)⟩, ⟨areaIndex (2,6,7), true, (104457/1000000)⟩, ⟨areaIndex (2,4,7), false, (417911/1000000)⟩, ⟨areaIndex (0,1,7), true, (6189/40000)⟩, ⟨areaIndex (0,1,6), true, (28423/200000)⟩, ⟨areaIndex (5,6,8), true, (203087/1000000)⟩, ⟨areaIndex (4,6,8), true, (28251/200000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 39, [335, 9, 26], ⟨areaIndex (0,3,5), true, (447907/1000000)⟩⟩, ⟨.polynomial 40, [336, 6, 314], ⟨areaIndex (0,3,1), true, (65623/200000)⟩⟩, ⟨.polynomial 43, [324, 321, 9], ⟨areaIndex (2,4,8), true, (65451/200000)⟩⟩, ⟨.polynomial 44, [31, 322, 9], ⟨areaIndex (2,5,8), true, (220901/500000)⟩⟩, ⟨.polynomial 2, [3, 320, 338, 126, 307], ⟨areaIndex (3,5,8), true, (941/6250)⟩⟩, ⟨.polynomial 4, [3, 0, 339, 320, 307], ⟨areaIndex (3,1,8), true, (9573/50000)⟩⟩, ⟨.polynomial 7, [329, 314, 3, 127, 302], ⟨areaIndex (4,1,8), true, (50303/250000)⟩⟩, ⟨.polynomial 11, [5, 128, 38, 324, 99], ⟨areaIndex (0,4,1), true, (1639/8000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (0,4,1), true, (1639/8000)⟩, ⟨areaIndex (4,1,8), true, (50303/250000)⟩, ⟨areaIndex (3,1,8), true, (9573/50000)⟩, ⟨areaIndex (3,5,8), true, (941/6250)⟩, ⟨areaIndex (2,5,8), true, (220901/500000)⟩, ⟨areaIndex (2,4,8), true, (65451/200000)⟩, ⟨areaIndex (0,3,1), true, (65623/200000)⟩, ⟨areaIndex (0,3,5), true, (447907/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 47, [6, 1, 0, 2, 101], ⟨areaIndex (0,1,8), true, (4723/31250)⟩⟩, ⟨.polynomial 12, [7, 314, 339, 324, 298], ⟨areaIndex (0,5,1), true, (25357/250000)⟩⟩, ⟨.polynomial 58, [330, 345, 147, 351, 38, 8, 312], ⟨areaIndex (2,1,6), true, (1738/15625)⟩⟩, ⟨.polynomial 48, [133, 2, 132, 345, 326, 11, 104], ⟨areaIndex (0,5,8), true, (155683/500000)⟩⟩, ⟨.polynomial 49, [134, 1, 133, 338, 327, 334, 105], ⟨areaIndex (2,5,6), true, (36433/250000)⟩⟩, ⟨.polynomial 17, [135, 332, 21, 338, 39, 10, 307], ⟨areaIndex (3,4,6), true, (1844/15625)⟩⟩, ⟨.polynomial 59, [329, 333, 151, 339, 327, 10, 307], ⟨areaIndex (3,5,6), true, (127337/1000000)⟩⟩, ⟨.polynomial 20, [355, 22, 3, 337, 353, 23, 309], ⟨areaIndex (0,4,6), true, (165741/1000000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (0,4,6), true, (165741/1000000)⟩, ⟨areaIndex (3,5,6), true, (127337/1000000)⟩, ⟨areaIndex (3,4,6), true, (1844/15625)⟩, ⟨areaIndex (2,5,6), true, (36433/250000)⟩, ⟨areaIndex (0,5,8), true, (155683/500000)⟩, ⟨areaIndex (2,1,6), true, (1738/15625)⟩, ⟨areaIndex (0,5,1), true, (25357/250000)⟩, ⟨areaIndex (0,1,8), true, (4723/31250)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 50, [15, 323, 6, 145, 14, 325, 108], ⟨areaIndex (0,4,7), true, (30193/250000)⟩⟩, ⟨.polynomial 51, [31, 324, 337, 146, 27, 326, 109], ⟨areaIndex (2,4,7), true, (131917/1000000)⟩⟩, ⟨.polynomial 52, [338, 324, 29, 327, 14, 325, 21], ⟨areaIndex (5,1,8), true, (232487/1000000)⟩⟩, ⟨.polynomial 53, [37, 150, 11, 333, 17, 328, 112], ⟨areaIndex (0,5,7), true, (4213/31250)⟩⟩, ⟨.polynomial 22, [35, 151, 343, 334, 30, 329, 113], ⟨areaIndex (2,5,7), true, (37157/250000)⟩⟩, ⟨.polynomial 54, [16, 26, 9, 334, 355, 158, 323], ⟨areaIndex (1,6,8), true, (29507/200000)⟩⟩, ⟨.polynomial 24, [357, 6, 8], ⟨areaIndex (0,3,4), true, (376757/1000000)⟩⟩, ⟨.polynomial 55, [358, 32, 8], ⟨areaIndex (0,3,5), true, (111983/250000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (0,3,5), true, (111983/250000)⟩, ⟨areaIndex (0,3,4), true, (376757/1000000)⟩, ⟨areaIndex (1,6,8), true, (29507/200000)⟩, ⟨areaIndex (2,5,7), true, (37157/250000)⟩, ⟨areaIndex (0,5,7), true, (4213/31250)⟩, ⟨areaIndex (5,1,8), true, (232487/1000000)⟩, ⟨areaIndex (2,4,7), true, (131917/1000000)⟩, ⟨areaIndex (0,4,7), true, (30193/250000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 26, [7, 4, 333], ⟨areaIndex (0,4,5), true, (87147/250000)⟩⟩, ⟨.polynomial 27, [351, 347, 11], ⟨areaIndex (2,3,4), true, (19001/62500)⟩⟩, ⟨.polynomial 28, [352, 13, 11], ⟨areaIndex (2,3,5), true, (366069/1000000)⟩⟩, ⟨.polynomial 29, [9, 6, 336], ⟨areaIndex (2,4,5), true, (74709/200000)⟩⟩, ⟨.polynomial 31, [15, 347, 34], ⟨areaIndex (2,5,8), true, (441819/1000000)⟩⟩, ⟨.polynomial 32, [18, 348, 7], ⟨areaIndex (2,1,8), true, (351767/1000000)⟩⟩, ⟨.polynomial 56, [4], ⟨areaIndex (2,3,1), true, (19001/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [330, 17, 353, 357, 371, 7, 6], ⟨areaIndex (0,5,6), true, (56907/250000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (0,5,6), true, (56907/250000)⟩, ⟨areaIndex (2,3,1), true, (19001/62500)⟩, ⟨areaIndex (2,1,8), true, (351767/1000000)⟩, ⟨areaIndex (2,5,8), true, (441819/1000000)⟩, ⟨areaIndex (2,4,5), true, (74709/200000)⟩, ⟨areaIndex (2,3,5), true, (366069/1000000)⟩, ⟨areaIndex (2,3,4), true, (19001/62500)⟩, ⟨areaIndex (0,4,5), true, (87147/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [329, 345, 21, 358, 4, 154, 153], ⟨areaIndex (4,5,6), true, (156743/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [330, 346, 22, 359, 30, 349, 26], ⟨areaIndex (4,6,8), true, (141257/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [331, 347, 23, 360, 5, 29, 15], ⟨areaIndex (5,6,8), true, (101573/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [277, 36, 37, 361, 374, 33, 39], ⟨areaIndex (0,1,6), true, (35541/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [328, 345, 350, 165, 34, 28, 26], ⟨areaIndex (0,1,7), true, (154769/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,4, true⟩, [329, 346, 351, 166, 11, 333], ⟨areaIndex (2,4,7), false, (83581/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [326, 169, 345, 347, 360, 25, 27], ⟨areaIndex (2,6,7), true, (52233/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [327, 170, 346, 348, 25, 24, 352], ⟨areaIndex (3,6,7), true, (5183/50000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (3,6,7), true, (5183/50000)⟩, ⟨areaIndex (2,6,7), true, (52233/500000)⟩, ⟨areaIndex (2,4,7), false, (83581/200000)⟩, ⟨areaIndex (0,1,7), true, (154769/1000000)⟩, ⟨areaIndex (0,1,6), true, (35541/250000)⟩, ⟨areaIndex (5,6,8), true, (101573/500000)⟩, ⟨areaIndex (4,6,8), true, (141257/1000000)⟩, ⟨areaIndex (4,5,6), true, (156743/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 37, [37, 344], ⟨areaIndex (0,4,8), true, (101577/500000)⟩⟩, ⟨.polynomial 39, [376, 9, 26], ⟨areaIndex (0,3,5), true, (89593/200000)⟩⟩, ⟨.polynomial 40, [377, 6, 355], ⟨areaIndex (0,3,1), true, (82041/250000)⟩⟩, ⟨.polynomial 43, [365, 362, 9], ⟨areaIndex (2,4,8), true, (327257/1000000)⟩⟩, ⟨.polynomial 44, [31, 363, 9], ⟨areaIndex (2,5,8), true, (220939/500000)⟩⟩, ⟨.polynomial 2, [3, 361, 379, 167, 348], ⟨areaIndex (3,5,8), true, (75283/500000)⟩⟩, ⟨.polynomial 4, [3, 0, 380, 361, 348], ⟨areaIndex (3,1,8), true, (19147/100000)⟩⟩, ⟨.polynomial 7, [370, 355, 3, 168, 343], ⟨areaIndex (4,1,8), true, (201213/1000000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (4,1,8), true, (201213/1000000)⟩, ⟨areaIndex (3,1,8), true, (19147/100000)⟩, ⟨areaIndex (3,5,8), true, (75283/500000)⟩, ⟨areaIndex (2,5,8), true, (220939/500000)⟩, ⟨areaIndex (2,4,8), true, (327257/1000000)⟩, ⟨areaIndex (0,3,1), true, (82041/250000)⟩, ⟨areaIndex (0,3,5), true, (89593/200000)⟩, ⟨areaIndex (0,4,8), true, (101577/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 11, [5, 169, 38, 365, 140], ⟨areaIndex (0,4,1), true, (102453/500000)⟩⟩, ⟨.polynomial 47, [6, 1, 0, 2, 142], ⟨areaIndex (0,1,8), true, (75581/500000)⟩⟩, ⟨.polynomial 12, [7, 355, 380, 365, 339], ⟨areaIndex (0,5,1), true, (50717/500000)⟩⟩, ⟨.polynomial 58, [371, 386, 188, 392, 38, 8, 353], ⟨areaIndex (2,1,6), true, (55623/500000)⟩⟩, ⟨.polynomial 48, [174, 2, 173, 386, 367, 11, 145], ⟨areaIndex (0,5,8), true, (15569/50000)⟩⟩, ⟨.polynomial 49, [175, 1, 174, 379, 368, 375, 146], ⟨areaIndex (2,5,6), true, (72869/500000)⟩⟩, ⟨.polynomial 17, [176, 373, 21, 379, 39, 10, 348], ⟨areaIndex (3,4,6), true, (118027/1000000)⟩⟩, ⟨.polynomial 59, [370, 374, 192, 380, 368, 10, 348], ⟨areaIndex (3,5,6), true, (63673/500000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (3,5,6), true, (63673/500000)⟩, ⟨areaIndex (3,4,6), true, (118027/1000000)⟩, ⟨areaIndex (2,5,6), true, (72869/500000)⟩, ⟨areaIndex (0,5,8), true, (15569/50000)⟩, ⟨areaIndex (2,1,6), true, (55623/500000)⟩, ⟨areaIndex (0,5,1), true, (50717/500000)⟩, ⟨areaIndex (0,1,8), true, (75581/500000)⟩, ⟨areaIndex (0,4,1), true, (102453/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 50, [14, 363, 5, 185, 13, 365, 148], ⟨areaIndex (0,4,7), true, (120787/1000000)⟩⟩, ⟨.polynomial 51, [30, 364, 377, 186, 26, 366, 149], ⟨areaIndex (2,4,7), true, (131927/1000000)⟩⟩, ⟨.polynomial 52, [378, 364, 28, 367, 13, 365, 20], ⟨areaIndex (5,1,8), true, (116261/500000)⟩⟩, ⟨.polynomial 53, [36, 190, 10, 373, 16, 368, 152], ⟨areaIndex (0,5,7), true, (33709/250000)⟩⟩, ⟨.polynomial 22, [34, 191, 383, 374, 29, 369, 153], ⟨areaIndex (2,5,7), true, (148639/1000000)⟩⟩, ⟨.polynomial 54, [15, 25, 8, 374, 395, 198, 363], ⟨areaIndex (1,6,8), true, (73773/500000)⟩⟩, ⟨.polynomial 55, [397, 30, 6], ⟨areaIndex (0,3,5), true, (223987/500000)⟩⟩, ⟨.polynomial 26, [6, 3, 372], ⟨areaIndex (0,4,5), true, (348623/1000000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (0,4,5), true, (348623/1000000)⟩, ⟨areaIndex (0,3,5), true, (223987/500000)⟩, ⟨areaIndex (1,6,8), true, (73773/500000)⟩, ⟨areaIndex (2,5,7), true, (148639/1000000)⟩, ⟨areaIndex (0,5,7), true, (33709/250000)⟩, ⟨areaIndex (5,1,8), true, (116261/500000)⟩, ⟨areaIndex (2,4,7), true, (131927/1000000)⟩, ⟨areaIndex (0,4,7), true, (120787/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 27, [390, 386, 9], ⟨areaIndex (2,3,4), true, (304027/1000000)⟩⟩, ⟨.polynomial 28, [391, 11, 9], ⟨areaIndex (2,3,5), true, (91521/250000)⟩⟩, ⟨.polynomial 29, [8, 5, 375], ⟨areaIndex (2,4,5), true, (186783/500000)⟩⟩, ⟨.polynomial 31, [13, 386, 32], ⟨areaIndex (2,5,8), true, (110471/250000)⟩⟩, ⟨.polynomial 32, [16, 387, 6], ⟨areaIndex (2,1,8), true, (21987/62500)⟩⟩, ⟨.polynomial 56, [4], ⟨areaIndex (2,3,1), true, (304027/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [369, 15, 392, 396, 410, 7, 6], ⟨areaIndex (0,5,6), true, (227639/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [368, 384, 19, 397, 4, 193, 192], ⟨areaIndex (4,5,6), true, (313489/1000000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (4,5,6), true, (313489/1000000)⟩, ⟨areaIndex (0,5,6), true, (227639/1000000)⟩, ⟨areaIndex (2,3,1), true, (304027/1000000)⟩, ⟨areaIndex (2,1,8), true, (21987/62500)⟩, ⟨areaIndex (2,5,8), true, (110471/250000)⟩, ⟨areaIndex (2,4,5), true, (186783/500000)⟩, ⟨areaIndex (2,3,5), true, (91521/250000)⟩, ⟨areaIndex (2,3,4), true, (304027/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [369, 385, 20, 398, 4, 26, 13], ⟨areaIndex (5,6,8), true, (50791/250000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [315, 33, 34, 399, 412, 30, 36], ⟨areaIndex (0,1,6), true, (71091/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [366, 383, 388, 203, 31, 25, 23], ⟨areaIndex (0,1,7), true, (77393/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,4, true⟩, [367, 384, 389, 204, 10, 371], ⟨areaIndex (2,4,7), false, (417903/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [364, 207, 383, 385, 398, 22, 24], ⟨areaIndex (2,6,7), true, (104469/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [365, 208, 384, 386, 22, 21, 390], ⟨areaIndex (3,6,7), true, (6479/62500)⟩⟩, ⟨.polynomial 39, [413, 7, 22], ⟨areaIndex (0,3,5), true, (89597/200000)⟩⟩, ⟨.polynomial 40, [414, 5, 392], ⟨areaIndex (0,3,1), true, (164091/500000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (0,3,1), true, (164091/500000)⟩, ⟨areaIndex (0,3,5), true, (89597/200000)⟩, ⟨areaIndex (3,6,7), true, (6479/62500)⟩, ⟨areaIndex (2,6,7), true, (104469/1000000)⟩, ⟨areaIndex (2,4,7), false, (417903/1000000)⟩, ⟨areaIndex (0,1,7), true, (77393/500000)⟩, ⟨areaIndex (0,1,6), true, (71091/500000)⟩, ⟨areaIndex (5,6,8), true, (50791/250000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 44, [26, 399, 7], ⟨areaIndex (2,5,8), true, (220951/500000)⟩⟩, ⟨.polynomial 2, [2, 397, 415, 203, 384], ⟨areaIndex (3,5,8), true, (18821/125000)⟩⟩, ⟨.polynomial 11, [2, 203, 31, 399, 174], ⟨areaIndex (0,4,1), true, (102459/500000)⟩⟩, ⟨.polynomial 12, [3, 388, 413, 398, 372], ⟨areaIndex (0,5,1), true, (101437/1000000)⟩⟩, ⟨.polynomial 58, [404, 419, 221, 425, 30, 4, 386], ⟨areaIndex (2,1,6), true, (27813/250000)⟩⟩, ⟨.polynomial 49, [207, 0, 206, 411, 400, 407, 178], ⟨areaIndex (2,5,6), true, (145741/1000000)⟩⟩, ⟨.polynomial 17, [208, 405, 14, 411, 30, 42, 380], ⟨areaIndex (3,4,6), true, (118031/1000000)⟩⟩, ⟨.polynomial 59, [402, 406, 224, 412, 400, 6, 380], ⟨areaIndex (3,5,6), true, (31837/250000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (3,5,6), true, (31837/250000)⟩, ⟨areaIndex (3,4,6), true, (118031/1000000)⟩, ⟨areaIndex (2,5,6), true, (145741/1000000)⟩, ⟨areaIndex (2,1,6), true, (27813/250000)⟩, ⟨areaIndex (0,5,1), true, (101437/1000000)⟩, ⟨areaIndex (0,4,1), true, (102459/500000)⟩, ⟨areaIndex (3,5,8), true, (18821/125000)⟩, ⟨areaIndex (2,5,8), true, (220951/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 51, [22, 395, 408, 217, 18, 397, 180], ⟨areaIndex (2,4,7), true, (131931/1000000)⟩⟩, ⟨.polynomial 52, [409, 395, 20, 398, 8, 396, 13], ⟨areaIndex (5,1,8), true, (116267/500000)⟩⟩, ⟨.polynomial 22, [25, 221, 413, 404, 20, 399, 183], ⟨areaIndex (2,5,7), true, (74321/500000)⟩⟩, ⟨.polynomial 27, [417, 413, 4], ⟨areaIndex (2,3,4), true, (304031/1000000)⟩⟩, ⟨.polynomial 29, [3, 1, 401], ⟨areaIndex (2,4,5), true, (373573/1000000)⟩⟩, ⟨.polynomial 31, [7, 412, 20], ⟨areaIndex (2,5,8), true, (88381/200000)⟩⟩, ⟨.polynomial 56, [2], ⟨areaIndex (2,3,1), true, (304031/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [392, 408, 10, 421, 2, 217, 216], ⟨areaIndex (4,5,6), true, (31349/100000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (4,5,6), true, (31349/100000)⟩, ⟨areaIndex (2,3,1), true, (304031/1000000)⟩, ⟨areaIndex (2,5,8), true, (88381/200000)⟩, ⟨areaIndex (2,4,5), true, (373573/1000000)⟩, ⟨areaIndex (2,3,4), true, (304031/1000000)⟩, ⟨areaIndex (2,5,7), true, (74321/500000)⟩, ⟨areaIndex (5,1,8), true, (116267/500000)⟩, ⟨areaIndex (2,4,7), true, (131931/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [393, 409, 11, 422, 2, 14, 6], ⟨areaIndex (5,6,8), true, (20317/100000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [339, 19, 20, 423, 436, 17, 22], ⟨areaIndex (0,1,6), true, (142189/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [390, 407, 412, 227, 18, 15, 14], ⟨areaIndex (0,1,7), true, (154793/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [387, 230, 406, 408, 421, 13, 14], ⟨areaIndex (2,6,7), true, (10447/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [388, 231, 407, 409, 13, 12, 413], ⟨areaIndex (3,6,7), true, (20733/200000)⟩⟩, ⟨.polynomial 40, [436, 3, 414], ⟨areaIndex (0,3,1), true, (328189/1000000)⟩⟩, ⟨.polynomial 44, [16, 421, 5], ⟨areaIndex (2,5,8), true, (441911/1000000)⟩⟩, ⟨.polynomial 11, [1, 224, 19, 420, 195], ⟨areaIndex (0,4,1), true, (204923/1000000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (0,4,1), true, (204923/1000000)⟩, ⟨areaIndex (2,5,8), true, (441911/1000000)⟩, ⟨areaIndex (0,3,1), true, (328189/1000000)⟩, ⟨areaIndex (3,6,7), true, (20733/200000)⟩, ⟨areaIndex (2,6,7), true, (10447/100000)⟩, ⟨areaIndex (0,1,7), true, (154793/1000000)⟩, ⟨areaIndex (0,1,6), true, (142189/1000000)⟩, ⟨areaIndex (5,6,8), true, (20317/100000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 12, [2, 409, 434, 419, 393], ⟨areaIndex (0,5,1), true, (50719/500000)⟩⟩, ⟨.polynomial 12, [3, 410, 435, 420, 405], ⟨areaIndex (3,1,9), true, (2121/20000)⟩⟩, ⟨.polynomial 60, [423, 411, 0, 227, 198], ⟨areaIndex (4,1,9), true, (51461/500000)⟩⟩, ⟨.polynomial 58, [427, 442, 244, 448, 21, 5, 409], ⟨areaIndex (2,1,6), true, (55627/500000)⟩⟩, ⟨.polynomial 17, [230, 427, 12, 433, 20, 64, 402], ⟨areaIndex (3,4,6), true, (7377/62500)⟩⟩, ⟨.polynomial 59, [424, 428, 246, 434, 422, 6, 402], ⟨areaIndex (3,5,6), true, (127349/1000000)⟩⟩, ⟨.polynomial 22, [18, 241, 433, 424, 15, 419, 203], ⟨areaIndex (2,5,7), true, (148643/1000000)⟩⟩, ⟨.polynomial 27, [437, 433, 2], ⟨areaIndex (2,3,4), true, (9501/31250)⟩⟩]
def state49 : List Endpoint := [⟨areaIndex (2,3,4), true, (9501/31250)⟩, ⟨areaIndex (2,5,7), true, (148643/1000000)⟩, ⟨areaIndex (3,5,6), true, (127349/1000000)⟩, ⟨areaIndex (3,4,6), true, (7377/62500)⟩, ⟨areaIndex (2,1,6), true, (55627/500000)⟩, ⟨areaIndex (4,1,9), true, (51461/500000)⟩, ⟨areaIndex (3,1,9), true, (2121/20000)⟩, ⟨areaIndex (0,5,1), true, (50719/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 28, [438, 26, 2], ⟨areaIndex (2,3,5), true, (36609/100000)⟩⟩, ⟨.polynomial 56, [1], ⟨areaIndex (2,3,1), true, (9501/31250)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,7, true⟩, [411, 427, 6, 440, 3, 428, 245], ⟨areaIndex (5,6,7), true, (13039/125000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [357, 14, 15, 441, 454, 13, 16], ⟨areaIndex (0,1,6), true, (8887/62500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [408, 425, 430, 245, 14, 12, 11], ⟨areaIndex (0,1,7), true, (38699/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [405, 248, 424, 426, 5, 4, 3], ⟨areaIndex (2,3,7), true, (314059/1000000)⟩⟩]
def state50 : List Endpoint := [⟨areaIndex (2,3,7), true, (314059/1000000)⟩, ⟨areaIndex (0,1,7), true, (38699/250000)⟩, ⟨areaIndex (0,1,6), true, (8887/62500)⟩, ⟨areaIndex (5,6,7), true, (13039/125000)⟩, ⟨areaIndex (2,3,1), true, (9501/31250)⟩, ⟨areaIndex (2,3,5), true, (36609/100000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-328189/1000000),[])]
def factor1 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-9501/31250),[])]
def factor2 : Polynomial := [(1,[2]), (-1,[1]), ((-36609/100000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-327257/1000000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-51461/500000),[])]
def factor6 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-8887/62500),[])]
def factor8 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-145741/1000000),[])]
def factor10 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-314059/1000000),[])]
def factor11 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-38699/250000),[])]
def factor12 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-148643/1000000),[])]
def factor13 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[2]), (-1,[6]), ((-23343/110000),[])]
def factor18 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation19
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation19
def factor19 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation20
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation20
def factor20 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
def factor21 : Polynomial := [((139273/200000),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor22 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((139273/200000),[])]
def factor23 : Polynomial := [(1,[6, 9]), (-1,[6]), (-1,[4, 9]), (-1,[7, 8]), (1,[4, 7]), (1,[8]), ((-13039/125000),[])]
def factor24 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor27 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor31 : Polynomial := [(-1,[4, 5]), (1,[2, 5]), (-1,[2]), ((139273/200000),[])]
def factor32 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state50, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨areaIndex (0,3,1), true, (328189/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((328189/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,4), true, (9501/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((9501/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,5), true, (36609/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((36609/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,4,8), true, (327257/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((327257/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,9), true, (51461/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((51461/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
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
  · have he := hb (⟨areaIndex (0,1,6), true, (8887/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((8887/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,1,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,6), true, (145741/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((145741/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,7), true, (314059/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((314059/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,7), true, (38699/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((38699/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,7), true, (148643/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((148643/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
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
  · have he := hb (⟨areaIndex (0,6,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,5,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,4,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := (p.lower_separation p.lowerP).1
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation19.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation19.rel.index facts true).getD [] = (CoordinateRelation19.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation19.rel.terms) hs (by decide +kernel) hr
    unfold factor19
    norm_num [CoordinateRelation19.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation20.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation20.rel.index facts true).getD [] = (CoordinateRelation20.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation20.rel.terms) hs (by decide +kernel) hr
    unfold factor20
    norm_num [CoordinateRelation20.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨areaIndex (3,4,5), true, (60727/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((60727/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,1), false, (139273/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((139273/200000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,6,7), true, (13039/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)
    change (((13039/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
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
  · have he := hb (⟨areaIndex (0,2,3), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,2,1), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,5,1), false, (139273/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((139273/200000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((2517/20000),(486679/1000000)), ((126409/1000000),(415601/1000000)), ((587743/1000000),(216151/250000)), ((21339/40000),(797467/1000000)), ((532117/1000000),(797467/1000000)), ((33607/62500),(172311/200000)), ((187767/500000),(630441/1000000)), ((2517/20000),(36281/100000)), ((628861/1000000),(220/251)), ((312769/500000),(220/251)), ((37953/50000),1), ((2517/20000),(438407/1000000)), ((126409/1000000),(31657/55000)), ((11334/15625),1)]

def box0 : Box := [((31/251),(502061/1000000)), ((31/251),(102081/200000)), ((97919/200000),(220/251)), ((124219/250000),(220/251)), ((23343/55000),(220/251)), ((497939/1000000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((23343/44000),1), ((31/251),(31657/55000)), ((31/251),(31657/55000)), ((23343/44000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(502061/1000000)⟩, ⟨0,2,true,(54481/125000)⟩, ⟨0,5,true,(497939/1000000)⟩, ⟨1,1,false,(264811/500000)⟩, ⟨1,2,true,(235189/500000)⟩, ⟨2,1,false,(102081/200000)⟩, ⟨2,2,true,(97919/200000)⟩, ⟨3,3,true,(124219/250000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(502061/1000000)), ((31/251),(102081/200000)), ((97919/200000),(220/251)), ((124219/250000),(220/251)), ((23343/55000),(220/251)), ((497939/1000000),(220/251)), ((47209/250000),(161721/250000)), ((31/251),(290777/500000)), ((31/251),(220/251)), ((31/251),(220/251)), ((33381/50000),1), ((31/251),(125781/250000)), ((31/251),(31657/55000)), ((168697/250000),1)]
def cutGroup1 : List Cut := [⟨3,10,true,(310191/500000)⟩, ⟨3,11,false,(125781/250000)⟩, ⟨4,10,true,(33381/50000)⟩, ⟨5,13,true,(600249/1000000)⟩, ⟨6,13,true,(168697/250000)⟩, ⟨7,6,true,(47209/250000)⟩, ⟨8,6,false,(161721/250000)⟩, ⟨8,7,false,(290777/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(502061/1000000)), ((31/251),(232729/500000)), ((97919/200000),(220/251)), ((124219/250000),(220/251)), ((23343/55000),(220/251)), ((497939/1000000),(220/251)), ((306411/1000000),(161721/250000)), ((31/251),(409749/1000000)), ((525467/1000000),(220/251)), ((590007/1000000),(220/251)), ((33381/50000),1), ((31/251),(125781/250000)), ((31/251),(31657/55000)), ((168697/250000),1)]
def cutGroup2 : List Cut := [⟨9,6,true,(306411/1000000)⟩, ⟨10,9,true,(417083/1000000)⟩, ⟨11,8,true,(8223/40000)⟩, ⟨12,8,true,(198827/500000)⟩, ⟨13,9,true,(590007/1000000)⟩, ⟨14,7,false,(409749/1000000)⟩, ⟨15,8,true,(525467/1000000)⟩, ⟨16,1,false,(232729/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(502061/1000000)), ((31/251),(232729/500000)), ((22613/40000),(220/251)), ((529671/1000000),(103067/125000)), ((124219/250000),(203181/250000)), ((529671/1000000),(220/251)), ((88279/250000),(161721/250000)), ((31/251),(409749/1000000)), ((525467/1000000),(220/251)), ((590007/1000000),(220/251)), ((732679/1000000),1), ((31/251),(125781/250000)), ((31/251),(31657/55000)), ((168697/250000),1)]
def cutGroup3 : List Cut := [⟨16,6,true,(88279/250000)⟩, ⟨17,2,true,(22613/40000)⟩, ⟨18,4,true,(124219/250000)⟩, ⟨19,5,true,(529671/1000000)⟩, ⟨20,3,true,(529671/1000000)⟩, ⟨4,10,true,(732679/1000000)⟩, ⟨21,4,false,(203181/250000)⟩, ⟨22,3,false,(103067/125000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(502061/1000000)), ((31/251),(448443/1000000)), ((22613/40000),(220/251)), ((529671/1000000),(103067/125000)), ((124219/250000),(203181/250000)), ((529671/1000000),(173013/200000)), ((73517/200000),(12877/20000)), ((31/251),(409749/1000000)), ((598329/1000000),(220/251)), ((622671/1000000),(220/251)), ((732679/1000000),1), ((31/251),(125781/250000)), ((31/251),(31657/55000)), ((357787/500000),1)]
def cutGroup4 : List Cut := [⟨6,5,false,(173013/200000)⟩, ⟨6,13,true,(357787/500000)⟩, ⟨8,6,false,(12877/20000)⟩, ⟨23,8,true,(3429/6250)⟩, ⟨13,9,true,(622671/1000000)⟩, ⟨15,8,true,(598329/1000000)⟩, ⟨16,1,false,(448443/1000000)⟩, ⟨16,6,true,(73517/200000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((31/251),(502061/1000000)), ((125411/1000000),(448443/1000000)), ((289897/500000),(867339/1000000)), ((529671/1000000),(203181/250000)), ((529671/1000000),(203181/250000)), ((535533/1000000),(173013/200000)), ((73517/200000),(12877/20000)), ((31/251),(191697/500000)), ((598329/1000000),(220/251)), ((622671/1000000),(220/251)), ((732679/1000000),1), ((31/251),(125781/250000)), ((125411/1000000),(31657/55000)), ((357787/500000),1)]
def cutGroup5 : List Cut := [⟨16,7,false,(191697/500000)⟩, ⟨24,2,false,(867339/1000000)⟩, ⟨25,12,true,(125411/1000000)⟩, ⟨26,1,true,(125411/1000000)⟩, ⟨17,2,true,(289897/500000)⟩, ⟨18,3,false,(203181/250000)⟩, ⟨18,4,true,(529671/1000000)⟩, ⟨19,5,true,(535533/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((125349/1000000),(486679/1000000)), ((125723/1000000),(213689/500000)), ((289897/500000),(867339/1000000)), ((532117/1000000),(203181/250000)), ((529671/1000000),(203181/250000)), ((535533/1000000),(173013/200000)), ((73517/200000),(12877/20000)), ((31/251),(191697/500000)), ((598329/1000000),(220/251)), ((622671/1000000),(220/251)), ((732679/1000000),1), ((125401/1000000),(438407/1000000)), ((125723/1000000),(31657/55000)), ((357787/500000),1)]
def cutGroup6 : List Cut := [⟨20,1,false,(213689/500000)⟩, ⟨20,3,true,(532117/1000000)⟩, ⟨27,0,true,(125349/1000000)⟩, ⟨28,1,true,(125723/1000000)⟩, ⟨0,0,false,(486679/1000000)⟩, ⟨29,12,true,(125723/1000000)⟩, ⟨30,11,true,(125401/1000000)⟩, ⟨3,11,false,(438407/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((125349/1000000),(486679/1000000)), ((125723/1000000),(213689/500000)), ((289897/500000),(864693/1000000)), ((532117/1000000),(203181/250000)), ((529671/1000000),(797467/1000000)), ((535533/1000000),(172311/200000)), ((73517/200000),(630441/1000000)), ((2517/20000),(191697/500000)), ((598329/1000000),(220/251)), ((622671/1000000),(220/251)), ((37953/50000),1), ((125401/1000000),(438407/1000000)), ((125723/1000000),(31657/55000)), ((11334/15625),1)]
def cutGroup7 : List Cut := [⟨4,2,false,(864693/1000000)⟩, ⟨4,10,true,(37953/50000)⟩, ⟨21,4,false,(159773/200000)⟩, ⟨31,4,false,(797467/1000000)⟩, ⟨6,5,false,(172311/200000)⟩, ⟨6,13,true,(11334/15625)⟩, ⟨32,7,true,(2517/20000)⟩, ⟨8,6,false,(630441/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((2517/20000),(486679/1000000)), ((125723/1000000),(213667/500000)), ((289897/500000),(864693/1000000)), ((532117/1000000),(203181/250000)), ((529671/1000000),(797467/1000000)), ((535533/1000000),(172311/200000)), ((187767/500000),(630441/1000000)), ((2517/20000),(36281/100000)), ((628861/1000000),(220/251)), ((312769/500000),(220/251)), ((37953/50000),1), ((2517/20000),(438407/1000000)), ((125723/1000000),(31657/55000)), ((11334/15625),1)]
def cutGroup8 : List Cut := [⟨13,9,true,(312769/500000)⟩, ⟨14,7,false,(75187/200000)⟩, ⟨15,8,true,(628861/1000000)⟩, ⟨16,1,false,(213667/500000)⟩, ⟨16,6,true,(187767/500000)⟩, ⟨16,7,false,(36281/100000)⟩, ⟨33,0,true,(2517/20000)⟩, ⟨34,11,true,(2517/20000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((2517/20000),(486679/1000000)), ((126409/1000000),(415601/1000000)), ((587743/1000000),(216151/250000)), ((532117/1000000),(797467/1000000)), ((532117/1000000),(797467/1000000)), ((33607/62500),(172311/200000)), ((187767/500000),(630441/1000000)), ((2517/20000),(36281/100000)), ((628861/1000000),(220/251)), ((312769/500000),(220/251)), ((37953/50000),1), ((2517/20000),(438407/1000000)), ((126409/1000000),(31657/55000)), ((11334/15625),1)]
def cutGroup9 : List Cut := [⟨24,2,false,(216151/250000)⟩, ⟨25,12,true,(126409/1000000)⟩, ⟨26,1,true,(126409/1000000)⟩, ⟨17,2,true,(587743/1000000)⟩, ⟨18,3,false,(797467/1000000)⟩, ⟨18,4,true,(532117/1000000)⟩, ⟨19,5,true,(33607/62500)⟩, ⟨20,1,false,(415601/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def cutGroup10 : List Cut := [⟨20,3,true,(21339/40000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state50, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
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
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hEHQ hACP hAPR hBPR hCFQ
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
  exact coordinate_bounds p hs hstate50

end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (2,4,6) false, Bracket.fact (6,9,3) false, Bracket.fact (6,9,2) true, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (6,8,9) true, Bracket.fact (1,7,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,7,9) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (3,5,7) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,6,8) false :: Bracket.fact (3,5,7) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) false hBPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-186415140517/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    apply Bracket.fact_intro (0,4,6) false
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 6 true
            [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6])] ((335531813/4000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,4,6) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,5,6) false) := by
    apply Bracket.fact_intro (0,5,6) false
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 6 true
            [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6])] ((-6965263289/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,5,6) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,5,7) false) := by
    apply Bracket.fact_intro (0,5,7) false
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((122726436599/2510000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,5,7) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-244069455431/2750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,6,9) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-165250290583/1568750000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (0,7,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((205040712032363/2761000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (0,7,9) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((12977625386789/251000000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-174624051433/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,1,7) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-3209769930799/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,7,8) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((28659757383/980468750000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (2,7,9) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((3143983453/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (3,5,6) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (3,7,9) true) := by
    apply Bracket.fact_intro (3,7,9) true
    have hl := p.domain.abs_clearance (a := 3) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 7 9 false
            [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9])] ((75554383341/1375000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (3,7,9) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-172230821483/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (4,1,6) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-767018753867/5500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb15 := (Bracket.fact (4,6,9) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-5865588557/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (5,6,8) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (1,7,8) false) := by
    apply Bracket.fact_intro (1,7,8) false
    have hl := p.domain.abs_clearance (a := 1) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 7 8 true
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((-7521068607/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb17 := (Bracket.fact (1,7,8) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((36401273183/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb18 := (Bracket.fact (6,8,9) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    have hout : ¬ InTriangle (W 8) (W 6) (W 1) (W 0) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hP 3)) (p.vertex_edge_nonneg 3 7) (p.vertex_edge_nonneg 3 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 1 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (1,0,8)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (0,6,8)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (1,6,8) true
    change 0 < sarea (W 1) (W 6) (W 8)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb19 := (Bracket.fact (1,6,8) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (7,0,4) true) := by
    have hout : ¬ InTriangle (W 4) (W 0) (W 7) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 4 (j := 1) (k := 4) (by decide) (by decide)) ((hQ 4).le) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 7 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,1,4)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (1,0,4)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (7,0,4) true
    change 0 < sarea (W 7) (W 0) (W 4)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb20 := (Bracket.fact (7,0,4) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (6,9,2) true) := by
    have hout : ¬ InTriangle (W 2) (W 9) (W 6) (W 5) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 1 (j := 1) (k := 5) (by decide) (by decide)) ((hP 1).le) (p.vertex_edge_nonneg 1 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 6 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,5,2)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (5,9,2)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (6,9,2) true
    change 0 < sarea (W 6) (W 9) (W 2)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb21 := (Bracket.fact (6,9,2) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (6,9,3) false) := by
    have hout : ¬ InTriangle (W 3) (W 6) (W 9) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        ((hP 2)) (p.vertex_edge_nonneg 2 6) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,3)) (sg := true) ht21 (by decide)) (Bracket.read_sound (b := (1,6,3)) (sg := true) ht21 (by decide))
    apply Bracket.fact_intro (6,9,3) false
    exact h
  let tb22 := (Bracket.fact (6,9,3) false) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  have hf22 : SFact.Holds W (Bracket.fact (2,4,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 1) (V 4) (V 5) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 1) (j := 4) (k := 5) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht22 (by decide)) (Bracket.read_sound (b := (5,2,6)) (sg := true) ht22 (by decide))
    apply Bracket.fact_intro (2,4,6) false
    exact h
  let tb23 := (Bracket.fact (2,4,6) false) :: tb22
  have ht23 : AllHold (SFact.Holds W) tb23 :=
    List.forall_mem_cons.mpr ⟨hf22,ht22⟩
  exact ht23

def seeds : List Endpoint := [⟨areaIndex (4,1,9), false, (25559970709/55000000000)⟩, ⟨areaIndex (4,5,1), false, (465666867679/1000000000000)⟩, ⟨areaIndex (3,1,9), false, (69/100)⟩, ⟨areaIndex (3,5,1), false, (51781476841/62500000000)⟩, ⟨areaIndex (3,4,5), false, (228308449671/500000000000)⟩, ⟨areaIndex (2,1,8), false, (202016321117/250000000000)⟩, ⟨areaIndex (2,5,8), false, (4112663241/5000000000)⟩, ⟨areaIndex (2,4,8), false, (586718566647/1000000000000)⟩, ⟨areaIndex (2,4,5), false, (6571559247/10000000000)⟩, ⟨areaIndex (2,3,1), false, (25439823729/40000000000)⟩, ⟨areaIndex (2,3,5), false, (147639/200000)⟩, ⟨areaIndex (2,3,4), false, (117737230413/200000000000)⟩, ⟨areaIndex (0,5,8), false, (17483/20000)⟩, ⟨areaIndex (0,4,5), false, (5257966463/8000000000)⟩, ⟨areaIndex (0,3,9), false, (45552680713/55000000000)⟩, ⟨areaIndex (0,3,1), false, (31804674291/50000000000)⟩, ⟨areaIndex (0,3,5), false, (17123096171/20000000000)⟩, ⟨areaIndex (0,3,4), false, (47211721747/62500000000)⟩, ⟨areaIndex (5,7,9), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (4,7,8), true, (93/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,8), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,6), true, (279/1000)⟩, ⟨areaIndex (4,5,1), true, (279/1000)⟩, ⟨areaIndex (3,6,8), true, (93/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,7), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (53981814157/100000000000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (133512168213/250000000000)⟩, ⟨areaIndex (3,4,5), true, (279/1000)⟩, ⟨areaIndex (2,6,8), true, (93/1000)⟩, ⟨areaIndex (2,1,7), true, (174624051433/500000000000)⟩, ⟨areaIndex (2,5,1), true, (2691898907/7812500000)⟩, ⟨areaIndex (2,4,8), true, (279/1000)⟩, ⟨areaIndex (2,4,6), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (535951098563/1000000000000)⟩, ⟨areaIndex (2,4,5), true, (139936733289/500000000000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,7), true, (279/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,5,8), true, (414278405881/1000000000000)⟩, ⟨areaIndex (0,4,5), true, (279/1000)⟩, ⟨areaIndex (0,3,8), true, (279/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,1), true, (279/1000)⟩, ⟨areaIndex (0,3,5), true, (280335496973/500000000000)⟩, ⟨areaIndex (0,3,4), true, (2923429923/8000000000)⟩, ⟨areaIndex (0,2,8), true, (279/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,5), true, (887336759/5000000000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (25559970709/55000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((25559970709/55000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (465666867679/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((465666867679/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,1) true (51781476841/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((51781476841/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (228308449671/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((228308449671/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (202016321117/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((202016321117/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (4112663241/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((4112663241/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (586718566647/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((586718566647/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (6571559247/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((6571559247/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (25439823729/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((25439823729/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (147639/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((147639/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (117737230413/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((117737230413/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (17483/20000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((17483/20000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (5257966463/8000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((5257966463/8000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (45552680713/55000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((45552680713/55000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (31804674291/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((31804674291/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (17123096171/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((17123096171/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (47211721747/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((47211721747/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (53981814157/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-53981814157/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (133512168213/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-133512168213/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,7) false (174624051433/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
              [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-174624051433/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,5,1) true (2691898907/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-2691898907/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (535951098563/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-535951098563/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (139936733289/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-139936733289/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (414278405881/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-414278405881/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (280335496973/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-280335496973/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (2923429923/8000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-2923429923/8000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (887336759/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-887336759/5000000000))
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
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,2,5,1,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,2,5,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,3,5,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,3,4,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,3,4,1,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,3,1,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨7,2,3,4,5⟩
def clause : Clause := [(rel.index facts false).getD []]
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨7,2,4,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C15

namespace C16
def rel : Relation := Relation.six 0 3 2 4 5 6
def clause : Clause := [(rel.index facts false).getD []]
end C16

namespace C17
def rel : Relation := Relation.six 0 3 2 4 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C17

namespace C18
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C18

namespace C19
def rel : Relation := Relation.six 2 4 3 1 6 8
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.six 3 1 2 4 6 8
def clause : Clause := [(rel.index facts false).getD []]
end C20

namespace C21
def rel : Relation := Relation.six 4 6 0 2 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C21

namespace C22
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C22

namespace C23
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C33

namespace C34
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C34

namespace C35
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C40

namespace C41
def rel : Relation := Relation.plucker ⟨2,0,4,5,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨4,0,2,5,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨4,2,3,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨4,2,5,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [(rel.index facts false).getD []]
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨1,0,3,4,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨1,0,4,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨1,3,4,5,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.six 0 3 2 4 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C52

namespace C53
def rel : Relation := Relation.six 0 8 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C53

namespace C54
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C54

namespace C55
def rel : Relation := Relation.six 2 8 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C55

namespace C56
def rel : Relation := Relation.six 2 8 3 4 5 6
def clause : Clause := [(rel.index facts false).getD []]
end C56

namespace C57
def rel : Relation := Relation.six 2 8 3 5 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C57

namespace C58
def rel : Relation := Relation.six 4 7 2 3 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C58

namespace C59
def rel : Relation := Relation.six 5 7 0 3 4 1
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [(rel.index facts true).getD []]
end C60

namespace C61
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [(rel.index facts true).getD []]
end C61

namespace C62
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C62

namespace C63
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C63

namespace C64
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [(rel.index facts true).getD []]
end C65

namespace C66
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨2,0,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨2,0,5,6,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨3,0,4,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨4,0,2,5,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C70

namespace C71
def rel : Relation := Relation.six 0 3 2 5 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C71

namespace C72
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C72

namespace C73
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [(rel.index facts false).getD []]
end C73

namespace C74
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨2,0,1,7,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨6,0,2,5,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨6,2,4,5,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C77

namespace C78
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [(rel.index facts true).getD []]
end C78

namespace C79
def rel : Relation := Relation.six 2 7 0 3 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C79

namespace C80
def rel : Relation := Relation.six 4 7 2 5 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C80

namespace C81
def rel : Relation := Relation.supportPent (0,1,9,5,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨2,0,5,7,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨1,0,3,5,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C83

namespace C84
def rel : Relation := Relation.affine (2,4,5,8)
def clause : Clause := [(rel.index facts false).getD []]
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨4,0,3,5,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨6,0,3,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C86

namespace C87
def rel : Relation := Relation.six 3 1 2 5 6 8
def clause : Clause := [(rel.index facts false).getD []]
end C87

namespace C88
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C88

namespace C89
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [(rel.index facts true).getD []]
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨2,4,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨4,0,3,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨5,0,3,7,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨6,0,3,5,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C94

namespace C95
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [(rel.index facts false).getD []]
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨5,2,4,1,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨6,2,3,5,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C97

namespace C98
def rel : Relation := Relation.six 3 6 0 4 5 1
def clause : Clause := [(rel.index facts true).getD []]
end C98

namespace C99
def rel : Relation := Relation.six 4 6 2 3 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C99

namespace C100
def rel : Relation := Relation.six 6 8 0 2 4 5
def clause : Clause := [(rel.index facts true).getD []]
end C100

namespace C101
def rel : Relation := Relation.affine (0,2,4,5)
def clause : Clause := [(rel.index facts false).getD []]
end C101

namespace C102
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨0,3,4,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨5,2,3,4,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C105

namespace C106
def rel : Relation := Relation.six 2 6 0 4 5 8
def clause : Clause := [(rel.index facts true).getD []]
end C106

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel true (by decide) (by decide +kernel),
    equation_clause hs C2.rel true (by decide) (by decide +kernel),
    equation_clause hs C3.rel true (by decide) (by decide +kernel),
    equation_clause hs C4.rel true (by decide) (by decide +kernel),
    equation_clause hs C5.rel true (by decide) (by decide +kernel),
    equation_clause hs C6.rel true (by decide) (by decide +kernel),
    equation_clause hs C7.rel false (by decide) (by decide +kernel),
    equation_clause hs C8.rel false (by decide) (by decide +kernel),
    equation_clause hs C9.rel false (by decide) (by decide +kernel),
    equation_clause hs C10.rel true (by decide) (by decide +kernel),
    equation_clause hs C11.rel true (by decide) (by decide +kernel),
    equation_clause hs C12.rel false (by decide) (by decide +kernel),
    equation_clause hs C13.rel false (by decide) (by decide +kernel),
    equation_clause hs C14.rel false (by decide) (by decide +kernel),
    equation_clause hs C15.rel true (by decide) (by decide +kernel),
    equation_clause hs C16.rel false (by decide) (by decide +kernel),
    equation_clause hs C17.rel false (by decide) (by decide +kernel),
    equation_clause hs C18.rel true (by decide) (by decide +kernel),
    equation_clause hs C19.rel true (by decide) (by decide +kernel),
    equation_clause hs C20.rel false (by decide) (by decide +kernel),
    equation_clause hs C21.rel false (by decide) (by decide +kernel),
    equation_clause hs C22.rel false (by decide) (by decide +kernel),
    equation_clause hs C23.rel true (by decide) (by decide +kernel),
    equation_clause hs C24.rel true (by decide) (by decide +kernel),
    equation_clause hs C25.rel true (by decide) (by decide +kernel),
    equation_clause hs C26.rel true (by decide) (by decide +kernel),
    equation_clause hs C27.rel true (by decide) (by decide +kernel),
    equation_clause hs C28.rel true (by decide) (by decide +kernel),
    equation_clause hs C29.rel true (by decide) (by decide +kernel),
    equation_clause hs C30.rel true (by decide) (by decide +kernel),
    equation_clause hs C31.rel true (by decide) (by decide +kernel),
    equation_clause hs C32.rel true (by decide) (by decide +kernel),
    signed_clause hs C33.terms (by
      have h := p.upper_area.1
      norm_num [C33.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C34.terms (by
      have h := p.upper_area.2
      norm_num [C34.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    equation_clause hs C35.rel true (by decide) (by decide +kernel),
    equation_clause hs C36.rel true (by decide) (by decide +kernel),
    equation_clause hs C37.rel true (by decide) (by decide +kernel),
    equation_clause hs C38.rel true (by decide) (by decide +kernel),
    equation_clause hs C39.rel true (by decide) (by decide +kernel),
    equation_clause hs C40.rel false (by decide) (by decide +kernel),
    equation_clause hs C41.rel true (by decide) (by decide +kernel),
    equation_clause hs C42.rel true (by decide) (by decide +kernel),
    equation_clause hs C43.rel false (by decide) (by decide +kernel),
    equation_clause hs C44.rel true (by decide) (by decide +kernel),
    equation_clause hs C45.rel false (by decide) (by decide +kernel),
    equation_clause hs C46.rel false (by decide) (by decide +kernel),
    equation_clause hs C47.rel false (by decide) (by decide +kernel),
    equation_clause hs C48.rel false (by decide) (by decide +kernel),
    equation_clause hs C49.rel true (by decide) (by decide +kernel),
    equation_clause hs C50.rel false (by decide) (by decide +kernel),
    equation_clause hs C51.rel true (by decide) (by decide +kernel),
    equation_clause hs C52.rel false (by decide) (by decide +kernel),
    equation_clause hs C53.rel false (by decide) (by decide +kernel),
    equation_clause hs C54.rel false (by decide) (by decide +kernel),
    equation_clause hs C55.rel false (by decide) (by decide +kernel),
    equation_clause hs C56.rel false (by decide) (by decide +kernel),
    equation_clause hs C57.rel false (by decide) (by decide +kernel),
    equation_clause hs C58.rel false (by decide) (by decide +kernel),
    equation_clause hs C59.rel true (by decide) (by decide +kernel),
    equation_clause hs C60.rel true (by decide) (by decide +kernel),
    equation_clause hs C61.rel true (by decide) (by decide +kernel),
    equation_clause hs C62.rel false (by decide) (by decide +kernel),
    equation_clause hs C63.rel true (by decide) (by decide +kernel),
    equation_clause hs C64.rel true (by decide) (by decide +kernel),
    equation_clause hs C65.rel true (by decide) (by decide +kernel),
    equation_clause hs C66.rel true (by decide) (by decide +kernel),
    equation_clause hs C67.rel true (by decide) (by decide +kernel),
    equation_clause hs C68.rel false (by decide) (by decide +kernel),
    equation_clause hs C69.rel true (by decide) (by decide +kernel),
    equation_clause hs C70.rel false (by decide) (by decide +kernel),
    equation_clause hs C71.rel false (by decide) (by decide +kernel),
    equation_clause hs C72.rel false (by decide) (by decide +kernel),
    equation_clause hs C73.rel false (by decide) (by decide +kernel),
    equation_clause hs C74.rel false (by decide) (by decide +kernel),
    equation_clause hs C75.rel false (by decide) (by decide +kernel),
    equation_clause hs C76.rel false (by decide) (by decide +kernel),
    equation_clause hs C77.rel false (by decide) (by decide +kernel),
    equation_clause hs C78.rel true (by decide) (by decide +kernel),
    equation_clause hs C79.rel true (by decide) (by decide +kernel),
    equation_clause hs C80.rel false (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,7) false (by decide +kernel) (by decide +kernel),
    equation_clause hs C82.rel false (by decide) (by decide +kernel),
    equation_clause hs C83.rel true (by decide) (by decide +kernel),
    equation_clause hs C84.rel false (by decide) (by decide +kernel),
    equation_clause hs C85.rel false (by decide) (by decide +kernel),
    equation_clause hs C86.rel false (by decide) (by decide +kernel),
    equation_clause hs C87.rel false (by decide) (by decide +kernel),
    equation_clause hs C88.rel true (by decide) (by decide +kernel),
    equation_clause hs C89.rel true (by decide) (by decide +kernel),
    equation_clause hs C90.rel true (by decide) (by decide +kernel),
    equation_clause hs C91.rel false (by decide) (by decide +kernel),
    equation_clause hs C92.rel true (by decide) (by decide +kernel),
    equation_clause hs C93.rel true (by decide) (by decide +kernel),
    equation_clause hs C94.rel true (by decide) (by decide +kernel),
    equation_clause hs C95.rel false (by decide) (by decide +kernel),
    equation_clause hs C96.rel true (by decide) (by decide +kernel),
    equation_clause hs C97.rel false (by decide) (by decide +kernel),
    equation_clause hs C98.rel true (by decide) (by decide +kernel),
    equation_clause hs C99.rel false (by decide) (by decide +kernel),
    equation_clause hs C100.rel true (by decide) (by decide +kernel),
    equation_clause hs C101.rel false (by decide) (by decide +kernel),
    equation_clause hs C102.rel false (by decide) (by decide +kernel),
    equation_clause hs C103.rel false (by decide) (by decide +kernel),
    equation_clause hs C104.rel true (by decide) (by decide +kernel),
    equation_clause hs C105.rel true (by decide) (by decide +kernel),
    equation_clause hs C106.rel true (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [4, 28, 23], ⟨areaIndex (3,4,7), false, (270617/1000000)⟩⟩, ⟨.polynomial 1, [2, 24, 22], ⟨areaIndex (5,1,7), false, (279667/1000000)⟩⟩, ⟨.polynomial 2, [55, 38, 54, 40, 7], ⟨areaIndex (0,2,4), true, (217157/1000000)⟩⟩, ⟨.polynomial 3, [53, 33, 50, 35, 20], ⟨areaIndex (3,5,8), true, (6883/40000)⟩⟩, ⟨.polynomial 4, [55, 31, 52, 35, 19], ⟨areaIndex (3,4,6), true, (32877/250000)⟩⟩, ⟨.polynomial 5, [55, 32, 53, 34, 20], ⟨areaIndex (3,5,6), true, (2514/15625)⟩⟩, ⟨.polynomial 6, [55, 2, 53, 35, 22], ⟨areaIndex (3,1,8), true, (57997/250000)⟩⟩, ⟨.polynomial 7, [45, 31, 44, 32, 15], ⟨areaIndex (4,1,6), true, (10681/40000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (4,1,6), true, (10681/40000)⟩, ⟨areaIndex (3,1,8), true, (57997/250000)⟩, ⟨areaIndex (3,5,6), true, (2514/15625)⟩, ⟨areaIndex (3,4,6), true, (32877/250000)⟩, ⟨areaIndex (3,5,8), true, (6883/40000)⟩, ⟨areaIndex (0,2,4), true, (217157/1000000)⟩, ⟨areaIndex (5,1,7), false, (279667/1000000)⟩, ⟨areaIndex (3,4,7), false, (270617/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [47, 29, 46, 31, 9], ⟨areaIndex (2,4,7), true, (162931/1000000)⟩⟩, ⟨.polynomial 9, [41, 30, 40, 32, 10], ⟨areaIndex (3,4,7), true, (20297/125000)⟩⟩, ⟨.polynomial 9, [42, 31, 41, 33, 9], ⟨areaIndex (4,5,1), true, (279411/1000000)⟩⟩, ⟨.polynomial 10, [61, 34, 57, 39, 15], ⟨areaIndex (0,5,7), true, (171017/1000000)⟩⟩, ⟨.polynomial 11, [41, 35, 40, 1, 16], ⟨areaIndex (5,1,7), true, (166853/1000000)⟩⟩, ⟨.polynomial 12, [42, 31, 41, 32, 11], ⟨areaIndex (3,5,9), true, (52609/250000)⟩⟩, ⟨.polynomial 13, [63, 33, 58, 43, 16], ⟨areaIndex (0,5,1), true, (55181/500000)⟩⟩, ⟨.polynomial 14, [56, 38, 6, 43, 14], ⟨areaIndex (2,5,7), true, (151873/1000000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (2,5,7), true, (151873/1000000)⟩, ⟨areaIndex (0,5,1), true, (55181/500000)⟩, ⟨areaIndex (3,5,9), true, (52609/250000)⟩, ⟨areaIndex (5,1,7), true, (166853/1000000)⟩, ⟨areaIndex (0,5,7), true, (171017/1000000)⟩, ⟨areaIndex (4,5,1), true, (279411/1000000)⟩, ⟨areaIndex (3,4,7), true, (20297/125000)⟩, ⟨areaIndex (2,4,7), true, (162931/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [0, 37, 50, 39, 14], ⟨areaIndex (2,4,7), true, (166641/1000000)⟩⟩, ⟨.polynomial 16, [56, 65, 41, 72, 54, 67, 34], ⟨areaIndex (2,5,6), true, (137833/1000000)⟩⟩, ⟨.polynomial 17, [56, 66, 10, 73, 55, 67, 35], ⟨areaIndex (2,1,6), true, (16651/125000)⟩⟩, ⟨.polynomial 18, [68, 56, 46, 16, 67, 57, 30], ⟨areaIndex (0,1,6), true, (163051/1000000)⟩⟩, ⟨.polynomial 19, [47, 56, 46, 58, 13, 57, 31], ⟨areaIndex (1,6,8), true, (82697/500000)⟩⟩, ⟨.polynomial 20, [58, 14, 54, 52, 57, 48, 30], ⟨areaIndex (4,6,8), true, (152813/1000000)⟩⟩, ⟨.polynomial 21, [76, 0, 67, 59, 74, 46, 28], ⟨areaIndex (0,4,6), true, (87223/500000)⟩⟩, ⟨.polynomial 22, [73, 44, 8, 13, 72, 46, 26], ⟨areaIndex (0,4,7), true, (115883/1000000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (0,4,7), true, (115883/1000000)⟩, ⟨areaIndex (0,4,6), true, (87223/500000)⟩, ⟨areaIndex (4,6,8), true, (152813/1000000)⟩, ⟨areaIndex (1,6,8), true, (82697/500000)⟩, ⟨areaIndex (0,1,6), true, (163051/1000000)⟩, ⟨areaIndex (2,1,6), true, (16651/125000)⟩, ⟨areaIndex (2,5,6), true, (137833/1000000)⟩, ⟨areaIndex (2,4,7), true, (166641/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [72, 1, 19], ⟨areaIndex (0,3,4), true, (199477/500000)⟩⟩, ⟨.polynomial 24, [73, 5, 52], ⟨areaIndex (0,3,1), true, (349051/1000000)⟩⟩, ⟨.polynomial 25, [2, 14, 49], ⟨areaIndex (0,4,5), true, (3799/10000)⟩⟩, ⟨.polynomial 26, [69, 9, 21], ⟨areaIndex (2,3,5), true, (391729/1000000)⟩⟩, ⟨.polynomial 27, [70, 9, 55], ⟨areaIndex (2,3,1), true, (39901/125000)⟩⟩, ⟨.polynomial 28, [12, 13, 52], ⟨areaIndex (2,4,5), true, (205757/500000)⟩⟩, ⟨.polynomial 29, [67, 63, 8], ⟨areaIndex (2,4,8), true, (338813/1000000)⟩⟩, ⟨.polynomial 30, [12, 64, 10], ⟨areaIndex (2,1,8), true, (195801/500000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (2,1,8), true, (195801/500000)⟩, ⟨areaIndex (2,4,8), true, (338813/1000000)⟩, ⟨areaIndex (2,4,5), true, (205757/500000)⟩, ⟨areaIndex (2,3,1), true, (39901/125000)⟩, ⟨areaIndex (2,3,5), true, (391729/1000000)⟩, ⟨areaIndex (0,4,5), true, (3799/10000)⟩, ⟨areaIndex (0,3,1), true, (349051/1000000)⟩, ⟨areaIndex (0,3,4), true, (199477/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [22, 60, 55], ⟨areaIndex (3,4,5), true, (43547/125000)⟩⟩, ⟨.polynomial 32, [56, 54, 20], ⟨areaIndex (4,5,1), true, (352853/1000000)⟩⟩, ⟨.polynomial 33, [0], ⟨areaIndex (3,4,1), false, (647147/1000000)⟩⟩, ⟨.polynomial 34, [2], ⟨areaIndex (3,5,1), false, (81453/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [51, 63, 16, 84, 11, 67], ⟨areaIndex (3,4,6), true, (136409/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, true⟩, [48, 0, 74, 79, 8, 75], ⟨areaIndex (2,1,6), true, (135097/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [49, 1, 75, 80, 73, 67, 4], ⟨areaIndex (5,1,6), true, (188359/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [48, 66, 1, 81, 9, 6, 5], ⟨areaIndex (4,5,6), true, (358263/1000000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (4,5,6), true, (358263/1000000)⟩, ⟨areaIndex (5,1,6), true, (188359/500000)⟩, ⟨areaIndex (2,1,6), true, (135097/1000000)⟩, ⟨areaIndex (3,4,6), true, (136409/1000000)⟩, ⟨areaIndex (3,5,1), false, (81453/125000)⟩, ⟨areaIndex (3,4,1), false, (647147/1000000)⟩, ⟨areaIndex (4,5,1), true, (352853/1000000)⟩, ⟨areaIndex (3,4,5), true, (43547/125000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [47, 18, 73, 77, 78, 8], ⟨areaIndex (2,1,6), true, (5881/40000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [45, 64, 69, 31, 91, 14], ⟨areaIndex (0,5,7), true, (191567/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,5, true⟩, [46, 65, 70, 32, 14, 12], ⟨areaIndex (2,5,7), true, (163597/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [47, 66, 71, 33, 72, 9], ⟨areaIndex (5,1,7), true, (181811/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [45, 0, 65, 67, 14, 82], ⟨areaIndex (2,4,7), true, (189221/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [46, 1, 66, 68, 12, 76], ⟨areaIndex (3,4,7), true, (22029/125000)⟩⟩, ⟨.polynomial 35, [94, 23, 9], ⟨areaIndex (0,3,4), true, (80771/200000)⟩⟩, ⟨.polynomial 36, [23, 5, 70], ⟨areaIndex (0,4,5), true, (8009/20000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (0,4,5), true, (8009/20000)⟩, ⟨areaIndex (0,3,4), true, (80771/200000)⟩, ⟨areaIndex (3,4,7), true, (22029/125000)⟩, ⟨areaIndex (2,4,7), true, (189221/1000000)⟩, ⟨areaIndex (5,1,7), true, (181811/1000000)⟩, ⟨areaIndex (2,5,7), true, (163597/1000000)⟩, ⟨areaIndex (0,5,7), true, (191567/1000000)⟩, ⟨areaIndex (2,1,6), true, (5881/40000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 37, [90, 85, 11], ⟨areaIndex (2,3,4), true, (322409/1000000)⟩⟩, ⟨.polynomial 38, [91, 8, 76], ⟨areaIndex (2,3,1), true, (13321/40000)⟩⟩, ⟨.polynomial 39, [5, 7, 73], ⟨areaIndex (2,4,5), true, (222909/500000)⟩⟩, ⟨.polynomial 40, [10, 84, 30], ⟨areaIndex (2,1,8), true, (405419/1000000)⟩⟩, ⟨.polynomial 0, [6, 80, 75], ⟨areaIndex (3,4,5), true, (45279/125000)⟩⟩, ⟨.polynomial 1, [76, 74, 9], ⟨areaIndex (4,5,1), true, (367811/1000000)⟩⟩, ⟨.polynomial 41, [108, 23, 106, 3, 60], ⟨areaIndex (0,2,4), true, (224321/1000000)⟩⟩, ⟨.polynomial 3, [105, 85, 102, 2, 72], ⟨areaIndex (3,5,8), true, (3169/15625)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (3,5,8), true, (3169/15625)⟩, ⟨areaIndex (0,2,4), true, (224321/1000000)⟩, ⟨areaIndex (4,5,1), true, (367811/1000000)⟩, ⟨areaIndex (3,4,5), true, (45279/125000)⟩, ⟨areaIndex (2,1,8), true, (405419/1000000)⟩, ⟨areaIndex (2,4,5), true, (222909/500000)⟩, ⟨areaIndex (2,3,1), true, (13321/40000)⟩, ⟨areaIndex (2,3,4), true, (322409/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 4, [9, 83, 104, 87, 71], ⟨areaIndex (3,4,6), true, (68563/500000)⟩⟩, ⟨.polynomial 6, [31, 1, 104, 86, 73], ⟨areaIndex (3,1,8), true, (1293/5000)⟩⟩, ⟨.polynomial 42, [9, 87, 8, 5, 23], ⟨areaIndex (2,3,5), true, (28459/62500)⟩⟩, ⟨.polynomial 43, [6, 86, 2, 88, 24], ⟨areaIndex (3,5,6), true, (166439/1000000)⟩⟩, ⟨.polynomial 44, [7, 2, 90, 89, 25], ⟨areaIndex (3,5,8), true, (222323/1000000)⟩⟩, ⟨.polynomial 45, [6, 83, 13, 30, 69], ⟨areaIndex (0,4,8), true, (238207/1000000)⟩⟩, ⟨.polynomial 46, [13, 8, 100, 9, 27], ⟨areaIndex (2,4,5), true, (96647/200000)⟩⟩, ⟨.polynomial 47, [101, 85, 32, 9, 71], ⟨areaIndex (4,1,8), true, (265481/1000000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (4,1,8), true, (265481/1000000)⟩, ⟨areaIndex (2,4,5), true, (96647/200000)⟩, ⟨areaIndex (0,4,8), true, (238207/1000000)⟩, ⟨areaIndex (3,5,8), true, (222323/1000000)⟩, ⟨areaIndex (3,5,6), true, (166439/1000000)⟩, ⟨areaIndex (2,3,5), true, (28459/62500)⟩, ⟨areaIndex (3,1,8), true, (1293/5000)⟩, ⟨areaIndex (3,4,6), true, (68563/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 9, [11, 85, 95, 87, 65], ⟨areaIndex (3,4,7), true, (178999/1000000)⟩⟩, ⟨.polynomial 11, [94, 88, 93, 11, 69], ⟨areaIndex (5,1,7), true, (92429/500000)⟩⟩, ⟨.polynomial 48, [40, 12, 51, 97, 30], ⟨areaIndex (0,4,1), true, (287471/1000000)⟩⟩, ⟨.polynomial 49, [41, 3, 0, 9, 32], ⟨areaIndex (0,1,8), true, (51613/200000)⟩⟩, ⟨.polynomial 50, [1, 87, 112, 14, 68], ⟨areaIndex (0,5,1), true, (131133/1000000)⟩⟩, ⟨.polynomial 51, [100, 30, 96, 15, 33], ⟨areaIndex (4,1,6), true, (361239/1000000)⟩⟩, ⟨.polynomial 52, [7, 117, 92, 125, 39, 120, 76], ⟨areaIndex (0,3,4), true, (3243/8000)⟩⟩, ⟨.polynomial 17, [109, 119, 1, 126, 108, 45, 88], ⟨areaIndex (2,1,6), true, (153431/1000000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (2,1,6), true, (153431/1000000)⟩, ⟨areaIndex (0,3,4), true, (3243/8000)⟩, ⟨areaIndex (4,1,6), true, (361239/1000000)⟩, ⟨areaIndex (0,5,1), true, (131133/1000000)⟩, ⟨areaIndex (0,1,8), true, (51613/200000)⟩, ⟨areaIndex (0,4,1), true, (287471/1000000)⟩, ⟨areaIndex (5,1,7), true, (92429/500000)⟩, ⟨areaIndex (3,4,7), true, (178999/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 53, [19, 4, 18, 119, 101, 10, 37], ⟨areaIndex (0,5,8), true, (12543/25000)⟩⟩, ⟨.polynomial 18, [47, 110, 100, 18, 121, 111, 84], ⟨areaIndex (0,1,6), true, (175249/1000000)⟩⟩, ⟨.polynomial 54, [21, 2, 20, 116, 103, 111, 39], ⟨areaIndex (2,5,6), true, (108157/500000)⟩⟩, ⟨.polynomial 55, [22, 23, 21, 115, 104, 44, 40], ⟨areaIndex (2,5,8), true, (281203/500000)⟩⟩, ⟨.polynomial 56, [23, 109, 36, 116, 16, 45, 82], ⟨areaIndex (3,4,6), true, (150021/1000000)⟩⟩, ⟨.polynomial 57, [106, 110, 38, 117, 104, 1, 82], ⟨areaIndex (3,5,6), true, (170211/1000000)⟩⟩, ⟨.polynomial 20, [115, 20, 111, 109, 47, 105, 87], ⟨areaIndex (4,6,8), true, (3309/20000)⟩⟩, ⟨.polynomial 21, [133, 0, 6, 116, 131, 39, 85], ⟨areaIndex (0,4,6), true, (42789/200000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (0,4,6), true, (42789/200000)⟩, ⟨areaIndex (4,6,8), true, (3309/20000)⟩, ⟨areaIndex (3,5,6), true, (170211/1000000)⟩, ⟨areaIndex (3,4,6), true, (150021/1000000)⟩, ⟨areaIndex (2,5,8), true, (281203/500000)⟩, ⟨areaIndex (2,5,6), true, (108157/500000)⟩, ⟨areaIndex (0,1,6), true, (175249/1000000)⟩, ⟨areaIndex (0,5,8), true, (12543/25000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 22, [130, 101, 11, 15, 54, 103, 44], ⟨areaIndex (0,4,7), true, (165857/1000000)⟩⟩, ⟨.polynomial 58, [22, 102, 116, 16, 31, 104, 45], ⟨areaIndex (2,4,7), true, (103583/500000)⟩⟩, ⟨.polynomial 59, [11, 16, 15, 110, 56, 105, 47], ⟨areaIndex (0,5,7), true, (51817/250000)⟩⟩, ⟨.polynomial 60, [34, 17, 121, 111, 33, 106, 48], ⟨areaIndex (2,5,7), true, (108487/500000)⟩⟩, ⟨.polynomial 61, [23, 10, 11, 111, 131, 45, 100], ⟨areaIndex (1,6,8), true, (22277/100000)⟩⟩, ⟨.polynomial 62, [32, 0, 31, 111, 114, 6, 50], ⟨areaIndex (5,6,8), true, (7889/25000)⟩⟩, ⟨.polynomial 23, [134, 6, 9], ⟨areaIndex (0,3,4), true, (228483/500000)⟩⟩, ⟨.polynomial 24, [135, 13, 114], ⟨areaIndex (0,3,1), true, (361249/1000000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (0,3,1), true, (361249/1000000)⟩, ⟨areaIndex (0,3,4), true, (228483/500000)⟩, ⟨areaIndex (5,6,8), true, (7889/25000)⟩, ⟨areaIndex (1,6,8), true, (22277/100000)⟩, ⟨areaIndex (2,5,7), true, (108487/500000)⟩, ⟨areaIndex (0,5,7), true, (51817/250000)⟩, ⟨areaIndex (2,4,7), true, (103583/500000)⟩, ⟨areaIndex (0,4,7), true, (165857/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 25, [7, 5, 111], ⟨areaIndex (0,4,5), true, (3729/8000)⟩⟩, ⟨.polynomial 63, [131, 126, 12], ⟨areaIndex (2,3,4), true, (336021/1000000)⟩⟩, ⟨.polynomial 28, [8, 6, 113], ⟨areaIndex (2,4,5), true, (25857/50000)⟩⟩, ⟨.polynomial 29, [128, 124, 12], ⟨areaIndex (2,4,8), true, (7029/20000)⟩⟩, ⟨.polynomial 64, [17, 125, 6], ⟨areaIndex (2,5,8), true, (312437/500000)⟩⟩, ⟨.polynomial 30, [21, 126, 8], ⟨areaIndex (2,1,8), true, (469201/1000000)⟩⟩, ⟨.polynomial 31, [29, 122, 117], ⟨areaIndex (3,4,5), true, (364999/1000000)⟩⟩, ⟨.polynomial 32, [118, 116, 29], ⟨areaIndex (4,5,1), true, (185429/500000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (4,5,1), true, (185429/500000)⟩, ⟨areaIndex (3,4,5), true, (364999/1000000)⟩, ⟨areaIndex (2,1,8), true, (469201/1000000)⟩, ⟨areaIndex (2,5,8), true, (312437/500000)⟩, ⟨areaIndex (2,4,8), true, (7029/20000)⟩, ⟨areaIndex (2,4,5), true, (25857/50000)⟩, ⟨areaIndex (2,3,4), true, (336021/1000000)⟩, ⟨areaIndex (0,4,5), true, (3729/8000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 33, [0], ⟨areaIndex (3,4,1), false, (314571/500000)⟩⟩, ⟨.polynomial 34, [2], ⟨areaIndex (3,5,1), false, (635001/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [109, 21, 135, 140, 133, 127, 2], ⟨areaIndex (5,1,6), true, (379563/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [109, 21, 24, 141, 152, 11, 30], ⟨areaIndex (0,1,6), true, (176409/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [109, 127, 28, 142, 9, 5, 4], ⟨areaIndex (4,5,6), true, (194051/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,2, false⟩, [107, 15, 134, 26, 155, 153], ⟨areaIndex (0,2,6), true, (46719/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 2,1, true⟩, [108, 16, 135, 27, 137, 8], ⟨areaIndex (2,1,6), true, (162351/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [107, 126, 131, 38, 153, 14], ⟨areaIndex (0,5,7), true, (209129/1000000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (0,5,7), true, (209129/1000000)⟩, ⟨areaIndex (2,1,6), true, (162351/1000000)⟩, ⟨areaIndex (0,2,6), true, (46719/500000)⟩, ⟨areaIndex (4,5,6), true, (194051/500000)⟩, ⟨areaIndex (0,1,6), true, (176409/1000000)⟩, ⟨areaIndex (5,1,6), true, (379563/1000000)⟩, ⟨areaIndex (3,5,1), false, (635001/1000000)⟩, ⟨areaIndex (3,4,1), false, (314571/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [108, 127, 132, 39, 133, 8], ⟨areaIndex (5,1,7), true, (185479/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [106, 0, 126, 128, 14, 143], ⟨areaIndex (2,4,7), true, (52579/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [107, 1, 127, 129, 11, 137], ⟨areaIndex (3,4,7), true, (5611/31250)⟩⟩, ⟨.polynomial 65, [5, 150, 140], ⟨areaIndex (0,2,8), true, (139719/500000)⟩⟩, ⟨.polynomial 66, [156, 8, 135], ⟨areaIndex (0,3,1), true, (362409/1000000)⟩⟩, ⟨.polynomial 36, [28, 5, 132], ⟨areaIndex (0,4,5), true, (233993/500000)⟩⟩, ⟨.polynomial 38, [152, 7, 137], ⟨areaIndex (2,3,1), true, (348351/1000000)⟩⟩, ⟨.polynomial 39, [5, 27, 134], ⟨areaIndex (2,4,5), true, (52029/100000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (2,4,5), true, (52029/100000)⟩, ⟨areaIndex (2,3,1), true, (348351/1000000)⟩, ⟨areaIndex (0,4,5), true, (233993/500000)⟩, ⟨areaIndex (0,3,1), true, (362409/1000000)⟩, ⟨areaIndex (0,2,8), true, (139719/500000)⟩, ⟨areaIndex (3,4,7), true, (5611/31250)⟩, ⟨areaIndex (2,4,7), true, (52579/250000)⟩, ⟨areaIndex (5,1,7), true, (185479/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 0, [5, 140, 135], ⟨areaIndex (3,4,5), true, (22847/62500)⟩⟩, ⟨.polynomial 1, [136, 134, 8], ⟨areaIndex (4,5,1), true, (371479/1000000)⟩⟩, ⟨.polynomial 41, [168, 22, 6, 2, 120], ⟨areaIndex (0,2,4), true, (50517/200000)⟩⟩, ⟨.polynomial 67, [168, 22, 7, 150, 120], ⟨areaIndex (0,2,5), true, (19107/100000)⟩⟩, ⟨.polynomial 68, [0, 149, 8, 41, 122], ⟨areaIndex (0,2,6), true, (95091/1000000)⟩⟩, ⟨.polynomial 69, [30, 146, 8, 4, 20], ⟨areaIndex (0,3,5), true, (301329/500000)⟩⟩, ⟨.polynomial 6, [9, 57, 165, 147, 134], ⟨areaIndex (3,1,8), true, (135011/500000)⟩⟩, ⟨.polynomial 42, [29, 148, 8, 6, 22], ⟨areaIndex (2,3,5), true, (122679/250000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (2,3,5), true, (122679/250000)⟩, ⟨areaIndex (3,1,8), true, (135011/500000)⟩, ⟨areaIndex (0,3,5), true, (301329/500000)⟩, ⟨areaIndex (0,2,6), true, (95091/1000000)⟩, ⟨areaIndex (0,2,5), true, (19107/100000)⟩, ⟨areaIndex (0,2,4), true, (50517/200000)⟩, ⟨areaIndex (4,5,1), true, (371479/1000000)⟩, ⟨areaIndex (3,4,5), true, (22847/62500)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 43, [7, 147, 43, 149, 23], ⟨areaIndex (3,5,6), true, (182757/1000000)⟩⟩, ⟨.polynomial 44, [8, 2, 151, 150, 24], ⟨areaIndex (3,5,8), true, (236687/1000000)⟩⟩, ⟨.polynomial 70, [7, 21, 12, 159, 130], ⟨areaIndex (0,4,6), true, (1077/5000)⟩⟩, ⟨.polynomial 45, [8, 145, 13, 31, 131], ⟨areaIndex (0,4,8), true, (143013/500000)⟩⟩, ⟨.polynomial 46, [132, 27, 162, 11, 10], ⟨areaIndex (2,3,4), false, (585569/1000000)⟩⟩, ⟨.polynomial 47, [163, 147, 33, 11, 133], ⟨areaIndex (4,1,8), true, (54903/200000)⟩⟩, ⟨.polynomial 9, [13, 147, 157, 149, 127], ⟨areaIndex (3,4,7), true, (89831/500000)⟩⟩, ⟨.polynomial 11, [156, 150, 155, 13, 131], ⟨areaIndex (5,1,7), true, (37121/200000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (5,1,7), true, (37121/200000)⟩, ⟨areaIndex (3,4,7), true, (89831/500000)⟩, ⟨areaIndex (4,1,8), true, (54903/200000)⟩, ⟨areaIndex (2,3,4), false, (585569/1000000)⟩, ⟨areaIndex (0,4,8), true, (143013/500000)⟩, ⟨areaIndex (0,4,6), true, (1077/5000)⟩, ⟨areaIndex (3,5,8), true, (236687/1000000)⟩, ⟨areaIndex (3,5,6), true, (182757/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 48, [19, 14, 59, 159, 30], ⟨areaIndex (0,4,1), true, (40287/125000)⟩⟩, ⟨.polynomial 49, [20, 3, 0, 10, 32], ⟨areaIndex (0,1,8), true, (296457/1000000)⟩⟩, ⟨.polynomial 50, [1, 149, 174, 16, 130], ⟨areaIndex (0,5,1), true, (34709/250000)⟩⟩, ⟨.polynomial 71, [166, 179, 32, 186, 56, 22, 147], ⟨areaIndex (2,1,6), true, (170223/1000000)⟩⟩, ⟨.polynomial 72, [19, 32, 18, 180, 161, 9, 35], ⟨areaIndex (0,5,6), true, (342229/1000000)⟩⟩, ⟨.polynomial 53, [20, 3, 19, 180, 162, 9, 36], ⟨areaIndex (0,5,8), true, (145601/250000)⟩⟩, ⟨.polynomial 18, [25, 171, 161, 19, 182, 172, 9], ⟨areaIndex (0,1,6), true, (22849/125000)⟩⟩, ⟨.polynomial 54, [22, 3, 21, 177, 164, 172, 38], ⟨areaIndex (2,5,6), true, (233613/1000000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (2,5,6), true, (233613/1000000)⟩, ⟨areaIndex (0,1,6), true, (22849/125000)⟩, ⟨areaIndex (0,5,8), true, (145601/250000)⟩, ⟨areaIndex (0,5,6), true, (342229/1000000)⟩, ⟨areaIndex (2,1,6), true, (170223/1000000)⟩, ⟨areaIndex (0,5,1), true, (34709/250000)⟩, ⟨areaIndex (0,1,8), true, (296457/1000000)⟩, ⟨areaIndex (0,4,1), true, (40287/125000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 55, [39, 142, 22, 176, 165, 44, 23], ⟨areaIndex (2,1,8), false, (802139/1000000)⟩⟩, ⟨.polynomial 56, [24, 170, 36, 177, 16, 45, 143], ⟨areaIndex (3,4,6), true, (1633/10000)⟩⟩, ⟨.polynomial 20, [175, 19, 171, 169, 46, 165, 147], ⟨areaIndex (4,6,8), true, (21121/125000)⟩⟩, ⟨.polynomial 21, [23, 0, 5, 176, 31, 38, 145], ⟨areaIndex (0,4,6), true, (236949/1000000)⟩⟩, ⟨.polynomial 22, [22, 161, 9, 13, 31, 163, 42], ⟨areaIndex (0,4,7), true, (180621/1000000)⟩⟩, ⟨.polynomial 58, [21, 162, 176, 14, 30, 164, 43], ⟨areaIndex (2,4,7), true, (110187/500000)⟩⟩, ⟨.polynomial 59, [55, 14, 13, 170, 33, 165, 45], ⟨areaIndex (0,5,7), true, (29503/125000)⟩⟩, ⟨.polynomial 60, [53, 15, 181, 171, 32, 166, 46], ⟨areaIndex (2,5,7), true, (28731/125000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (2,5,7), true, (28731/125000)⟩, ⟨areaIndex (0,5,7), true, (29503/125000)⟩, ⟨areaIndex (2,4,7), true, (110187/500000)⟩, ⟨areaIndex (0,4,7), true, (180621/1000000)⟩, ⟨areaIndex (0,4,6), true, (236949/1000000)⟩, ⟨areaIndex (4,6,8), true, (21121/125000)⟩, ⟨areaIndex (3,4,6), true, (1633/10000)⟩, ⟨areaIndex (2,1,8), false, (802139/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 61, [22, 9, 10, 171, 191, 45, 160], ⟨areaIndex (1,6,8), true, (237487/1000000)⟩⟩, ⟨.polynomial 62, [32, 0, 31, 171, 174, 6, 48], ⟨areaIndex (5,6,8), true, (168939/500000)⟩⟩, ⟨.polynomial 73, [29, 189, 179], ⟨areaIndex (0,2,8), true, (281091/1000000)⟩⟩, ⟨.polynomial 23, [195, 7, 9], ⟨areaIndex (0,3,4), true, (493249/1000000)⟩⟩, ⟨.polynomial 24, [196, 13, 175], ⟨areaIndex (0,3,1), true, (46099/125000)⟩⟩, ⟨.polynomial 25, [8, 6, 172], ⟨areaIndex (0,4,5), true, (101929/200000)⟩⟩, ⟨.polynomial 63, [192, 187, 12], ⟨areaIndex (2,3,4), true, (3493/10000)⟩⟩, ⟨.polynomial 27, [193, 19, 178], ⟨areaIndex (2,3,1), true, (356223/1000000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (2,3,1), true, (356223/1000000)⟩, ⟨areaIndex (2,3,4), true, (3493/10000)⟩, ⟨areaIndex (0,4,5), true, (101929/200000)⟩, ⟨areaIndex (0,3,1), true, (46099/125000)⟩, ⟨areaIndex (0,3,4), true, (493249/1000000)⟩, ⟨areaIndex (0,2,8), true, (281091/1000000)⟩, ⟨areaIndex (5,6,8), true, (168939/500000)⟩, ⟨areaIndex (1,6,8), true, (237487/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 28, [10, 8, 175], ⟨areaIndex (2,4,5), true, (271611/500000)⟩⟩, ⟨.polynomial 29, [190, 186, 14], ⟨areaIndex (2,4,8), true, (44371/125000)⟩⟩, ⟨.polynomial 64, [160, 187, 8], ⟨areaIndex (2,5,6), false, (78331/200000)⟩⟩, ⟨.polynomial 64, [19, 188, 9], ⟨areaIndex (2,5,8), true, (664491/1000000)⟩⟩, ⟨.polynomial 64, [20, 162, 189], ⟨areaIndex (5,6,8), false, (6199/12500)⟩⟩, ⟨.polynomial 30, [25, 190, 12], ⟨areaIndex (2,1,8), true, (50071/100000)⟩⟩, ⟨.polynomial 31, [31, 186, 181], ⟨areaIndex (3,4,5), true, (182831/500000)⟩⟩, ⟨.polynomial 32, [182, 180, 31], ⟨areaIndex (4,5,1), true, (74321/200000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (4,5,1), true, (74321/200000)⟩, ⟨areaIndex (3,4,5), true, (182831/500000)⟩, ⟨areaIndex (2,1,8), true, (50071/100000)⟩, ⟨areaIndex (5,6,8), false, (6199/12500)⟩, ⟨areaIndex (2,5,8), true, (664491/1000000)⟩, ⟨areaIndex (2,5,6), false, (78331/200000)⟩, ⟨areaIndex (2,4,8), true, (44371/125000)⟩, ⟨areaIndex (2,4,5), true, (271611/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 33, [0], ⟨areaIndex (3,4,1), false, (125679/200000)⟩⟩, ⟨.polynomial 34, [2], ⟨areaIndex (3,5,1), false, (317169/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [37, 24, 199, 204, 197, 191, 2], ⟨areaIndex (5,1,6), true, (94967/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [173, 42, 27, 205, 216, 14, 32], ⟨areaIndex (0,1,6), true, (186053/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [173, 191, 32, 206, 11, 5, 4], ⟨areaIndex (4,5,6), true, (78499/200000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,2, false⟩, [171, 19, 198, 29, 49, 18], ⟨areaIndex (0,2,6), true, (101437/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 2,1, true⟩, [172, 20, 199, 30, 201, 8], ⟨areaIndex (2,1,6), true, (11323/62500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [171, 190, 195, 40, 18, 38, 36], ⟨areaIndex (0,1,7), true, (223037/1000000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (0,1,7), true, (223037/1000000)⟩, ⟨areaIndex (2,1,6), true, (11323/62500)⟩, ⟨areaIndex (0,2,6), true, (101437/1000000)⟩, ⟨areaIndex (4,5,6), true, (78499/200000)⟩, ⟨areaIndex (0,1,6), true, (186053/1000000)⟩, ⟨areaIndex (5,1,6), true, (94967/250000)⟩, ⟨areaIndex (3,5,1), false, (317169/500000)⟩, ⟨areaIndex (3,4,1), false, (125679/200000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,3, true⟩, [172, 191, 196, 41, 43, 178], ⟨areaIndex (2,3,7), false, (13919/25000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,4, true⟩, [173, 192, 197, 42, 18, 177], ⟨areaIndex (2,4,7), false, (159163/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [174, 193, 198, 43, 18, 208, 205], ⟨areaIndex (2,1,7), true, (192959/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [175, 194, 199, 44, 200, 11], ⟨areaIndex (5,1,7), true, (185631/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,5, false⟩, [173, 0, 193, 195, 185, 41], ⟨areaIndex (0,5,7), false, (366997/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [174, 1, 194, 196, 210, 37, 6], ⟨areaIndex (2,6,7), true, (13869/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [175, 2, 195, 197, 15, 205], ⟨areaIndex (3,4,7), true, (44921/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [176, 3, 196, 198, 36, 29, 30], ⟨areaIndex (6,7,8), true, (43277/200000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (6,7,8), true, (43277/200000)⟩, ⟨areaIndex (3,4,7), true, (44921/250000)⟩, ⟨areaIndex (2,6,7), true, (13869/100000)⟩, ⟨areaIndex (0,5,7), false, (366997/1000000)⟩, ⟨areaIndex (5,1,7), true, (185631/1000000)⟩, ⟨areaIndex (2,1,7), true, (192959/500000)⟩, ⟨areaIndex (2,4,7), false, (159163/500000)⟩, ⟨areaIndex (2,3,7), false, (13919/25000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 65, [10, 219, 209], ⟨areaIndex (0,2,8), true, (287437/1000000)⟩⟩, ⟨.polynomial 66, [225, 13, 204], ⟨areaIndex (0,3,1), true, (372053/1000000)⟩⟩, ⟨.polynomial 38, [220, 11, 205], ⟨areaIndex (2,3,1), true, (5737/15625)⟩⟩, ⟨.polynomial 40, [12, 212, 34], ⟨areaIndex (2,1,8), true, (102331/200000)⟩⟩, ⟨.polynomial 74, [6, 213, 4], ⟨areaIndex (2,7,8), true, (17923/40000)⟩⟩, ⟨.polynomial 0, [6, 209, 204], ⟨areaIndex (3,4,5), true, (91421/250000)⟩⟩, ⟨.polynomial 1, [205, 203, 10], ⟨areaIndex (4,5,1), true, (371631/1000000)⟩⟩, ⟨.polynomial 41, [67, 29, 6, 30, 189], ⟨areaIndex (0,2,4), true, (8509/31250)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (0,2,4), true, (8509/31250)⟩, ⟨areaIndex (4,5,1), true, (371631/1000000)⟩, ⟨areaIndex (3,4,5), true, (91421/250000)⟩, ⟨areaIndex (2,7,8), true, (17923/40000)⟩, ⟨areaIndex (2,1,8), true, (102331/200000)⟩, ⟨areaIndex (2,3,1), true, (5737/15625)⟩, ⟨areaIndex (0,3,1), true, (372053/1000000)⟩, ⟨areaIndex (0,2,8), true, (287437/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 67, [237, 28, 7, 219, 47], ⟨areaIndex (0,2,5), true, (200511/1000000)⟩⟩, ⟨.polynomial 75, [238, 4, 8, 14, 48], ⟨areaIndex (0,2,7), true, (95119/500000)⟩⟩, ⟨.polynomial 69, [38, 215, 8, 4, 25], ⟨areaIndex (0,3,5), true, (80029/125000)⟩⟩, ⟨.polynomial 6, [9, 65, 234, 216, 203], ⟨areaIndex (3,1,8), true, (17423/62500)⟩⟩, ⟨.polynomial 42, [37, 217, 9, 6, 27], ⟨areaIndex (2,3,5), true, (51373/100000)⟩⟩, ⟨.polynomial 43, [7, 216, 51, 218, 28], ⟨areaIndex (3,5,6), true, (194401/1000000)⟩⟩, ⟨.polynomial 44, [8, 2, 220, 219, 29], ⟨areaIndex (3,5,8), true, (48423/200000)⟩⟩, ⟨.polynomial 45, [7, 213, 41, 37, 199], ⟨areaIndex (0,4,8), true, (156911/500000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (0,4,8), true, (156911/500000)⟩, ⟨areaIndex (3,5,8), true, (48423/200000)⟩, ⟨areaIndex (3,5,6), true, (194401/1000000)⟩, ⟨areaIndex (2,3,5), true, (51373/100000)⟩, ⟨areaIndex (3,1,8), true, (17423/62500)⟩, ⟨areaIndex (0,3,5), true, (80029/125000)⟩, ⟨areaIndex (0,2,7), true, (95119/500000)⟩, ⟨areaIndex (0,2,5), true, (200511/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 46, [200, 31, 230, 10, 9], ⟨areaIndex (2,3,4), false, (291909/500000)⟩⟩, ⟨.polynomial 47, [231, 215, 39, 10, 201], ⟨areaIndex (4,1,8), true, (138293/500000)⟩⟩, ⟨.polynomial 9, [12, 215, 225, 217, 195], ⟨areaIndex (3,4,7), true, (22461/125000)⟩⟩, ⟨.polynomial 11, [224, 218, 223, 12, 199], ⟨areaIndex (5,1,7), true, (46409/250000)⟩⟩, ⟨.polynomial 48, [18, 13, 65, 227, 34], ⟨areaIndex (0,4,1), true, (66971/200000)⟩⟩, ⟨.polynomial 49, [19, 3, 0, 9, 36], ⟨areaIndex (0,1,8), true, (62461/200000)⟩⟩, ⟨.polynomial 50, [1, 217, 242, 15, 198], ⟨areaIndex (0,5,1), true, (7069/50000)⟩⟩, ⟨.polynomial 76, [66, 232, 242, 63, 42], ⟨areaIndex (0,2,6), true, (107987/1000000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (0,2,6), true, (107987/1000000)⟩, ⟨areaIndex (0,5,1), true, (7069/50000)⟩, ⟨areaIndex (0,1,8), true, (62461/200000)⟩, ⟨areaIndex (0,4,1), true, (66971/200000)⟩, ⟨areaIndex (5,1,7), true, (46409/250000)⟩, ⟨areaIndex (3,4,7), true, (22461/125000)⟩, ⟨areaIndex (4,1,8), true, (138293/500000)⟩, ⟨areaIndex (2,3,4), false, (291909/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 77, [237, 54, 233, 35, 45], ⟨areaIndex (4,6,8), true, (173429/1000000)⟩⟩, ⟨.polynomial 72, [19, 37, 18, 249, 230, 61, 40], ⟨areaIndex (0,5,6), true, (366819/1000000)⟩⟩, ⟨.polynomial 53, [20, 4, 19, 249, 231, 10, 41], ⟨areaIndex (0,5,8), true, (308163/500000)⟩⟩, ⟨.polynomial 78, [232, 3, 4, 245, 25, 67, 219], ⟨areaIndex (2,1,6), true, (46241/250000)⟩⟩, ⟨.polynomial 54, [22, 0, 21, 246, 233, 241, 43], ⟨areaIndex (2,5,6), true, (242527/1000000)⟩⟩, ⟨.polynomial 79, [27, 31, 232, 19, 253, 34, 36], ⟨areaIndex (0,1,6), true, (94459/500000)⟩⟩, ⟨.polynomial 55, [45, 212, 23, 246, 235, 52, 24], ⟨areaIndex (2,1,8), false, (794937/1000000)⟩⟩, ⟨.polynomial 56, [25, 240, 42, 247, 17, 53, 213], ⟨areaIndex (3,4,6), true, (84809/500000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (3,4,6), true, (84809/500000)⟩, ⟨areaIndex (2,1,8), false, (794937/1000000)⟩, ⟨areaIndex (0,1,6), true, (94459/500000)⟩, ⟨areaIndex (2,5,6), true, (242527/1000000)⟩, ⟨areaIndex (2,1,6), true, (46241/250000)⟩, ⟨areaIndex (0,5,8), true, (308163/500000)⟩, ⟨areaIndex (0,5,6), true, (366819/1000000)⟩, ⟨areaIndex (4,6,8), true, (173429/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 21, [23, 7, 5, 245, 31, 43, 214], ⟨areaIndex (0,4,6), true, (249121/1000000)⟩⟩, ⟨.polynomial 22, [22, 230, 10, 14, 31, 232, 47], ⟨areaIndex (0,4,7), true, (188459/1000000)⟩⟩, ⟨.polynomial 58, [21, 231, 245, 15, 31, 233, 48], ⟨areaIndex (2,4,7), true, (226751/1000000)⟩⟩, ⟨.polynomial 80, [246, 231, 31, 234, 55, 232, 41], ⟨areaIndex (5,1,8), true, (11107/25000)⟩⟩, ⟨.polynomial 59, [64, 16, 15, 240, 34, 235, 51], ⟨areaIndex (0,5,7), true, (250331/1000000)⟩⟩, ⟨.polynomial 60, [62, 17, 251, 241, 34, 236, 52], ⟨areaIndex (2,5,7), true, (47369/200000)⟩⟩, ⟨.polynomial 61, [23, 8, 11, 241, 261, 51, 230], ⟨areaIndex (1,6,8), true, (244163/1000000)⟩⟩, ⟨.polynomial 62, [33, 0, 32, 241, 244, 14, 54], ⟨areaIndex (5,6,8), true, (346069/1000000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (5,6,8), true, (346069/1000000)⟩, ⟨areaIndex (1,6,8), true, (244163/1000000)⟩, ⟨areaIndex (2,5,7), true, (47369/200000)⟩, ⟨areaIndex (0,5,7), true, (250331/1000000)⟩, ⟨areaIndex (5,1,8), true, (11107/25000)⟩, ⟨areaIndex (2,4,7), true, (226751/1000000)⟩, ⟨areaIndex (0,4,7), true, (188459/1000000)⟩, ⟨areaIndex (0,4,6), true, (249121/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 73, [16, 259, 249], ⟨areaIndex (0,2,8), true, (293987/1000000)⟩⟩, ⟨.polynomial 23, [265, 8, 9], ⟨areaIndex (0,3,4), true, (511739/1000000)⟩⟩, ⟨.polynomial 24, [266, 12, 245], ⟨areaIndex (0,3,1), true, (187459/500000)⟩⟩, ⟨.polynomial 25, [9, 6, 242], ⟨areaIndex (0,4,5), true, (53179/100000)⟩⟩, ⟨.polynomial 63, [262, 257, 12], ⟨areaIndex (2,3,4), true, (177809/500000)⟩⟩, ⟨.polynomial 26, [263, 16, 31], ⟨areaIndex (2,3,5), true, (66241/125000)⟩⟩, ⟨.polynomial 27, [264, 18, 249], ⟨areaIndex (2,3,1), true, (92741/250000)⟩⟩, ⟨.polynomial 28, [12, 9, 246], ⟨areaIndex (2,4,5), true, (139149/250000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (2,4,5), true, (139149/250000)⟩, ⟨areaIndex (2,3,1), true, (92741/250000)⟩, ⟨areaIndex (2,3,5), true, (66241/125000)⟩, ⟨areaIndex (2,3,4), true, (177809/500000)⟩, ⟨areaIndex (0,4,5), true, (53179/100000)⟩, ⟨areaIndex (0,3,1), true, (187459/500000)⟩, ⟨areaIndex (0,3,4), true, (511739/1000000)⟩, ⟨areaIndex (0,2,8), true, (293987/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 29, [261, 257, 23], ⟨areaIndex (2,4,8), true, (359429/1000000)⟩⟩, ⟨.polynomial 64, [231, 258, 9], ⟨areaIndex (2,5,6), false, (47933/125000)⟩⟩, ⟨.polynomial 64, [21, 259, 10], ⟨areaIndex (2,5,8), true, (170399/250000)⟩⟩, ⟨.polynomial 64, [22, 233, 260], ⟨areaIndex (5,6,8), false, (243503/500000)⟩⟩, ⟨.polynomial 30, [24, 261, 13], ⟨areaIndex (2,1,8), true, (522127/1000000)⟩⟩, ⟨.polynomial 31, [34, 257, 252], ⟨areaIndex (3,4,5), true, (45711/125000)⟩⟩, ⟨.polynomial 32, [253, 251, 34], ⟨areaIndex (4,5,1), true, (92909/250000)⟩⟩, ⟨.polynomial 81, [63, 58], ⟨areaIndex (0,5,1), true, (143023/1000000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (0,5,1), true, (143023/1000000)⟩, ⟨areaIndex (4,5,1), true, (92909/250000)⟩, ⟨areaIndex (3,4,5), true, (45711/125000)⟩, ⟨areaIndex (2,1,8), true, (522127/1000000)⟩, ⟨areaIndex (5,6,8), false, (243503/500000)⟩, ⟨areaIndex (2,5,8), true, (170399/250000)⟩, ⟨areaIndex (2,5,6), false, (47933/125000)⟩, ⟨areaIndex (2,4,8), true, (359429/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 33, [1], ⟨areaIndex (3,4,1), false, (157091/250000)⟩⟩, ⟨.polynomial 34, [3], ⟨areaIndex (3,5,1), false, (79289/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [41, 26, 271, 276, 269, 263, 3], ⟨areaIndex (5,1,6), true, (379979/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [245, 45, 30, 277, 288, 16, 3], ⟨areaIndex (0,1,6), true, (191923/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [245, 263, 32, 278, 12, 6, 5], ⟨areaIndex (4,5,6), true, (394473/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,2, false⟩, [243, 21, 270, 32, 52, 20], ⟨areaIndex (0,2,6), true, (54677/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 2,1, true⟩, [244, 22, 271, 33, 273, 9], ⟨areaIndex (2,1,6), true, (192909/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [243, 262, 267, 44, 20, 42, 7], ⟨areaIndex (0,1,7), true, (57331/250000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (0,1,7), true, (57331/250000)⟩, ⟨areaIndex (2,1,6), true, (192909/1000000)⟩, ⟨areaIndex (0,2,6), true, (54677/500000)⟩, ⟨areaIndex (4,5,6), true, (394473/1000000)⟩, ⟨areaIndex (0,1,6), true, (191923/1000000)⟩, ⟨areaIndex (5,1,6), true, (379979/1000000)⟩, ⟨areaIndex (3,5,1), false, (79289/125000)⟩, ⟨areaIndex (3,4,1), false, (157091/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,3, true⟩, [244, 263, 268, 45, 47, 250], ⟨areaIndex (2,3,7), false, (139101/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,4, true⟩, [245, 264, 269, 46, 20, 249], ⟨areaIndex (2,4,7), false, (317039/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [246, 265, 270, 47, 19, 280, 277], ⟨areaIndex (2,1,7), true, (9723/25000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [247, 266, 271, 48, 272, 12], ⟨areaIndex (5,1,7), true, (185637/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,5, false⟩, [245, 0, 265, 267, 257, 12], ⟨areaIndex (0,5,7), false, (366161/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [246, 1, 266, 268, 282, 40, 6], ⟨areaIndex (2,6,7), true, (28563/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [247, 2, 267, 269, 16, 277], ⟨areaIndex (3,4,7), true, (179689/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [248, 3, 268, 270, 46, 31, 32], ⟨areaIndex (6,7,8), true, (111017/500000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (6,7,8), true, (111017/500000)⟩, ⟨areaIndex (3,4,7), true, (179689/1000000)⟩, ⟨areaIndex (2,6,7), true, (28563/200000)⟩, ⟨areaIndex (0,5,7), false, (366161/1000000)⟩, ⟨areaIndex (5,1,7), true, (185637/1000000)⟩, ⟨areaIndex (2,1,7), true, (9723/25000)⟩, ⟨areaIndex (2,4,7), false, (317039/1000000)⟩, ⟨areaIndex (2,3,7), false, (139101/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 65, [10, 291, 281], ⟨areaIndex (0,2,8), true, (147677/500000)⟩⟩, ⟨.polynomial 66, [297, 13, 276], ⟨areaIndex (0,3,1), true, (377923/1000000)⟩⟩, ⟨.polynomial 38, [292, 11, 277], ⟨areaIndex (2,3,1), true, (378909/1000000)⟩⟩, ⟨.polynomial 40, [12, 284, 36], ⟨areaIndex (2,1,8), true, (66259/125000)⟩⟩, ⟨.polynomial 74, [6, 285, 4], ⟨areaIndex (2,7,8), true, (457849/1000000)⟩⟩, ⟨.polynomial 0, [6, 281, 276], ⟨areaIndex (3,4,5), true, (365689/1000000)⟩⟩, ⟨.polynomial 1, [277, 275, 10], ⟨areaIndex (4,5,1), true, (371637/1000000)⟩⟩, ⟨.polynomial 41, [70, 30, 6, 31, 261], ⟨areaIndex (0,2,4), true, (7187/25000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (0,2,4), true, (7187/25000)⟩, ⟨areaIndex (4,5,1), true, (371637/1000000)⟩, ⟨areaIndex (3,4,5), true, (365689/1000000)⟩, ⟨areaIndex (2,7,8), true, (457849/1000000)⟩, ⟨areaIndex (2,1,8), true, (66259/125000)⟩, ⟨areaIndex (2,3,1), true, (378909/1000000)⟩, ⟨areaIndex (0,3,1), true, (377923/1000000)⟩, ⟨areaIndex (0,2,8), true, (147677/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 67, [309, 29, 7, 291, 49], ⟨areaIndex (0,2,5), true, (2597/12500)⟩⟩, ⟨.polynomial 82, [0, 4, 8, 43, 263], ⟨areaIndex (0,2,7), true, (50173/250000)⟩⟩, ⟨.polynomial 69, [40, 287, 8, 4, 25], ⟨areaIndex (0,3,5), true, (659567/1000000)⟩⟩, ⟨.polynomial 6, [9, 68, 306, 288, 275], ⟨areaIndex (3,1,8), true, (282787/1000000)⟩⟩, ⟨.polynomial 43, [6, 287, 52, 289, 27], ⟨areaIndex (3,5,6), true, (199839/1000000)⟩⟩, ⟨.polynomial 44, [7, 1, 291, 290, 28], ⟨areaIndex (3,5,8), true, (61117/250000)⟩⟩, ⟨.polynomial 45, [6, 284, 42, 37, 270], ⟨areaIndex (0,4,8), true, (41443/125000)⟩⟩, ⟨.polynomial 46, [271, 30, 301, 9, 8], ⟨areaIndex (2,3,4), false, (583747/1000000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (2,3,4), false, (583747/1000000)⟩, ⟨areaIndex (0,4,8), true, (41443/125000)⟩, ⟨areaIndex (3,5,8), true, (61117/250000)⟩, ⟨areaIndex (3,5,6), true, (199839/1000000)⟩, ⟨areaIndex (3,1,8), true, (282787/1000000)⟩, ⟨areaIndex (0,3,5), true, (659567/1000000)⟩, ⟨areaIndex (0,2,7), true, (50173/250000)⟩, ⟨areaIndex (0,2,5), true, (2597/12500)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 48, [14, 9, 32, 295, 30], ⟨areaIndex (0,4,1), true, (341837/1000000)⟩⟩, ⟨.polynomial 83, [15, 53, 33, 5, 31], ⟨areaIndex (0,1,8), true, (20529/62500)⟩⟩, ⟨.polynomial 76, [64, 299, 309, 61, 38], ⟨areaIndex (0,2,6), true, (58181/500000)⟩⟩, ⟨.polynomial 77, [304, 51, 300, 30, 41], ⟨areaIndex (4,6,8), true, (449/2500)⟩⟩, ⟨.polynomial 72, [14, 32, 13, 316, 297, 59, 35], ⟨areaIndex (0,5,6), true, (380713/1000000)⟩⟩, ⟨.polynomial 53, [15, 3, 14, 316, 298, 6, 36], ⟨areaIndex (0,5,8), true, (640991/1000000)⟩⟩, ⟨.polynomial 78, [299, 3, 38, 312, 20, 65, 286], ⟨areaIndex (2,1,6), true, (195959/1000000)⟩⟩, ⟨.polynomial 54, [17, 0, 16, 313, 300, 308, 38], ⟨areaIndex (2,5,6), true, (12447/50000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (2,5,6), true, (12447/50000)⟩, ⟨areaIndex (2,1,6), true, (195959/1000000)⟩, ⟨areaIndex (0,5,8), true, (640991/1000000)⟩, ⟨areaIndex (0,5,6), true, (380713/1000000)⟩, ⟨areaIndex (4,6,8), true, (449/2500)⟩, ⟨areaIndex (0,2,6), true, (58181/500000)⟩, ⟨areaIndex (0,1,8), true, (20529/62500)⟩, ⟨areaIndex (0,4,1), true, (341837/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 79, [22, 26, 299, 14, 320, 29, 31], ⟨areaIndex (0,1,6), true, (195553/1000000)⟩⟩, ⟨.polynomial 55, [40, 279, 18, 313, 302, 48, 19], ⟨areaIndex (2,1,8), false, (78827/100000)⟩⟩, ⟨.polynomial 56, [20, 307, 37, 314, 13, 49, 280], ⟨areaIndex (3,4,6), true, (173273/1000000)⟩⟩, ⟨.polynomial 21, [18, 7, 5, 312, 26, 38, 281], ⟨areaIndex (0,4,6), true, (51897/200000)⟩⟩, ⟨.polynomial 22, [17, 297, 44, 29, 26, 299, 42], ⟨areaIndex (0,4,7), true, (192627/1000000)⟩⟩, ⟨.polynomial 58, [55, 298, 312, 30, 26, 300, 43], ⟨areaIndex (2,4,7), true, (115429/500000)⟩⟩, ⟨.polynomial 80, [313, 298, 26, 301, 51, 299, 36], ⟨areaIndex (5,1,8), true, (456503/1000000)⟩⟩, ⟨.polynomial 59, [61, 35, 14, 307, 29, 302, 46], ⟨areaIndex (0,5,7), true, (257709/1000000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (0,5,7), true, (257709/1000000)⟩, ⟨areaIndex (5,1,8), true, (456503/1000000)⟩, ⟨areaIndex (2,4,7), true, (115429/500000)⟩, ⟨areaIndex (0,4,7), true, (192627/1000000)⟩, ⟨areaIndex (0,4,6), true, (51897/200000)⟩, ⟨areaIndex (3,4,6), true, (173273/1000000)⟩, ⟨areaIndex (2,1,8), false, (78827/100000)⟩, ⟨areaIndex (0,1,6), true, (195553/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 60, [59, 36, 318, 308, 29, 303, 47], ⟨areaIndex (2,5,7), true, (120231/500000)⟩⟩, ⟨.polynomial 61, [19, 8, 11, 308, 328, 46, 297], ⟨areaIndex (1,6,8), true, (62323/250000)⟩⟩, ⟨.polynomial 62, [28, 0, 27, 308, 311, 14, 49], ⟨areaIndex (5,6,8), true, (567/1600)⟩⟩, ⟨.polynomial 73, [16, 326, 316], ⟨areaIndex (0,2,8), true, (151181/500000)⟩⟩, ⟨.polynomial 23, [332, 8, 9], ⟨areaIndex (0,3,4), true, (262879/500000)⟩⟩, ⟨.polynomial 24, [333, 12, 312], ⟨areaIndex (0,3,1), true, (381553/1000000)⟩⟩, ⟨.polynomial 25, [9, 6, 309], ⟨areaIndex (0,4,5), true, (67917/125000)⟩⟩, ⟨.polynomial 63, [329, 324, 12], ⟨areaIndex (2,3,4), true, (359273/1000000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (2,3,4), true, (359273/1000000)⟩, ⟨areaIndex (0,4,5), true, (67917/125000)⟩, ⟨areaIndex (0,3,1), true, (381553/1000000)⟩, ⟨areaIndex (0,3,4), true, (262879/500000)⟩, ⟨areaIndex (0,2,8), true, (151181/500000)⟩, ⟨areaIndex (5,6,8), true, (567/1600)⟩, ⟨areaIndex (1,6,8), true, (62323/250000)⟩, ⟨areaIndex (2,5,7), true, (120231/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 26, [330, 16, 27], ⟨areaIndex (2,3,5), true, (541779/1000000)⟩⟩, ⟨.polynomial 27, [331, 18, 316], ⟨areaIndex (2,3,1), true, (381959/1000000)⟩⟩, ⟨.polynomial 28, [12, 9, 313], ⟨areaIndex (2,4,5), true, (3527/6250)⟩⟩, ⟨.polynomial 84, [0, 66, 297], ⟨areaIndex (4,5,8), true, (3163/31250)⟩⟩, ⟨.polynomial 29, [329, 325, 24], ⟨areaIndex (2,4,8), true, (457/1250)⟩⟩, ⟨.polynomial 64, [299, 326, 10], ⟨areaIndex (2,5,6), false, (187579/500000)⟩⟩, ⟨.polynomial 64, [22, 327, 11], ⟨areaIndex (2,5,8), true, (139263/200000)⟩⟩, ⟨.polynomial 64, [23, 301, 328], ⟨areaIndex (5,6,8), false, (480593/1000000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (5,6,8), false, (480593/1000000)⟩, ⟨areaIndex (2,5,8), true, (139263/200000)⟩, ⟨areaIndex (2,5,6), false, (187579/500000)⟩, ⟨areaIndex (2,4,8), true, (457/1250)⟩, ⟨areaIndex (4,5,8), true, (3163/31250)⟩, ⟨areaIndex (2,4,5), true, (3527/6250)⟩, ⟨areaIndex (2,3,1), true, (381959/1000000)⟩, ⟨areaIndex (2,3,5), true, (541779/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 30, [25, 329, 14], ⟨areaIndex (2,1,8), true, (538251/1000000)⟩⟩, ⟨.polynomial 81, [57, 52], ⟨areaIndex (0,5,1), true, (73621/500000)⟩⟩, ⟨.polynomial 33, [43], ⟨areaIndex (3,4,1), false, (628363/1000000)⟩⟩, ⟨.polynomial 34, [45], ⟨areaIndex (3,5,1), false, (634311/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,4, false⟩, [313, 323, 20, 23, 15, 46], ⟨areaIndex (3,4,7), true, (181571/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [37, 26, 338, 343, 336, 330, 46], ⟨areaIndex (5,1,6), true, (379983/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [312, 41, 30, 344, 355, 16, 4], ⟨areaIndex (0,1,6), true, (197141/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [312, 330, 32, 345, 12, 49, 48], ⟨areaIndex (4,5,6), true, (98901/250000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (4,5,6), true, (98901/250000)⟩, ⟨areaIndex (0,1,6), true, (197141/1000000)⟩, ⟨areaIndex (5,1,6), true, (379983/1000000)⟩, ⟨areaIndex (3,4,7), true, (181571/1000000)⟩, ⟨areaIndex (3,5,1), false, (634311/1000000)⟩, ⟨areaIndex (3,4,1), false, (628363/1000000)⟩, ⟨areaIndex (0,5,1), true, (73621/500000)⟩, ⟨areaIndex (2,1,8), true, (538251/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(2,8,5), 6, 2,1, true⟩, [310, 21, 337, 32, 339, 7], ⟨areaIndex (2,1,6), true, (10093/50000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 3,5, true⟩, [311, 22, 338, 33, 315, 43], ⟨areaIndex (3,5,6), false, (22333/62500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [310, 329, 334, 5, 20, 41, 8], ⟨areaIndex (0,1,7), true, (117299/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,3, true⟩, [311, 330, 335, 6, 43, 317], ⟨areaIndex (2,3,7), false, (556389/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,4, true⟩, [312, 331, 336, 7, 20, 316], ⟨areaIndex (2,4,7), false, (158147/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [313, 332, 337, 8, 19, 347, 344], ⟨areaIndex (2,1,7), true, (391159/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,5, false⟩, [311, 66, 331, 333, 323, 12], ⟨areaIndex (0,5,7), false, (182659/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [312, 67, 332, 334, 348, 39, 6], ⟨areaIndex (2,6,7), true, (36471/250000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (2,6,7), true, (36471/250000)⟩, ⟨areaIndex (0,5,7), false, (182659/500000)⟩, ⟨areaIndex (2,1,7), true, (391159/1000000)⟩, ⟨areaIndex (2,4,7), false, (158147/500000)⟩, ⟨areaIndex (2,3,7), false, (556389/1000000)⟩, ⟨areaIndex (0,1,7), true, (117299/500000)⟩, ⟨areaIndex (3,5,6), false, (22333/62500)⟩, ⟨areaIndex (2,1,6), true, (10093/50000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [313, 68, 333, 335, 44, 29, 30], ⟨areaIndex (6,7,8), true, (228423/1000000)⟩⟩, ⟨.polynomial 66, [361, 10, 340], ⟨areaIndex (0,3,1), true, (383141/1000000)⟩⟩, ⟨.polynomial 40, [9, 347, 32], ⟨areaIndex (2,1,8), true, (68019/125000)⟩⟩, ⟨.polynomial 74, [3, 348, 2], ⟨areaIndex (2,7,8), true, (467307/1000000)⟩⟩, ⟨.polynomial 0, [15, 344, 339], ⟨areaIndex (3,4,5), true, (367571/1000000)⟩⟩, ⟨.polynomial 41, [60, 24, 33, 26, 323], ⟨areaIndex (0,2,4), true, (74947/250000)⟩⟩, ⟨.polynomial 67, [371, 23, 34, 353, 44], ⟨areaIndex (0,2,5), true, (214317/1000000)⟩⟩, ⟨.polynomial 82, [0, 3, 35, 38, 325], ⟨areaIndex (0,2,7), true, (210153/1000000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (0,2,7), true, (210153/1000000)⟩, ⟨areaIndex (0,2,5), true, (214317/1000000)⟩, ⟨areaIndex (0,2,4), true, (74947/250000)⟩, ⟨areaIndex (3,4,5), true, (367571/1000000)⟩, ⟨areaIndex (2,7,8), true, (467307/1000000)⟩, ⟨areaIndex (2,1,8), true, (68019/125000)⟩, ⟨areaIndex (0,3,1), true, (383141/1000000)⟩, ⟨areaIndex (6,7,8), true, (228423/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 69, [35, 349, 6, 3, 21], ⟨areaIndex (0,3,5), true, (168949/250000)⟩⟩, ⟨.polynomial 6, [7, 59, 368, 350, 337], ⟨areaIndex (3,1,8), true, (71329/250000)⟩⟩, ⟨.polynomial 43, [5, 349, 47, 351, 23], ⟨areaIndex (3,5,6), true, (101629/500000)⟩⟩, ⟨.polynomial 44, [6, 1, 353, 352, 24], ⟨areaIndex (3,5,8), true, (49359/200000)⟩⟩, ⟨.polynomial 45, [6, 32, 37, 31, 332], ⟨areaIndex (0,4,8), true, (348451/1000000)⟩⟩, ⟨.polynomial 85, [40, 348, 48, 8, 338], ⟨areaIndex (3,4,7), true, (182123/1000000)⟩⟩, ⟨.polynomial 46, [334, 27, 364, 9, 71], ⟨areaIndex (2,3,4), false, (581031/1000000)⟩⟩, ⟨.polynomial 48, [13, 72, 29, 358, 27], ⟨areaIndex (0,4,1), true, (348447/1000000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (0,4,1), true, (348447/1000000)⟩, ⟨areaIndex (2,3,4), false, (581031/1000000)⟩, ⟨areaIndex (3,4,7), true, (182123/1000000)⟩, ⟨areaIndex (0,4,8), true, (348451/1000000)⟩, ⟨areaIndex (3,5,8), true, (49359/200000)⟩, ⟨areaIndex (3,5,6), true, (101629/500000)⟩, ⟨areaIndex (3,1,8), true, (71329/250000)⟩, ⟨areaIndex (0,3,5), true, (168949/250000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 83, [14, 49, 30, 6, 28], ⟨areaIndex (0,1,8), true, (34197/100000)⟩⟩, ⟨.polynomial 76, [60, 362, 372, 57, 33], ⟨areaIndex (0,2,6), true, (30461/250000)⟩⟩, ⟨.polynomial 86, [378, 28, 61, 357, 24], ⟨areaIndex (0,1,6), true, (98991/500000)⟩⟩, ⟨.polynomial 77, [368, 48, 364, 27, 37], ⟨areaIndex (4,6,8), true, (46479/250000)⟩⟩, ⟨.polynomial 15, [51, 353, 22, 355, 23], ⟨areaIndex (5,1,7), true, (37143/200000)⟩⟩, ⟨.polynomial 72, [16, 2, 78, 381, 362, 57, 34], ⟨areaIndex (0,5,6), true, (49217/125000)⟩⟩, ⟨.polynomial 53, [17, 5, 79, 381, 363, 9, 35], ⟨areaIndex (0,5,8), true, (664401/1000000)⟩⟩, ⟨.polynomial 78, [364, 5, 37, 377, 21, 63, 351], ⟨areaIndex (2,1,6), true, (102111/500000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (2,1,6), true, (102111/500000)⟩, ⟨areaIndex (0,5,8), true, (664401/1000000)⟩, ⟨areaIndex (0,5,6), true, (49217/125000)⟩, ⟨areaIndex (5,1,7), true, (37143/200000)⟩, ⟨areaIndex (4,6,8), true, (46479/250000)⟩, ⟨areaIndex (0,1,6), true, (98991/500000)⟩, ⟨areaIndex (0,2,6), true, (30461/250000)⟩, ⟨areaIndex (0,1,8), true, (34197/100000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 54, [19, 0, 81, 378, 365, 373, 37], ⟨areaIndex (2,5,6), true, (254361/1000000)⟩⟩, ⟨.polynomial 79, [23, 25, 364, 17, 385, 27, 29], ⟨areaIndex (0,1,6), true, (200967/1000000)⟩⟩, ⟨.polynomial 55, [39, 344, 83, 378, 367, 45, 21], ⟨areaIndex (2,1,8), false, (775169/1000000)⟩⟩, ⟨.polynomial 56, [22, 372, 35, 379, 16, 46, 345], ⟨areaIndex (3,4,6), true, (22079/125000)⟩⟩, ⟨.polynomial 87, [3, 18, 373, 369, 45, 367, 44], ⟨areaIndex (2,3,1), true, (390213/1000000)⟩⟩, ⟨.polynomial 21, [22, 9, 6, 378, 57, 37, 347], ⟨areaIndex (0,4,6), true, (134493/500000)⟩⟩, ⟨.polynomial 22, [21, 363, 44, 16, 28, 365, 42], ⟨areaIndex (0,4,7), true, (49383/250000)⟩⟩, ⟨.polynomial 58, [54, 364, 378, 17, 2, 366, 43], ⟨areaIndex (2,4,7), true, (9423/40000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (2,4,7), true, (9423/40000)⟩, ⟨areaIndex (0,4,7), true, (49383/250000)⟩, ⟨areaIndex (0,4,6), true, (134493/500000)⟩, ⟨areaIndex (2,3,1), true, (390213/1000000)⟩, ⟨areaIndex (3,4,6), true, (22079/125000)⟩, ⟨areaIndex (2,1,8), false, (775169/1000000)⟩, ⟨areaIndex (0,1,6), true, (200967/1000000)⟩, ⟨areaIndex (2,5,6), true, (254361/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 80, [379, 364, 29, 367, 49, 365, 35], ⟨areaIndex (5,1,8), true, (233023/500000)⟩⟩, ⟨.polynomial 59, [60, 12, 17, 373, 31, 368, 46], ⟨areaIndex (0,5,7), true, (263667/1000000)⟩⟩, ⟨.polynomial 60, [58, 13, 384, 374, 5, 369, 47], ⟨areaIndex (2,5,7), true, (12163/50000)⟩⟩, ⟨.polynomial 61, [23, 9, 12, 374, 394, 45, 363], ⟨areaIndex (1,6,8), true, (31741/125000)⟩⟩, ⟨.polynomial 62, [31, 0, 93, 374, 377, 16, 49], ⟨areaIndex (5,6,8), true, (18163/50000)⟩⟩, ⟨.polynomial 73, [19, 392, 382], ⟨areaIndex (0,2,8), true, (76961/250000)⟩⟩, ⟨.polynomial 23, [398, 8, 10], ⟨areaIndex (0,3,4), true, (269309/500000)⟩⟩, ⟨.polynomial 88, [367, 399, 28], ⟨areaIndex (0,5,6), false, (559897/1000000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (0,5,6), false, (559897/1000000)⟩, ⟨areaIndex (0,3,4), true, (269309/500000)⟩, ⟨areaIndex (0,2,8), true, (76961/250000)⟩, ⟨areaIndex (5,6,8), true, (18163/50000)⟩, ⟨areaIndex (1,6,8), true, (31741/125000)⟩, ⟨areaIndex (2,5,7), true, (12163/50000)⟩, ⟨areaIndex (0,5,7), true, (263667/1000000)⟩, ⟨areaIndex (5,1,8), true, (233023/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 24, [400, 14, 379], ⟨areaIndex (0,3,1), true, (386967/1000000)⟩⟩, ⟨.polynomial 25, [10, 7, 376], ⟨areaIndex (0,4,5), true, (554199/1000000)⟩⟩, ⟨.polynomial 63, [396, 391, 14], ⟨areaIndex (2,3,4), true, (45329/125000)⟩⟩, ⟨.polynomial 26, [397, 18, 32], ⟨areaIndex (2,3,5), true, (550619/1000000)⟩⟩, ⟨.polynomial 27, [398, 20, 383], ⟨areaIndex (2,3,1), true, (195111/500000)⟩⟩, ⟨.polynomial 28, [13, 10, 380], ⟨areaIndex (2,4,5), true, (114367/200000)⟩⟩, ⟨.polynomial 84, [0, 65, 364], ⟨areaIndex (4,5,8), true, (57451/500000)⟩⟩, ⟨.polynomial 29, [396, 392, 27], ⟨areaIndex (2,4,8), true, (92979/250000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (2,4,8), true, (92979/250000)⟩, ⟨areaIndex (4,5,8), true, (57451/500000)⟩, ⟨areaIndex (2,4,5), true, (114367/200000)⟩, ⟨areaIndex (2,3,1), true, (195111/500000)⟩, ⟨areaIndex (2,3,5), true, (550619/1000000)⟩, ⟨areaIndex (2,3,4), true, (45329/125000)⟩, ⟨areaIndex (0,4,5), true, (554199/1000000)⟩, ⟨areaIndex (0,3,1), true, (386967/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 64, [366, 393, 11], ⟨areaIndex (2,5,6), false, (366273/1000000)⟩⟩, ⟨.polynomial 64, [24, 394, 12], ⟨areaIndex (2,5,8), true, (710621/1000000)⟩⟩, ⟨.polynomial 64, [25, 368, 395], ⟨areaIndex (5,6,8), false, (118793/250000)⟩⟩, ⟨.polynomial 30, [27, 396, 15], ⟨areaIndex (2,1,8), true, (11023/20000)⟩⟩, ⟨.polynomial 31, [38, 392, 387], ⟨areaIndex (3,4,5), true, (368123/1000000)⟩⟩, ⟨.polynomial 32, [388, 386, 32], ⟨areaIndex (4,5,1), true, (74343/200000)⟩⟩, ⟨.polynomial 81, [59, 55], ⟨areaIndex (0,5,1), true, (150821/1000000)⟩⟩, ⟨.polynomial 33, [1], ⟨areaIndex (3,4,1), false, (125657/200000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (3,4,1), false, (125657/200000)⟩, ⟨areaIndex (0,5,1), true, (150821/1000000)⟩, ⟨areaIndex (4,5,1), true, (74343/200000)⟩, ⟨areaIndex (3,4,5), true, (368123/1000000)⟩, ⟨areaIndex (2,1,8), true, (11023/20000)⟩, ⟨areaIndex (5,6,8), false, (118793/250000)⟩, ⟨areaIndex (2,5,8), true, (710621/1000000)⟩, ⟨areaIndex (2,5,6), false, (366273/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 34, [3], ⟨areaIndex (3,5,1), false, (631877/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [385, 46, 35, 417, 416, 45], ⟨areaIndex (3,6,8), true, (23261/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,4, false⟩, [383, 393, 24, 27, 19, 5], ⟨areaIndex (3,4,7), true, (186851/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [44, 31, 408, 413, 406, 400, 5], ⟨areaIndex (5,1,6), true, (380161/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [382, 49, 35, 414, 425, 19, 5], ⟨areaIndex (0,1,6), true, (201577/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [382, 400, 37, 415, 15, 8, 7], ⟨areaIndex (4,5,6), true, (99609/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 5,1, false⟩, [382, 397, 27, 30, 409, 8], ⟨areaIndex (5,1,7), true, (4659/25000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 2,1, true⟩, [381, 26, 408, 38, 410, 11], ⟨areaIndex (2,1,6), true, (52349/250000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (2,1,6), true, (52349/250000)⟩, ⟨areaIndex (5,1,7), true, (4659/25000)⟩, ⟨areaIndex (4,5,6), true, (99609/250000)⟩, ⟨areaIndex (0,1,6), true, (201577/1000000)⟩, ⟨areaIndex (5,1,6), true, (380161/1000000)⟩, ⟨areaIndex (3,4,7), true, (186851/1000000)⟩, ⟨areaIndex (3,6,8), true, (23261/250000)⟩, ⟨areaIndex (3,5,1), false, (631877/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(2,8,5), 6, 3,5, true⟩, [382, 27, 409, 39, 386, 52], ⟨areaIndex (3,5,6), false, (87533/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [381, 400, 405, 6, 24, 49, 10], ⟨areaIndex (0,1,7), true, (3737/15625)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,3, true⟩, [382, 401, 406, 7, 51, 388], ⟨areaIndex (2,3,7), false, (138959/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,4, true⟩, [383, 402, 407, 8, 24, 387], ⟨areaIndex (2,4,7), false, (31561/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [384, 403, 408, 9, 23, 418, 415], ⟨areaIndex (2,1,7), true, (196421/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,5, false⟩, [382, 6, 402, 404, 394, 14], ⟨areaIndex (0,5,7), false, (364603/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [383, 7, 403, 405, 419, 45, 6], ⟨areaIndex (2,6,7), true, (148471/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [384, 8, 404, 406, 51, 34, 35], ⟨areaIndex (6,7,8), true, (58729/250000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (6,7,8), true, (58729/250000)⟩, ⟨areaIndex (2,6,7), true, (148471/1000000)⟩, ⟨areaIndex (0,5,7), false, (364603/1000000)⟩, ⟨areaIndex (2,1,7), true, (196421/500000)⟩, ⟨areaIndex (2,4,7), false, (31561/100000)⟩, ⟨areaIndex (2,3,7), false, (138959/250000)⟩, ⟨areaIndex (0,1,7), true, (3737/15625)⟩, ⟨areaIndex (3,5,6), false, (87533/250000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 66, [432, 11, 411], ⟨areaIndex (0,3,1), true, (387577/1000000)⟩⟩, ⟨.polynomial 89, [433, 428, 15], ⟨areaIndex (0,3,8), true, (69761/250000)⟩⟩, ⟨.polynomial 40, [10, 419, 38], ⟨areaIndex (2,1,8), true, (139081/250000)⟩⟩, ⟨.polynomial 74, [4, 420, 3], ⟨areaIndex (2,7,8), true, (476387/1000000)⟩⟩, ⟨.polynomial 0, [17, 416, 411], ⟨areaIndex (3,4,5), true, (372851/1000000)⟩⟩, ⟨.polynomial 1, [412, 410, 14], ⟨areaIndex (4,5,1), true, (9309/25000)⟩⟩, ⟨.polynomial 41, [71, 30, 40, 32, 396], ⟨areaIndex (0,2,4), true, (155461/500000)⟩⟩, ⟨.polynomial 67, [444, 29, 41, 426, 52], ⟨areaIndex (0,2,5), true, (55523/250000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (0,2,5), true, (55523/250000)⟩, ⟨areaIndex (0,2,4), true, (155461/500000)⟩, ⟨areaIndex (4,5,1), true, (9309/25000)⟩, ⟨areaIndex (3,4,5), true, (372851/1000000)⟩, ⟨areaIndex (2,7,8), true, (476387/1000000)⟩, ⟨areaIndex (2,1,8), true, (139081/250000)⟩, ⟨areaIndex (0,3,8), true, (69761/250000)⟩, ⟨areaIndex (0,3,1), true, (387577/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 82, [0, 4, 42, 45, 398], ⟨areaIndex (0,2,7), true, (27459/125000)⟩⟩, ⟨.polynomial 90, [35, 6, 33, 428, 399], ⟨areaIndex (2,4,1), true, (3391/6250)⟩⟩, ⟨.polynomial 69, [43, 423, 9, 5, 26], ⟨areaIndex (0,3,5), true, (692781/1000000)⟩⟩, ⟨.polynomial 6, [10, 71, 9, 424, 411], ⟨areaIndex (3,1,8), true, (17979/62500)⟩⟩, ⟨.polynomial 43, [7, 423, 56, 425, 28], ⟨areaIndex (3,5,6), true, (206951/1000000)⟩⟩, ⟨.polynomial 44, [8, 1, 427, 426, 29], ⟨areaIndex (3,5,8), true, (31327/125000)⟩⟩, ⟨.polynomial 45, [7, 39, 44, 38, 406], ⟨areaIndex (0,4,8), true, (368011/1000000)⟩⟩, ⟨.polynomial 91, [412, 31, 48, 9, 10], ⟨areaIndex (0,4,1), false, (284803/500000)⟩⟩]
def state49 : List Endpoint := [⟨areaIndex (0,4,1), false, (284803/500000)⟩, ⟨areaIndex (0,4,8), true, (368011/1000000)⟩, ⟨areaIndex (3,5,8), true, (31327/125000)⟩, ⟨areaIndex (3,5,6), true, (206951/1000000)⟩, ⟨areaIndex (3,1,8), true, (17979/62500)⟩, ⟨areaIndex (0,3,5), true, (692781/1000000)⟩, ⟨areaIndex (2,4,1), true, (3391/6250)⟩, ⟨areaIndex (0,2,7), true, (27459/125000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 85, [49, 423, 57, 11, 413], ⟨areaIndex (3,4,7), true, (11767/62500)⟩⟩, ⟨.polynomial 46, [409, 33, 7, 12, 11], ⟨areaIndex (2,3,4), false, (141387/250000)⟩⟩, ⟨.polynomial 92, [7, 421, 35, 388, 33], ⟨areaIndex (0,5,9), true, (2378/15625)⟩⟩, ⟨.polynomial 93, [8, 421, 0, 431, 21], ⟨areaIndex (3,5,9), true, (26941/125000)⟩⟩, ⟨.polynomial 48, [19, 14, 37, 435, 35], ⟨areaIndex (0,4,1), true, (177933/500000)⟩⟩, ⟨.polynomial 83, [20, 60, 38, 9, 36], ⟨areaIndex (0,1,8), true, (177261/500000)⟩⟩, ⟨.polynomial 76, [72, 439, 449, 69, 43], ⟨areaIndex (0,2,6), true, (31711/250000)⟩⟩, ⟨.polynomial 86, [455, 35, 73, 434, 30], ⟨areaIndex (0,1,6), true, (205557/1000000)⟩⟩]
def state50 : List Endpoint := [⟨areaIndex (0,1,6), true, (205557/1000000)⟩, ⟨areaIndex (0,2,6), true, (31711/250000)⟩, ⟨areaIndex (0,1,8), true, (177261/500000)⟩, ⟨areaIndex (0,4,1), true, (177933/500000)⟩, ⟨areaIndex (3,5,9), true, (26941/125000)⟩, ⟨areaIndex (0,5,9), true, (2378/15625)⟩, ⟨areaIndex (2,3,4), false, (141387/250000)⟩, ⟨areaIndex (3,4,7), true, (11767/62500)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 94, [456, 59, 451, 11, 56], ⟨areaIndex (3,6,8), true, (94713/1000000)⟩⟩, ⟨.polynomial 77, [446, 60, 442, 35, 48], ⟨areaIndex (4,6,8), true, (193401/1000000)⟩⟩, ⟨.polynomial 15, [63, 431, 29, 433, 30], ⟨areaIndex (5,1,7), true, (93719/500000)⟩⟩, ⟨.polynomial 72, [22, 3, 21, 459, 440, 69, 43], ⟨areaIndex (0,5,6), true, (204107/500000)⟩⟩, ⟨.polynomial 53, [23, 6, 22, 26, 441, 13, 44], ⟨areaIndex (0,5,8), true, (691959/1000000)⟩⟩, ⟨.polynomial 78, [442, 6, 46, 455, 28, 76, 429], ⟨areaIndex (2,1,6), true, (211507/1000000)⟩⟩, ⟨.polynomial 54, [25, 0, 24, 456, 443, 451, 46], ⟨areaIndex (2,5,6), true, (260539/1000000)⟩⟩, ⟨.polynomial 79, [30, 32, 442, 22, 463, 34, 36], ⟨areaIndex (0,1,6), true, (206009/1000000)⟩⟩]
def state51 : List Endpoint := [⟨areaIndex (0,1,6), true, (206009/1000000)⟩, ⟨areaIndex (2,5,6), true, (260539/1000000)⟩, ⟨areaIndex (2,1,6), true, (211507/1000000)⟩, ⟨areaIndex (0,5,8), true, (691959/1000000)⟩, ⟨areaIndex (0,5,6), true, (204107/500000)⟩, ⟨areaIndex (5,1,7), true, (93719/500000)⟩, ⟨areaIndex (4,6,8), true, (193401/1000000)⟩, ⟨areaIndex (3,6,8), true, (94713/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 55, [48, 422, 26, 456, 445, 56, 27], ⟨areaIndex (2,1,8), false, (150939/200000)⟩⟩, ⟨.polynomial 55, [28, 30, 27, 457, 446, 57, 423], ⟨areaIndex (3,4,1), true, (134591/250000)⟩⟩, ⟨.polynomial 56, [29, 451, 44, 458, 21, 58, 424], ⟨areaIndex (3,4,6), true, (9039/50000)⟩⟩, ⟨.polynomial 87, [4, 23, 452, 448, 57, 446, 56], ⟨areaIndex (2,3,1), true, (402461/1000000)⟩⟩, ⟨.polynomial 21, [28, 10, 7, 457, 70, 46, 426], ⟨areaIndex (0,4,6), true, (34947/125000)⟩⟩, ⟨.polynomial 22, [26, 442, 54, 20, 36, 444, 52], ⟨areaIndex (0,4,7), true, (40789/200000)⟩⟩, ⟨.polynomial 58, [66, 443, 457, 21, 2, 445, 53], ⟨areaIndex (2,4,7), true, (242939/1000000)⟩⟩, ⟨.polynomial 59, [72, 12, 18, 451, 38, 446, 55], ⟨areaIndex (0,5,7), true, (270733/1000000)⟩⟩]
def state52 : List Endpoint := [⟨areaIndex (0,5,7), true, (270733/1000000)⟩, ⟨areaIndex (2,4,7), true, (242939/1000000)⟩, ⟨areaIndex (0,4,7), true, (40789/200000)⟩, ⟨areaIndex (0,4,6), true, (34947/125000)⟩, ⟨areaIndex (2,3,1), true, (402461/1000000)⟩, ⟨areaIndex (3,4,6), true, (9039/50000)⟩, ⟨areaIndex (3,4,1), true, (134591/250000)⟩, ⟨areaIndex (2,1,8), false, (150939/200000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 60, [69, 13, 30, 452, 4, 447, 56], ⟨areaIndex (2,5,7), true, (62017/250000)⟩⟩, ⟨.polynomial 61, [27, 9, 12, 452, 39, 53, 441], ⟨areaIndex (1,6,8), true, (64843/250000)⟩⟩, ⟨.polynomial 62, [37, 0, 36, 17, 455, 16, 58], ⟨areaIndex (5,6,8), true, (376223/1000000)⟩⟩, ⟨.polynomial 73, [20, 470, 460], ⟨areaIndex (0,2,8), true, (78211/250000)⟩⟩, ⟨.polynomial 23, [476, 7, 9], ⟨areaIndex (0,3,4), true, (138339/250000)⟩⟩, ⟨.polynomial 88, [445, 477, 32], ⟨areaIndex (0,5,6), false, (139051/250000)⟩⟩, ⟨.polynomial 24, [478, 14, 457], ⟨areaIndex (0,3,1), true, (392009/1000000)⟩⟩, ⟨.polynomial 95, [479, 474, 22], ⟨areaIndex (0,3,8), true, (280713/1000000)⟩⟩]
def state53 : List Endpoint := [⟨areaIndex (0,3,8), true, (280713/1000000)⟩, ⟨areaIndex (0,3,1), true, (392009/1000000)⟩, ⟨areaIndex (0,5,6), false, (139051/250000)⟩, ⟨areaIndex (0,3,4), true, (138339/250000)⟩, ⟨areaIndex (0,2,8), true, (78211/250000)⟩, ⟨areaIndex (5,6,8), true, (376223/1000000)⟩, ⟨areaIndex (1,6,8), true, (64843/250000)⟩, ⟨areaIndex (2,5,7), true, (62017/250000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 25, [10, 8, 455], ⟨areaIndex (0,4,5), true, (283839/500000)⟩⟩, ⟨.polynomial 25, [446, 11, 456], ⟨areaIndex (0,5,7), false, (360301/1000000)⟩⟩, ⟨.polynomial 63, [476, 471, 15], ⟨areaIndex (2,3,4), true, (18339/50000)⟩⟩, ⟨.polynomial 28, [12, 10, 458], ⟨areaIndex (2,4,5), true, (584007/1000000)⟩⟩, ⟨.polynomial 84, [0, 76, 442], ⟨areaIndex (4,5,8), true, (13339/100000)⟩⟩, ⟨.polynomial 29, [474, 470, 27], ⟨areaIndex (2,4,8), true, (379401/1000000)⟩⟩, ⟨.polynomial 64, [444, 471, 11], ⟨areaIndex (2,5,6), false, (35331/100000)⟩⟩, ⟨.polynomial 64, [24, 472, 12], ⟨areaIndex (2,5,8), true, (364881/500000)⟩⟩]
def state54 : List Endpoint := [⟨areaIndex (2,5,8), true, (364881/500000)⟩, ⟨areaIndex (2,5,6), false, (35331/100000)⟩, ⟨areaIndex (2,4,8), true, (379401/1000000)⟩, ⟨areaIndex (4,5,8), true, (13339/100000)⟩, ⟨areaIndex (2,4,5), true, (584007/1000000)⟩, ⟨areaIndex (2,3,4), true, (18339/50000)⟩, ⟨areaIndex (0,5,7), false, (360301/1000000)⟩, ⟨areaIndex (0,4,5), true, (283839/500000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 64, [25, 446, 473], ⟨areaIndex (5,6,8), false, (234497/500000)⟩⟩, ⟨.polynomial 30, [27, 474, 15], ⟨areaIndex (2,1,8), true, (563879/1000000)⟩⟩, ⟨.polynomial 31, [41, 470, 465], ⟨areaIndex (3,4,5), true, (5848/15625)⟩⟩, ⟨.polynomial 32, [466, 464, 32], ⟨areaIndex (4,5,1), true, (186719/500000)⟩⟩, ⟨.polynomial 81, [66, 10], ⟨areaIndex (0,5,1), true, (38733/250000)⟩⟩, ⟨.polynomial 33, [1], ⟨areaIndex (3,4,1), false, (313281/500000)⟩⟩, ⟨.polynomial 34, [3], ⟨areaIndex (3,5,1), false, (9777/15625)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [463, 50, 35, 495, 15, 49], ⟨areaIndex (3,6,8), true, (95077/1000000)⟩⟩]
def state55 : List Endpoint := [⟨areaIndex (3,6,8), true, (95077/1000000)⟩, ⟨areaIndex (3,5,1), false, (9777/15625)⟩, ⟨areaIndex (3,4,1), false, (313281/500000)⟩, ⟨areaIndex (0,5,1), true, (38733/250000)⟩, ⟨areaIndex (4,5,1), true, (186719/500000)⟩, ⟨areaIndex (3,4,5), true, (5848/15625)⟩, ⟨areaIndex (2,1,8), true, (563879/1000000)⟩, ⟨areaIndex (5,6,8), false, (234497/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,1, true⟩, [464, 51, 36, 496, 48, 2, 4], ⟨areaIndex (4,1,6), false, (50417/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,4, false⟩, [462, 472, 25, 27, 20, 6], ⟨areaIndex (3,4,7), true, (194437/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [48, 31, 487, 492, 485, 479, 6], ⟨areaIndex (5,1,6), true, (381419/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [461, 54, 36, 493, 504, 20, 6], ⟨areaIndex (0,1,6), true, (103167/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [461, 479, 38, 494, 16, 9, 8], ⟨areaIndex (4,5,6), true, (202253/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 5,1, false⟩, [461, 476, 28, 30, 488, 9], ⟨areaIndex (5,1,7), true, (18973/100000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 2,1, true⟩, [460, 27, 487, 39, 489, 12], ⟨areaIndex (2,1,6), true, (6799/31250)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 3,5, true⟩, [461, 28, 488, 40, 465, 57], ⟨areaIndex (3,5,6), false, (341523/1000000)⟩⟩]
def state56 : List Endpoint := [⟨areaIndex (3,5,6), false, (341523/1000000)⟩, ⟨areaIndex (2,1,6), true, (6799/31250)⟩, ⟨areaIndex (5,1,7), true, (18973/100000)⟩, ⟨areaIndex (4,5,6), true, (202253/500000)⟩, ⟨areaIndex (0,1,6), true, (103167/500000)⟩, ⟨areaIndex (5,1,6), true, (381419/1000000)⟩, ⟨areaIndex (3,4,7), true, (194437/1000000)⟩, ⟨areaIndex (4,1,6), false, (50417/100000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [460, 479, 484, 6, 25, 51, 11], ⟨areaIndex (0,1,7), true, (122071/500000)⟩⟩, ⟨.polynomial 66, [505, 5, 484], ⟨areaIndex (0,3,1), true, (196167/500000)⟩⟩, ⟨.polynomial 89, [506, 501, 10], ⟨areaIndex (0,3,8), true, (281077/1000000)⟩⟩, ⟨.polynomial 40, [4, 492, 33], ⟨areaIndex (2,1,8), true, (28497/50000)⟩⟩, ⟨.polynomial 0, [10, 488, 483], ⟨areaIndex (3,4,5), true, (380437/1000000)⟩⟩, ⟨.polynomial 1, [484, 482, 7], ⟨areaIndex (4,5,1), true, (37573/100000)⟩⟩, ⟨.polynomial 41, [70, 24, 34, 26, 468], ⟨areaIndex (0,2,4), true, (81141/250000)⟩⟩, ⟨.polynomial 67, [516, 23, 35, 498, 46], ⟨areaIndex (0,2,5), true, (232759/1000000)⟩⟩]
def state57 : List Endpoint := [⟨areaIndex (0,2,5), true, (232759/1000000)⟩, ⟨areaIndex (0,2,4), true, (81141/250000)⟩, ⟨areaIndex (4,5,1), true, (37573/100000)⟩, ⟨areaIndex (3,4,5), true, (380437/1000000)⟩, ⟨areaIndex (2,1,8), true, (28497/50000)⟩, ⟨areaIndex (0,3,8), true, (281077/1000000)⟩, ⟨areaIndex (0,3,1), true, (196167/500000)⟩, ⟨areaIndex (0,1,7), true, (122071/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 90, [28, 4, 26, 499, 470], ⟨areaIndex (2,4,1), true, (140899/250000)⟩⟩, ⟨.polynomial 69, [36, 494, 7, 4, 19], ⟨areaIndex (0,3,5), true, (142993/200000)⟩⟩, ⟨.polynomial 6, [8, 68, 7, 495, 482], ⟨areaIndex (3,1,8), true, (73017/250000)⟩⟩, ⟨.polynomial 43, [6, 494, 48, 496, 21], ⟨areaIndex (3,5,6), true, (212219/1000000)⟩⟩, ⟨.polynomial 44, [7, 1, 498, 497, 22], ⟨areaIndex (3,5,8), true, (257463/1000000)⟩⟩, ⟨.polynomial 70, [6, 16, 36, 506, 477], ⟨areaIndex (0,4,6), true, (280119/1000000)⟩⟩, ⟨.polynomial 45, [7, 33, 37, 32, 478], ⟨areaIndex (0,4,8), true, (196811/500000)⟩⟩, ⟨.polynomial 91, [484, 25, 42, 9, 10], ⟨areaIndex (0,4,1), false, (66993/125000)⟩⟩]
def state58 : List Endpoint := [⟨areaIndex (0,4,1), false, (66993/125000)⟩, ⟨areaIndex (0,4,8), true, (196811/500000)⟩, ⟨areaIndex (0,4,6), true, (280119/1000000)⟩, ⟨areaIndex (3,5,8), true, (257463/1000000)⟩, ⟨areaIndex (3,5,6), true, (212219/1000000)⟩, ⟨areaIndex (3,1,8), true, (73017/250000)⟩, ⟨areaIndex (0,3,5), true, (142993/200000)⟩, ⟨areaIndex (2,4,1), true, (140899/250000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 85, [43, 495, 50, 11, 485], ⟨areaIndex (3,4,7), true, (3927/20000)⟩⟩, ⟨.polynomial 46, [481, 27, 8, 12, 11], ⟨areaIndex (2,3,4), false, (65651/125000)⟩⟩, ⟨.polynomial 47, [9, 37, 36, 12, 482], ⟨areaIndex (4,1,8), true, (165661/500000)⟩⟩, ⟨.polynomial 92, [9, 494, 30, 71, 28], ⟨areaIndex (0,5,9), true, (39907/250000)⟩⟩, ⟨.polynomial 96, [511, 499, 51, 14, 484], ⟨areaIndex (5,1,7), true, (38119/200000)⟩⟩, ⟨.polynomial 48, [19, 15, 32, 59, 30], ⟨areaIndex (0,4,1), true, (92221/250000)⟩⟩, ⟨.polynomial 49, [20, 3, 0, 11, 32], ⟨areaIndex (0,1,8), true, (47427/125000)⟩⟩, ⟨.polynomial 76, [67, 512, 522, 64, 38], ⟨areaIndex (0,2,6), true, (132611/1000000)⟩⟩]
def state59 : List Endpoint := [⟨areaIndex (0,2,6), true, (132611/1000000)⟩, ⟨areaIndex (0,1,8), true, (47427/125000)⟩, ⟨areaIndex (0,4,1), true, (92221/250000)⟩, ⟨areaIndex (5,1,7), true, (38119/200000)⟩, ⟨areaIndex (0,5,9), true, (39907/250000)⟩, ⟨areaIndex (4,1,8), true, (165661/500000)⟩, ⟨areaIndex (2,3,4), false, (65651/125000)⟩, ⟨areaIndex (3,4,7), true, (3927/20000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 86, [528, 29, 68, 507, 24], ⟨areaIndex (0,1,6), true, (13439/62500)⟩⟩, ⟨.polynomial 94, [529, 54, 524, 13, 51], ⟨areaIndex (3,6,8), true, (9839/100000)⟩⟩, ⟨.polynomial 97, [67, 0, 515, 14, 41], ⟨areaIndex (2,3,6), true, (4837/50000)⟩⟩, ⟨.polynomial 77, [520, 56, 516, 30, 44], ⟨areaIndex (4,6,8), true, (205507/1000000)⟩⟩, ⟨.polynomial 72, [23, 3, 22, 532, 513, 14, 38], ⟨areaIndex (0,5,6), true, (213833/500000)⟩⟩, ⟨.polynomial 53, [24, 6, 23, 26, 514, 14, 39], ⟨areaIndex (0,5,8), true, (147611/200000)⟩⟩, ⟨.polynomial 18, [28, 523, 513, 23, 534, 21, 12], ⟨areaIndex (0,1,6), true, (11337/50000)⟩⟩, ⟨.polynomial 78, [516, 7, 42, 4, 29, 72, 503], ⟨areaIndex (2,1,6), true, (220511/1000000)⟩⟩]
def state60 : List Endpoint := [⟨areaIndex (2,1,6), true, (220511/1000000)⟩, ⟨areaIndex (0,1,6), true, (11337/50000)⟩, ⟨areaIndex (0,5,8), true, (147611/200000)⟩, ⟨areaIndex (0,5,6), true, (213833/500000)⟩, ⟨areaIndex (4,6,8), true, (205507/1000000)⟩, ⟨areaIndex (2,3,6), true, (4837/50000)⟩, ⟨areaIndex (3,6,8), true, (9839/100000)⟩, ⟨areaIndex (0,1,6), true, (13439/62500)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 54, [27, 0, 26, 5, 517, 525, 42], ⟨areaIndex (2,5,6), true, (136013/500000)⟩⟩, ⟨.polynomial 56, [28, 522, 36, 529, 21, 51, 495], ⟨areaIndex (3,4,6), true, (186637/1000000)⟩⟩, ⟨.polynomial 87, [1, 23, 523, 519, 50, 517, 49], ⟨areaIndex (2,3,1), true, (210579/500000)⟩⟩, ⟨.polynomial 98, [58, 518, 29, 539, 46, 1, 19], ⟨areaIndex (3,5,6), true, (108829/500000)⟩⟩, ⟨.polynomial 21, [28, 8, 6, 529, 64, 39, 498], ⟨areaIndex (0,4,6), true, (295453/1000000)⟩⟩, ⟨.polynomial 99, [522, 530, 528, 3, 2, 40, 44], ⟨areaIndex (2,3,5), true, (70629/125000)⟩⟩, ⟨.polynomial 22, [28, 515, 49, 21, 36, 517, 47], ⟨areaIndex (0,4,7), true, (213191/1000000)⟩⟩, ⟨.polynomial 58, [1, 516, 530, 22, 4, 518, 48], ⟨areaIndex (2,4,7), true, (31837/125000)⟩⟩]
def state61 : List Endpoint := [⟨areaIndex (2,4,7), true, (31837/125000)⟩, ⟨areaIndex (0,4,7), true, (213191/1000000)⟩, ⟨areaIndex (2,3,5), true, (70629/125000)⟩, ⟨areaIndex (0,4,6), true, (295453/1000000)⟩, ⟨areaIndex (3,5,6), true, (108829/500000)⟩, ⟨areaIndex (2,3,1), true, (210579/500000)⟩, ⟨areaIndex (3,4,6), true, (186637/1000000)⟩, ⟨areaIndex (2,5,6), true, (136013/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 59, [67, 19, 18, 524, 38, 519, 50], ⟨areaIndex (0,5,7), true, (281313/1000000)⟩⟩, ⟨.polynomial 60, [62, 20, 32, 525, 6, 520, 51], ⟨areaIndex (2,5,7), true, (257737/1000000)⟩⟩, ⟨.polynomial 61, [29, 11, 12, 525, 39, 47, 514], ⟨areaIndex (1,6,8), true, (273577/1000000)⟩⟩, ⟨.polynomial 100, [63, 542, 66, 532, 35, 15, 58], ⟨areaIndex (0,2,4), true, (330367/1000000)⟩⟩, ⟨.polynomial 62, [39, 1, 38, 18, 529, 16, 54], ⟨areaIndex (5,6,8), true, (50271/125000)⟩⟩, ⟨.polynomial 101, [1, 68, 509], ⟨areaIndex (0,2,5), true, (240889/1000000)⟩⟩, ⟨.polynomial 73, [22, 545, 535], ⟨areaIndex (0,2,8), true, (318611/1000000)⟩⟩, ⟨.polynomial 23, [551, 10, 13], ⟨areaIndex (0,3,4), true, (57509/100000)⟩⟩]
def state62 : List Endpoint := [⟨areaIndex (0,3,4), true, (57509/100000)⟩, ⟨areaIndex (0,2,8), true, (318611/1000000)⟩, ⟨areaIndex (0,2,5), true, (240889/1000000)⟩, ⟨areaIndex (5,6,8), true, (50271/125000)⟩, ⟨areaIndex (0,2,4), true, (330367/1000000)⟩, ⟨areaIndex (1,6,8), true, (273577/1000000)⟩, ⟨areaIndex (2,5,7), true, (257737/1000000)⟩, ⟨areaIndex (0,5,7), true, (281313/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 88, [552, 19, 12], ⟨areaIndex (0,3,5), true, (184581/250000)⟩⟩, ⟨.polynomial 24, [553, 18, 532], ⟨areaIndex (0,3,1), true, (20637/50000)⟩⟩, ⟨.polynomial 95, [554, 549, 24], ⟨areaIndex (0,3,8), true, (28439/100000)⟩⟩, ⟨.polynomial 25, [12, 10, 530], ⟨areaIndex (0,4,5), true, (36719/62500)⟩⟩, ⟨.polynomial 25, [521, 13, 531], ⟨areaIndex (0,5,7), false, (70211/200000)⟩⟩, ⟨.polynomial 26, [26, 20, 17], ⟨areaIndex (2,3,5), true, (73303/125000)⟩⟩, ⟨.polynomial 28, [14, 12, 533], ⟨areaIndex (2,4,5), true, (605433/1000000)⟩⟩, ⟨.polynomial 84, [0, 73, 517], ⟨areaIndex (4,5,8), true, (162301/1000000)⟩⟩]
def state63 : List Endpoint := [⟨areaIndex (4,5,8), true, (162301/1000000)⟩, ⟨areaIndex (2,4,5), true, (605433/1000000)⟩, ⟨areaIndex (2,3,5), true, (73303/125000)⟩, ⟨areaIndex (0,5,7), false, (70211/200000)⟩, ⟨areaIndex (0,4,5), true, (36719/62500)⟩, ⟨areaIndex (0,3,8), true, (28439/100000)⟩, ⟨areaIndex (0,3,1), true, (20637/50000)⟩, ⟨areaIndex (0,3,5), true, (184581/250000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 29, [549, 545, 28], ⟨areaIndex (2,4,8), true, (391507/1000000)⟩⟩, ⟨.polynomial 64, [519, 546, 12], ⟨areaIndex (2,5,6), false, (65473/200000)⟩⟩, ⟨.polynomial 64, [25, 520, 547], ⟨areaIndex (5,6,8), false, (457507/1000000)⟩⟩, ⟨.polynomial 30, [27, 548, 16], ⟨areaIndex (2,1,8), true, (36693/62500)⟩⟩, ⟨.polynomial 31, [43, 544, 539], ⟨areaIndex (3,4,5), true, (7647/20000)⟩⟩, ⟨.polynomial 32, [540, 538, 40], ⟨areaIndex (4,5,1), true, (75319/200000)⟩⟩, ⟨.polynomial 81, [61, 9], ⟨areaIndex (0,5,1), true, (160361/1000000)⟩⟩, ⟨.polynomial 33, [1], ⟨areaIndex (3,4,1), false, (124681/200000)⟩⟩]
def state64 : List Endpoint := [⟨areaIndex (3,4,1), false, (124681/200000)⟩, ⟨areaIndex (0,5,1), true, (160361/1000000)⟩, ⟨areaIndex (4,5,1), true, (75319/200000)⟩, ⟨areaIndex (3,4,5), true, (7647/20000)⟩, ⟨areaIndex (2,1,8), true, (36693/62500)⟩, ⟨areaIndex (5,6,8), false, (457507/1000000)⟩, ⟨areaIndex (2,5,6), false, (65473/200000)⟩, ⟨areaIndex (2,4,8), true, (391507/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 34, [3], ⟨areaIndex (3,5,1), false, (12353/20000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,4, false⟩, [537, 29, 36, 569, 17, 4], ⟨areaIndex (3,4,6), true, (23467/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [538, 30, 37, 570, 15, 53], ⟨areaIndex (3,6,8), true, (50133/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,4, false⟩, [536, 546, 26, 28, 19, 6], ⟨areaIndex (3,4,7), true, (205397/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 5,1, false⟩, [532, 547, 26, 28, 559, 6], ⟨areaIndex (5,1,7), true, (196463/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 2,3, false⟩, [531, 24, 558, 36, 15, 565], ⟨areaIndex (2,3,6), true, (97061/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 2,1, true⟩, [532, 25, 559, 37, 561, 10], ⟨areaIndex (2,1,6), true, (116559/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 4,8, true⟩, [533, 26, 560, 38, 14, 15], ⟨areaIndex (4,6,8), true, (209773/1000000)⟩⟩]
def state65 : List Endpoint := [⟨areaIndex (4,6,8), true, (209773/1000000)⟩, ⟨areaIndex (2,1,6), true, (116559/500000)⟩, ⟨areaIndex (2,3,6), true, (97061/1000000)⟩, ⟨areaIndex (5,1,7), true, (196463/1000000)⟩, ⟨areaIndex (3,4,7), true, (205397/1000000)⟩, ⟨areaIndex (3,6,8), true, (50133/500000)⟩, ⟨areaIndex (3,4,6), true, (23467/125000)⟩, ⟨areaIndex (3,5,1), false, (12353/20000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 35, [576, 35, 6], ⟨areaIndex (0,3,4), true, (576189/1000000)⟩⟩, ⟨.polynomial 89, [577, 572, 6], ⟨areaIndex (0,3,8), true, (143133/500000)⟩⟩, ⟨.polynomial 37, [4, 567, 8], ⟨areaIndex (2,3,4), true, (377797/1000000)⟩⟩, ⟨.polynomial 38, [5, 4, 558], ⟨areaIndex (2,3,1), true, (423179/1000000)⟩⟩, ⟨.polynomial 102, [569, 565, 4], ⟨areaIndex (2,4,8), true, (395773/1000000)⟩⟩, ⟨.polynomial 40, [6, 566, 34], ⟨areaIndex (2,1,8), true, (119939/200000)⟩⟩, ⟨.polynomial 0, [10, 562, 557], ⟨areaIndex (3,4,5), true, (391397/1000000)⟩⟩, ⟨.polynomial 1, [558, 556, 10], ⟨areaIndex (4,5,1), true, (382463/1000000)⟩⟩]
def state66 : List Endpoint := [⟨areaIndex (4,5,1), true, (382463/1000000)⟩, ⟨areaIndex (3,4,5), true, (391397/1000000)⟩, ⟨areaIndex (2,1,8), true, (119939/200000)⟩, ⟨areaIndex (2,4,8), true, (395773/1000000)⟩, ⟨areaIndex (2,3,1), true, (423179/1000000)⟩, ⟨areaIndex (2,3,4), true, (377797/1000000)⟩, ⟨areaIndex (0,3,8), true, (143133/500000)⟩, ⟨areaIndex (0,3,4), true, (576189/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 103, [7, 17, 30, 28, 552], ⟨areaIndex (0,4,1), true, (391149/1000000)⟩⟩, ⟨.polynomial 104, [32, 581, 31, 61, 551], ⟨areaIndex (0,5,1), true, (162453/1000000)⟩⟩, ⟨.polynomial 41, [36, 5, 35, 27, 544], ⟨areaIndex (0,2,4), true, (350423/1000000)⟩⟩, ⟨.polynomial 90, [28, 5, 6, 574, 545], ⟨areaIndex (2,4,1), true, (303601/500000)⟩⟩, ⟨.polynomial 69, [11, 569, 34, 5, 20], ⟨areaIndex (0,3,5), true, (379033/500000)⟩⟩, ⟨.polynomial 69, [557, 21, 35, 6, 570], ⟨areaIndex (0,3,4), false, (344733/500000)⟩⟩, ⟨.polynomial 3, [1, 572, 12, 7, 0], ⟨areaIndex (3,5,8), true, (264761/1000000)⟩⟩, ⟨.polynomial 6, [37, 0, 13, 572, 559], ⟨areaIndex (3,1,8), true, (77033/250000)⟩⟩]
def state67 : List Endpoint := [⟨areaIndex (3,1,8), true, (77033/250000)⟩, ⟨areaIndex (3,5,8), true, (264761/1000000)⟩, ⟨areaIndex (0,3,4), false, (344733/500000)⟩, ⟨areaIndex (0,3,5), true, (379033/500000)⟩, ⟨areaIndex (2,4,1), true, (303601/500000)⟩, ⟨areaIndex (0,2,4), true, (350423/1000000)⟩, ⟨areaIndex (0,5,1), true, (162453/1000000)⟩, ⟨areaIndex (0,4,1), true, (391149/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 42, [13, 573, 12, 9, 24], ⟨areaIndex (2,3,5), true, (592829/1000000)⟩⟩, ⟨.polynomial 45, [6, 33, 37, 12, 553], ⟨areaIndex (0,4,8), true, (44037/100000)⟩⟩, ⟨.polynomial 91, [17, 10, 9, 11, 26], ⟨areaIndex (0,4,5), true, (599073/1000000)⟩⟩, ⟨.polynomial 46, [16, 11, 7, 12, 555], ⟨areaIndex (3,4,1), true, (581521/1000000)⟩⟩, ⟨.polynomial 47, [8, 36, 15, 12, 556], ⟨areaIndex (4,1,8), true, (190151/500000)⟩⟩, ⟨.polynomial 105, [4, 13, 584, 14, 557], ⟨areaIndex (3,5,1), true, (137561/250000)⟩⟩, ⟨.polynomial 48, [44, 14, 12, 2, 29], ⟨areaIndex (0,4,1), true, (25533/62500)⟩⟩, ⟨.polynomial 49, [45, 2, 0, 7, 31], ⟨areaIndex (0,1,8), true, (28357/62500)⟩⟩]
def state68 : List Endpoint := [⟨areaIndex (0,1,8), true, (28357/62500)⟩, ⟨areaIndex (0,4,1), true, (25533/62500)⟩, ⟨areaIndex (3,5,1), true, (137561/250000)⟩, ⟨areaIndex (4,1,8), true, (190151/500000)⟩, ⟨areaIndex (3,4,1), true, (581521/1000000)⟩, ⟨areaIndex (0,4,5), true, (599073/1000000)⟩, ⟨areaIndex (0,4,8), true, (44037/100000)⟩, ⟨areaIndex (2,3,5), true, (592829/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 76, [67, 585, 595, 63, 37], ⟨areaIndex (0,2,6), true, (14223/100000)⟩⟩, ⟨.polynomial 53, [33, 565, 18, 1, 17, 23, 3], ⟨areaIndex (0,4,8), false, (468669/1000000)⟩⟩, ⟨.polynomial 53, [19, 2, 18, 24, 4, 8, 34], ⟨areaIndex (0,5,8), true, (212293/250000)⟩⟩, ⟨.polynomial 106, [1, 41, 43, 2, 0, 592, 588], ⟨areaIndex (0,4,5), false, (552353/1000000)⟩⟩]
def state69 : List Endpoint := [⟨areaIndex (0,4,5), false, (552353/1000000)⟩, ⟨areaIndex (0,5,8), true, (212293/250000)⟩, ⟨areaIndex (0,4,8), false, (468669/1000000)⟩, ⟨areaIndex (0,2,6), true, (14223/100000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7))) : False := by
  have hs := signs_hold p hc hbox hEHQ hACP hAPR hBPR hCFQ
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
  exact false_of_endpoints (index := areaIndex (0,4,5))
    (l := 9) (u := 0) (low := (599073/1000000)) (high := (552353/1000000))
    hstate69 (by decide +kernel) (by decide +kernel) (by norm_num)

end Stage1

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7))) : False := by
  have hbox := Stage0.phaseOne_box p hc hEHQ hACP hAPR hBPR hCFQ
  exact Stage1.excluded p hc hbox hEHQ hACP hAPR hBPR hCFQ

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_EF.Rmppmm
