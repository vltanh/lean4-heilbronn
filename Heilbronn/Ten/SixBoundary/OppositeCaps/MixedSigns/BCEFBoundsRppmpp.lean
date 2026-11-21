module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCEF
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal

/-! The scalar contradiction of the BC/EF route BoundsRppmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_EF.BoundsRppmpp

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

def facts : List SFact := [Bracket.fact (2,4,6) false, Bracket.fact (7,9,4) false, Bracket.fact (6,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,9,2) true, Bracket.fact (7,9,0) true, Bracket.fact (6,9,2) true, Bracket.fact (6,9,0) true, Bracket.fact (6,5,3) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (7,2,1) false, Bracket.fact (7,0,3) true, Bracket.fact (1,6,4) true, Bracket.fact (1,6,8) true, Bracket.fact (5,6,8) true, Bracket.fact (7,0,5) false, Bracket.fact (2,7,4) false, Bracket.fact (6,0,5) false, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, base_holds p hc⟩⟩⟩⟩⟩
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
  have hf5 : SFact.Holds W (Bracket.fact (1,6,4) true) := by
    have hout : ¬ InTriangle (W 4) (W 6) (W 1) (W 0) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        ((hP 4)) (p.vertex_edge_nonneg 4 7) (p.vertex_edge_nonneg 4 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 1 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (1,0,4)) (sg := true) ht5 (by decide)) (Bracket.read_sound (b := (0,6,4)) (sg := true) ht5 (by decide))
    apply Bracket.fact_intro (1,6,4) true
    change 0 < sarea (W 1) (W 6) (W 4)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb6 := (Bracket.fact (1,6,4) true) :: tb5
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
  have hf7 : SFact.Holds W (Bracket.fact (7,2,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 7) (W 2) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hQ 7)) (p.vertex_edge_nonneg 7 1) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 2 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,1)) (sg := true) ht7 (by decide)) (Bracket.read_sound (b := (3,7,1)) (sg := true) ht7 (by decide))
    apply Bracket.fact_intro (7,2,1) false
    exact h
  let tb8 := (Bracket.fact (7,2,1) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (7,8,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        ((hQ 0)) (p.vertex_edge_nonneg 0 3) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,0)) (sg := true) ht8 (by decide)) (Bracket.read_sound (b := (4,7,0)) (sg := true) ht8 (by decide))
    apply Bracket.fact_intro (7,8,0) false
    exact h
  let tb9 := (Bracket.fact (7,8,0) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (7,8,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hQ 1)) (p.vertex_edge_nonneg 1 3) (p.vertex_edge_nonneg 1 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,2)) (sg := true) ht9 (by decide)) (Bracket.read_sound (b := (4,7,2)) (sg := true) ht9 (by decide))
    apply Bracket.fact_intro (7,8,2) false
    exact h
  let tb10 := (Bracket.fact (7,8,2) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (6,5,3) false) := by
    have hout : ¬ InTriangle (W 3) (W 6) (W 5) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        ((hP 2)) (p.vertex_edge_nonneg 2 5) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 5 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,1,3)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (1,6,3)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (6,5,3) false
    exact h
  let tb11 := (Bracket.fact (6,5,3) false) :: tb10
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
  have hf19 : SFact.Holds W (Bracket.fact (2,4,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 1) (V 4) (V 5) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 1) (j := 4) (k := 5) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (5,2,6)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (2,4,6) false
    exact h
  let tb20 := (Bracket.fact (2,4,6) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨areaIndex (3,1,9), false, (69/100)⟩, ⟨areaIndex (3,4,5), false, (31657/55000)⟩, ⟨areaIndex (2,4,5), false, (69/100)⟩, ⟨areaIndex (2,3,1), false, (41580/63001)⟩, ⟨areaIndex (2,3,4), false, (41580/63001)⟩, ⟨areaIndex (0,1,8), false, (189/251)⟩, ⟨areaIndex (0,4,1), false, (189/251)⟩, ⟨areaIndex (0,4,5), false, (69/100)⟩, ⟨areaIndex (0,3,8), false, (31657/55000)⟩, ⟨areaIndex (0,3,1), false, (41580/63001)⟩, ⟨areaIndex (0,3,4), false, (2908323117/3465055000)⟩, ⟨areaIndex (5,6,7), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (4,7,8), true, (93/1000)⟩, ⟨areaIndex (4,6,7), true, (93/1000)⟩, ⟨areaIndex (4,1,9), true, (93/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (3,6,8), true, (93/1000)⟩, ⟨areaIndex (3,6,7), true, (93/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (23343/55000)⟩, ⟨areaIndex (2,5,7), true, (93/1000)⟩, ⟨areaIndex (2,5,1), true, (190743992899/759275000000)⟩, ⟨areaIndex (2,4,6), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (23343/55000)⟩, ⟨areaIndex (2,4,5), true, (279/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,4,7), true, (93/1000)⟩, ⟨areaIndex (0,4,1), true, (279/1000)⟩, ⟨areaIndex (0,4,5), true, (279/1000)⟩, ⟨areaIndex (0,3,8), true, (279/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,1), true, (279/1000)⟩, ⟨areaIndex (0,3,5), true, (23343/55000)⟩, ⟨areaIndex (0,3,4), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,5), true, (556731883/3465055000)⟩, ⟨areaIndex (0,2,4), true, (556731883/3465055000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,4,5) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((31657/55000))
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
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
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
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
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
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (190743992899/759275000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-190743992899/759275000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C2

namespace C3
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C3

namespace C4
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [(rel.index facts true).getD []]
end C4

namespace C5
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [(rel.index facts false).getD []]
end C5

namespace C6
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C6

namespace C7
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C7

namespace C8
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C8

namespace C9
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C9

namespace C10
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C10

namespace C11
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C11

namespace C12
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨3,0,4,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C13

namespace C14
def rel : Relation := Relation.six 4 7 0 3 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C14

namespace C15
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C15

namespace C16
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C16

namespace C17
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [(rel.index facts true).getD []]
end C17

namespace C18
def rel : Relation := Relation.six 0 3 2 4 5 6
def clause : Clause := [(rel.index facts false).getD []]
end C18

namespace C19
def rel : Relation := Relation.six 2 6 0 3 4 1
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C22

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel true (by decide) (by decide +kernel),
    equation_clause hs C2.rel false (by decide) (by decide +kernel),
    equation_clause hs C3.rel true (by decide) (by decide +kernel),
    equation_clause hs C4.rel true (by decide) (by decide +kernel),
    equation_clause hs C5.rel false (by decide) (by decide +kernel),
    equation_clause hs C6.rel true (by decide) (by decide +kernel),
    equation_clause hs C7.rel true (by decide) (by decide +kernel),
    equation_clause hs C8.rel true (by decide) (by decide +kernel),
    equation_clause hs C9.rel true (by decide) (by decide +kernel),
    equation_clause hs C10.rel true (by decide) (by decide +kernel),
    equation_clause hs C11.rel true (by decide) (by decide +kernel),
    equation_clause hs C12.rel true (by decide) (by decide +kernel),
    equation_clause hs C13.rel true (by decide) (by decide +kernel),
    equation_clause hs C14.rel false (by decide) (by decide +kernel),
    equation_clause hs C15.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    equation_clause hs C17.rel true (by decide) (by decide +kernel),
    equation_clause hs C18.rel false (by decide) (by decide +kernel),
    equation_clause hs C19.rel true (by decide) (by decide +kernel),
    equation_clause hs C20.rel true (by decide) (by decide +kernel),
    equation_clause hs C21.rel true (by decide) (by decide +kernel),
    equation_clause hs C22.rel true (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [39, 20, 36, 23, 9], ⟨areaIndex (3,4,6), true, (99119/1000000)⟩⟩, ⟨.polynomial 1, [39, 21, 37, 22, 10], ⟨areaIndex (3,5,6), true, (11961/100000)⟩⟩, ⟨.polynomial 2, [39, 14, 33, 23, 2], ⟨areaIndex (0,5,1), true, (11851/125000)⟩⟩, ⟨.polynomial 3, [40, 29, 23, 46, 39, 30, 7], ⟨areaIndex (0,1,6), true, (121759/1000000)⟩⟩, ⟨.polynomial 4, [37, 28, 20, 46, 36, 29, 6], ⟨areaIndex (0,1,7), true, (93119/1000000)⟩⟩, ⟨.polynomial 5, [48, 25, 31, 42, 45, 28, 8], ⟨areaIndex (0,4,6), true, (121759/1000000)⟩⟩, ⟨.polynomial 6, [42, 0, 5], ⟨areaIndex (0,3,4), true, (156939/500000)⟩⟩, ⟨.polynomial 7, [43, 3, 27], ⟨areaIndex (0,3,1), true, (307759/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (0,3,1), true, (307759/1000000)⟩, ⟨areaIndex (0,3,4), true, (156939/500000)⟩, ⟨areaIndex (0,4,6), true, (121759/1000000)⟩, ⟨areaIndex (0,1,7), true, (93119/1000000)⟩, ⟨areaIndex (0,1,6), true, (121759/1000000)⟩, ⟨areaIndex (0,5,1), true, (11851/125000)⟩, ⟨areaIndex (3,5,6), true, (11961/100000)⟩, ⟨areaIndex (3,4,6), true, (99119/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [40, 3, 24], ⟨areaIndex (0,4,1), true, (279119/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [18, 29, 5, 45, 2, 32], ⟨areaIndex (3,4,6), true, (52017/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [14, 0, 36, 39, 52, 48, 44], ⟨areaIndex (0,5,6), true, (214509/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [15, 1, 37, 40, 52, 3, 2], ⟨areaIndex (0,1,6), true, (9343/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,5, true⟩, [16, 2, 38, 41, 14, 13], ⟨areaIndex (4,5,6), false, (576649/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [0, 24, 27, 30, 4, 10, 1], ⟨areaIndex (0,1,7), true, (133351/1000000)⟩⟩, ⟨.polynomial 9, [50, 8, 4], ⟨areaIndex (0,3,4), true, (318793/1000000)⟩⟩, ⟨.polynomial 10, [51, 4, 13], ⟨areaIndex (0,3,5), true, (427119/1000000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (0,3,5), true, (427119/1000000)⟩, ⟨areaIndex (0,3,4), true, (318793/1000000)⟩, ⟨areaIndex (0,1,7), true, (133351/1000000)⟩, ⟨areaIndex (4,5,6), false, (576649/1000000)⟩, ⟨areaIndex (0,1,6), true, (9343/62500)⟩, ⟨areaIndex (0,5,6), true, (214509/1000000)⟩, ⟨areaIndex (3,4,6), true, (52017/500000)⟩, ⟨areaIndex (0,4,1), true, (279119/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 11, [52, 4, 36], ⟨areaIndex (0,3,1), true, (5242/15625)⟩⟩, ⟨.polynomial 12, [49, 3, 33], ⟨areaIndex (0,4,1), true, (319351/1000000)⟩⟩, ⟨.polynomial 0, [3, 38, 54, 41, 27], ⟨areaIndex (3,4,6), true, (52363/500000)⟩⟩, ⟨.polynomial 13, [2, 41, 54, 42, 29], ⟨areaIndex (3,1,8), true, (178253/1000000)⟩⟩, ⟨.polynomial 1, [4, 40, 56, 41, 29], ⟨areaIndex (3,5,6), true, (119991/1000000)⟩⟩, ⟨.polynomial 5, [64, 41, 47, 4, 61, 44, 24], ⟨areaIndex (0,4,6), true, (129719/1000000)⟩⟩, ⟨.polynomial 14, [5, 35, 2, 54, 57, 38, 27], ⟨areaIndex (3,4,7), true, (97909/1000000)⟩⟩, ⟨.polynomial 6, [59, 1, 4], ⟨areaIndex (0,3,4), true, (65489/200000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (0,3,4), true, (65489/200000)⟩, ⟨areaIndex (3,4,7), true, (97909/1000000)⟩, ⟨areaIndex (0,4,6), true, (129719/1000000)⟩, ⟨areaIndex (3,5,6), true, (119991/1000000)⟩, ⟨areaIndex (3,1,8), true, (178253/1000000)⟩, ⟨areaIndex (3,4,6), true, (52363/500000)⟩, ⟨areaIndex (0,4,1), true, (319351/1000000)⟩, ⟨areaIndex (0,3,1), true, (5242/15625)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 15, [60, 13, 3], ⟨areaIndex (0,3,5), true, (171/400)⟩⟩, ⟨.polynomial 16, [7, 32], ⟨areaIndex (0,5,1), true, (6497/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [35, 46, 14, 62, 2, 49], ⟨areaIndex (3,4,6), true, (52973/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [36, 47, 15, 63, 2, 48], ⟨areaIndex (3,5,6), true, (30011/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [36, 46, 58, 64, 60, 5, 41], ⟨areaIndex (4,6,7), true, (93793/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [33, 2, 55, 58, 71, 4, 63], ⟨areaIndex (0,5,6), true, (214943/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [34, 3, 56, 59, 71, 13, 12], ⟨areaIndex (0,1,6), true, (19883/125000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [18, 42, 2, 48, 13, 5, 0], ⟨areaIndex (0,1,7), true, (147579/1000000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (0,1,7), true, (147579/1000000)⟩, ⟨areaIndex (0,1,6), true, (19883/125000)⟩, ⟨areaIndex (0,5,6), true, (214943/1000000)⟩, ⟨areaIndex (4,6,7), true, (93793/1000000)⟩, ⟨areaIndex (3,5,6), true, (30011/250000)⟩, ⟨areaIndex (3,4,6), true, (52973/500000)⟩, ⟨areaIndex (0,5,1), true, (6497/62500)⟩, ⟨areaIndex (0,3,5), true, (171/400)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 9, [68, 10, 5], ⟨areaIndex (0,3,4), true, (65733/200000)⟩⟩, ⟨.polynomial 10, [69, 3, 5], ⟨areaIndex (0,3,5), true, (427987/1000000)⟩⟩, ⟨.polynomial 11, [70, 3, 54], ⟨areaIndex (0,3,1), true, (43133/125000)⟩⟩, ⟨.polynomial 12, [67, 3, 51], ⟨areaIndex (0,4,1), true, (333579/1000000)⟩⟩, ⟨.polynomial 0, [3, 56, 72, 59, 45], ⟨areaIndex (3,4,6), true, (106117/1000000)⟩⟩, ⟨.polynomial 13, [2, 59, 72, 60, 47], ⟨areaIndex (3,1,8), true, (89657/500000)⟩⟩, ⟨.polynomial 1, [4, 58, 74, 59, 47], ⟨areaIndex (3,5,6), true, (120113/1000000)⟩⟩, ⟨.polynomial 5, [82, 59, 65, 4, 79, 62, 42], ⟨areaIndex (0,4,6), true, (131069/1000000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (0,4,6), true, (131069/1000000)⟩, ⟨areaIndex (3,5,6), true, (120113/1000000)⟩, ⟨areaIndex (3,1,8), true, (89657/500000)⟩, ⟨areaIndex (3,4,6), true, (106117/1000000)⟩, ⟨areaIndex (0,4,1), true, (333579/1000000)⟩, ⟨areaIndex (0,3,1), true, (43133/125000)⟩, ⟨areaIndex (0,3,5), true, (427987/1000000)⟩, ⟨areaIndex (0,3,4), true, (65733/200000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 14, [5, 53, 2, 72, 75, 56, 45], ⟨areaIndex (3,4,7), true, (99223/1000000)⟩⟩, ⟨.polynomial 6, [77, 1, 4], ⟨areaIndex (0,3,4), true, (165093/500000)⟩⟩, ⟨.polynomial 15, [78, 12, 3], ⟨areaIndex (0,3,5), true, (53507/125000)⟩⟩, ⟨.polynomial 16, [7, 50], ⟨areaIndex (0,5,1), true, (13573/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [53, 64, 13, 80, 2, 67], ⟨areaIndex (3,4,6), true, (26583/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [54, 65, 14, 81, 2, 66], ⟨areaIndex (3,5,6), true, (120123/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [54, 64, 76, 82, 78, 5, 59], ⟨areaIndex (4,6,7), true, (18801/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [51, 2, 73, 76, 89, 4, 81], ⟨areaIndex (0,5,6), true, (107511/500000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (0,5,6), true, (107511/500000)⟩, ⟨areaIndex (4,6,7), true, (18801/200000)⟩, ⟨areaIndex (3,5,6), true, (120123/1000000)⟩, ⟨areaIndex (3,4,6), true, (26583/250000)⟩, ⟨areaIndex (0,5,1), true, (13573/125000)⟩, ⟨areaIndex (0,3,5), true, (53507/125000)⟩, ⟨areaIndex (0,3,4), true, (165093/500000)⟩, ⟨areaIndex (3,4,7), true, (99223/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [52, 3, 74, 77, 89, 13, 12], ⟨areaIndex (0,1,6), true, (81209/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [36, 60, 2, 66, 13, 5, 0], ⟨areaIndex (0,1,7), true, (9597/62500)⟩⟩, ⟨.polynomial 9, [86, 10, 5], ⟨areaIndex (0,3,4), true, (330401/1000000)⟩⟩, ⟨.polynomial 10, [87, 3, 5], ⟨areaIndex (0,3,5), true, (85629/200000)⟩⟩, ⟨.polynomial 11, [88, 3, 72], ⟨areaIndex (0,3,1), true, (174209/500000)⟩⟩, ⟨.polynomial 12, [85, 3, 69], ⟨areaIndex (0,4,1), true, (10611/31250)⟩⟩, ⟨.polynomial 0, [3, 74, 90, 77, 63], ⟨areaIndex (3,4,6), true, (53181/500000)⟩⟩, ⟨.polynomial 13, [2, 77, 90, 78, 65], ⟨areaIndex (3,1,8), true, (35937/200000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (3,1,8), true, (35937/200000)⟩, ⟨areaIndex (3,4,6), true, (53181/500000)⟩, ⟨areaIndex (0,4,1), true, (10611/31250)⟩, ⟨areaIndex (0,3,1), true, (174209/500000)⟩, ⟨areaIndex (0,3,5), true, (85629/200000)⟩, ⟨areaIndex (0,3,4), true, (330401/1000000)⟩, ⟨areaIndex (0,1,7), true, (9597/62500)⟩, ⟨areaIndex (0,1,6), true, (81209/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 1, [4, 76, 92, 77, 65], ⟨areaIndex (3,5,6), true, (24027/200000)⟩⟩, ⟨.polynomial 5, [100, 77, 83, 4, 97, 80, 60], ⟨areaIndex (0,4,6), true, (131541/1000000)⟩⟩, ⟨.polynomial 14, [5, 71, 2, 90, 93, 74, 63], ⟨areaIndex (3,4,7), true, (99683/1000000)⟩⟩, ⟨.polynomial 6, [95, 1, 4], ⟨areaIndex (0,3,4), true, (330903/1000000)⟩⟩, ⟨.polynomial 15, [96, 12, 3], ⟨areaIndex (0,3,5), true, (428157/1000000)⟩⟩, ⟨.polynomial 16, [7, 68], ⟨areaIndex (0,5,1), true, (1727/15625)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [71, 82, 13, 98, 2, 85], ⟨areaIndex (3,4,6), true, (106433/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [72, 83, 14, 99, 2, 84], ⟨areaIndex (3,5,6), true, (120137/1000000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (3,5,6), true, (120137/1000000)⟩, ⟨areaIndex (3,4,6), true, (106433/1000000)⟩, ⟨areaIndex (0,5,1), true, (1727/15625)⟩, ⟨areaIndex (0,3,5), true, (428157/1000000)⟩, ⟨areaIndex (0,3,4), true, (330903/1000000)⟩, ⟨areaIndex (3,4,7), true, (99683/1000000)⟩, ⟨areaIndex (0,4,6), true, (131541/1000000)⟩, ⟨areaIndex (3,5,6), true, (24027/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [72, 82, 94, 100, 96, 5, 77], ⟨areaIndex (4,6,7), true, (94079/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [69, 2, 91, 94, 107, 4, 99], ⟨areaIndex (0,5,6), true, (53759/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [70, 3, 92, 95, 107, 13, 12], ⟨areaIndex (0,1,6), true, (163733/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [54, 78, 2, 84, 13, 5, 0], ⟨areaIndex (0,1,7), true, (39011/250000)⟩⟩, ⟨.polynomial 9, [104, 10, 5], ⟨areaIndex (0,3,4), true, (165487/500000)⟩⟩, ⟨.polynomial 10, [105, 3, 5], ⟨areaIndex (0,3,5), true, (428173/1000000)⟩⟩, ⟨.polynomial 11, [106, 3, 90], ⟨areaIndex (0,3,1), true, (349733/1000000)⟩⟩, ⟨.polynomial 12, [103, 3, 87], ⟨areaIndex (0,4,1), true, (85511/250000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (0,4,1), true, (85511/250000)⟩, ⟨areaIndex (0,3,1), true, (349733/1000000)⟩, ⟨areaIndex (0,3,5), true, (428173/1000000)⟩, ⟨areaIndex (0,3,4), true, (165487/500000)⟩, ⟨areaIndex (0,1,7), true, (39011/250000)⟩, ⟨areaIndex (0,1,6), true, (163733/1000000)⟩, ⟨areaIndex (0,5,6), true, (53759/250000)⟩, ⟨areaIndex (4,6,7), true, (94079/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 0, [3, 92, 108, 95, 81], ⟨areaIndex (3,4,6), true, (106443/1000000)⟩⟩, ⟨.polynomial 13, [2, 95, 108, 96, 83], ⟨areaIndex (3,1,8), true, (179831/1000000)⟩⟩, ⟨.polynomial 1, [4, 94, 110, 95, 83], ⟨areaIndex (3,5,6), true, (120139/1000000)⟩⟩, ⟨.polynomial 5, [118, 95, 101, 4, 115, 98, 78], ⟨areaIndex (0,4,6), true, (65863/500000)⟩⟩, ⟨.polynomial 14, [5, 89, 2, 108, 111, 92, 81], ⟨areaIndex (3,4,7), true, (12483/125000)⟩⟩, ⟨.polynomial 6, [113, 1, 4], ⟨areaIndex (0,3,4), true, (331169/1000000)⟩⟩, ⟨.polynomial 15, [114, 12, 3], ⟨areaIndex (0,3,5), true, (17127/40000)⟩⟩, ⟨.polynomial 16, [7, 86], ⟨areaIndex (0,5,1), true, (111339/1000000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (0,5,1), true, (111339/1000000)⟩, ⟨areaIndex (0,3,5), true, (17127/40000)⟩, ⟨areaIndex (0,3,4), true, (331169/1000000)⟩, ⟨areaIndex (3,4,7), true, (12483/125000)⟩, ⟨areaIndex (0,4,6), true, (65863/500000)⟩, ⟨areaIndex (3,5,6), true, (120139/1000000)⟩, ⟨areaIndex (3,1,8), true, (179831/1000000)⟩, ⟨areaIndex (3,4,6), true, (106443/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [89, 100, 13, 116, 2, 103], ⟨areaIndex (3,4,6), true, (10647/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [90, 101, 14, 117, 2, 102], ⟨areaIndex (3,5,6), true, (6007/50000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [90, 100, 112, 118, 114, 5, 95], ⟨areaIndex (4,6,7), true, (94109/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [87, 2, 109, 112, 125, 4, 117], ⟨areaIndex (0,5,6), true, (107519/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [88, 3, 110, 113, 125, 13, 12], ⟨areaIndex (0,1,6), true, (164269/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [72, 96, 2, 102, 13, 5, 0], ⟨areaIndex (0,1,7), true, (78541/500000)⟩⟩, ⟨.polynomial 9, [122, 10, 5], ⟨areaIndex (0,3,4), true, (82799/250000)⟩⟩, ⟨.polynomial 10, [123, 3, 5], ⟨areaIndex (0,3,5), true, (214089/500000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (0,3,5), true, (214089/500000)⟩, ⟨areaIndex (0,3,4), true, (82799/250000)⟩, ⟨areaIndex (0,1,7), true, (78541/500000)⟩, ⟨areaIndex (0,1,6), true, (164269/1000000)⟩, ⟨areaIndex (0,5,6), true, (107519/500000)⟩, ⟨areaIndex (4,6,7), true, (94109/1000000)⟩, ⟨areaIndex (3,5,6), true, (6007/50000)⟩, ⟨areaIndex (3,4,6), true, (10647/100000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 11, [124, 3, 108], ⟨areaIndex (0,3,1), true, (350269/1000000)⟩⟩, ⟨.polynomial 12, [121, 3, 105], ⟨areaIndex (0,4,1), true, (171541/500000)⟩⟩, ⟨.polynomial 0, [3, 110, 126, 113, 99], ⟨areaIndex (3,4,6), true, (53237/500000)⟩⟩, ⟨.polynomial 13, [2, 113, 126, 114, 101], ⟨areaIndex (3,1,8), true, (17989/100000)⟩⟩, ⟨.polynomial 5, [135, 112, 118, 3, 132, 115, 95], ⟨areaIndex (0,4,6), true, (65901/500000)⟩⟩, ⟨.polynomial 14, [4, 106, 1, 125, 128, 109, 98], ⟨areaIndex (3,4,7), true, (99937/1000000)⟩⟩, ⟨.polynomial 6, [130, 1, 3], ⟨areaIndex (0,3,4), true, (82819/250000)⟩⟩, ⟨.polynomial 16, [5, 102], ⟨areaIndex (0,5,1), true, (111677/1000000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (0,5,1), true, (111677/1000000)⟩, ⟨areaIndex (0,3,4), true, (82819/250000)⟩, ⟨areaIndex (3,4,7), true, (99937/1000000)⟩, ⟨areaIndex (0,4,6), true, (65901/500000)⟩, ⟨areaIndex (3,1,8), true, (17989/100000)⟩, ⟨areaIndex (3,4,6), true, (53237/500000)⟩, ⟨areaIndex (0,4,1), true, (171541/500000)⟩, ⟨areaIndex (0,3,1), true, (350269/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [105, 116, 11, 132, 1, 119], ⟨areaIndex (3,4,6), true, (21297/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [105, 115, 127, 133, 129, 3, 110], ⟨areaIndex (4,6,7), true, (2353/25000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [102, 1, 124, 127, 140, 10, 132], ⟨areaIndex (0,5,6), true, (215039/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [103, 2, 125, 128, 140, 10, 9], ⟨areaIndex (0,1,6), true, (164491/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [87, 111, 2, 117, 10, 4, 0], ⟨areaIndex (0,1,7), true, (78757/500000)⟩⟩, ⟨.polynomial 9, [137, 8, 4], ⟨areaIndex (0,3,4), true, (331287/1000000)⟩⟩, ⟨.polynomial 10, [138, 3, 20], ⟨areaIndex (0,3,5), true, (428179/1000000)⟩⟩, ⟨.polynomial 11, [139, 3, 123], ⟨areaIndex (0,3,1), true, (350491/1000000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (0,3,1), true, (350491/1000000)⟩, ⟨areaIndex (0,3,5), true, (428179/1000000)⟩, ⟨areaIndex (0,3,4), true, (331287/1000000)⟩, ⟨areaIndex (0,1,7), true, (78757/500000)⟩, ⟨areaIndex (0,1,6), true, (164491/1000000)⟩, ⟨areaIndex (0,5,6), true, (215039/1000000)⟩, ⟨areaIndex (4,6,7), true, (2353/25000)⟩, ⟨areaIndex (3,4,6), true, (21297/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 12, [136, 3, 120], ⟨areaIndex (0,4,1), true, (171757/500000)⟩⟩, ⟨.polynomial 0, [3, 125, 141, 128, 114], ⟨areaIndex (3,4,6), true, (106487/1000000)⟩⟩, ⟨.polynomial 13, [2, 128, 141, 129, 116], ⟨areaIndex (3,1,8), true, (35983/200000)⟩⟩, ⟨.polynomial 5, [150, 127, 133, 3, 147, 130, 110], ⟨areaIndex (0,4,6), true, (131833/1000000)⟩⟩, ⟨.polynomial 14, [4, 121, 1, 140, 143, 124, 113], ⟨areaIndex (3,4,7), true, (1562/15625)⟩⟩, ⟨.polynomial 6, [145, 1, 3], ⟨areaIndex (0,3,4), true, (8283/25000)⟩⟩, ⟨.polynomial 16, [5, 117], ⟨areaIndex (0,5,1), true, (55909/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [120, 131, 11, 147, 1, 134], ⟨areaIndex (3,4,6), true, (26623/250000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (3,4,6), true, (26623/250000)⟩, ⟨areaIndex (0,5,1), true, (55909/500000)⟩, ⟨areaIndex (0,3,4), true, (8283/25000)⟩, ⟨areaIndex (3,4,7), true, (1562/15625)⟩, ⟨areaIndex (0,4,6), true, (131833/1000000)⟩, ⟨areaIndex (3,1,8), true, (35983/200000)⟩, ⟨areaIndex (3,4,6), true, (106487/1000000)⟩, ⟨areaIndex (0,4,1), true, (171757/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [120, 130, 142, 148, 144, 3, 125], ⟨areaIndex (4,6,7), true, (753/8000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [117, 1, 139, 142, 154, 9, 8], ⟨areaIndex (0,1,6), true, (164583/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [101, 125, 1, 131, 9, 3, 0], ⟨areaIndex (0,1,7), true, (78847/500000)⟩⟩, ⟨.polynomial 11, [151, 1, 135], ⟨areaIndex (0,3,1), true, (350583/1000000)⟩⟩, ⟨.polynomial 12, [148, 1, 132], ⟨areaIndex (0,4,1), true, (171847/500000)⟩⟩, ⟨.polynomial 13, [1, 139, 152, 140, 127], ⟨areaIndex (3,1,8), true, (7197/40000)⟩⟩, ⟨.polynomial 5, [161, 138, 144, 2, 158, 141, 121], ⟨areaIndex (0,4,6), true, (65923/500000)⟩⟩, ⟨.polynomial 14, [3, 132, 1, 151, 154, 135, 124], ⟨areaIndex (3,4,7), true, (4999/50000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (3,4,7), true, (4999/50000)⟩, ⟨areaIndex (0,4,6), true, (65923/500000)⟩, ⟨areaIndex (3,1,8), true, (7197/40000)⟩, ⟨areaIndex (0,4,1), true, (171847/500000)⟩, ⟨areaIndex (0,3,1), true, (350583/1000000)⟩, ⟨areaIndex (0,1,7), true, (78847/500000)⟩, ⟨areaIndex (0,1,6), true, (164583/1000000)⟩, ⟨areaIndex (4,6,7), true, (753/8000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 6, [156, 1, 8], ⟨areaIndex (0,3,4), true, (165669/500000)⟩⟩, ⟨.polynomial 16, [4, 128], ⟨areaIndex (0,5,1), true, (27969/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [131, 142, 8, 158, 1, 145], ⟨areaIndex (3,4,6), true, (53247/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [131, 141, 153, 159, 155, 3, 136], ⟨areaIndex (4,6,7), true, (94127/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [128, 1, 150, 153, 165, 8, 7], ⟨areaIndex (0,1,6), true, (164621/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [112, 136, 1, 142, 8, 3, 0], ⟨areaIndex (0,1,7), true, (157769/1000000)⟩⟩, ⟨.polynomial 11, [162, 1, 146], ⟨areaIndex (0,3,1), true, (350621/1000000)⟩⟩, ⟨.polynomial 12, [159, 1, 143], ⟨areaIndex (0,4,1), true, (343769/1000000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (0,4,1), true, (343769/1000000)⟩, ⟨areaIndex (0,3,1), true, (350621/1000000)⟩, ⟨areaIndex (0,1,7), true, (157769/1000000)⟩, ⟨areaIndex (0,1,6), true, (164621/1000000)⟩, ⟨areaIndex (4,6,7), true, (94127/1000000)⟩, ⟨areaIndex (3,4,6), true, (53247/500000)⟩, ⟨areaIndex (0,5,1), true, (27969/250000)⟩, ⟨areaIndex (0,3,4), true, (165669/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 17, [145, 4, 139], ⟨areaIndex (4,5,6), true, (280127/1000000)⟩⟩, ⟨.polynomial 13, [2, 151, 164, 152, 139], ⟨areaIndex (3,1,8), true, (179929/1000000)⟩⟩, ⟨.polynomial 18, [158, 166, 1, 174, 156, 27, 140], ⟨areaIndex (2,5,6), true, (27349/250000)⟩⟩, ⟨.polynomial 19, [154, 171, 3, 160, 4, 157, 141], ⟨areaIndex (2,1,6), true, (61983/500000)⟩⟩, ⟨.polynomial 5, [175, 152, 158, 5, 172, 155, 135], ⟨areaIndex (0,4,6), true, (32963/250000)⟩⟩, ⟨.polynomial 14, [6, 146, 3, 165, 168, 149, 138], ⟨areaIndex (3,4,7), true, (19997/200000)⟩⟩, ⟨.polynomial 6, [170, 1, 11], ⟨areaIndex (0,3,4), true, (165673/500000)⟩⟩, ⟨.polynomial 16, [7, 142], ⟨areaIndex (0,5,1), true, (111901/1000000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (0,5,1), true, (111901/1000000)⟩, ⟨areaIndex (0,3,4), true, (165673/500000)⟩, ⟨areaIndex (3,4,7), true, (19997/200000)⟩, ⟨areaIndex (0,4,6), true, (32963/250000)⟩, ⟨areaIndex (2,1,6), true, (61983/500000)⟩, ⟨areaIndex (2,5,6), true, (27349/250000)⟩, ⟨areaIndex (3,1,8), true, (179929/1000000)⟩, ⟨areaIndex (4,5,6), true, (280127/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [145, 156, 11, 172, 1, 159], ⟨areaIndex (3,4,6), true, (21299/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [145, 155, 167, 173, 169, 3, 150], ⟨areaIndex (4,6,7), true, (5883/62500)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [144, 154, 12, 170, 178, 164, 6], ⟨areaIndex (2,6,7), true, (12103/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [143, 2, 165, 168, 180, 12, 11], ⟨areaIndex (0,1,6), true, (164637/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [127, 151, 2, 157, 12, 4, 0], ⟨areaIndex (0,1,7), true, (789/5000)⟩⟩, ⟨.polynomial 11, [177, 1, 161], ⟨areaIndex (0,3,1), true, (350637/1000000)⟩⟩, ⟨.polynomial 12, [174, 1, 158], ⟨areaIndex (0,4,1), true, (1719/5000)⟩⟩, ⟨.polynomial 20, [172, 169, 6], ⟨areaIndex (2,3,4), true, (58499/200000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (2,3,4), true, (58499/200000)⟩, ⟨areaIndex (0,4,1), true, (1719/5000)⟩, ⟨areaIndex (0,3,1), true, (350637/1000000)⟩, ⟨areaIndex (0,1,7), true, (789/5000)⟩, ⟨areaIndex (0,1,6), true, (164637/1000000)⟩, ⟨areaIndex (2,6,7), true, (12103/125000)⟩, ⟨areaIndex (4,6,7), true, (5883/62500)⟩, ⟨areaIndex (3,4,6), true, (21299/200000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 21, [173, 5, 163], ⟨areaIndex (2,3,7), true, (35353/125000)⟩⟩, ⟨.polynomial 13, [3, 167, 180, 168, 155], ⟨areaIndex (3,1,8), true, (179931/1000000)⟩⟩, ⟨.polynomial 19, [169, 186, 3, 175, 4, 172, 156], ⟨areaIndex (2,1,6), true, (30993/250000)⟩⟩, ⟨.polynomial 5, [190, 167, 173, 5, 187, 170, 150], ⟨areaIndex (0,4,6), true, (65927/500000)⟩⟩, ⟨.polynomial 14, [6, 161, 2, 180, 183, 164, 153], ⟨areaIndex (3,4,7), true, (24997/250000)⟩⟩, ⟨.polynomial 6, [185, 1, 12], ⟨areaIndex (0,3,4), true, (331349/1000000)⟩⟩, ⟨.polynomial 22, [179, 3, 170], ⟨areaIndex (2,3,1), true, (77493/250000)⟩⟩, ⟨.polynomial 16, [8, 158], ⟨areaIndex (0,5,1), true, (111911/1000000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (0,5,1), true, (111911/1000000)⟩, ⟨areaIndex (2,3,1), true, (77493/250000)⟩, ⟨areaIndex (0,3,4), true, (331349/1000000)⟩, ⟨areaIndex (3,4,7), true, (24997/250000)⟩, ⟨areaIndex (0,4,6), true, (65927/500000)⟩, ⟨areaIndex (2,1,6), true, (30993/250000)⟩, ⟨areaIndex (3,1,8), true, (179931/1000000)⟩, ⟨areaIndex (2,3,7), true, (35353/125000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [161, 172, 12, 188, 2, 175], ⟨areaIndex (3,4,6), true, (1664/15625)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [161, 171, 183, 189, 185, 4, 166], ⟨areaIndex (4,6,7), true, (94129/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [158, 1, 180, 183, 195, 12, 11], ⟨areaIndex (0,1,6), true, (41161/250000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [142, 166, 1, 172, 12, 3, 0], ⟨areaIndex (0,1,7), true, (157813/1000000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (0,1,7), true, (157813/1000000)⟩, ⟨areaIndex (0,1,6), true, (41161/250000)⟩, ⟨areaIndex (4,6,7), true, (94129/1000000)⟩, ⟨areaIndex (3,4,6), true, (1664/15625)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-350637/1000000),[])]
def factor1 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-58499/200000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-77493/250000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-41161/250000),[])]
def factor7 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-27349/250000),[])]
def factor9 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-35353/125000),[])]
def factor10 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-157813/1000000),[])]
def factor11 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[2]), (-1,[6]), ((-23343/110000),[])]
namespace CoordinateRelation16
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation16
def factor16 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation17
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation17
def factor17 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
def factor18 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-279/1000),[])]
def factor19 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[6, 9]), (-1,[6]), (-1,[4, 9]), (-1,[7, 8]), (1,[4, 7]), (1,[8]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[2]),(-1,[4])]
def factor23 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation29
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
end CoordinateRelation29
def factor29 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), (-1,[2, 3]), (1,[1, 3])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state19, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨areaIndex (0,3,1), true, (350637/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((350637/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,4), true, (58499/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((58499/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,1), true, (77493/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((77493/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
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
  · have he := hb (⟨areaIndex (0,1,6), true, (41161/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((41161/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,1,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,6), true, (27349/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((27349/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,7), true, (35353/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((35353/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,7), true, (157813/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((157813/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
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
  · have he := hb (⟨areaIndex (0,6,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,4,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := (p.lower_separation p.lowerP).1
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation17.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation17.rel.index facts true).getD [] = (CoordinateRelation17.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation17.rel.terms) hs (by decide +kernel) hr
    unfold factor17
    norm_num [CoordinateRelation17.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨areaIndex (0,3,8), true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,6,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := signed_clause hs CoordinateRelation29.terms (by simpa [CoordinateRelation29.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation29.terms) hs (by decide +kernel) hr
    unfold factor29
    norm_num [CoordinateRelation29.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((123631/1000000),(476071/1000000)), ((123541/1000000),(464329/1000000)), ((565639/1000000),(13684/15625)), ((530323/1000000),(13684/15625)), ((265149/500000),(13684/15625)), ((530323/1000000),(876369/1000000)), ((35343/100000),(161529/250000)), ((123631/1000000),(208063/500000)), ((101291/200000),(220/251)), ((422577/1000000),(783137/1000000)), ((45921/62500),1), ((31811/250000),(31657/55000)), ((123541/1000000),(31657/55000)), ((351363/500000),1)]

def box0 : Box := [((31/251),(9529/20000)), ((31/251),(104569/200000)), ((95431/200000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((10471/20000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((656933/1000000),1), ((31/251),(31657/55000)), ((31/251),(31657/55000)), ((559491/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(9529/20000)⟩, ⟨0,2,true,(23283/50000)⟩, ⟨0,5,true,(10471/20000)⟩, ⟨1,1,false,(8481/15625)⟩, ⟨2,1,false,(104569/200000)⟩, ⟨2,2,true,(95431/200000)⟩, ⟨3,10,true,(656933/1000000)⟩, ⟨4,13,true,(559491/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(9529/20000)), ((31/251),(104569/200000)), ((95431/200000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((10471/20000),(220/251)), ((135033/500000),(161721/250000)), ((31/251),(68967/125000)), ((329529/1000000),(220/251)), ((187801/500000),(220/251)), ((656933/1000000),1), ((31/251),(31657/55000)), ((31/251),(31657/55000)), ((69679/100000),1)]
def cutGroup1 : List Cut := [⟨5,13,true,(69679/100000)⟩, ⟨6,6,true,(109327/500000)⟩, ⟨7,6,false,(161721/250000)⟩, ⟨7,7,false,(68967/125000)⟩, ⟨8,6,true,(135033/500000)⟩, ⟨9,9,true,(187801/500000)⟩, ⟨10,8,true,(104791/500000)⟩, ⟨11,8,true,(329529/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(9529/20000)), ((31/251),(232729/500000)), ((22613/40000),(220/251)), ((529671/1000000),(220/251)), ((23343/55000),(220/251)), ((529671/1000000),(220/251)), ((88279/250000),(161721/250000)), ((31/251),(208637/500000)), ((329529/1000000),(220/251)), ((187801/500000),(156699/200000)), ((656933/1000000),1), ((31/251),(31657/55000)), ((31/251),(31657/55000)), ((69679/100000),1)]
def cutGroup2 : List Cut := [⟨12,9,false,(156699/200000)⟩, ⟨13,7,false,(447577/1000000)⟩, ⟨14,1,false,(232729/500000)⟩, ⟨14,6,true,(88279/250000)⟩, ⟨14,7,false,(208637/500000)⟩, ⟨15,2,true,(22613/40000)⟩, ⟨16,5,true,(529671/1000000)⟩, ⟨17,3,true,(529671/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(9529/20000)), ((31/251),(232729/500000)), ((22613/40000),(875887/1000000)), ((529671/1000000),(220/251)), ((23343/55000),(220/251)), ((529671/1000000),(220/251)), ((88279/250000),(323131/500000)), ((123607/1000000),(104239/250000)), ((329529/1000000),(220/251)), ((75181/200000),(156699/200000)), ((734501/1000000),1), ((127181/1000000),(31657/55000)), ((31/251),(31657/55000)), ((702049/1000000),1)]
def cutGroup3 : List Cut := [⟨18,11,true,(127181/1000000)⟩, ⟨3,2,false,(875887/1000000)⟩, ⟨3,10,true,(734501/1000000)⟩, ⟨5,13,true,(702049/1000000)⟩, ⟨19,7,true,(123607/1000000)⟩, ⟨7,6,false,(323131/500000)⟩, ⟨7,7,false,(104239/250000)⟩, ⟨9,9,true,(75181/200000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((123607/1000000),(9529/20000)), ((31/251),(232331/500000)), ((22613/40000),(875887/1000000)), ((529671/1000000),(220/251)), ((23343/55000),(875887/1000000)), ((529671/1000000),(220/251)), ((353217/1000000),(323131/500000)), ((123607/1000000),(104163/250000)), ((475773/1000000),(220/251)), ((102437/250000),(156699/200000)), ((734501/1000000),1), ((127181/1000000),(31657/55000)), ((31/251),(31657/55000)), ((702049/1000000),1)]
def cutGroup4 : List Cut := [⟨11,8,true,(16481/50000)⟩, ⟨20,8,true,(475773/1000000)⟩, ⟨21,9,true,(102437/250000)⟩, ⟨14,1,false,(232331/500000)⟩, ⟨14,6,true,(353217/1000000)⟩, ⟨14,7,false,(104163/250000)⟩, ⟨22,4,false,(875887/1000000)⟩, ⟨23,0,true,(123607/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((123607/1000000),(9529/20000)), ((123541/1000000),(232331/500000)), ((282713/500000),(875887/1000000)), ((529671/1000000),(875887/1000000)), ((529671/1000000),(875887/1000000)), ((530057/1000000),(876393/1000000)), ((353217/1000000),(323131/500000)), ((123607/1000000),(104163/250000)), ((475773/1000000),(220/251)), ((102437/250000),(156699/200000)), ((734501/1000000),1), ((127181/1000000),(31657/55000)), ((123541/1000000),(31657/55000)), ((702049/1000000),1)]
def cutGroup5 : List Cut := [⟨24,3,false,(876393/1000000)⟩, ⟨25,5,false,(876393/1000000)⟩, ⟨26,12,true,(123541/1000000)⟩, ⟨27,1,true,(123541/1000000)⟩, ⟨15,2,true,(282713/500000)⟩, ⟨28,3,false,(875887/1000000)⟩, ⟨28,4,true,(529671/1000000)⟩, ⟨16,5,true,(530057/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((123607/1000000),(476071/1000000)), ((123541/1000000),(232331/500000)), ((282713/500000),(13684/15625)), ((265149/500000),(875887/1000000)), ((529671/1000000),(875887/1000000)), ((265149/500000),(876393/1000000)), ((353217/1000000),(323131/500000)), ((123631/1000000),(104163/250000)), ((475773/1000000),(220/251)), ((102437/250000),(156699/200000)), ((45921/62500),1), ((31811/250000),(31657/55000)), ((123541/1000000),(31657/55000)), ((351363/500000),1)]
def cutGroup6 : List Cut := [⟨17,3,true,(265149/500000)⟩, ⟨29,5,true,(265149/500000)⟩, ⟨18,11,true,(31811/250000)⟩, ⟨0,0,false,(476071/1000000)⟩, ⟨3,2,false,(13684/15625)⟩, ⟨3,10,true,(45921/62500)⟩, ⟨5,13,true,(351363/500000)⟩, ⟨19,7,true,(123631/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((123607/1000000),(476071/1000000)), ((123541/1000000),(464329/1000000)), ((282713/500000),(13684/15625)), ((265149/500000),(875887/1000000)), ((529671/1000000),(13684/15625)), ((265149/500000),(876393/1000000)), ((35343/100000),(161529/250000)), ((123631/1000000),(208063/500000)), ((101291/200000),(220/251)), ((422577/1000000),(783137/1000000)), ((45921/62500),1), ((31811/250000),(31657/55000)), ((123541/1000000),(31657/55000)), ((351363/500000),1)]
def cutGroup7 : List Cut := [⟨7,6,false,(161529/250000)⟩, ⟨20,8,true,(101291/200000)⟩, ⟨12,9,false,(783137/1000000)⟩, ⟨21,9,true,(422577/1000000)⟩, ⟨14,1,false,(464329/1000000)⟩, ⟨14,6,true,(35343/100000)⟩, ⟨14,7,false,(208063/500000)⟩, ⟨22,4,false,(13684/15625)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def cutGroup8 : List Cut := [⟨23,0,true,(123631/1000000)⟩, ⟨25,5,false,(876369/1000000)⟩, ⟨15,2,true,(565639/1000000)⟩, ⟨28,3,false,(13684/15625)⟩, ⟨28,4,true,(265149/500000)⟩, ⟨17,3,true,(530323/1000000)⟩, ⟨29,5,true,(530323/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state19, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hEHQ hACP hAEP hAEQ hAPR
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
  exact coordinate_bounds p hs hstate19


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (2,4,6) false, Bracket.fact (7,9,4) false, Bracket.fact (6,9,3) false, Bracket.fact (6,9,2) true, Bracket.fact (6,5,3) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,9,8) false, Bracket.fact (1,6,8) true, Bracket.fact (7,0,5) false, Bracket.fact (2,7,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (0,5,6) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-194259776961/1000000000000))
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
            [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6])] ((-1071499891/20000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-7989243227/220000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,6,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((37978205917/440000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-218555142531/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,1,7) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((934188933309/11000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,7,9) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-114197/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (4,1,6) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-1830287333/22000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (4,6,9) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((3593040567/137500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (5,6,8) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,7,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 2) (W 7) (W 0) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 4 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 4).le) (p.vertex_edge_nonneg 4 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 2 7 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,0,4)) (sg := true) ht9 (by decide)) (Bracket.read_sound (b := (0,2,4)) (sg := true) ht9 (by decide))
    apply Bracket.fact_intro (2,7,4) false
    exact h
  let tb10 := (Bracket.fact (2,7,4) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (7,0,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 7) (W 0) (W 2) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        ((hQ 5)) (p.vertex_edge_nonneg 5 0) (p.vertex_edge_nonneg 5 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 0 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,5)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (2,7,5)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (7,0,5) false
    exact h
  let tb11 := (Bracket.fact (7,0,5) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    have hout : ¬ InTriangle (W 8) (W 6) (W 1) (W 0) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hP 3)) (p.vertex_edge_nonneg 3 7) (p.vertex_edge_nonneg 3 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 1 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (1,0,8)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (0,6,8)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (1,6,8) true
    change 0 < sarea (W 1) (W 6) (W 8)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb12 := (Bracket.fact (1,6,8) true) :: tb11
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
  have hf15 : SFact.Holds W (Bracket.fact (6,5,3) false) := by
    have hout : ¬ InTriangle (W 3) (W 6) (W 5) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        ((hP 2)) (p.vertex_edge_nonneg 2 5) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 5 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,1,3)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (1,6,3)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (6,5,3) false
    exact h
  let tb16 := (Bracket.fact (6,5,3) false) :: tb15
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
  have hf19 : SFact.Holds W (Bracket.fact (2,4,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 1) (V 4) (V 5) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 1) (j := 4) (k := 5) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (5,2,6)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (2,4,6) false
    exact h
  let tb20 := (Bracket.fact (2,4,6) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨areaIndex (4,5,6), false, (247351551837/500000000000)⟩, ⟨areaIndex (2,3,1), false, (131847086943/200000000000)⟩, ⟨areaIndex (2,3,4), false, (514679187/781250000)⟩, ⟨areaIndex (0,4,1), false, (376369/500000)⟩, ⟨areaIndex (0,4,5), false, (82587630723/125000000000)⟩, ⟨areaIndex (0,3,8), false, (8800315411/15625000000)⟩, ⟨areaIndex (0,3,1), false, (1287558349/1953125000)⟩, ⟨areaIndex (5,6,7), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (5,1,6), true, (7079886963/31250000000)⟩, ⟨areaIndex (4,7,8), true, (93/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (3,6,8), true, (93/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (534667243171/1000000000000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (530323/1000000)⟩, ⟨areaIndex (2,4,6), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (530323/1000000)⟩, ⟨areaIndex (2,4,5), true, (279/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,4,7), true, (93/1000)⟩, ⟨areaIndex (0,4,1), true, (279/1000)⟩, ⟨areaIndex (0,3,8), true, (279/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,1), true, (279/1000)⟩, ⟨areaIndex (0,3,5), true, (548814174789/1000000000000)⟩, ⟨areaIndex (0,3,4), true, (88417964047/250000000000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,4), true, (43468534093/250000000000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,6) true (247351551837/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 true
              [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), (1,[]), (1,[3, 6])] ((247351551837/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (131847086943/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((131847086943/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (514679187/781250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((514679187/781250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (376369/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((376369/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (82587630723/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((82587630723/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (8800315411/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((8800315411/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (1287558349/1953125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((1287558349/1953125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,6) true (7079886963/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-7079886963/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (534667243171/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-534667243171/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (530323/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-530323/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (530323/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-530323/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (548814174789/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-548814174789/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (88417964047/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-88417964047/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (43468534093/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-43468534093/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨4,0,3,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C2

namespace C3
def rel : Relation := Relation.six 2 4 0 3 5 6
def clause : Clause := [(rel.index facts true).getD []]
end C3

namespace C4
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C4

namespace C5
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [(rel.index facts false).getD []]
end C5

namespace C6
def rel : Relation := Relation.six 5 6 0 4 1 7
def clause : Clause := [(rel.index facts false).getD []]
end C6

namespace C7
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C7

namespace C8
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C8

namespace C9
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C9

namespace C10
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C10

namespace C11
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C11

namespace C12
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C12

namespace C13
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C13

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel true (by decide) (by decide +kernel),
    equation_clause hs C2.rel false (by decide) (by decide +kernel),
    equation_clause hs C3.rel true (by decide) (by decide +kernel),
    equation_clause hs C4.rel true (by decide) (by decide +kernel),
    equation_clause hs C5.rel false (by decide) (by decide +kernel),
    equation_clause hs C6.rel false (by decide) (by decide +kernel),
    equation_clause hs C7.rel true (by decide) (by decide +kernel),
    equation_clause hs C8.rel true (by decide) (by decide +kernel),
    equation_clause hs C9.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    equation_clause hs C11.rel true (by decide) (by decide +kernel),
    equation_clause hs C12.rel true (by decide) (by decide +kernel),
    equation_clause hs C13.rel true (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [29, 14, 26, 17, 6], ⟨areaIndex (3,4,6), true, (31177/250000)⟩⟩, ⟨.polynomial 1, [29, 15, 27, 16, 7], ⟨areaIndex (3,5,6), true, (3057/20000)⟩⟩, ⟨.polynomial 2, [31, 13, 25, 19, 5], ⟨areaIndex (3,4,7), true, (3413/31250)⟩⟩, ⟨.polynomial 3, [31, 21, 1, 35, 29, 23, 5], ⟨areaIndex (0,5,6), true, (78601/500000)⟩⟩, ⟨.polynomial 4, [31, 22, 18, 36, 30, 23, 6], ⟨areaIndex (0,1,6), true, (34699/250000)⟩⟩, ⟨.polynomial 5, [37, 19, 23, 32, 35, 22, 6], ⟨areaIndex (0,4,6), true, (69351/500000)⟩⟩, ⟨.polynomial 6, [30, 13, 17, 2, 29, 15, 6], ⟨areaIndex (0,1,7), true, (7787/62500)⟩⟩, ⟨.polynomial 7, [33, 1, 6], ⟨areaIndex (0,3,4), true, (35641/100000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (0,3,4), true, (35641/100000)⟩, ⟨areaIndex (0,1,7), true, (7787/62500)⟩, ⟨areaIndex (0,4,6), true, (69351/500000)⟩, ⟨areaIndex (0,1,6), true, (34699/250000)⟩, ⟨areaIndex (0,5,6), true, (78601/500000)⟩, ⟨areaIndex (3,4,7), true, (3413/31250)⟩, ⟨areaIndex (3,5,6), true, (3057/20000)⟩, ⟨areaIndex (3,4,6), true, (31177/250000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [34, 3, 22], ⟨areaIndex (0,3,1), true, (81199/250000)⟩⟩, ⟨.polynomial 9, [32, 2, 20], ⟨areaIndex (0,4,1), true, (4853/15625)⟩⟩, ⟨.polynomial 10, [0, 14], ⟨areaIndex (0,5,1), true, (109997/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [17, 25, 6, 37, 3, 28], ⟨areaIndex (3,4,6), true, (62547/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [17, 25, 34, 38, 35, 9, 22], ⟨areaIndex (4,6,7), true, (95677/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [15, 1, 31, 34, 44, 4, 3], ⟨areaIndex (0,1,6), true, (156439/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [14, 21, 1, 26, 4, 3, 0], ⟨areaIndex (0,1,7), true, (156437/1000000)⟩⟩, ⟨.polynomial 11, [41, 9, 3], ⟨areaIndex (0,3,4), true, (89199/250000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (0,3,4), true, (89199/250000)⟩, ⟨areaIndex (0,1,7), true, (156437/1000000)⟩, ⟨areaIndex (0,1,6), true, (156439/1000000)⟩, ⟨areaIndex (4,6,7), true, (95677/1000000)⟩, ⟨areaIndex (3,4,6), true, (62547/500000)⟩, ⟨areaIndex (0,5,1), true, (109997/1000000)⟩, ⟨areaIndex (0,4,1), true, (4853/15625)⟩, ⟨areaIndex (0,3,1), true, (81199/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 12, [42, 2, 30], ⟨areaIndex (0,3,1), true, (342439/1000000)⟩⟩, ⟨.polynomial 13, [40, 2, 28], ⟨areaIndex (0,4,1), true, (342437/1000000)⟩⟩, ⟨.polynomial 0, [2, 32, 44, 35, 24], ⟨areaIndex (3,4,6), true, (125149/1000000)⟩⟩, ⟨.polynomial 2, [3, 30, 42, 36, 22], ⟨areaIndex (3,4,7), true, (54801/500000)⟩⟩, ⟨.polynomial 5, [52, 34, 38, 3, 50, 37, 21], ⟨areaIndex (0,4,6), true, (147651/1000000)⟩⟩, ⟨.polynomial 7, [47, 0, 2], ⟨areaIndex (0,3,4), true, (1829/5000)⟩⟩, ⟨.polynomial 10, [4, 26], ⟨areaIndex (0,5,1), true, (4851/40000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [29, 37, 9, 49, 1, 40], ⟨areaIndex (3,4,6), true, (126419/1000000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (3,4,6), true, (126419/1000000)⟩, ⟨areaIndex (0,5,1), true, (4851/40000)⟩, ⟨areaIndex (0,3,4), true, (1829/5000)⟩, ⟨areaIndex (0,4,6), true, (147651/1000000)⟩, ⟨areaIndex (3,4,7), true, (54801/500000)⟩, ⟨areaIndex (3,4,6), true, (125149/1000000)⟩, ⟨areaIndex (0,4,1), true, (342437/1000000)⟩, ⟨areaIndex (0,3,1), true, (342439/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [29, 37, 46, 50, 47, 4, 34], ⟨areaIndex (4,6,7), true, (95741/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [27, 1, 43, 46, 56, 8, 7], ⟨areaIndex (0,1,6), true, (6537/40000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [26, 33, 1, 38, 8, 3, 0], ⟨areaIndex (0,1,7), true, (6831/40000)⟩⟩, ⟨.polynomial 11, [53, 6, 3], ⟨areaIndex (0,3,4), true, (36707/100000)⟩⟩, ⟨.polynomial 12, [54, 2, 42], ⟨areaIndex (0,3,1), true, (13977/40000)⟩⟩, ⟨.polynomial 13, [52, 2, 40], ⟨areaIndex (0,4,1), true, (14271/40000)⟩⟩, ⟨.polynomial 0, [2, 44, 56, 47, 36], ⟨areaIndex (3,4,6), true, (63299/500000)⟩⟩, ⟨.polynomial 2, [3, 42, 54, 48, 34], ⟨areaIndex (3,4,7), true, (110871/1000000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (3,4,7), true, (110871/1000000)⟩, ⟨areaIndex (3,4,6), true, (63299/500000)⟩, ⟨areaIndex (0,4,1), true, (14271/40000)⟩, ⟨areaIndex (0,3,1), true, (13977/40000)⟩, ⟨areaIndex (0,3,4), true, (36707/100000)⟩, ⟨areaIndex (0,1,7), true, (6831/40000)⟩, ⟨areaIndex (0,1,6), true, (6537/40000)⟩, ⟨areaIndex (4,6,7), true, (95741/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 5, [64, 46, 50, 3, 62, 49, 33], ⟨areaIndex (0,4,6), true, (148637/1000000)⟩⟩, ⟨.polynomial 7, [59, 0, 2], ⟨areaIndex (0,3,4), true, (73647/200000)⟩⟩, ⟨.polynomial 10, [4, 38], ⟨areaIndex (0,5,1), true, (126353/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [41, 49, 9, 61, 1, 52], ⟨areaIndex (3,4,6), true, (63381/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [41, 49, 58, 62, 59, 4, 46], ⟨areaIndex (4,6,7), true, (1919/20000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [39, 1, 55, 58, 68, 8, 7], ⟨areaIndex (0,1,6), true, (33287/200000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [38, 45, 1, 50, 8, 3, 0], ⟨areaIndex (0,1,7), true, (35441/200000)⟩⟩, ⟨.polynomial 11, [65, 6, 3], ⟨areaIndex (0,3,4), true, (368399/1000000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (0,3,4), true, (368399/1000000)⟩, ⟨areaIndex (0,1,7), true, (35441/200000)⟩, ⟨areaIndex (0,1,6), true, (33287/200000)⟩, ⟨areaIndex (4,6,7), true, (1919/20000)⟩, ⟨areaIndex (3,4,6), true, (63381/500000)⟩, ⟨areaIndex (0,5,1), true, (126353/1000000)⟩, ⟨areaIndex (0,3,4), true, (73647/200000)⟩, ⟨areaIndex (0,4,6), true, (148637/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 12, [66, 2, 54], ⟨areaIndex (0,3,1), true, (70487/200000)⟩⟩, ⟨.polynomial 13, [64, 2, 52], ⟨areaIndex (0,4,1), true, (72641/200000)⟩⟩, ⟨.polynomial 0, [2, 56, 68, 59, 48], ⟨areaIndex (3,4,6), true, (63393/500000)⟩⟩, ⟨.polynomial 2, [3, 54, 66, 60, 46], ⟨areaIndex (3,4,7), true, (27759/250000)⟩⟩, ⟨.polynomial 5, [76, 58, 62, 3, 74, 61, 45], ⟨areaIndex (0,4,6), true, (149061/1000000)⟩⟩, ⟨.polynomial 7, [71, 0, 2], ⟨areaIndex (0,3,4), true, (368847/1000000)⟩⟩, ⟨.polynomial 10, [4, 50], ⟨areaIndex (0,5,1), true, (12863/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [53, 61, 9, 73, 1, 64], ⟨areaIndex (3,4,6), true, (126849/1000000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (3,4,6), true, (126849/1000000)⟩, ⟨areaIndex (0,5,1), true, (12863/100000)⟩, ⟨areaIndex (0,3,4), true, (368847/1000000)⟩, ⟨areaIndex (0,4,6), true, (149061/1000000)⟩, ⟨areaIndex (3,4,7), true, (27759/250000)⟩, ⟨areaIndex (3,4,6), true, (63393/500000)⟩, ⟨areaIndex (0,4,1), true, (72641/200000)⟩, ⟨areaIndex (0,3,1), true, (70487/200000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [53, 61, 70, 74, 71, 4, 58], ⟨areaIndex (4,6,7), true, (47989/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [51, 1, 67, 70, 80, 8, 7], ⟨areaIndex (0,1,6), true, (20971/125000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [50, 57, 1, 62, 8, 3, 0], ⟨areaIndex (0,1,7), true, (36017/200000)⟩⟩, ⟨.polynomial 11, [77, 6, 3], ⟨areaIndex (0,3,4), true, (36891/100000)⟩⟩, ⟨.polynomial 12, [78, 2, 66], ⟨areaIndex (0,3,1), true, (44221/125000)⟩⟩, ⟨.polynomial 13, [76, 2, 64], ⟨areaIndex (0,4,1), true, (73217/200000)⟩⟩, ⟨.polynomial 0, [2, 68, 80, 71, 60], ⟨areaIndex (3,4,6), true, (63429/500000)⟩⟩, ⟨.polynomial 2, [3, 66, 78, 72, 58], ⟨areaIndex (3,4,7), true, (111099/1000000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (3,4,7), true, (111099/1000000)⟩, ⟨areaIndex (3,4,6), true, (63429/500000)⟩, ⟨areaIndex (0,4,1), true, (73217/200000)⟩, ⟨areaIndex (0,3,1), true, (44221/125000)⟩, ⟨areaIndex (0,3,4), true, (36891/100000)⟩, ⟨areaIndex (0,1,7), true, (36017/200000)⟩, ⟨areaIndex (0,1,6), true, (20971/125000)⟩, ⟨areaIndex (4,6,7), true, (47989/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 5, [88, 70, 74, 3, 86, 73, 57], ⟨areaIndex (0,4,6), true, (149249/1000000)⟩⟩, ⟨.polynomial 7, [83, 0, 2], ⟨areaIndex (0,3,4), true, (369107/1000000)⟩⟩, ⟨.polynomial 10, [4, 62], ⟨areaIndex (0,5,1), true, (2593/20000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [65, 73, 9, 85, 1, 76], ⟨areaIndex (3,4,6), true, (25377/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [65, 73, 82, 86, 83, 4, 70], ⟨areaIndex (4,6,7), true, (23997/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [63, 1, 79, 82, 92, 8, 7], ⟨areaIndex (0,1,6), true, (84181/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [62, 69, 1, 74, 8, 3, 0], ⟨areaIndex (0,1,7), true, (1451/8000)⟩⟩, ⟨.polynomial 11, [89, 6, 3], ⟨areaIndex (0,3,4), true, (184567/500000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (0,3,4), true, (184567/500000)⟩, ⟨areaIndex (0,1,7), true, (1451/8000)⟩, ⟨areaIndex (0,1,6), true, (84181/500000)⟩, ⟨areaIndex (4,6,7), true, (23997/250000)⟩, ⟨areaIndex (3,4,6), true, (25377/200000)⟩, ⟨areaIndex (0,5,1), true, (2593/20000)⟩, ⟨areaIndex (0,3,4), true, (369107/1000000)⟩, ⟨areaIndex (0,4,6), true, (149249/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 12, [90, 2, 78], ⟨areaIndex (0,3,1), true, (177181/500000)⟩⟩, ⟨.polynomial 13, [88, 2, 76], ⟨areaIndex (0,4,1), true, (2939/8000)⟩⟩, ⟨.polynomial 0, [2, 80, 92, 83, 72], ⟨areaIndex (3,4,6), true, (126889/1000000)⟩⟩, ⟨.polynomial 2, [3, 78, 90, 84, 70], ⟨areaIndex (3,4,7), true, (55563/500000)⟩⟩, ⟨.polynomial 5, [100, 82, 86, 3, 98, 85, 69], ⟨areaIndex (0,4,6), true, (149333/1000000)⟩⟩, ⟨.polynomial 7, [95, 0, 2], ⟨areaIndex (0,3,4), true, (184611/500000)⟩⟩, ⟨.polynomial 10, [4, 74], ⟨areaIndex (0,5,1), true, (130107/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [77, 85, 9, 97, 1, 88], ⟨areaIndex (3,4,6), true, (63451/500000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (3,4,6), true, (63451/500000)⟩, ⟨areaIndex (0,5,1), true, (130107/1000000)⟩, ⟨areaIndex (0,3,4), true, (184611/500000)⟩, ⟨areaIndex (0,4,6), true, (149333/1000000)⟩, ⟨areaIndex (3,4,7), true, (55563/500000)⟩, ⟨areaIndex (3,4,6), true, (126889/1000000)⟩, ⟨areaIndex (0,4,1), true, (2939/8000)⟩, ⟨areaIndex (0,3,1), true, (177181/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [77, 85, 94, 98, 95, 4, 82], ⟨areaIndex (4,6,7), true, (11999/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [75, 1, 91, 94, 104, 8, 7], ⟨areaIndex (0,1,6), true, (42157/250000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [74, 81, 1, 86, 8, 3, 0], ⟨areaIndex (0,1,7), true, (2843/15625)⟩⟩, ⟨.polynomial 11, [101, 6, 3], ⟨areaIndex (0,3,4), true, (73847/200000)⟩⟩, ⟨.polynomial 12, [102, 2, 90], ⟨areaIndex (0,3,1), true, (88657/250000)⟩⟩, ⟨.polynomial 13, [100, 2, 88], ⟨areaIndex (0,4,1), true, (22997/62500)⟩⟩, ⟨.polynomial 0, [2, 92, 104, 95, 84], ⟨areaIndex (3,4,6), true, (126903/1000000)⟩⟩, ⟨.polynomial 2, [3, 90, 102, 96, 82], ⟨areaIndex (3,4,7), true, (111139/1000000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (3,4,7), true, (111139/1000000)⟩, ⟨areaIndex (3,4,6), true, (126903/1000000)⟩, ⟨areaIndex (0,4,1), true, (22997/62500)⟩, ⟨areaIndex (0,3,1), true, (88657/250000)⟩, ⟨areaIndex (0,3,4), true, (73847/200000)⟩, ⟨areaIndex (0,1,7), true, (2843/15625)⟩, ⟨areaIndex (0,1,6), true, (42157/250000)⟩, ⟨areaIndex (4,6,7), true, (11999/125000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 5, [112, 94, 98, 3, 110, 97, 81], ⟨areaIndex (0,4,6), true, (149371/1000000)⟩⟩, ⟨.polynomial 7, [107, 0, 2], ⟨areaIndex (0,3,4), true, (184637/500000)⟩⟩, ⟨.polynomial 10, [4, 86], ⟨areaIndex (0,5,1), true, (130311/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [89, 97, 9, 109, 1, 100], ⟨areaIndex (3,4,6), true, (126909/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [89, 97, 106, 110, 107, 4, 94], ⟨areaIndex (4,6,7), true, (19199/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [87, 1, 103, 106, 116, 8, 7], ⟨areaIndex (0,1,6), true, (168747/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [86, 93, 1, 98, 8, 3, 0], ⟨areaIndex (0,1,7), true, (182211/1000000)⟩⟩, ⟨.polynomial 11, [113, 6, 3], ⟨areaIndex (0,3,4), true, (1154/3125)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (0,3,4), true, (1154/3125)⟩, ⟨areaIndex (0,1,7), true, (182211/1000000)⟩, ⟨areaIndex (0,1,6), true, (168747/1000000)⟩, ⟨areaIndex (4,6,7), true, (19199/200000)⟩, ⟨areaIndex (3,4,6), true, (126909/1000000)⟩, ⟨areaIndex (0,5,1), true, (130311/1000000)⟩, ⟨areaIndex (0,3,4), true, (184637/500000)⟩, ⟨areaIndex (0,4,6), true, (149371/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 12, [114, 2, 102], ⟨areaIndex (0,3,1), true, (354747/1000000)⟩⟩, ⟨.polynomial 13, [112, 2, 100], ⟨areaIndex (0,4,1), true, (368211/1000000)⟩⟩, ⟨.polynomial 0, [2, 104, 116, 107, 96], ⟨areaIndex (3,4,6), true, (12691/100000)⟩⟩, ⟨.polynomial 2, [3, 102, 114, 108, 94], ⟨areaIndex (3,4,7), true, (22229/200000)⟩⟩, ⟨.polynomial 5, [124, 106, 110, 3, 122, 109, 93], ⟨areaIndex (0,4,6), true, (149387/1000000)⟩⟩, ⟨.polynomial 7, [119, 0, 2], ⟨areaIndex (0,3,4), true, (369297/1000000)⟩⟩, ⟨.polynomial 10, [4, 98], ⟨areaIndex (0,5,1), true, (130403/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [101, 109, 9, 121, 1, 112], ⟨areaIndex (3,4,6), true, (1983/15625)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (3,4,6), true, (1983/15625)⟩, ⟨areaIndex (0,5,1), true, (130403/1000000)⟩, ⟨areaIndex (0,3,4), true, (369297/1000000)⟩, ⟨areaIndex (0,4,6), true, (149387/1000000)⟩, ⟨areaIndex (3,4,7), true, (22229/200000)⟩, ⟨areaIndex (3,4,6), true, (12691/100000)⟩, ⟨areaIndex (0,4,1), true, (368211/1000000)⟩, ⟨areaIndex (0,3,1), true, (354747/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [101, 109, 118, 122, 119, 4, 106], ⟨areaIndex (4,6,7), true, (23999/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [99, 1, 115, 118, 128, 8, 7], ⟨areaIndex (0,1,6), true, (168801/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [98, 105, 1, 110, 8, 3, 0], ⟨areaIndex (0,1,7), true, (182327/1000000)⟩⟩, ⟨.polynomial 11, [125, 6, 3], ⟨areaIndex (0,3,4), true, (369299/1000000)⟩⟩, ⟨.polynomial 12, [126, 2, 114], ⟨areaIndex (0,3,1), true, (354801/1000000)⟩⟩, ⟨.polynomial 13, [124, 2, 112], ⟨areaIndex (0,4,1), true, (368327/1000000)⟩⟩, ⟨.polynomial 0, [2, 116, 128, 119, 108], ⟨areaIndex (3,4,6), true, (126913/1000000)⟩⟩, ⟨.polynomial 5, [135, 117, 121, 2, 133, 120, 104], ⟨areaIndex (0,4,6), true, (29879/200000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (0,4,6), true, (29879/200000)⟩, ⟨areaIndex (3,4,6), true, (126913/1000000)⟩, ⟨areaIndex (0,4,1), true, (368327/1000000)⟩, ⟨areaIndex (0,3,1), true, (354801/1000000)⟩, ⟨areaIndex (0,3,4), true, (369299/1000000)⟩, ⟨areaIndex (0,1,7), true, (182327/1000000)⟩, ⟨areaIndex (0,1,6), true, (168801/1000000)⟩, ⟨areaIndex (4,6,7), true, (23999/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 7, [130, 0, 1], ⟨areaIndex (0,3,4), true, (92327/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [111, 119, 7, 131, 0, 122], ⟨areaIndex (3,4,6), true, (63457/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [108, 0, 124, 127, 137, 5, 4], ⟨areaIndex (0,1,6), true, (6753/40000)⟩⟩, ⟨.polynomial 12, [133, 0, 121], ⟨areaIndex (0,3,1), true, (14193/40000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (0,3,1), true, (14193/40000)⟩, ⟨areaIndex (0,1,6), true, (6753/40000)⟩, ⟨areaIndex (3,4,6), true, (63457/500000)⟩, ⟨areaIndex (0,3,4), true, (92327/250000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-279/1000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-14193/40000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor5 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[6, 9]), (-1,[6]), (-1,[4, 9]), (-1,[7, 8]), (1,[4, 7]), (1,[8]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[2]),(-1,[4])]
def factor11 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[2]), (-1,[6]), ((-23343/110000),[])]
def factor16 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation17
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation17
def factor17 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation18
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
end CoordinateRelation18
def factor18 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), (-1,[2, 3]), (1,[1, 3])]
namespace CoordinateRelation19
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation19
def factor19 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state13, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨areaIndex (0,3,8), true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,3,1), true, (14193/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((14193/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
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
  · have he := hb (⟨areaIndex (5,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,1,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,6,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,4,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := (p.lower_separation p.lowerP).1
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation17.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation17.rel.index facts true).getD [] = (CoordinateRelation17.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation17.rel.terms) hs (by decide +kernel) hr
    unfold factor17
    norm_num [CoordinateRelation17.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation18.terms (by simpa [CoordinateRelation18.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation18.terms) hs (by decide +kernel) hr
    unfold factor18
    norm_num [CoordinateRelation18.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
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

def terminalBox : Box := [((6189/50000),(235377/500000)), ((123589/1000000),(23147/50000)), ((566051/1000000),(218729/250000)), ((531091/1000000),(218729/250000)), ((265527/500000),(218729/250000)), ((531091/1000000),(43811/50000)), ((176921/500000),(64519/100000)), ((6189/50000),(207337/500000)), ((103207/200000),(220/251)), ((213467/500000),(782627/1000000)), ((23043/31250),1), ((2631/20000),(31657/55000)), ((123589/1000000),(31657/55000)), ((351783/500000),1)]

def box0 : Box := [((123631/1000000),(94243/200000)), ((123541/1000000),(464329/1000000)), ((565639/1000000),(875687/1000000)), ((530323/1000000),(13684/15625)), ((265149/500000),(13684/15625)), ((530323/1000000),(876369/1000000)), ((35343/100000),(323009/500000)), ((61823/500000),(208063/500000)), ((102933/200000),(220/251)), ((422577/1000000),(783137/1000000)), ((735149/1000000),1), ((63833/500000),(31657/55000)), ((123541/1000000),(31657/55000)), ((702769/1000000),1)]
def cutGroup0 : List Cut := [⟨0,11,true,(63833/500000)⟩, ⟨1,0,false,(94243/200000)⟩, ⟨2,2,false,(875687/1000000)⟩, ⟨2,10,true,(735149/1000000)⟩, ⟨3,13,true,(702769/1000000)⟩, ⟨4,7,true,(61823/500000)⟩, ⟨5,6,false,(323009/500000)⟩, ⟨6,8,true,(102933/200000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((61823/500000),(94243/200000)), ((123541/1000000),(464177/1000000)), ((565639/1000000),(875687/1000000)), ((530323/1000000),(13684/15625)), ((265149/500000),(875687/1000000)), ((530323/1000000),(438177/500000)), ((176737/500000),(323009/500000)), ((61823/500000),(207981/500000)), ((102933/200000),(220/251)), ((425941/1000000),(97883/125000)), ((735149/1000000),1), ((63833/500000),(31657/55000)), ((123541/1000000),(31657/55000)), ((702769/1000000),1)]
def cutGroup1 : List Cut := [⟨7,9,false,(97883/125000)⟩, ⟨8,9,true,(425941/1000000)⟩, ⟨9,1,false,(464177/1000000)⟩, ⟨9,6,true,(176737/500000)⟩, ⟨9,7,false,(207981/500000)⟩, ⟨10,4,false,(875687/1000000)⟩, ⟨11,0,true,(61823/500000)⟩, ⟨12,5,false,(438177/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((61823/500000),(94243/200000)), ((123553/1000000),(464177/1000000)), ((565683/1000000),(875687/1000000)), ((530403/1000000),(875687/1000000)), ((530323/1000000),(875687/1000000)), ((530403/1000000),(438177/500000)), ((176737/500000),(323009/500000)), ((61823/500000),(207981/500000)), ((102933/200000),(220/251)), ((425941/1000000),(97883/125000)), ((735149/1000000),1), ((65711/500000),(31657/55000)), ((123553/1000000),(31657/55000)), ((702769/1000000),1)]
def cutGroup2 : List Cut := [⟨13,12,true,(123553/1000000)⟩, ⟨14,1,true,(123553/1000000)⟩, ⟨15,2,true,(565683/1000000)⟩, ⟨16,3,false,(875687/1000000)⟩, ⟨16,4,true,(530323/1000000)⟩, ⟨17,3,true,(530403/1000000)⟩, ⟨18,5,true,(530403/1000000)⟩, ⟨0,11,true,(65711/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((61823/500000),(235579/500000)), ((123553/1000000),(464177/1000000)), ((565683/1000000),(175009/200000)), ((530403/1000000),(875687/1000000)), ((530323/1000000),(875687/1000000)), ((530403/1000000),(438177/500000)), ((176737/500000),(161339/250000)), ((123753/1000000),(207981/500000)), ((515731/1000000),(220/251)), ((425941/1000000),(783011/1000000)), ((737067/1000000),1), ((65711/500000),(31657/55000)), ((123553/1000000),(31657/55000)), ((351431/500000),1)]
def cutGroup3 : List Cut := [⟨1,0,false,(235579/500000)⟩, ⟨2,2,false,(175009/200000)⟩, ⟨2,10,true,(737067/1000000)⟩, ⟨3,13,true,(351431/500000)⟩, ⟨4,7,true,(123753/1000000)⟩, ⟨5,6,false,(161339/250000)⟩, ⟨6,8,true,(515731/1000000)⟩, ⟨7,9,false,(783011/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((123753/1000000),(235579/500000)), ((123553/1000000),(115827/250000)), ((565683/1000000),(175009/200000)), ((530403/1000000),(875687/1000000)), ((530323/1000000),(175009/200000)), ((530403/1000000),(876247/1000000)), ((70723/200000),(161339/250000)), ((123753/1000000),(415241/1000000)), ((515731/1000000),(220/251)), ((426423/1000000),(783011/1000000)), ((737067/1000000),1), ((65711/500000),(31657/55000)), ((123589/1000000),(31657/55000)), ((351431/500000),1)]
def cutGroup4 : List Cut := [⟨8,9,true,(426423/1000000)⟩, ⟨9,1,false,(115827/250000)⟩, ⟨9,6,true,(70723/200000)⟩, ⟨9,7,false,(415241/1000000)⟩, ⟨10,4,false,(175009/200000)⟩, ⟨11,0,true,(123753/1000000)⟩, ⟨12,5,false,(876247/1000000)⟩, ⟨13,12,true,(123589/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((123753/1000000),(235579/500000)), ((123589/1000000),(115827/250000)), ((8841/15625),(175009/200000)), ((265527/500000),(175009/200000)), ((530403/1000000),(175009/200000)), ((265527/500000),(876247/1000000)), ((70723/200000),(161339/250000)), ((123753/1000000),(415241/1000000)), ((515731/1000000),(220/251)), ((426423/1000000),(783011/1000000)), ((737067/1000000),1), ((2631/20000),(31657/55000)), ((123589/1000000),(31657/55000)), ((351431/500000),1)]
def cutGroup5 : List Cut := [⟨14,1,true,(123589/1000000)⟩, ⟨15,2,true,(8841/15625)⟩, ⟨16,3,false,(175009/200000)⟩, ⟨16,4,true,(530403/1000000)⟩, ⟨19,5,true,(106119/200000)⟩, ⟨17,3,true,(265527/500000)⟩, ⟨18,5,true,(265527/500000)⟩, ⟨0,11,true,(2631/20000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((123753/1000000),(235377/500000)), ((123589/1000000),(115827/250000)), ((8841/15625),(218729/250000)), ((265527/500000),(175009/200000)), ((530403/1000000),(175009/200000)), ((265527/500000),(876247/1000000)), ((70723/200000),(64519/100000)), ((6189/50000),(415241/1000000)), ((103207/200000),(220/251)), ((426423/1000000),(782627/1000000)), ((23043/31250),1), ((2631/20000),(31657/55000)), ((123589/1000000),(31657/55000)), ((351783/500000),1)]
def cutGroup6 : List Cut := [⟨1,0,false,(235377/500000)⟩, ⟨2,2,false,(218729/250000)⟩, ⟨2,10,true,(23043/31250)⟩, ⟨3,13,true,(351783/500000)⟩, ⟨4,7,true,(6189/50000)⟩, ⟨5,6,false,(64519/100000)⟩, ⟨6,8,true,(103207/200000)⟩, ⟨7,9,false,(782627/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((6189/50000),(235377/500000)), ((123589/1000000),(23147/50000)), ((566051/1000000),(218729/250000)), ((265527/500000),(175009/200000)), ((530403/1000000),(218729/250000)), ((265527/500000),(43811/50000)), ((176921/500000),(64519/100000)), ((6189/50000),(207337/500000)), ((103207/200000),(220/251)), ((213467/500000),(782627/1000000)), ((23043/31250),1), ((2631/20000),(31657/55000)), ((123589/1000000),(31657/55000)), ((351783/500000),1)]
def cutGroup7 : List Cut := [⟨8,9,true,(213467/500000)⟩, ⟨9,1,false,(23147/50000)⟩, ⟨9,6,true,(176921/500000)⟩, ⟨9,7,false,(207337/500000)⟩, ⟨10,4,false,(218729/250000)⟩, ⟨11,0,true,(6189/50000)⟩, ⟨12,5,false,(43811/50000)⟩, ⟨15,2,true,(566051/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def cutGroup8 : List Cut := [⟨16,3,false,(218729/250000)⟩, ⟨16,4,true,(265527/500000)⟩, ⟨17,3,true,(531091/1000000)⟩, ⟨18,5,true,(531091/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state13, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hACP hAEP hAEQ hAPR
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
  exact coordinate_bounds p hbox hs hstate13


end Stage1

theorem bounds_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := Stage0.phaseOne_box p hc hEHQ hACP hAEP hAEQ hAPR
  exact Stage1.phaseOne_box p hc hbox hEHQ hACP hAEP hAEQ hAPR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_EF.BoundsRppmpp
