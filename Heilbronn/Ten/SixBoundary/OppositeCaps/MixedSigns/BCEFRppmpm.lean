module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCEF
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal

/-! The scalar contradiction of the BC/EF route rppmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_EF.Rppmpm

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

def facts : List SFact := [Bracket.fact (2,4,6) false, Bracket.fact (7,9,4) false, Bracket.fact (6,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,9,2) true, Bracket.fact (7,9,0) true, Bracket.fact (6,9,2) true, Bracket.fact (6,9,0) true, Bracket.fact (6,5,8) false, Bracket.fact (6,5,3) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,1) true, Bracket.fact (7,2,1) false, Bracket.fact (7,0,3) true, Bracket.fact (1,6,4) true, Bracket.fact (7,0,5) false, Bracket.fact (2,7,4) false, Bracket.fact (6,0,5) false, Bracket.fact (2,6,8) false, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    have hout : ¬ InTriangle (W 8) (W 2) (W 6) (W 0) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 3 (j := 1) (k := 6) (by decide) (by decide)) ((hP 3).le) (p.vertex_edge_nonneg 3 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 2 6 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,0,8)) (sg := true) ht0 (by decide)) (Bracket.read_sound (b := (0,2,8)) (sg := true) ht0 (by decide))
    apply Bracket.fact_intro (2,6,8) false
    exact h
  let tb1 := (Bracket.fact (2,6,8) false) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (6,0,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 6) (W 0) (W 2) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        ((hP 5)) (p.vertex_edge_nonneg 5 0) (p.vertex_edge_nonneg 5 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 0 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,5)) (sg := true) ht1 (by decide)) (Bracket.read_sound (b := (2,6,5)) (sg := true) ht1 (by decide))
    apply Bracket.fact_intro (6,0,5) false
    exact h
  let tb2 := (Bracket.fact (6,0,5) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,7,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 2) (W 7) (W 0) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 4 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 4).le) (p.vertex_edge_nonneg 4 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 2 7 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,0,4)) (sg := true) ht2 (by decide)) (Bracket.read_sound (b := (0,2,4)) (sg := true) ht2 (by decide))
    apply Bracket.fact_intro (2,7,4) false
    exact h
  let tb3 := (Bracket.fact (2,7,4) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (7,0,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 7) (W 0) (W 2) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        ((hQ 5)) (p.vertex_edge_nonneg 5 0) (p.vertex_edge_nonneg 5 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 0 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,5)) (sg := true) ht3 (by decide)) (Bracket.read_sound (b := (2,7,5)) (sg := true) ht3 (by decide))
    apply Bracket.fact_intro (7,0,5) false
    exact h
  let tb4 := (Bracket.fact (7,0,5) false) :: tb3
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
  have hf7 : SFact.Holds W (Bracket.fact (6,8,1) true) := by
    have hout : ¬ InTriangle (W 1) (W 8) (W 6) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 7 (j := 1) (k := 4) (by decide) (by decide)) ((hP 7).le) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,1)) (sg := true) ht7 (by decide)) (Bracket.read_sound (b := (3,8,1)) (sg := true) ht7 (by decide))
    apply Bracket.fact_intro (6,8,1) true
    change 0 < sarea (W 6) (W 8) (W 1)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb8 := (Bracket.fact (6,8,1) true) :: tb7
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
  have hf11 : SFact.Holds W (Bracket.fact (6,5,8) false) := by
    have hout : ¬ InTriangle (W 8) (W 6) (W 5) (W 1) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hP 3)) (p.vertex_edge_nonneg 3 5) (p.vertex_edge_nonneg 3 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 5 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,1,8)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (1,6,8)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (6,5,8) false
    exact h
  let tb12 := (Bracket.fact (6,5,8) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (6,9,0) true) := by
    have hout : ¬ InTriangle (W 0) (W 9) (W 6) (W 5) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 6) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,5,0)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (5,9,0)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (6,9,0) true
    change 0 < sarea (W 6) (W 9) (W 0)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb13 := (Bracket.fact (6,9,0) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (6,9,2) true) := by
    have hout : ¬ InTriangle (W 2) (W 9) (W 6) (W 5) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 1 (j := 1) (k := 5) (by decide) (by decide)) ((hP 1).le) (p.vertex_edge_nonneg 1 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 6 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,5,2)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (5,9,2)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (6,9,2) true
    change 0 < sarea (W 6) (W 9) (W 2)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb14 := (Bracket.fact (6,9,2) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (7,9,0) true) := by
    have hout : ¬ InTriangle (W 0) (W 9) (W 7) (W 5) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 0).le) (p.vertex_edge_nonneg 0 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 7 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,0)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (5,9,0)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (7,9,0) true
    change 0 < sarea (W 7) (W 9) (W 0)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb15 := (Bracket.fact (7,9,0) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (7,9,2) true) := by
    have hout : ¬ InTriangle (W 2) (W 9) (W 7) (W 5) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 1 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 1).le) (p.vertex_edge_nonneg 1 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 7 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,2)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (5,9,2)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (7,9,2) true
    change 0 < sarea (W 7) (W 9) (W 2)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb16 := (Bracket.fact (7,9,2) true) :: tb15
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
  have hf20 : SFact.Holds W (Bracket.fact (2,4,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 1) (V 4) (V 5) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 1) (j := 4) (k := 5) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (5,2,6)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (2,4,6) false
    exact h
  let tb21 := (Bracket.fact (2,4,6) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨areaIndex (4,1,8), false, (189/251)⟩, ⟨areaIndex (4,5,8), false, (27134527/55220000)⟩, ⟨areaIndex (3,1,9), false, (69/100)⟩, ⟨areaIndex (3,4,5), false, (31657/55000)⟩, ⟨areaIndex (2,4,8), false, (41580/63001)⟩, ⟨areaIndex (2,4,5), false, (69/100)⟩, ⟨areaIndex (2,3,1), false, (41580/63001)⟩, ⟨areaIndex (2,3,5), false, (189/251)⟩, ⟨areaIndex (2,3,4), false, (41580/63001)⟩, ⟨areaIndex (0,1,8), false, (189/251)⟩, ⟨areaIndex (0,4,8), false, (189/251)⟩, ⟨areaIndex (0,4,1), false, (189/251)⟩, ⟨areaIndex (0,4,5), false, (69/100)⟩, ⟨areaIndex (0,3,1), false, (41580/63001)⟩, ⟨areaIndex (0,3,5), false, (220/251)⟩, ⟨areaIndex (0,3,4), false, (2908323117/3465055000)⟩, ⟨areaIndex (6,7,8), true, (93/1000)⟩, ⟨areaIndex (1,8,9), true, (93/1000)⟩, ⟨areaIndex (5,6,7), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (4,7,9), true, (93/1000)⟩, ⟨areaIndex (4,7,8), true, (93/1000)⟩, ⟨areaIndex (4,6,9), true, (279/1000)⟩, ⟨areaIndex (4,6,7), true, (93/1000)⟩, ⟨areaIndex (4,1,9), true, (93/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,1,6), true, (279/1000)⟩, ⟨areaIndex (4,5,8), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,6), true, (279/1000)⟩, ⟨areaIndex (4,5,1), true, (31/251)⟩, ⟨areaIndex (3,8,9), true, (93/1000)⟩, ⟨areaIndex (3,6,9), true, (93/1000)⟩, ⟨areaIndex (3,6,8), true, (93/1000)⟩, ⟨areaIndex (3,6,7), true, (93/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (23343/55000)⟩, ⟨areaIndex (2,6,8), true, (93/1000)⟩, ⟨areaIndex (2,6,7), true, (93/1000)⟩, ⟨areaIndex (2,5,7), true, (93/1000)⟩, ⟨areaIndex (2,5,1), true, (190743992899/759275000000)⟩, ⟨areaIndex (2,4,9), true, (279/1000)⟩, ⟨areaIndex (2,4,8), true, (279/1000)⟩, ⟨areaIndex (2,4,7), true, (93/1000)⟩, ⟨areaIndex (2,4,6), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (23343/55000)⟩, ⟨areaIndex (2,4,5), true, (279/1000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (2,3,1), true, (279/1000)⟩, ⟨areaIndex (0,8,9), true, (279/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,1,8), true, (279/1000)⟩, ⟨areaIndex (0,5,9), true, (93/1000)⟩, ⟨areaIndex (0,4,9), true, (279/1000)⟩, ⟨areaIndex (0,4,8), true, (279/1000)⟩, ⟨areaIndex (0,4,7), true, (93/1000)⟩, ⟨areaIndex (0,4,1), true, (279/1000)⟩, ⟨areaIndex (0,4,5), true, (279/1000)⟩, ⟨areaIndex (0,3,9), true, (279/1000)⟩, ⟨areaIndex (0,3,8), true, (93/1000)⟩, ⟨areaIndex (0,3,7), true, (279/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,1), true, (279/1000)⟩, ⟨areaIndex (0,3,5), true, (23343/55000)⟩, ⟨areaIndex (0,2,9), true, (93/1000)⟩, ⟨areaIndex (0,2,8), true, (93/1000)⟩, ⟨areaIndex (0,2,7), true, (93/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,5), true, (556731883/3465055000)⟩, ⟨areaIndex (0,2,4), true, (556731883/3465055000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,8) true (27134527/55220000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((27134527/55220000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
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
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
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
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (190743992899/759275000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-190743992899/759275000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨3,4,1,6,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨4,2,5,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C3

namespace C4
def rel : Relation := Relation.six 0 8 2 4 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C4

namespace C5
def rel : Relation := Relation.six 0 8 2 4 6 9
def clause : Clause := [(rel.index facts true).getD []]
end C5

namespace C6
def rel : Relation := Relation.six 0 8 3 4 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C6

namespace C7
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C7

namespace C8
def rel : Relation := Relation.six 2 4 0 3 6 9
def clause : Clause := [(rel.index facts false).getD []]
end C8

namespace C9
def rel : Relation := Relation.six 2 4 3 1 6 8
def clause : Clause := [(rel.index facts true).getD []]
end C9

namespace C10
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [(rel.index facts true).getD []]
end C10

namespace C11
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [(rel.index facts false).getD []]
end C11

namespace C12
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [(rel.index facts false).getD []]
end C12

namespace C13
def rel : Relation := Relation.six 6 7 2 3 5 1
def clause : Clause := [(rel.index facts true).getD []]
end C13

namespace C14
def rel : Relation := Relation.six 6 9 2 3 4 8
def clause : Clause := [(rel.index facts false).getD []]
end C14

namespace C15
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C15

namespace C16
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C16

namespace C17
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C17

namespace C18
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C18

namespace C19
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def rel : Relation := Relation.supportPent (5,6,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C26

namespace C27
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C28

namespace C29
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C29

namespace C30
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C30

namespace C31
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C33

namespace C34
def rel : Relation := Relation.six 0 8 2 4 5 6
def clause : Clause := [(rel.index facts false).getD []]
end C34

namespace C35
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C35

namespace C36
def rel : Relation := Relation.six 3 1 0 5 6 8
def clause : Clause := [(rel.index facts false).getD []]
end C36

namespace C37
def rel : Relation := Relation.six 4 1 0 5 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.six 4 1 2 5 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C45

namespace C46
def rel : Relation := Relation.six 2 6 0 3 4 1
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C47

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel true (by decide) (by decide +kernel),
    equation_clause hs C2.rel false (by decide) (by decide +kernel),
    equation_clause hs C3.rel false (by decide) (by decide +kernel),
    equation_clause hs C4.rel false (by decide) (by decide +kernel),
    equation_clause hs C5.rel true (by decide) (by decide +kernel),
    equation_clause hs C6.rel false (by decide) (by decide +kernel),
    equation_clause hs C7.rel true (by decide) (by decide +kernel),
    equation_clause hs C8.rel false (by decide) (by decide +kernel),
    equation_clause hs C9.rel true (by decide) (by decide +kernel),
    equation_clause hs C10.rel true (by decide) (by decide +kernel),
    equation_clause hs C11.rel false (by decide) (by decide +kernel),
    equation_clause hs C12.rel false (by decide) (by decide +kernel),
    equation_clause hs C13.rel true (by decide) (by decide +kernel),
    equation_clause hs C14.rel false (by decide) (by decide +kernel),
    equation_clause hs C15.rel true (by decide) (by decide +kernel),
    equation_clause hs C16.rel false (by decide) (by decide +kernel),
    equation_clause hs C17.rel true (by decide) (by decide +kernel),
    equation_clause hs C18.rel true (by decide) (by decide +kernel),
    equation_clause hs C19.rel true (by decide) (by decide +kernel),
    equation_clause hs C20.rel true (by decide) (by decide +kernel),
    equation_clause hs C21.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (5,6,3,8,4) true (by decide +kernel) (by decide +kernel),
    equation_clause hs C23.rel true (by decide) (by decide +kernel),
    equation_clause hs C24.rel true (by decide) (by decide +kernel),
    equation_clause hs C25.rel true (by decide) (by decide +kernel),
    equation_clause hs C26.rel false (by decide) (by decide +kernel),
    equation_clause hs C27.rel true (by decide) (by decide +kernel),
    equation_clause hs C28.rel false (by decide) (by decide +kernel),
    equation_clause hs C29.rel false (by decide) (by decide +kernel),
    equation_clause hs C30.rel false (by decide) (by decide +kernel),
    equation_clause hs C31.rel true (by decide) (by decide +kernel),
    equation_clause hs C32.rel true (by decide) (by decide +kernel),
    equation_clause hs C33.rel false (by decide) (by decide +kernel),
    equation_clause hs C34.rel false (by decide) (by decide +kernel),
    equation_clause hs C35.rel false (by decide) (by decide +kernel),
    equation_clause hs C36.rel false (by decide) (by decide +kernel),
    equation_clause hs C37.rel true (by decide) (by decide +kernel),
    equation_clause hs C38.rel true (by decide) (by decide +kernel),
    equation_clause hs C39.rel true (by decide) (by decide +kernel),
    equation_clause hs C40.rel true (by decide) (by decide +kernel),
    equation_clause hs C41.rel true (by decide) (by decide +kernel),
    equation_clause hs C42.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    equation_clause hs C44.rel true (by decide) (by decide +kernel),
    equation_clause hs C45.rel true (by decide) (by decide +kernel),
    equation_clause hs C46.rel true (by decide) (by decide +kernel),
    equation_clause hs C47.rel true (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [8, 50, 46], ⟨areaIndex (3,4,6), false, (47399/100000)⟩⟩, ⟨.polynomial 1, [39, 34, 38, 36, 0], ⟨areaIndex (3,1,8), true, (1269/12500)⟩⟩, ⟨.polynomial 2, [49, 29, 46, 32, 7], ⟨areaIndex (4,1,8), true, (107143/1000000)⟩⟩, ⟨.polynomial 3, [69, 22, 57, 39, 5], ⟨areaIndex (0,5,1), true, (11851/125000)⟩⟩, ⟨.polynomial 4, [51, 57, 30, 73, 50, 59, 14], ⟨areaIndex (2,1,6), true, (15167/125000)⟩⟩, ⟨.polynomial 5, [51, 57, 27, 74, 48, 58, 15], ⟨areaIndex (2,6,9), true, (6461/62500)⟩⟩, ⟨.polynomial 6, [44, 59, 32, 69, 41, 64, 15], ⟨areaIndex (3,4,6), true, (15167/125000)⟩⟩, ⟨.polynomial 7, [73, 53, 42, 81, 72, 54, 15], ⟨areaIndex (0,1,6), true, (121759/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (0,1,6), true, (121759/1000000)⟩, ⟨areaIndex (3,4,6), true, (15167/125000)⟩, ⟨areaIndex (2,6,9), true, (6461/62500)⟩, ⟨areaIndex (2,1,6), true, (15167/125000)⟩, ⟨areaIndex (0,5,1), true, (11851/125000)⟩, ⟨areaIndex (4,1,8), true, (107143/1000000)⟩, ⟨areaIndex (3,1,8), true, (1269/12500)⟩, ⟨areaIndex (3,4,6), false, (47399/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [73, 51, 40, 82, 70, 54, 16], ⟨areaIndex (0,6,9), true, (25317/250000)⟩⟩, ⟨.polynomial 9, [44, 53, 42, 56, 7, 55, 17], ⟨areaIndex (1,6,8), true, (7089/62500)⟩⟩, ⟨.polynomial 10, [70, 51, 35, 83, 69, 52, 15], ⟨areaIndex (0,1,7), true, (93119/1000000)⟩⟩, ⟨.polynomial 11, [85, 46, 57, 77, 82, 49, 17], ⟨areaIndex (0,4,6), true, (121759/1000000)⟩⟩, ⟨.polynomial 12, [0, 10, 65, 50, 70, 47, 25], ⟨areaIndex (4,6,8), true, (14731/125000)⟩⟩, ⟨.polynomial 13, [49, 53, 55, 47, 64, 31, 20], ⟨areaIndex (1,6,7), true, (23581/200000)⟩⟩, ⟨.polynomial 14, [51, 8, 58, 46, 63, 36, 22], ⟨areaIndex (6,8,9), true, (18639/200000)⟩⟩, ⟨.polynomial 15, [80, 7, 50], ⟨areaIndex (0,3,1), true, (307759/1000000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (0,3,1), true, (307759/1000000)⟩, ⟨areaIndex (6,8,9), true, (18639/200000)⟩, ⟨areaIndex (1,6,7), true, (23581/200000)⟩, ⟨areaIndex (4,6,8), true, (14731/125000)⟩, ⟨areaIndex (0,4,6), true, (121759/1000000)⟩, ⟨areaIndex (0,1,7), true, (93119/1000000)⟩, ⟨areaIndex (1,6,8), true, (7089/62500)⟩, ⟨areaIndex (0,6,9), true, (25317/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [81, 7, 48], ⟨areaIndex (0,3,9), true, (71817/250000)⟩⟩, ⟨.polynomial 17, [76, 6, 42], ⟨areaIndex (0,4,1), true, (279119/1000000)⟩⟩, ⟨.polynomial 18, [6, 71, 5], ⟨areaIndex (0,4,8), true, (332607/1000000)⟩⟩, ⟨.polynomial 19, [69, 65, 12], ⟨areaIndex (2,3,4), true, (38417/125000)⟩⟩, ⟨.polynomial 20, [59, 14, 5], ⟨areaIndex (2,8,9), true, (289571/1000000)⟩⟩, ⟨.polynomial 21, [46, 44, 7], ⟨areaIndex (4,1,6), true, (60781/200000)⟩⟩, ⟨.polynomial 22, [51, 23], ⟨areaIndex (5,6,8), true, (18123/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [36, 58, 15, 88, 4, 60, 20], ⟨areaIndex (4,6,8), true, (32189/250000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (4,6,8), true, (32189/250000)⟩, ⟨areaIndex (5,6,8), true, (18123/125000)⟩, ⟨areaIndex (4,1,6), true, (60781/200000)⟩, ⟨areaIndex (2,8,9), true, (289571/1000000)⟩, ⟨areaIndex (2,3,4), true, (38417/125000)⟩, ⟨areaIndex (0,4,8), true, (332607/1000000)⟩, ⟨areaIndex (0,4,1), true, (279119/1000000)⟩, ⟨areaIndex (0,3,9), true, (71817/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [35, 49, 13, 83, 95, 70, 19], ⟨areaIndex (2,6,7), true, (96499/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [35, 1, 78, 13, 100, 5, 74], ⟨areaIndex (2,3,6), true, (7467/62500)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,1, true⟩, [36, 2, 79, 14, 37, 26], ⟨areaIndex (4,1,6), false, (659989/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [35, 20, 73, 1, 100, 94, 88], ⟨areaIndex (0,5,6), true, (43851/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [36, 21, 74, 2, 100, 12, 10], ⟨areaIndex (0,1,6), true, (156953/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [37, 22, 75, 3, 99, 93, 88], ⟨areaIndex (0,6,7), true, (119209/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [38, 23, 76, 4, 98, 13, 87], ⟨areaIndex (0,6,9), true, (38511/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,4, true⟩, [39, 24, 77, 5, 39], ⟨areaIndex (3,4,6), false, (223759/500000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (3,4,6), false, (223759/500000)⟩, ⟨areaIndex (0,6,9), true, (38511/250000)⟩, ⟨areaIndex (0,6,7), true, (119209/1000000)⟩, ⟨areaIndex (0,1,6), true, (156953/1000000)⟩, ⟨areaIndex (0,5,6), true, (43851/200000)⟩, ⟨areaIndex (4,1,6), false, (659989/1000000)⟩, ⟨areaIndex (2,3,6), true, (7467/62500)⟩, ⟨areaIndex (2,6,7), true, (96499/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 4,5, true⟩, [40, 25, 78, 6, 37, 35], ⟨areaIndex (4,5,6), false, (548973/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [41, 26, 79, 7, 75, 69, 63], ⟨areaIndex (5,1,6), true, (189387/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [40, 69, 29, 8, 13, 65, 51], ⟨areaIndex (6,8,9), true, (120699/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,2, false⟩, [2, 53, 58, 63, 109, 108, 106], ⟨areaIndex (0,2,7), true, (115927/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [3, 54, 59, 64, 18, 32, 7], ⟨areaIndex (0,1,7), true, (136559/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,9, true⟩, [4, 55, 60, 65, 94, 93, 6], ⟨areaIndex (0,7,9), true, (134851/1000000)⟩⟩, ⟨.polynomial 23, [103, 9, 73], ⟨areaIndex (0,3,1), true, (342953/1000000)⟩⟩, ⟨.polynomial 24, [104, 8, 71], ⟨areaIndex (0,3,9), true, (85011/250000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (0,3,9), true, (85011/250000)⟩, ⟨areaIndex (0,3,1), true, (342953/1000000)⟩, ⟨areaIndex (0,7,9), true, (134851/1000000)⟩, ⟨areaIndex (0,1,7), true, (136559/1000000)⟩, ⟨areaIndex (0,2,7), true, (115927/1000000)⟩, ⟨areaIndex (6,8,9), true, (120699/1000000)⟩, ⟨areaIndex (5,1,6), true, (189387/1000000)⟩, ⟨areaIndex (4,5,6), false, (548973/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 25, [99, 3, 65], ⟨areaIndex (0,4,1), true, (322559/1000000)⟩⟩, ⟨.polynomial 26, [29, 94, 17], ⟨areaIndex (0,4,8), true, (68703/200000)⟩⟩, ⟨.polynomial 27, [101, 4, 62], ⟨areaIndex (0,4,9), true, (320851/1000000)⟩⟩, ⟨.polynomial 28, [15, 96, 20], ⟨areaIndex (0,5,8), true, (457239/1000000)⟩⟩, ⟨.polynomial 29, [15, 97, 34], ⟨areaIndex (0,1,8), true, (363377/1000000)⟩⟩, ⟨.polynomial 30, [15, 98, 61], ⟨areaIndex (0,7,8), true, (305209/1000000)⟩⟩, ⟨.polynomial 31, [99, 15, 11], ⟨areaIndex (0,8,9), true, (367743/1000000)⟩⟩, ⟨.polynomial 32, [21, 42, 82], ⟨areaIndex (2,3,1), true, (20863/62500)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (2,3,1), true, (20863/62500)⟩, ⟨areaIndex (0,8,9), true, (367743/1000000)⟩, ⟨areaIndex (0,7,8), true, (305209/1000000)⟩, ⟨areaIndex (0,1,8), true, (363377/1000000)⟩, ⟨areaIndex (0,5,8), true, (457239/1000000)⟩, ⟨areaIndex (0,4,9), true, (320851/1000000)⟩, ⟨areaIndex (0,4,8), true, (68703/200000)⟩, ⟨areaIndex (0,4,1), true, (322559/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 33, [94, 87, 24], ⟨areaIndex (2,4,8), true, (78689/250000)⟩⟩, ⟨.polynomial 1, [87, 82, 86, 84, 17], ⟨areaIndex (3,1,8), true, (53763/500000)⟩⟩, ⟨.polynomial 2, [97, 77, 1, 80, 55], ⟨areaIndex (4,1,8), true, (113543/1000000)⟩⟩, ⟨.polynomial 34, [99, 104, 80, 120, 97, 7, 61], ⟨areaIndex (2,5,6), true, (12539/100000)⟩⟩, ⟨.polynomial 4, [99, 105, 30, 121, 98, 7, 62], ⟨areaIndex (2,1,6), true, (134833/1000000)⟩⟩, ⟨.polynomial 6, [91, 106, 31, 116, 88, 11, 62], ⟨areaIndex (3,4,6), true, (6619/50000)⟩⟩, ⟨.polynomial 35, [90, 107, 20, 117, 89, 10, 63], ⟨areaIndex (3,5,6), true, (66141/500000)⟩⟩, ⟨.polynomial 9, [90, 6, 88, 102, 5, 101, 63], ⟨areaIndex (1,6,8), true, (119309/1000000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (1,6,8), true, (119309/1000000)⟩, ⟨areaIndex (3,5,6), true, (66141/500000)⟩, ⟨areaIndex (3,4,6), true, (6619/50000)⟩, ⟨areaIndex (2,1,6), true, (134833/1000000)⟩, ⟨areaIndex (2,5,6), true, (12539/100000)⟩, ⟨areaIndex (4,1,8), true, (113543/1000000)⟩, ⟨areaIndex (3,1,8), true, (53763/500000)⟩, ⟨areaIndex (2,4,8), true, (78689/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 11, [130, 91, 102, 17, 127, 94, 62], ⟨areaIndex (0,4,6), true, (130771/1000000)⟩⟩, ⟨.polynomial 12, [0, 7, 110, 95, 15, 92, 70], ⟨areaIndex (4,6,8), true, (25903/200000)⟩⟩, ⟨.polynomial 36, [30, 8, 111, 94, 14, 93, 71], ⟨areaIndex (5,6,8), true, (39989/250000)⟩⟩, ⟨.polynomial 37, [31, 84, 77, 18, 29, 89, 32], ⟨areaIndex (0,5,7), true, (19731/200000)⟩⟩, ⟨.polynomial 38, [8, 85, 78, 107, 35, 90, 33], ⟨areaIndex (2,5,7), true, (23883/250000)⟩⟩, ⟨.polynomial 13, [97, 36, 103, 95, 13, 79, 68], ⟨areaIndex (1,6,7), true, (63323/500000)⟩⟩, ⟨.polynomial 39, [127, 34, 7], ⟨areaIndex (0,3,5), true, (444537/1000000)⟩⟩, ⟨.polynomial 40, [122, 3, 91], ⟨areaIndex (0,4,5), true, (56931/200000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (0,4,5), true, (56931/200000)⟩, ⟨areaIndex (0,3,5), true, (444537/1000000)⟩, ⟨areaIndex (1,6,7), true, (63323/500000)⟩, ⟨areaIndex (2,5,7), true, (23883/250000)⟩, ⟨areaIndex (0,5,7), true, (19731/200000)⟩, ⟨areaIndex (5,6,8), true, (39989/250000)⟩, ⟨areaIndex (4,6,8), true, (25903/200000)⟩, ⟨areaIndex (0,4,6), true, (130771/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 18, [7, 117, 6], ⟨areaIndex (0,4,8), true, (176643/500000)⟩⟩, ⟨.polynomial 41, [39, 12, 100], ⟨areaIndex (2,3,1), true, (69461/200000)⟩⟩, ⟨.polynomial 42, [111, 5, 94], ⟨areaIndex (2,4,5), true, (70383/250000)⟩⟩, ⟨.polynomial 21, [92, 90, 5], ⟨areaIndex (4,1,6), true, (156323/500000)⟩⟩, ⟨.polynomial 43, [27, 80], ⟨areaIndex (0,5,1), true, (104997/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [82, 104, 40, 134, 4, 106, 18], ⟨areaIndex (4,6,8), true, (132571/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [83, 105, 41, 135, 23, 101, 87], ⟨areaIndex (6,8,9), true, (65857/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [82, 96, 34, 130, 142, 117, 18], ⟨areaIndex (2,6,7), true, (49083/500000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (2,6,7), true, (49083/500000)⟩, ⟨areaIndex (6,8,9), true, (65857/500000)⟩, ⟨areaIndex (4,6,8), true, (132571/1000000)⟩, ⟨areaIndex (0,5,1), true, (104997/1000000)⟩, ⟨areaIndex (4,1,6), true, (156323/500000)⟩, ⟨areaIndex (2,4,5), true, (70383/250000)⟩, ⟨areaIndex (2,3,1), true, (69461/200000)⟩, ⟨areaIndex (0,4,8), true, (176643/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [81, 16, 125, 43, 147, 6, 121], ⟨areaIndex (2,3,6), true, (15551/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [81, 19, 119, 0, 146, 10, 9], ⟨areaIndex (0,5,6), true, (224041/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [82, 20, 120, 1, 146, 35, 33], ⟨areaIndex (0,1,6), true, (171493/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [83, 21, 121, 2, 143, 35, 32], ⟨areaIndex (0,6,9), true, (170761/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,5, true⟩, [84, 22, 122, 3, 81, 79], ⟨areaIndex (4,5,6), false, (543813/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [85, 23, 123, 4, 119, 113, 107], ⟨areaIndex (5,1,6), true, (47881/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [82, 8, 117, 124, 42, 137, 32], ⟨areaIndex (0,6,7), true, (127507/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,2, false⟩, [2, 97, 102, 107, 153, 152, 150], ⟨areaIndex (0,2,7), true, (23229/200000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (0,2,7), true, (23229/200000)⟩, ⟨areaIndex (0,6,7), true, (127507/1000000)⟩, ⟨areaIndex (5,1,6), true, (47881/250000)⟩, ⟨areaIndex (4,5,6), false, (543813/1000000)⟩, ⟨areaIndex (0,6,9), true, (170761/1000000)⟩, ⟨areaIndex (0,1,6), true, (171493/1000000)⟩, ⟨areaIndex (0,5,6), true, (224041/1000000)⟩, ⟨areaIndex (2,3,6), true, (15551/125000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [3, 98, 103, 108, 39, 11, 5], ⟨areaIndex (0,1,7), true, (6143/40000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,9, true⟩, [4, 99, 104, 109, 38, 137, 5], ⟨areaIndex (0,7,9), true, (9079/62500)⟩⟩, ⟨.polynomial 23, [147, 7, 117], ⟨areaIndex (0,3,1), true, (357493/1000000)⟩⟩, ⟨.polynomial 44, [148, 4, 117], ⟨areaIndex (0,3,7), true, (313507/1000000)⟩⟩, ⟨.polynomial 24, [149, 8, 116], ⟨areaIndex (0,3,9), true, (356761/1000000)⟩⟩, ⟨.polynomial 25, [144, 4, 110], ⟨areaIndex (0,4,1), true, (13583/40000)⟩⟩, ⟨.polynomial 26, [29, 139, 16], ⟨areaIndex (0,4,8), true, (178171/500000)⟩⟩, ⟨.polynomial 27, [146, 5, 107], ⟨areaIndex (0,4,9), true, (5176/15625)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (0,4,9), true, (5176/15625)⟩, ⟨areaIndex (0,4,8), true, (178171/500000)⟩, ⟨areaIndex (0,4,1), true, (13583/40000)⟩, ⟨areaIndex (0,3,9), true, (356761/1000000)⟩, ⟨areaIndex (0,3,7), true, (313507/1000000)⟩, ⟨areaIndex (0,3,1), true, (357493/1000000)⟩, ⟨areaIndex (0,7,9), true, (9079/62500)⟩, ⟨areaIndex (0,1,7), true, (6143/40000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 28, [14, 141, 29], ⟨areaIndex (0,5,8), true, (476997/1000000)⟩⟩, ⟨.polynomial 29, [14, 142, 33], ⟨areaIndex (0,1,8), true, (191901/500000)⟩⟩, ⟨.polynomial 31, [143, 14, 19], ⟨areaIndex (0,8,9), true, (15819/40000)⟩⟩, ⟨.polynomial 32, [18, 38, 126], ⟨areaIndex (2,3,1), true, (352241/1000000)⟩⟩, ⟨.polynomial 33, [138, 131, 22], ⟨areaIndex (2,4,8), true, (318571/1000000)⟩⟩, ⟨.polynomial 45, [1, 130, 142, 131, 101], ⟨areaIndex (3,1,8), true, (342/3125)⟩⟩, ⟨.polynomial 34, [27, 147, 123, 163, 140, 5, 104], ⟨areaIndex (2,5,6), true, (128143/1000000)⟩⟩, ⟨.polynomial 4, [142, 148, 27, 164, 141, 5, 105], ⟨areaIndex (2,1,6), true, (27687/200000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (2,1,6), true, (27687/200000)⟩, ⟨areaIndex (2,5,6), true, (128143/1000000)⟩, ⟨areaIndex (3,1,8), true, (342/3125)⟩, ⟨areaIndex (2,4,8), true, (318571/1000000)⟩, ⟨areaIndex (2,3,1), true, (352241/1000000)⟩, ⟨areaIndex (0,8,9), true, (15819/40000)⟩, ⟨areaIndex (0,1,8), true, (191901/500000)⟩, ⟨areaIndex (0,5,8), true, (476997/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 6, [134, 149, 28, 159, 131, 9, 105], ⟨areaIndex (3,4,6), true, (33761/250000)⟩⟩, ⟨.polynomial 35, [133, 150, 19, 160, 132, 8, 106], ⟨areaIndex (3,5,6), true, (67493/500000)⟩⟩, ⟨.polynomial 9, [133, 5, 131, 145, 4, 144, 106], ⟨areaIndex (1,6,8), true, (30029/250000)⟩⟩, ⟨.polynomial 11, [173, 134, 145, 16, 170, 137, 105], ⟨areaIndex (0,4,6), true, (6641/50000)⟩⟩, ⟨.polynomial 36, [26, 6, 153, 136, 11, 135, 113], ⟨areaIndex (5,6,8), true, (16417/100000)⟩⟩, ⟨.polynomial 37, [27, 126, 119, 15, 22, 131, 74], ⟨areaIndex (0,5,7), true, (1291/12500)⟩⟩, ⟨.polynomial 38, [7, 127, 120, 149, 30, 132, 75], ⟨areaIndex (2,5,7), true, (12029/125000)⟩⟩, ⟨.polynomial 13, [139, 31, 145, 137, 11, 121, 110], ⟨areaIndex (1,6,7), true, (64931/500000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (1,6,7), true, (64931/500000)⟩, ⟨areaIndex (2,5,7), true, (12029/125000)⟩, ⟨areaIndex (0,5,7), true, (1291/12500)⟩, ⟨areaIndex (5,6,8), true, (16417/100000)⟩, ⟨areaIndex (0,4,6), true, (6641/50000)⟩, ⟨areaIndex (1,6,8), true, (30029/250000)⟩, ⟨areaIndex (3,5,6), true, (67493/500000)⟩, ⟨areaIndex (3,4,6), true, (33761/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 39, [169, 30, 6], ⟨areaIndex (0,3,5), true, (452027/1000000)⟩⟩, ⟨.polynomial 40, [164, 3, 133], ⟨areaIndex (0,4,5), true, (904/3125)⟩⟩, ⟨.polynomial 18, [6, 159, 36], ⟨areaIndex (0,4,8), true, (358391/1000000)⟩⟩, ⟨.polynomial 41, [34, 11, 142], ⟨areaIndex (2,3,1), true, (355843/1000000)⟩⟩, ⟨.polynomial 42, [153, 5, 136], ⟨areaIndex (2,4,5), true, (35279/125000)⟩⟩, ⟨.polynomial 21, [134, 132, 5], ⟨areaIndex (4,1,6), true, (157931/500000)⟩⟩, ⟨.polynomial 43, [24, 122], ⟨areaIndex (0,5,1), true, (13817/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [125, 13, 37, 176, 4, 148, 138], ⟨areaIndex (4,6,8), true, (8367/62500)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (4,6,8), true, (8367/62500)⟩, ⟨areaIndex (0,5,1), true, (13817/125000)⟩, ⟨areaIndex (4,1,6), true, (157931/500000)⟩, ⟨areaIndex (2,4,5), true, (35279/125000)⟩, ⟨areaIndex (2,3,1), true, (355843/1000000)⟩, ⟨areaIndex (0,4,8), true, (358391/1000000)⟩, ⟨areaIndex (0,4,5), true, (904/3125)⟩, ⟨areaIndex (0,3,5), true, (452027/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [125, 147, 37, 177, 21, 143, 129], ⟨areaIndex (6,8,9), true, (67811/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [124, 138, 32, 172, 184, 159, 17], ⟨areaIndex (2,6,7), true, (98611/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [123, 15, 167, 39, 189, 6, 163], ⟨areaIndex (2,3,6), true, (125463/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [123, 18, 161, 0, 188, 10, 9], ⟨areaIndex (0,5,6), true, (113087/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [124, 19, 162, 1, 188, 33, 30], ⟨areaIndex (0,1,6), true, (177143/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [125, 20, 163, 2, 37, 33, 176], ⟨areaIndex (0,6,7), true, (128807/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [126, 21, 164, 3, 186, 33, 30], ⟨areaIndex (0,6,9), true, (8773/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,5, true⟩, [127, 22, 165, 4, 124, 122], ⟨areaIndex (4,5,6), false, (54271/100000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (4,5,6), false, (54271/100000)⟩, ⟨areaIndex (0,6,9), true, (8773/50000)⟩, ⟨areaIndex (0,6,7), true, (128807/1000000)⟩, ⟨areaIndex (0,1,6), true, (177143/1000000)⟩, ⟨areaIndex (0,5,6), true, (113087/500000)⟩, ⟨areaIndex (2,3,6), true, (125463/1000000)⟩, ⟨areaIndex (2,6,7), true, (98611/1000000)⟩, ⟨areaIndex (6,8,9), true, (67811/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [128, 23, 166, 5, 162, 156, 150], ⟨areaIndex (5,1,6), true, (192039/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,2, false⟩, [1, 139, 144, 149, 195, 194, 192], ⟨areaIndex (0,2,7), true, (3631/31250)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [2, 140, 145, 150, 36, 11, 5], ⟨areaIndex (0,1,7), true, (80599/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,9, true⟩, [3, 141, 146, 151, 35, 179, 4], ⟨areaIndex (0,7,9), true, (147959/1000000)⟩⟩, ⟨.polynomial 23, [189, 7, 159], ⟨areaIndex (0,3,1), true, (363143/1000000)⟩⟩, ⟨.polynomial 44, [190, 7, 159], ⟨areaIndex (0,3,7), true, (314807/1000000)⟩⟩, ⟨.polynomial 24, [191, 7, 158], ⟨areaIndex (0,3,9), true, (18073/50000)⟩⟩, ⟨.polynomial 25, [186, 4, 152], ⟨areaIndex (0,4,1), true, (173599/500000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (0,4,1), true, (173599/500000)⟩, ⟨areaIndex (0,3,9), true, (18073/50000)⟩, ⟨areaIndex (0,3,7), true, (314807/1000000)⟩, ⟨areaIndex (0,3,1), true, (363143/1000000)⟩, ⟨areaIndex (0,7,9), true, (147959/1000000)⟩, ⟨areaIndex (0,1,7), true, (80599/500000)⟩, ⟨areaIndex (0,2,7), true, (3631/31250)⟩, ⟨areaIndex (5,1,6), true, (192039/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 26, [28, 181, 16], ⟨areaIndex (0,4,8), true, (89923/250000)⟩⟩, ⟨.polynomial 27, [188, 5, 149], ⟨areaIndex (0,4,9), true, (333959/1000000)⟩⟩, ⟨.polynomial 28, [14, 183, 29], ⟨areaIndex (0,5,8), true, (30209/62500)⟩⟩, ⟨.polynomial 29, [14, 184, 32], ⟨areaIndex (0,1,8), true, (390259/1000000)⟩⟩, ⟨.polynomial 31, [185, 13, 19], ⟨areaIndex (0,8,9), true, (202041/500000)⟩⟩, ⟨.polynomial 32, [18, 37, 168], ⟨areaIndex (2,3,1), true, (178449/500000)⟩⟩, ⟨.polynomial 33, [180, 173, 22], ⟨areaIndex (2,4,8), true, (4998/15625)⟩⟩, ⟨.polynomial 45, [1, 172, 184, 173, 143], ⟨areaIndex (3,1,8), true, (6881/62500)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (3,1,8), true, (6881/62500)⟩, ⟨areaIndex (2,4,8), true, (4998/15625)⟩, ⟨areaIndex (2,3,1), true, (178449/500000)⟩, ⟨areaIndex (0,8,9), true, (202041/500000)⟩, ⟨areaIndex (0,1,8), true, (390259/1000000)⟩, ⟨areaIndex (0,5,8), true, (30209/62500)⟩, ⟨areaIndex (0,4,9), true, (333959/1000000)⟩, ⟨areaIndex (0,4,8), true, (89923/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 34, [27, 189, 165, 205, 182, 5, 146], ⟨areaIndex (2,5,6), true, (129013/1000000)⟩⟩, ⟨.polynomial 4, [184, 190, 27, 206, 183, 5, 147], ⟨areaIndex (2,1,6), true, (13963/100000)⟩⟩, ⟨.polynomial 6, [176, 191, 28, 201, 173, 9, 147], ⟨areaIndex (3,4,6), true, (27171/200000)⟩⟩, ⟨.polynomial 35, [175, 192, 18, 202, 174, 8, 148], ⟨areaIndex (3,5,6), true, (67917/500000)⟩⟩, ⟨.polynomial 9, [175, 5, 173, 187, 4, 186, 148], ⟨areaIndex (1,6,8), true, (15049/125000)⟩⟩, ⟨.polynomial 11, [215, 176, 187, 16, 212, 179, 147], ⟨areaIndex (0,4,6), true, (8351/62500)⟩⟩, ⟨.polynomial 36, [26, 6, 195, 178, 11, 177, 155], ⟨areaIndex (5,6,8), true, (165643/1000000)⟩⟩, ⟨.polynomial 37, [27, 168, 161, 15, 25, 173, 116], ⟨areaIndex (0,5,7), true, (52449/500000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (0,5,7), true, (52449/500000)⟩, ⟨areaIndex (5,6,8), true, (165643/1000000)⟩, ⟨areaIndex (0,4,6), true, (8351/62500)⟩, ⟨areaIndex (1,6,8), true, (15049/125000)⟩, ⟨areaIndex (3,5,6), true, (67917/500000)⟩, ⟨areaIndex (3,4,6), true, (27171/200000)⟩, ⟨areaIndex (2,1,6), true, (13963/100000)⟩, ⟨areaIndex (2,5,6), true, (129013/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 38, [7, 169, 162, 191, 30, 174, 117], ⟨areaIndex (2,5,7), true, (48219/500000)⟩⟩, ⟨.polynomial 13, [181, 31, 187, 179, 11, 163, 152], ⟨areaIndex (1,6,7), true, (2042/15625)⟩⟩, ⟨.polynomial 39, [211, 30, 6], ⟨areaIndex (0,3,5), true, (14219/31250)⟩⟩, ⟨.polynomial 40, [206, 3, 175], ⟨areaIndex (0,4,5), true, (145449/500000)⟩⟩, ⟨.polynomial 18, [6, 201, 36], ⟨areaIndex (0,4,8), true, (45061/125000)⟩⟩, ⟨.polynomial 41, [34, 11, 184], ⟨areaIndex (2,3,1), true, (358093/1000000)⟩⟩, ⟨.polynomial 42, [195, 5, 178], ⟨areaIndex (2,4,5), true, (141219/500000)⟩⟩, ⟨.polynomial 21, [176, 174, 5], ⟨areaIndex (4,1,6), true, (19793/62500)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (4,1,6), true, (19793/62500)⟩, ⟨areaIndex (2,4,5), true, (141219/500000)⟩, ⟨areaIndex (2,3,1), true, (358093/1000000)⟩, ⟨areaIndex (0,4,8), true, (45061/125000)⟩, ⟨areaIndex (0,4,5), true, (145449/500000)⟩, ⟨areaIndex (0,3,5), true, (14219/31250)⟩, ⟨areaIndex (1,6,7), true, (2042/15625)⟩, ⟨areaIndex (2,5,7), true, (48219/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 43, [24, 164], ⟨areaIndex (0,5,1), true, (113017/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [167, 13, 37, 218, 4, 190, 180], ⟨areaIndex (4,6,8), true, (134453/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [167, 189, 37, 219, 21, 185, 171], ⟨areaIndex (6,8,9), true, (68417/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [166, 180, 32, 214, 226, 201, 17], ⟨areaIndex (2,6,7), true, (98759/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [165, 15, 209, 39, 231, 6, 205], ⟨areaIndex (2,3,6), true, (125741/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [165, 18, 203, 0, 230, 10, 9], ⟨areaIndex (0,5,6), true, (56739/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [166, 19, 204, 1, 230, 33, 30], ⟨areaIndex (0,1,6), true, (35899/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [167, 20, 205, 2, 37, 33, 218], ⟨areaIndex (0,6,7), true, (129029/1000000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (0,6,7), true, (129029/1000000)⟩, ⟨areaIndex (0,1,6), true, (35899/200000)⟩, ⟨areaIndex (0,5,6), true, (56739/250000)⟩, ⟨areaIndex (2,3,6), true, (125741/1000000)⟩, ⟨areaIndex (2,6,7), true, (98759/1000000)⟩, ⟨areaIndex (6,8,9), true, (68417/500000)⟩, ⟨areaIndex (4,6,8), true, (134453/1000000)⟩, ⟨areaIndex (0,5,1), true, (113017/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [168, 21, 206, 3, 228, 33, 30], ⟨areaIndex (0,6,9), true, (5523/31250)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,5, true⟩, [169, 22, 207, 4, 166, 164], ⟨areaIndex (4,5,6), false, (542419/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [170, 23, 208, 5, 204, 198, 192], ⟨areaIndex (5,1,6), true, (48049/250000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,2, false⟩, [1, 181, 186, 191, 237, 236, 234], ⟨areaIndex (0,2,7), true, (29051/250000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [2, 182, 187, 192, 36, 11, 5], ⟨areaIndex (0,1,7), true, (82283/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,9, true⟩, [3, 183, 188, 193, 35, 221, 4], ⟨areaIndex (0,7,9), true, (14867/100000)⟩⟩, ⟨.polynomial 23, [231, 7, 201], ⟨areaIndex (0,3,1), true, (73099/200000)⟩⟩, ⟨.polynomial 44, [232, 7, 201], ⟨areaIndex (0,3,7), true, (315029/1000000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (0,3,7), true, (315029/1000000)⟩, ⟨areaIndex (0,3,1), true, (73099/200000)⟩, ⟨areaIndex (0,7,9), true, (14867/100000)⟩, ⟨areaIndex (0,1,7), true, (82283/500000)⟩, ⟨areaIndex (0,2,7), true, (29051/250000)⟩, ⟨areaIndex (5,1,6), true, (48049/250000)⟩, ⟨areaIndex (4,5,6), false, (542419/1000000)⟩, ⟨areaIndex (0,6,9), true, (5523/31250)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 24, [233, 7, 200], ⟨areaIndex (0,3,9), true, (22671/62500)⟩⟩, ⟨.polynomial 25, [228, 4, 194], ⟨areaIndex (0,4,1), true, (175283/500000)⟩⟩, ⟨.polynomial 26, [28, 223, 16], ⟨areaIndex (0,4,8), true, (361069/1000000)⟩⟩, ⟨.polynomial 27, [230, 5, 191], ⟨areaIndex (0,4,9), true, (33467/100000)⟩⟩, ⟨.polynomial 28, [14, 225, 29], ⟨areaIndex (0,5,8), true, (485599/1000000)⟩⟩, ⟨.polynomial 29, [14, 226, 32], ⟨areaIndex (0,1,8), true, (392887/1000000)⟩⟩, ⟨.polynomial 31, [227, 13, 19], ⟨areaIndex (0,8,9), true, (40657/100000)⟩⟩, ⟨.polynomial 32, [18, 37, 210], ⟨areaIndex (2,3,1), true, (358371/1000000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (2,3,1), true, (358371/1000000)⟩, ⟨areaIndex (0,8,9), true, (40657/100000)⟩, ⟨areaIndex (0,1,8), true, (392887/1000000)⟩, ⟨areaIndex (0,5,8), true, (485599/1000000)⟩, ⟨areaIndex (0,4,9), true, (33467/100000)⟩, ⟨areaIndex (0,4,8), true, (361069/1000000)⟩, ⟨areaIndex (0,4,1), true, (175283/500000)⟩, ⟨areaIndex (0,3,9), true, (22671/62500)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 33, [222, 215, 22], ⟨areaIndex (2,4,8), true, (320453/1000000)⟩⟩, ⟨.polynomial 45, [1, 214, 226, 215, 185], ⟨areaIndex (3,1,8), true, (110303/1000000)⟩⟩, ⟨.polynomial 34, [27, 231, 207, 247, 224, 5, 188], ⟨areaIndex (2,5,6), true, (129317/1000000)⟩⟩, ⟨.polynomial 4, [226, 232, 27, 248, 225, 5, 189], ⟨areaIndex (2,1,6), true, (140057/1000000)⟩⟩, ⟨.polynomial 6, [218, 233, 28, 243, 215, 9, 189], ⟨areaIndex (3,4,6), true, (136127/1000000)⟩⟩, ⟨.polynomial 35, [217, 234, 18, 244, 216, 8, 190], ⟨areaIndex (3,5,6), true, (34033/250000)⟩⟩, ⟨.polynomial 9, [217, 5, 215, 229, 4, 228, 190], ⟨areaIndex (1,6,8), true, (120503/1000000)⟩⟩, ⟨.polynomial 11, [257, 218, 229, 16, 254, 221, 189], ⟨areaIndex (0,4,6), true, (133947/1000000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (0,4,6), true, (133947/1000000)⟩, ⟨areaIndex (1,6,8), true, (120503/1000000)⟩, ⟨areaIndex (3,5,6), true, (34033/250000)⟩, ⟨areaIndex (3,4,6), true, (136127/1000000)⟩, ⟨areaIndex (2,1,6), true, (140057/1000000)⟩, ⟨areaIndex (2,5,6), true, (129317/1000000)⟩, ⟨areaIndex (3,1,8), true, (110303/1000000)⟩, ⟨areaIndex (2,4,8), true, (320453/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 36, [26, 6, 237, 220, 11, 219, 197], ⟨areaIndex (5,6,8), true, (83081/500000)⟩⟩, ⟨.polynomial 37, [27, 210, 203, 15, 25, 215, 158], ⟨areaIndex (0,5,7), true, (4221/40000)⟩⟩, ⟨.polynomial 38, [7, 211, 204, 233, 30, 216, 159], ⟨areaIndex (2,5,7), true, (24127/250000)⟩⟩, ⟨.polynomial 13, [223, 31, 229, 221, 11, 205, 194], ⟨areaIndex (1,6,7), true, (65477/500000)⟩⟩, ⟨.polynomial 39, [253, 30, 6], ⟨areaIndex (0,3,5), true, (57011/125000)⟩⟩, ⟨.polynomial 40, [248, 3, 217], ⟨areaIndex (0,4,5), true, (11661/40000)⟩⟩, ⟨.polynomial 18, [6, 243, 36], ⟨areaIndex (0,4,8), true, (1807/5000)⟩⟩, ⟨.polynomial 41, [34, 11, 226], ⟨areaIndex (2,3,1), true, (179399/500000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (2,3,1), true, (179399/500000)⟩, ⟨areaIndex (0,4,8), true, (1807/5000)⟩, ⟨areaIndex (0,4,5), true, (11661/40000)⟩, ⟨areaIndex (0,3,5), true, (57011/125000)⟩, ⟨areaIndex (1,6,7), true, (65477/500000)⟩, ⟨areaIndex (2,5,7), true, (24127/250000)⟩, ⟨areaIndex (0,5,7), true, (4221/40000)⟩, ⟨areaIndex (5,6,8), true, (83081/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 42, [237, 5, 220], ⟨areaIndex (2,4,5), true, (70627/250000)⟩⟩, ⟨.polynomial 21, [218, 216, 5], ⟨areaIndex (4,1,6), true, (158477/500000)⟩⟩, ⟨.polynomial 43, [24, 206], ⟨areaIndex (0,5,1), true, (114113/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [209, 13, 37, 260, 4, 232, 222], ⟨areaIndex (4,6,8), true, (67343/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [209, 231, 37, 261, 21, 227, 213], ⟨areaIndex (6,8,9), true, (27437/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [208, 222, 32, 256, 268, 243, 17], ⟨areaIndex (2,6,7), true, (98811/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [207, 15, 251, 39, 273, 6, 247], ⟨areaIndex (2,3,6), true, (31457/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [207, 18, 245, 0, 272, 10, 9], ⟨areaIndex (0,5,6), true, (45449/200000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (0,5,6), true, (45449/200000)⟩, ⟨areaIndex (2,3,6), true, (31457/250000)⟩, ⟨areaIndex (2,6,7), true, (98811/1000000)⟩, ⟨areaIndex (6,8,9), true, (27437/200000)⟩, ⟨areaIndex (4,6,8), true, (67343/500000)⟩, ⟨areaIndex (0,5,1), true, (114113/1000000)⟩, ⟨areaIndex (4,1,6), true, (158477/500000)⟩, ⟨areaIndex (2,4,5), true, (70627/250000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [208, 19, 246, 1, 272, 33, 30], ⟨areaIndex (0,1,6), true, (90251/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [209, 20, 247, 2, 37, 33, 260], ⟨areaIndex (0,6,7), true, (8067/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [210, 21, 248, 3, 270, 33, 30], ⟨areaIndex (0,6,9), true, (177083/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,5, true⟩, [211, 22, 249, 4, 208, 206], ⟨areaIndex (4,5,6), false, (67791/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [212, 23, 250, 5, 246, 240, 234], ⟨areaIndex (5,1,6), true, (192249/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,2, false⟩, [1, 223, 228, 233, 279, 278, 276], ⟨areaIndex (0,2,7), true, (7263/62500)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [2, 224, 229, 234, 36, 11, 5], ⟨areaIndex (0,1,7), true, (33209/200000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,9, true⟩, [3, 225, 230, 235, 35, 263, 4], ⟨areaIndex (0,7,9), true, (148861/1000000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (0,7,9), true, (148861/1000000)⟩, ⟨areaIndex (0,1,7), true, (33209/200000)⟩, ⟨areaIndex (0,2,7), true, (7263/62500)⟩, ⟨areaIndex (5,1,6), true, (192249/1000000)⟩, ⟨areaIndex (4,5,6), false, (67791/125000)⟩, ⟨areaIndex (0,6,9), true, (177083/1000000)⟩, ⟨areaIndex (0,6,7), true, (8067/62500)⟩, ⟨areaIndex (0,1,6), true, (90251/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 23, [273, 7, 243], ⟨areaIndex (0,3,1), true, (183251/500000)⟩⟩, ⟨.polynomial 44, [274, 7, 243], ⟨areaIndex (0,3,7), true, (4923/15625)⟩⟩, ⟨.polynomial 24, [275, 7, 242], ⟨areaIndex (0,3,9), true, (363083/1000000)⟩⟩, ⟨.polynomial 25, [270, 4, 236], ⟨areaIndex (0,4,1), true, (70409/200000)⟩⟩, ⟨.polynomial 26, [28, 265, 16], ⟨areaIndex (0,4,8), true, (361633/1000000)⟩⟩, ⟨.polynomial 27, [272, 5, 233], ⟨areaIndex (0,4,9), true, (334861/1000000)⟩⟩, ⟨.polynomial 28, [14, 267, 29], ⟨areaIndex (0,5,8), true, (486407/1000000)⟩⟩, ⟨.polynomial 31, [268, 12, 18], ⟨areaIndex (0,8,9), true, (101817/250000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (0,8,9), true, (101817/250000)⟩, ⟨areaIndex (0,5,8), true, (486407/1000000)⟩, ⟨areaIndex (0,4,9), true, (334861/1000000)⟩, ⟨areaIndex (0,4,8), true, (361633/1000000)⟩, ⟨areaIndex (0,4,1), true, (70409/200000)⟩, ⟨areaIndex (0,3,9), true, (363083/1000000)⟩, ⟨areaIndex (0,3,7), true, (4923/15625)⟩, ⟨areaIndex (0,3,1), true, (183251/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 32, [17, 36, 251], ⟨areaIndex (2,3,1), true, (71777/200000)⟩⟩, ⟨.polynomial 33, [263, 256, 21], ⟨areaIndex (2,4,8), true, (160343/500000)⟩⟩, ⟨.polynomial 45, [1, 255, 267, 256, 226], ⟨areaIndex (3,1,8), true, (13797/125000)⟩⟩, ⟨.polynomial 34, [26, 272, 248, 288, 265, 4, 229], ⟨areaIndex (2,5,6), true, (5177/40000)⟩⟩, ⟨.polynomial 6, [258, 273, 26, 283, 255, 7, 229], ⟨areaIndex (3,4,6), true, (136229/1000000)⟩⟩, ⟨.polynomial 35, [257, 274, 16, 284, 256, 6, 230], ⟨areaIndex (3,5,6), true, (68119/500000)⟩⟩, ⟨.polynomial 9, [257, 4, 255, 269, 3, 268, 230], ⟨areaIndex (1,6,8), true, (60273/500000)⟩⟩, ⟨.polynomial 46, [261, 294, 11, 24, 14, 269, 238], ⟨areaIndex (2,1,6), true, (35103/250000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (2,1,6), true, (35103/250000)⟩, ⟨areaIndex (1,6,8), true, (60273/500000)⟩, ⟨areaIndex (3,5,6), true, (68119/500000)⟩, ⟨areaIndex (3,4,6), true, (136229/1000000)⟩, ⟨areaIndex (2,5,6), true, (5177/40000)⟩, ⟨areaIndex (3,1,8), true, (13797/125000)⟩, ⟨areaIndex (2,4,8), true, (160343/500000)⟩, ⟨areaIndex (2,3,1), true, (71777/200000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 11, [298, 259, 270, 15, 295, 262, 230], ⟨areaIndex (0,4,6), true, (134089/1000000)⟩⟩, ⟨.polynomial 36, [25, 6, 278, 261, 10, 260, 238], ⟨areaIndex (5,6,8), true, (166349/1000000)⟩⟩, ⟨.polynomial 37, [26, 251, 244, 14, 24, 256, 199], ⟨areaIndex (0,5,7), true, (52891/500000)⟩⟩, ⟨.polynomial 38, [7, 252, 245, 274, 29, 257, 200], ⟨areaIndex (2,5,7), true, (96533/1000000)⟩⟩, ⟨.polynomial 13, [264, 30, 270, 262, 11, 246, 235], ⟨areaIndex (1,6,7), true, (65523/500000)⟩⟩, ⟨.polynomial 39, [294, 29, 7], ⟨areaIndex (0,3,5), true, (456483/1000000)⟩⟩, ⟨.polynomial 40, [289, 3, 258], ⟨areaIndex (0,4,5), true, (145891/500000)⟩⟩, ⟨.polynomial 18, [6, 284, 35], ⟨areaIndex (0,4,8), true, (14471/40000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (0,4,8), true, (14471/40000)⟩, ⟨areaIndex (0,4,5), true, (145891/500000)⟩, ⟨areaIndex (0,3,5), true, (456483/1000000)⟩, ⟨areaIndex (1,6,7), true, (65523/500000)⟩, ⟨areaIndex (2,5,7), true, (96533/1000000)⟩, ⟨areaIndex (0,5,7), true, (52891/500000)⟩, ⟨areaIndex (5,6,8), true, (166349/1000000)⟩, ⟨areaIndex (0,4,6), true, (134089/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 41, [33, 8, 267], ⟨areaIndex (2,3,1), true, (8981/25000)⟩⟩, ⟨.polynomial 42, [278, 5, 261], ⟨areaIndex (2,4,5), true, (282533/1000000)⟩⟩, ⟨.polynomial 21, [259, 257, 5], ⟨areaIndex (4,1,6), true, (158523/500000)⟩⟩, ⟨.polynomial 43, [23, 247], ⟨areaIndex (0,5,1), true, (22919/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [250, 14, 36, 301, 4, 273, 263], ⟨areaIndex (4,6,8), true, (134777/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [250, 272, 36, 302, 21, 268, 254], ⟨areaIndex (6,8,9), true, (137283/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [249, 263, 31, 297, 309, 284, 14], ⟨areaIndex (2,6,7), true, (19771/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [248, 16, 292, 38, 314, 6, 288], ⟨areaIndex (2,3,6), true, (62941/500000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (2,3,6), true, (62941/500000)⟩, ⟨areaIndex (2,6,7), true, (19771/200000)⟩, ⟨areaIndex (6,8,9), true, (137283/1000000)⟩, ⟨areaIndex (4,6,8), true, (134777/1000000)⟩, ⟨areaIndex (0,5,1), true, (22919/200000)⟩, ⟨areaIndex (4,1,6), true, (158523/500000)⟩, ⟨areaIndex (2,4,5), true, (282533/1000000)⟩, ⟨areaIndex (2,3,1), true, (8981/25000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [248, 19, 286, 0, 313, 10, 9], ⟨areaIndex (0,5,6), true, (227361/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [249, 20, 287, 1, 313, 32, 29], ⟨areaIndex (0,1,6), true, (45237/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [250, 21, 288, 2, 36, 32, 301], ⟨areaIndex (0,6,7), true, (64541/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [251, 22, 289, 3, 311, 32, 29], ⟨areaIndex (0,6,9), true, (44297/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,5, true⟩, [252, 23, 290, 4, 249, 247], ⟨areaIndex (4,5,6), false, (8473/15625)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [253, 24, 291, 5, 287, 281, 275], ⟨areaIndex (5,1,6), true, (192269/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,2, false⟩, [1, 264, 269, 274, 320, 319, 317], ⟨areaIndex (0,2,7), true, (116211/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [2, 265, 270, 275, 35, 11, 5], ⟨areaIndex (0,1,7), true, (166697/1000000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (0,1,7), true, (166697/1000000)⟩, ⟨areaIndex (0,2,7), true, (116211/1000000)⟩, ⟨areaIndex (5,1,6), true, (192269/1000000)⟩, ⟨areaIndex (4,5,6), false, (8473/15625)⟩, ⟨areaIndex (0,6,9), true, (44297/250000)⟩, ⟨areaIndex (0,6,7), true, (64541/500000)⟩, ⟨areaIndex (0,1,6), true, (45237/250000)⟩, ⟨areaIndex (0,5,6), true, (227361/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 0,9, true⟩, [3, 266, 271, 276, 34, 304, 4], ⟨areaIndex (0,7,9), true, (148917/1000000)⟩⟩, ⟨.polynomial 23, [314, 7, 284], ⟨areaIndex (0,3,1), true, (91737/250000)⟩⟩, ⟨.polynomial 44, [315, 7, 284], ⟨areaIndex (0,3,7), true, (157541/500000)⟩⟩, ⟨.polynomial 24, [316, 7, 283], ⟨areaIndex (0,3,9), true, (90797/250000)⟩⟩, ⟨.polynomial 25, [311, 4, 277], ⟨areaIndex (0,4,1), true, (352697/1000000)⟩⟩, ⟨.polynomial 26, [28, 306, 16], ⟨areaIndex (0,4,8), true, (180933/500000)⟩⟩, ⟨.polynomial 27, [313, 5, 274], ⟨areaIndex (0,4,9), true, (334917/1000000)⟩⟩, ⟨.polynomial 28, [14, 308, 29], ⟨areaIndex (0,5,8), true, (48671/100000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (0,5,8), true, (48671/100000)⟩, ⟨areaIndex (0,4,9), true, (334917/1000000)⟩, ⟨areaIndex (0,4,8), true, (180933/500000)⟩, ⟨areaIndex (0,4,1), true, (352697/1000000)⟩, ⟨areaIndex (0,3,9), true, (90797/250000)⟩, ⟨areaIndex (0,3,7), true, (157541/500000)⟩, ⟨areaIndex (0,3,1), true, (91737/250000)⟩, ⟨areaIndex (0,7,9), true, (148917/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 31, [309, 12, 18], ⟨areaIndex (0,8,9), true, (407471/1000000)⟩⟩, ⟨.polynomial 32, [17, 33, 292], ⟨areaIndex (2,3,1), true, (179647/500000)⟩⟩, ⟨.polynomial 33, [304, 297, 21], ⟨areaIndex (2,4,8), true, (320777/1000000)⟩⟩, ⟨.polynomial 45, [1, 296, 308, 297, 267], ⟨areaIndex (3,1,8), true, (110433/1000000)⟩⟩, ⟨.polynomial 34, [26, 313, 289, 329, 306, 4, 270], ⟨areaIndex (2,5,6), true, (64733/500000)⟩⟩, ⟨.polynomial 6, [299, 314, 26, 324, 296, 7, 270], ⟨areaIndex (3,4,6), true, (13627/100000)⟩⟩, ⟨.polynomial 35, [298, 315, 16, 325, 297, 6, 271], ⟨areaIndex (3,5,6), true, (68139/500000)⟩⟩, ⟨.polynomial 9, [298, 4, 296, 310, 3, 309, 271], ⟨areaIndex (1,6,8), true, (120567/1000000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (1,6,8), true, (120567/1000000)⟩, ⟨areaIndex (3,5,6), true, (68139/500000)⟩, ⟨areaIndex (3,4,6), true, (13627/100000)⟩, ⟨areaIndex (2,5,6), true, (64733/500000)⟩, ⟨areaIndex (3,1,8), true, (110433/1000000)⟩, ⟨areaIndex (2,4,8), true, (320777/1000000)⟩, ⟨areaIndex (2,3,1), true, (179647/500000)⟩, ⟨areaIndex (0,8,9), true, (407471/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 46, [302, 335, 11, 24, 14, 310, 279], ⟨areaIndex (2,1,6), true, (70291/500000)⟩⟩, ⟨.polynomial 11, [339, 300, 311, 15, 336, 303, 271], ⟨areaIndex (0,4,6), true, (16769/125000)⟩⟩, ⟨.polynomial 36, [25, 6, 319, 302, 10, 301, 279], ⟨areaIndex (5,6,8), true, (166431/1000000)⟩⟩, ⟨.polynomial 37, [26, 292, 285, 14, 24, 297, 240], ⟨areaIndex (0,5,7), true, (26473/250000)⟩⟩, ⟨.polynomial 38, [7, 293, 286, 315, 29, 298, 241], ⟨areaIndex (2,5,7), true, (96547/1000000)⟩⟩, ⟨.polynomial 13, [305, 30, 311, 303, 11, 287, 276], ⟨areaIndex (1,6,7), true, (65561/500000)⟩⟩, ⟨.polynomial 39, [335, 29, 7], ⟨areaIndex (0,3,5), true, (456639/1000000)⟩⟩, ⟨.polynomial 40, [330, 3, 299], ⟨areaIndex (0,4,5), true, (72973/250000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (0,4,5), true, (72973/250000)⟩, ⟨areaIndex (0,3,5), true, (456639/1000000)⟩, ⟨areaIndex (1,6,7), true, (65561/500000)⟩, ⟨areaIndex (2,5,7), true, (96547/1000000)⟩, ⟨areaIndex (0,5,7), true, (26473/250000)⟩, ⟨areaIndex (5,6,8), true, (166431/1000000)⟩, ⟨areaIndex (0,4,6), true, (16769/125000)⟩, ⟨areaIndex (2,1,6), true, (70291/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 18, [6, 325, 35], ⟨areaIndex (0,4,8), true, (361929/1000000)⟩⟩, ⟨.polynomial 41, [33, 8, 308], ⟨areaIndex (2,3,1), true, (44933/125000)⟩⟩, ⟨.polynomial 42, [319, 5, 302], ⟨areaIndex (2,4,5), true, (282547/1000000)⟩⟩, ⟨.polynomial 21, [300, 298, 5], ⟨areaIndex (4,1,6), true, (158561/500000)⟩⟩, ⟨.polynomial 43, [23, 288], ⟨areaIndex (0,5,1), true, (114807/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [291, 14, 36, 342, 4, 314, 304], ⟨areaIndex (4,6,8), true, (134813/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [291, 313, 36, 343, 21, 309, 295], ⟨areaIndex (6,8,9), true, (4291/31250)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [290, 304, 31, 338, 350, 325, 14], ⟨areaIndex (2,6,7), true, (24719/250000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (2,6,7), true, (24719/250000)⟩, ⟨areaIndex (6,8,9), true, (4291/31250)⟩, ⟨areaIndex (4,6,8), true, (134813/1000000)⟩, ⟨areaIndex (0,5,1), true, (114807/1000000)⟩, ⟨areaIndex (4,1,6), true, (158561/500000)⟩, ⟨areaIndex (2,4,5), true, (282547/1000000)⟩, ⟨areaIndex (2,3,1), true, (44933/125000)⟩, ⟨areaIndex (0,4,8), true, (361929/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [289, 16, 333, 38, 355, 6, 329], ⟨areaIndex (2,3,6), true, (12591/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [289, 19, 327, 0, 354, 10, 9], ⟨areaIndex (0,5,6), true, (227409/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [290, 20, 328, 1, 354, 32, 29], ⟨areaIndex (0,1,6), true, (90573/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [291, 21, 329, 2, 36, 32, 342], ⟨areaIndex (0,6,7), true, (64543/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [292, 22, 330, 3, 352, 32, 29], ⟨areaIndex (0,6,9), true, (22153/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,5, true⟩, [293, 23, 331, 4, 290, 288], ⟨areaIndex (4,5,6), false, (271121/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [294, 24, 332, 5, 328, 322, 316], ⟨areaIndex (5,1,6), true, (192277/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,2, false⟩, [1, 305, 310, 315, 361, 360, 358], ⟨areaIndex (0,2,7), true, (29053/250000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (0,2,7), true, (29053/250000)⟩, ⟨areaIndex (5,1,6), true, (192277/1000000)⟩, ⟨areaIndex (4,5,6), false, (271121/500000)⟩, ⟨areaIndex (0,6,9), true, (22153/125000)⟩, ⟨areaIndex (0,6,7), true, (64543/500000)⟩, ⟨areaIndex (0,1,6), true, (90573/500000)⟩, ⟨areaIndex (0,5,6), true, (227409/1000000)⟩, ⟨areaIndex (2,3,6), true, (12591/100000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [2, 306, 311, 316, 35, 11, 5], ⟨areaIndex (0,1,7), true, (33397/200000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,9, true⟩, [3, 307, 312, 317, 34, 345, 4], ⟨areaIndex (0,7,9), true, (18617/125000)⟩⟩, ⟨.polynomial 23, [355, 7, 325], ⟨areaIndex (0,3,1), true, (183573/500000)⟩⟩, ⟨.polynomial 44, [356, 7, 325], ⟨areaIndex (0,3,7), true, (157543/500000)⟩⟩, ⟨.polynomial 24, [357, 7, 324], ⟨areaIndex (0,3,9), true, (45403/125000)⟩⟩, ⟨.polynomial 25, [352, 4, 318], ⟨areaIndex (0,4,1), true, (70597/200000)⟩⟩, ⟨.polynomial 26, [28, 347, 16], ⟨areaIndex (0,4,8), true, (72393/200000)⟩⟩, ⟨.polynomial 27, [354, 5, 315], ⟨areaIndex (0,4,9), true, (41867/125000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (0,4,9), true, (41867/125000)⟩, ⟨areaIndex (0,4,8), true, (72393/200000)⟩, ⟨areaIndex (0,4,1), true, (70597/200000)⟩, ⟨areaIndex (0,3,9), true, (45403/125000)⟩, ⟨areaIndex (0,3,7), true, (157543/500000)⟩, ⟨areaIndex (0,3,1), true, (183573/500000)⟩, ⟨areaIndex (0,7,9), true, (18617/125000)⟩, ⟨areaIndex (0,1,7), true, (33397/200000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 28, [14, 349, 29], ⟨areaIndex (0,5,8), true, (12171/25000)⟩⟩, ⟨.polynomial 31, [350, 12, 18], ⟨areaIndex (0,8,9), true, (25471/62500)⟩⟩, ⟨.polynomial 32, [17, 33, 333], ⟨areaIndex (2,3,1), true, (89873/250000)⟩⟩, ⟨.polynomial 33, [345, 338, 21], ⟨areaIndex (2,4,8), true, (320813/1000000)⟩⟩, ⟨.polynomial 45, [1, 337, 349, 338, 308], ⟨areaIndex (3,1,8), true, (110461/1000000)⟩⟩, ⟨.polynomial 34, [26, 354, 330, 370, 347, 4, 311], ⟨areaIndex (2,5,6), true, (32371/250000)⟩⟩, ⟨.polynomial 6, [340, 355, 26, 365, 337, 7, 311], ⟨areaIndex (3,4,6), true, (136291/1000000)⟩⟩, ⟨.polynomial 35, [339, 356, 16, 366, 338, 6, 312], ⟨areaIndex (3,5,6), true, (27259/200000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (3,5,6), true, (27259/200000)⟩, ⟨areaIndex (3,4,6), true, (136291/1000000)⟩, ⟨areaIndex (2,5,6), true, (32371/250000)⟩, ⟨areaIndex (3,1,8), true, (110461/1000000)⟩, ⟨areaIndex (2,4,8), true, (320813/1000000)⟩, ⟨areaIndex (2,3,1), true, (89873/250000)⟩, ⟨areaIndex (0,8,9), true, (25471/62500)⟩, ⟨areaIndex (0,5,8), true, (12171/25000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 9, [339, 4, 337, 351, 3, 350, 312], ⟨areaIndex (1,6,8), true, (1884/15625)⟩⟩, ⟨.polynomial 46, [343, 376, 11, 24, 14, 351, 320], ⟨areaIndex (2,1,6), true, (140659/1000000)⟩⟩, ⟨.polynomial 11, [380, 341, 352, 15, 377, 344, 312], ⟨areaIndex (0,4,6), true, (6709/50000)⟩⟩, ⟨.polynomial 36, [25, 6, 360, 343, 10, 342, 320], ⟨areaIndex (5,6,8), true, (166467/1000000)⟩⟩, ⟨.polynomial 37, [26, 333, 326, 14, 24, 338, 281], ⟨areaIndex (0,5,7), true, (5297/50000)⟩⟩, ⟨.polynomial 38, [7, 334, 327, 356, 29, 339, 282], ⟨areaIndex (2,5,7), true, (48277/500000)⟩⟩, ⟨.polynomial 13, [346, 30, 352, 344, 11, 328, 317], ⟨areaIndex (1,6,7), true, (65579/500000)⟩⟩, ⟨.polynomial 39, [376, 29, 7], ⟨areaIndex (0,3,5), true, (7136/15625)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (0,3,5), true, (7136/15625)⟩, ⟨areaIndex (1,6,7), true, (65579/500000)⟩, ⟨areaIndex (2,5,7), true, (48277/500000)⟩, ⟨areaIndex (0,5,7), true, (5297/50000)⟩, ⟨areaIndex (5,6,8), true, (166467/1000000)⟩, ⟨areaIndex (0,4,6), true, (6709/50000)⟩, ⟨areaIndex (2,1,6), true, (140659/1000000)⟩, ⟨areaIndex (1,6,8), true, (1884/15625)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 40, [371, 3, 340], ⟨areaIndex (0,4,5), true, (14597/50000)⟩⟩, ⟨.polynomial 18, [6, 366, 35], ⟨areaIndex (0,4,8), true, (361993/1000000)⟩⟩, ⟨.polynomial 41, [33, 8, 349], ⟨areaIndex (2,3,1), true, (359569/1000000)⟩⟩, ⟨.polynomial 42, [360, 5, 343], ⟨areaIndex (2,4,5), true, (141277/500000)⟩⟩, ⟨.polynomial 21, [341, 339, 5], ⟨areaIndex (4,1,6), true, (158579/500000)⟩⟩, ⟨.polynomial 43, [23, 329], ⟨areaIndex (0,5,1), true, (114901/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [332, 14, 36, 383, 4, 355, 345], ⟨areaIndex (4,6,8), true, (33707/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [332, 354, 36, 384, 21, 350, 336], ⟨areaIndex (6,8,9), true, (137321/1000000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (6,8,9), true, (137321/1000000)⟩, ⟨areaIndex (4,6,8), true, (33707/250000)⟩, ⟨areaIndex (0,5,1), true, (114901/1000000)⟩, ⟨areaIndex (4,1,6), true, (158579/500000)⟩, ⟨areaIndex (2,4,5), true, (141277/500000)⟩, ⟨areaIndex (2,3,1), true, (359569/1000000)⟩, ⟨areaIndex (0,4,8), true, (361993/1000000)⟩, ⟨areaIndex (0,4,5), true, (14597/50000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [331, 345, 31, 379, 391, 366, 14], ⟨areaIndex (2,6,7), true, (49443/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [330, 16, 374, 38, 396, 6, 370], ⟨areaIndex (2,3,6), true, (125923/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [330, 19, 368, 0, 395, 10, 9], ⟨areaIndex (0,5,6), true, (22743/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [331, 20, 369, 1, 395, 32, 29], ⟨areaIndex (0,1,6), true, (90617/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [332, 21, 370, 2, 36, 32, 383], ⟨areaIndex (0,6,7), true, (129087/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [333, 22, 371, 3, 393, 32, 29], ⟨areaIndex (0,6,9), true, (177237/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,5, true⟩, [334, 23, 372, 4, 331, 329], ⟨areaIndex (4,5,6), false, (542229/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [335, 24, 373, 5, 369, 363, 357], ⟨areaIndex (5,1,6), true, (192281/1000000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (5,1,6), true, (192281/1000000)⟩, ⟨areaIndex (4,5,6), false, (542229/1000000)⟩, ⟨areaIndex (0,6,9), true, (177237/1000000)⟩, ⟨areaIndex (0,6,7), true, (129087/1000000)⟩, ⟨areaIndex (0,1,6), true, (90617/500000)⟩, ⟨areaIndex (0,5,6), true, (22743/100000)⟩, ⟨areaIndex (2,3,6), true, (125923/1000000)⟩, ⟨areaIndex (2,6,7), true, (49443/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [1, 346, 351, 356, 34, 10, 4], ⟨areaIndex (0,1,7), true, (20889/125000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,9, true⟩, [2, 347, 352, 357, 33, 385, 3], ⟨areaIndex (0,7,9), true, (148943/1000000)⟩⟩, ⟨.polynomial 23, [395, 6, 365], ⟨areaIndex (0,3,1), true, (183617/500000)⟩⟩, ⟨.polynomial 44, [396, 6, 365], ⟨areaIndex (0,3,7), true, (315087/1000000)⟩⟩, ⟨.polynomial 24, [397, 6, 364], ⟨areaIndex (0,3,9), true, (363237/1000000)⟩⟩, ⟨.polynomial 25, [392, 4, 358], ⟨areaIndex (0,4,1), true, (44139/125000)⟩⟩, ⟨.polynomial 26, [27, 387, 15], ⟨areaIndex (0,4,8), true, (45251/125000)⟩⟩, ⟨.polynomial 27, [394, 5, 355], ⟨areaIndex (0,4,9), true, (334943/1000000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (0,4,9), true, (334943/1000000)⟩, ⟨areaIndex (0,4,8), true, (45251/125000)⟩, ⟨areaIndex (0,4,1), true, (44139/125000)⟩, ⟨areaIndex (0,3,9), true, (363237/1000000)⟩, ⟨areaIndex (0,3,7), true, (315087/1000000)⟩, ⟨areaIndex (0,3,1), true, (183617/500000)⟩, ⟨areaIndex (0,7,9), true, (148943/1000000)⟩, ⟨areaIndex (0,1,7), true, (20889/125000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 28, [13, 389, 28], ⟨areaIndex (0,5,8), true, (486897/1000000)⟩⟩, ⟨.polynomial 31, [390, 11, 17], ⟨areaIndex (0,8,9), true, (203779/500000)⟩⟩, ⟨.polynomial 32, [16, 32, 373], ⟨areaIndex (2,3,1), true, (179791/500000)⟩⟩, ⟨.polynomial 33, [385, 378, 20], ⟨areaIndex (2,4,8), true, (80207/250000)⟩⟩, ⟨.polynomial 45, [1, 377, 389, 378, 348], ⟨areaIndex (3,1,8), true, (55237/500000)⟩⟩, ⟨.polynomial 34, [25, 394, 370, 410, 387, 4, 351], ⟨areaIndex (2,5,6), true, (32373/250000)⟩⟩, ⟨.polynomial 6, [380, 395, 25, 405, 377, 7, 351], ⟨areaIndex (3,4,6), true, (136301/1000000)⟩⟩, ⟨.polynomial 35, [379, 396, 15, 406, 378, 6, 352], ⟨areaIndex (3,5,6), true, (68151/500000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (3,5,6), true, (68151/500000)⟩, ⟨areaIndex (3,4,6), true, (136301/1000000)⟩, ⟨areaIndex (2,5,6), true, (32373/250000)⟩, ⟨areaIndex (3,1,8), true, (55237/500000)⟩, ⟨areaIndex (2,4,8), true, (80207/250000)⟩, ⟨areaIndex (2,3,1), true, (179791/500000)⟩, ⟨areaIndex (0,8,9), true, (203779/500000)⟩, ⟨areaIndex (0,5,8), true, (486897/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 9, [379, 4, 377, 391, 3, 390, 352], ⟨areaIndex (1,6,8), true, (6029/50000)⟩⟩, ⟨.polynomial 46, [383, 416, 11, 23, 14, 391, 360], ⟨areaIndex (2,1,6), true, (140693/1000000)⟩⟩, ⟨.polynomial 11, [420, 381, 392, 15, 417, 384, 352], ⟨areaIndex (0,4,6), true, (134193/1000000)⟩⟩, ⟨.polynomial 36, [24, 6, 400, 383, 10, 382, 360], ⟨areaIndex (5,6,8), true, (166483/1000000)⟩⟩, ⟨.polynomial 37, [25, 373, 366, 14, 23, 378, 321], ⟨areaIndex (0,5,7), true, (105961/1000000)⟩⟩, ⟨.polynomial 38, [7, 374, 367, 396, 28, 379, 322], ⟨areaIndex (2,5,7), true, (96557/1000000)⟩⟩, ⟨.polynomial 13, [386, 29, 392, 384, 11, 368, 357], ⟨areaIndex (1,6,7), true, (5247/40000)⟩⟩, ⟨.polynomial 39, [416, 28, 7], ⟨areaIndex (0,3,5), true, (114183/250000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (0,3,5), true, (114183/250000)⟩, ⟨areaIndex (1,6,7), true, (5247/40000)⟩, ⟨areaIndex (2,5,7), true, (96557/1000000)⟩, ⟨areaIndex (0,5,7), true, (105961/1000000)⟩, ⟨areaIndex (5,6,8), true, (166483/1000000)⟩, ⟨areaIndex (0,4,6), true, (134193/1000000)⟩, ⟨areaIndex (2,1,6), true, (140693/1000000)⟩, ⟨areaIndex (1,6,8), true, (6029/50000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 40, [411, 3, 380], ⟨areaIndex (0,4,5), true, (291961/1000000)⟩⟩, ⟨.polynomial 18, [6, 406, 34], ⟨areaIndex (0,4,8), true, (362021/1000000)⟩⟩, ⟨.polynomial 41, [32, 8, 389], ⟨areaIndex (2,3,1), true, (5619/15625)⟩⟩, ⟨.polynomial 42, [400, 5, 383], ⟨areaIndex (2,4,5), true, (282557/1000000)⟩⟩, ⟨.polynomial 21, [381, 379, 5], ⟨areaIndex (4,1,6), true, (12687/40000)⟩⟩, ⟨.polynomial 43, [23, 369], ⟨areaIndex (0,5,1), true, (57471/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [372, 14, 35, 423, 4, 395, 385], ⟨areaIndex (4,6,8), true, (67417/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [372, 394, 35, 424, 21, 390, 376], ⟨areaIndex (6,8,9), true, (34331/250000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (6,8,9), true, (34331/250000)⟩, ⟨areaIndex (4,6,8), true, (67417/500000)⟩, ⟨areaIndex (0,5,1), true, (57471/500000)⟩, ⟨areaIndex (4,1,6), true, (12687/40000)⟩, ⟨areaIndex (2,4,5), true, (282557/1000000)⟩, ⟨areaIndex (2,3,1), true, (5619/15625)⟩, ⟨areaIndex (0,4,8), true, (362021/1000000)⟩, ⟨areaIndex (0,4,5), true, (291961/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [371, 385, 31, 419, 431, 406, 14], ⟨areaIndex (2,6,7), true, (9889/100000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [370, 16, 414, 37, 436, 6, 410], ⟨areaIndex (2,3,6), true, (125929/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [370, 19, 408, 0, 435, 10, 9], ⟨areaIndex (0,5,6), true, (227439/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [371, 20, 409, 1, 435, 32, 29], ⟨areaIndex (0,1,6), true, (181273/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [372, 21, 410, 2, 76, 32, 423], ⟨areaIndex (0,6,7), true, (2017/15625)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [373, 22, 411, 3, 433, 32, 29], ⟨areaIndex (0,6,9), true, (177243/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,5, true⟩, [374, 23, 412, 4, 371, 369], ⟨areaIndex (4,5,6), false, (542223/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [0, 385, 390, 395, 33, 9, 3], ⟨areaIndex (0,1,7), true, (2612/15625)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (0,1,7), true, (2612/15625)⟩, ⟨areaIndex (4,5,6), false, (542223/1000000)⟩, ⟨areaIndex (0,6,9), true, (177243/1000000)⟩, ⟨areaIndex (0,6,7), true, (2017/15625)⟩, ⟨areaIndex (0,1,6), true, (181273/1000000)⟩, ⟨areaIndex (0,5,6), true, (227439/1000000)⟩, ⟨areaIndex (2,3,6), true, (125929/1000000)⟩, ⟨areaIndex (2,6,7), true, (9889/100000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 23, [433, 4, 403], ⟨areaIndex (0,3,1), true, (367273/1000000)⟩⟩, ⟨.polynomial 25, [428, 1, 394], ⟨areaIndex (0,4,1), true, (22073/62500)⟩⟩, ⟨.polynomial 26, [23, 423, 11], ⟨areaIndex (0,4,8), true, (362027/1000000)⟩⟩, ⟨.polynomial 28, [8, 424, 23], ⟨areaIndex (0,5,8), true, (243461/500000)⟩⟩, ⟨.polynomial 30, [7, 425, 388], ⟨areaIndex (0,7,8), true, (19693/62500)⟩⟩, ⟨.polynomial 31, [426, 7, 13], ⟨areaIndex (0,8,9), true, (407567/1000000)⟩⟩, ⟨.polynomial 32, [12, 28, 409], ⟨areaIndex (2,3,1), true, (179811/500000)⟩⟩, ⟨.polynomial 47, [13, 14, 409], ⟨areaIndex (2,3,7), true, (317819/1000000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (2,3,7), true, (317819/1000000)⟩, ⟨areaIndex (2,3,1), true, (179811/500000)⟩, ⟨areaIndex (0,8,9), true, (407567/1000000)⟩, ⟨areaIndex (0,7,8), true, (19693/62500)⟩, ⟨areaIndex (0,5,8), true, (243461/500000)⟩, ⟨areaIndex (0,4,8), true, (362027/1000000)⟩, ⟨areaIndex (0,4,1), true, (22073/62500)⟩, ⟨areaIndex (0,3,1), true, (367273/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 33, [422, 415, 17], ⟨areaIndex (2,4,8), true, (160417/500000)⟩⟩, ⟨.polynomial 45, [2, 414, 426, 415, 385], ⟨areaIndex (3,1,8), true, (1381/12500)⟩⟩, ⟨.polynomial 34, [22, 431, 407, 447, 424, 6, 388], ⟨areaIndex (2,5,6), true, (25899/200000)⟩⟩, ⟨.polynomial 6, [417, 432, 22, 442, 414, 8, 388], ⟨areaIndex (3,4,6), true, (27261/200000)⟩⟩, ⟨.polynomial 9, [415, 3, 413, 427, 2, 426, 388], ⟨areaIndex (1,6,8), true, (60291/500000)⟩⟩, ⟨.polynomial 46, [419, 452, 11, 19, 12, 427, 396], ⟨areaIndex (2,1,6), true, (140709/1000000)⟩⟩, ⟨.polynomial 11, [456, 417, 428, 13, 453, 420, 388], ⟨areaIndex (0,4,6), true, (67099/500000)⟩⟩, ⟨.polynomial 38, [4, 408, 401, 430, 22, 413, 356], ⟨areaIndex (2,5,7), true, (48279/500000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (2,5,7), true, (48279/500000)⟩, ⟨areaIndex (0,4,6), true, (67099/500000)⟩, ⟨areaIndex (2,1,6), true, (140709/1000000)⟩, ⟨areaIndex (1,6,8), true, (60291/500000)⟩, ⟨areaIndex (3,4,6), true, (27261/200000)⟩, ⟨areaIndex (2,5,6), true, (25899/200000)⟩, ⟨areaIndex (3,1,8), true, (1381/12500)⟩, ⟨areaIndex (2,4,8), true, (160417/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 18, [1, 437, 25], ⟨areaIndex (0,4,8), true, (22627/62500)⟩⟩, ⟨.polynomial 19, [23, 431, 5], ⟨areaIndex (2,3,4), true, (177617/500000)⟩⟩, ⟨.polynomial 41, [24, 4, 421], ⟨areaIndex (2,3,1), true, (179819/500000)⟩⟩, ⟨.polynomial 43, [17, 399], ⟨areaIndex (0,5,1), true, (1437/12500)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [397, 7, 441, 24, 463, 1, 437], ⟨areaIndex (2,3,6), true, (125931/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [397, 9, 435, 0, 461, 20, 19], ⟨areaIndex (0,1,6), true, (18129/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,5, true⟩, [398, 10, 436, 1, 395, 393], ⟨areaIndex (4,5,6), false, (27111/50000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [0, 409, 414, 419, 21, 3, 1], ⟨areaIndex (0,1,7), true, (167193/1000000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (0,1,7), true, (167193/1000000)⟩, ⟨areaIndex (4,5,6), false, (27111/50000)⟩, ⟨areaIndex (0,1,6), true, (18129/100000)⟩, ⟨areaIndex (2,3,6), true, (125931/1000000)⟩, ⟨areaIndex (0,5,1), true, (1437/12500)⟩, ⟨areaIndex (2,3,1), true, (179819/500000)⟩, ⟨areaIndex (2,3,4), true, (177617/500000)⟩, ⟨areaIndex (0,4,8), true, (22627/62500)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-367273/1000000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-22627/62500),[])]
def factor2 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-407567/1000000),[])]
def factor3 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-177617/500000),[])]
def factor4 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-179819/500000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-160417/500000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-125931/1000000),[])]
def factor10 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-18129/100000),[])]
def factor11 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-25899/200000),[])]
def factor13 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-317819/1000000),[])]
def factor14 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-167193/1000000),[])]
def factor15 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-48279/500000),[])]
def factor16 : Polynomial := [(1,[6, 9]), (-1,[6]), (-1,[4, 9]), (-1,[7, 8]), (1,[4, 7]), (1,[8]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor18 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor19 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-19693/62500),[])]
def factor20 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[5]),(-1,[3])]
def factor22 : Polynomial := [(1,[2]), (-1,[6]), ((-23343/110000),[])]
def factor23 : Polynomial := [(1,[9]), (-1,[7]), ((-62/251),[])]
def factor24 : Polynomial := [(1,[4]),(-1,[3])]
def factor25 : Polynomial := [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), ((721/1000),[]), (1,[3, 6])]
def factor26 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor31 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state48, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨areaIndex (0,3,1), true, (367273/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((367273/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,8), true, (22627/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((22627/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,8,9), true, (407567/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((407567/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,4), true, (177617/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((177617/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,1), true, (179819/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((179819/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,4,8), true, (160417/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((160417/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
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
  · have he := hb (⟨areaIndex (4,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,6), true, (125931/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((125931/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,6), true, (18129/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((18129/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,1,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,6), true, (25899/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((25899/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,7), true, (317819/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((317819/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,7), true, (167193/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((167193/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,7), true, (48279/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((48279/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,6,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,6,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,7,8), true, (19693/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((19693/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,4,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := (p.lower_separation p.lowerP).1
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.bc_separation.1 (Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel))
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨areaIndex (4,5,6), true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,6)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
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
  · have he := hb (⟨areaIndex (0,2,3), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,2,1), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,7,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((15499/125000),(185099/500000)), ((31503/250000),(256093/1000000)), ((734497/1000000),(218477/250000)), ((661969/1000000),(49869/62500)), ((661969/1000000),(49869/62500)), ((661969/1000000),(862013/1000000)), ((452103/1000000),(275521/500000)), ((8663/40000),(156937/500000)), ((319457/500000),(873979/1000000)), ((139349/250000),(773013/1000000)), ((879561/1000000),1), ((15499/125000),(71721/200000)), ((31503/250000),(261391/500000)), ((814297/1000000),1)]

def box0 : Box := [((31/251),(457469/1000000)), ((31/251),(94241/200000)), ((105759/200000),(220/251)), ((485537/1000000),(220/251)), ((23343/55000),(220/251)), ((542531/1000000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((23343/44000),1), ((31/251),(514463/1000000)), ((31/251),(31657/55000)), ((8298/15625),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(457469/1000000)⟩, ⟨0,2,true,(243877/500000)⟩, ⟨0,5,true,(542531/1000000)⟩, ⟨1,3,true,(485537/1000000)⟩, ⟨1,11,false,(514463/1000000)⟩, ⟨2,13,true,(8298/15625)⟩, ⟨3,1,false,(94241/200000)⟩, ⟨3,2,true,(105759/200000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(457469/1000000)), ((31/251),(23309/50000)), ((26691/50000),(220/251)), ((122387/250000),(220/251)), ((23343/55000),(220/251)), ((542531/1000000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((705613/1000000),1), ((31/251),(127613/250000)), ((31/251),(31657/55000)), ((713097/1000000),1)]
def cutGroup1 : List Cut := [⟨4,1,false,(23309/50000)⟩, ⟨4,2,true,(26691/50000)⟩, ⟨5,3,true,(122387/250000)⟩, ⟨5,10,true,(306527/500000)⟩, ⟨5,11,false,(127613/250000)⟩, ⟨6,10,true,(705613/1000000)⟩, ⟨7,13,true,(302517/500000)⟩, ⟨8,13,true,(713097/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(457469/1000000)), ((31/251),(23309/50000)), ((26691/50000),(220/251)), ((122387/250000),(220/251)), ((23343/55000),(220/251)), ((542531/1000000),(220/251)), ((12133/40000),(603149/1000000)), ((167241/1000000),(52963/100000)), ((5423/15625),(220/251)), ((422077/1000000),(220/251)), ((705613/1000000),1), ((31/251),(127613/250000)), ((31/251),(31657/55000)), ((713097/1000000),1)]
def cutGroup2 : List Cut := [⟨9,7,true,(167241/1000000)⟩, ⟨10,6,true,(6019/25000)⟩, ⟨11,6,false,(603149/1000000)⟩, ⟨11,7,false,(52963/100000)⟩, ⟨12,6,true,(12133/40000)⟩, ⟨13,9,true,(422077/1000000)⟩, ⟨14,8,true,(222039/1000000)⟩, ⟨15,8,true,(5423/15625)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(457469/1000000)), ((31/251),(166027/500000)), ((26691/50000),(220/251)), ((147383/250000),(220/251)), ((23343/55000),(220/251)), ((542531/1000000),(220/251)), ((89223/200000),(603149/1000000)), ((43301/200000),(373539/1000000)), ((369983/1000000),(220/251)), ((438593/1000000),(156699/200000)), ((705613/1000000),1), ((31/251),(127613/250000)), ((31/251),(31657/55000)), ((713097/1000000),1)]
def cutGroup3 : List Cut := [⟨16,8,true,(369983/1000000)⟩, ⟨17,9,false,(156699/200000)⟩, ⟨18,7,true,(43301/200000)⟩, ⟨19,9,true,(438593/1000000)⟩, ⟨20,1,false,(166027/500000)⟩, ⟨20,3,true,(147383/250000)⟩, ⟨20,6,true,(89223/200000)⟩, ⟨20,7,false,(373539/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(457469/1000000)), ((31/251),(166027/500000)), ((733371/1000000),(220/251)), ((147383/250000),(220/251)), ((147383/250000),(107693/125000)), ((147383/250000),(220/251)), ((89223/200000),(603149/1000000)), ((43301/200000),(373539/1000000)), ((369983/1000000),(220/251)), ((115879/250000),(156699/200000)), ((812573/1000000),1), ((31/251),(127613/250000)), ((31/251),(31657/55000)), ((30139/40000),1)]
def cutGroup4 : List Cut := [⟨21,5,true,(147383/250000)⟩, ⟨22,2,true,(164581/250000)⟩, ⟨23,9,true,(115879/250000)⟩, ⟨24,4,true,(147383/250000)⟩, ⟨6,10,true,(812573/1000000)⟩, ⟨8,13,true,(30139/40000)⟩, ⟨25,4,false,(107693/125000)⟩, ⟨11,2,true,(733371/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((31/251),(197321/500000)), ((31/251),(166027/500000)), ((733371/1000000),(220/251)), ((147383/250000),(220/251)), ((147383/250000),(107693/125000)), ((328507/500000),(220/251)), ((89223/200000),(110777/200000)), ((43301/200000),(12971/40000)), ((152507/250000),(220/251)), ((250397/500000),(156699/200000)), ((812573/1000000),1), ((31/251),(365079/1000000)), ((31/251),(31657/55000)), ((30139/40000),1)]
def cutGroup5 : List Cut := [⟨11,5,true,(328507/500000)⟩, ⟨11,6,false,(110777/200000)⟩, ⟨11,7,false,(12971/40000)⟩, ⟨15,8,true,(218037/500000)⟩, ⟨16,8,true,(152507/250000)⟩, ⟨26,9,true,(250397/500000)⟩, ⟨18,0,false,(197321/500000)⟩, ⟨18,11,false,(365079/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((31/251),(197321/500000)), ((123919/1000000),(266629/1000000)), ((733371/1000000),(220/251)), ((328507/500000),(107693/125000)), ((328507/500000),(107693/125000)), ((328507/500000),(873991/1000000)), ((89223/200000),(110777/200000)), ((43301/200000),(12971/40000)), ((152507/250000),(220/251)), ((250397/500000),(156699/200000)), ((812573/1000000),1), ((31/251),(365079/1000000)), ((123919/1000000),(31657/55000)), ((30139/40000),1)]
def cutGroup6 : List Cut := [⟨20,1,false,(266629/1000000)⟩, ⟨20,3,true,(328507/500000)⟩, ⟨27,3,false,(873991/1000000)⟩, ⟨28,5,false,(873991/1000000)⟩, ⟨29,12,true,(123919/1000000)⟩, ⟨30,1,true,(123919/1000000)⟩, ⟨24,3,false,(107693/125000)⟩, ⟨24,4,true,(328507/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((4943/40000),(197321/500000)), ((123931/1000000),(266629/1000000)), ((733371/1000000),(873979/1000000)), ((328507/500000),(107693/125000)), ((328507/500000),(107693/125000)), ((328507/500000),(436959/500000)), ((89223/200000),(110777/200000)), ((43301/200000),(12971/40000)), ((152507/250000),(220/251)), ((250397/500000),(156699/200000)), ((879561/1000000),1), ((123577/1000000),(365079/1000000)), ((123931/1000000),(31657/55000)), ((814297/1000000),1)]
def cutGroup7 : List Cut := [⟨31,0,true,(4943/40000)⟩, ⟨32,1,true,(123931/1000000)⟩, ⟨33,12,true,(123931/1000000)⟩, ⟨34,11,true,(123577/1000000)⟩, ⟨6,2,false,(873979/1000000)⟩, ⟨6,10,true,(879561/1000000)⟩, ⟨8,5,false,(436959/500000)⟩, ⟨8,13,true,(814297/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((4943/40000),(197321/500000)), ((123931/1000000),(266629/1000000)), ((734497/1000000),(873979/1000000)), ((328507/500000),(107693/125000)), ((328507/500000),(49869/62500)), ((164901/250000),(436959/500000)), ((89223/200000),(275521/500000)), ((43301/200000),(12857/40000)), ((319457/500000),(873979/1000000)), ((250397/500000),(773013/1000000)), ((879561/1000000),1), ((123577/1000000),(365079/1000000)), ((123931/1000000),(31657/55000)), ((814297/1000000),1)]
def cutGroup8 : List Cut := [⟨25,4,false,(49869/62500)⟩, ⟨11,2,true,(734497/1000000)⟩, ⟨11,5,true,(164901/250000)⟩, ⟨11,6,false,(275521/500000)⟩, ⟨11,7,false,(12857/40000)⟩, ⟨35,8,false,(873979/1000000)⟩, ⟨16,8,true,(319457/500000)⟩, ⟨17,9,false,(773013/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((4943/40000),(185099/500000)), ((123931/1000000),(256093/1000000)), ((734497/1000000),(873979/1000000)), ((661969/1000000),(107693/125000)), ((328507/500000),(49869/62500)), ((164901/250000),(436959/500000)), ((452103/1000000),(275521/500000)), ((8663/40000),(156937/500000)), ((319457/500000),(873979/1000000)), ((139349/250000),(773013/1000000)), ((879561/1000000),1), ((123577/1000000),(71721/200000)), ((123931/1000000),(31657/55000)), ((814297/1000000),1)]
def cutGroup9 : List Cut := [⟨26,9,true,(139349/250000)⟩, ⟨18,0,false,(185099/500000)⟩, ⟨18,7,true,(8663/40000)⟩, ⟨18,11,false,(71721/200000)⟩, ⟨20,1,false,(256093/1000000)⟩, ⟨20,3,true,(661969/1000000)⟩, ⟨20,6,true,(452103/1000000)⟩, ⟨20,7,false,(156937/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((15499/125000),(185099/500000)), ((31503/250000),(256093/1000000)), ((734497/1000000),(218477/250000)), ((661969/1000000),(107693/125000)), ((328507/500000),(49869/62500)), ((661969/1000000),(862013/1000000)), ((452103/1000000),(275521/500000)), ((8663/40000),(156937/500000)), ((319457/500000),(873979/1000000)), ((139349/250000),(773013/1000000)), ((879561/1000000),1), ((15499/125000),(71721/200000)), ((31503/250000),(261391/500000)), ((814297/1000000),1)]
def cutGroup10 : List Cut := [⟨21,5,true,(661969/1000000)⟩, ⟨36,0,true,(15499/125000)⟩, ⟨37,11,true,(15499/125000)⟩, ⟨38,2,false,(218477/250000)⟩, ⟨27,12,false,(261391/500000)⟩, ⟨28,5,false,(862013/1000000)⟩, ⟨29,12,true,(31503/250000)⟩, ⟨30,1,true,(31503/250000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨24,3,false,(49869/62500)⟩, ⟨24,4,true,(661969/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state48, e.Holds (areaVars W)) :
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
  have hbox := refineBox_sound hbox hf cutCheck11
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8))) : terminalBox.Holds (coords a h b c e f X) := by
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
  exact coordinate_bounds p hs hstate48

end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (5,8,7) false, Bracket.fact (2,4,6) false, Bracket.fact (2,7,4) false, Bracket.fact (6,8,9) true, Bracket.fact (1,7,8) false, Bracket.fact (1,6,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,7,9) true, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-187010527189/500000000000))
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
            [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6])] ((-30567279687/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,5,6) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,5,7) false) := by
    apply Bracket.fact_intro (0,5,7) false
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((-653708177/15625000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,5,7) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-41575198017/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,6,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-67210543/390625000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,7,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-18289159289/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (0,7,9) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-396160848377/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,1,7) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-431279661/40000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,6,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-9487951473/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,6,9) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-62970780149/500000000000))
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
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-2639398197/25000000000))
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
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-5021573329/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (3,5,6) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((8320152951/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (3,6,9) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (3,7,9) true) := by
    apply Bracket.fact_intro (3,7,9) true
    have hl := p.domain.abs_clearance (a := 3) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 7 9 false
            [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9])] ((4909721513/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (3,7,9) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-69619/200000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (4,1,6) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-117253036967/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb16 := (Bracket.fact (4,6,9) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((9731824573/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb17 := (Bracket.fact (4,7,9) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-26795380409/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb18 := (Bracket.fact (5,6,8) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((-9722864261/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb19 := (Bracket.fact (1,6,8) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (1,7,8) false) := by
    apply Bracket.fact_intro (1,7,8) false
    have hl := p.domain.abs_clearance (a := 1) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 7 8 true
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((-531794341/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb20 := (Bracket.fact (1,7,8) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-83692917077/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb21 := (Bracket.fact (6,8,9) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (2,7,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 2) (W 7) (W 0) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 4 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 4).le) (p.vertex_edge_nonneg 4 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 2 7 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,0,4)) (sg := true) ht21 (by decide)) (Bracket.read_sound (b := (0,2,4)) (sg := true) ht21 (by decide))
    apply Bracket.fact_intro (2,7,4) false
    exact h
  let tb22 := (Bracket.fact (2,7,4) false) :: tb21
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
  have hf23 : SFact.Holds W (Bracket.fact (5,8,7) false) := by
    have hout : ¬ InTriangle (W 7) (W 5) (W 8) (W 4) := by
      intro hq
      have hc := p.one_triangle_cost (i := 5) (j := 3) (k := 4) (by decide) (by decide) (by decide) 1 hq
      have hcap := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 8 4 true
            [(1,[3, 10]), (-1,[10]), (-1,[3, 4]), (-1,[11]), (1,[4, 11]), (1,[])] ((31517923427/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
      change (279/1000:ℝ) ≤ sarea (W 5) (W 8) (W 4) at hc
      norm_num [vertices,sixConfig,nConfig] at hc hcap
      linarith only [hc,hcap]
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 8 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,7)) (sg := true) ht23 (by decide)) (Bracket.read_sound (b := (4,5,7)) (sg := true) ht23 (by decide))
    apply Bracket.fact_intro (5,8,7) false
    exact h
  let tb24 := (Bracket.fact (5,8,7) false) :: tb23
  have ht24 : AllHold (SFact.Holds W) tb24 :=
    List.forall_mem_cons.mpr ⟨hf23,ht23⟩
  exact ht24

def seeds : List Endpoint := [⟨areaIndex (5,6,8), false, (57656437651/125000000000)⟩, ⟨areaIndex (4,1,6), false, (616454128773/1000000000000)⟩, ⟨areaIndex (4,5,6), false, (335763150021/1000000000000)⟩, ⟨areaIndex (3,5,6), false, (4053444337/10000000000)⟩, ⟨areaIndex (3,4,7), false, (71243351943/250000000000)⟩, ⟨areaIndex (3,4,6), false, (47017112141/125000000000)⟩, ⟨areaIndex (2,5,8), false, (100941702457/125000000000)⟩, ⟨areaIndex (2,5,6), false, (12358204509/40000000000)⟩, ⟨areaIndex (2,4,8), false, (18405968783/31250000000)⟩, ⟨areaIndex (2,4,5), false, (519201080667/1000000000000)⟩, ⟨areaIndex (2,3,1), false, (80587009331/125000000000)⟩, ⟨areaIndex (2,3,5), false, (93487/125000)⟩, ⟨areaIndex (2,3,4), false, (4662103203/7812500000)⟩, ⟨areaIndex (0,1,8), false, (738021/1000000)⟩, ⟨areaIndex (0,1,6), false, (203340283941/500000000000)⟩, ⟨areaIndex (0,5,8), false, (109501/125000)⟩, ⟨areaIndex (0,4,8), false, (84239/125000)⟩, ⟨areaIndex (0,4,1), false, (738021/1000000)⟩, ⟨areaIndex (0,4,5), false, (519883903287/1000000000000)⟩, ⟨areaIndex (0,3,1), false, (161240614017/250000000000)⟩, ⟨areaIndex (5,7,8), true, (93/1000)⟩, ⟨areaIndex (5,6,8), true, (279/1000)⟩, ⟨areaIndex (5,6,7), true, (93/1000)⟩, ⟨areaIndex (5,1,8), true, (454608474059/1000000000000)⟩, ⟨areaIndex (5,1,6), true, (47906616031/125000000000)⟩, ⟨areaIndex (4,6,7), true, (93/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,8), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,6), true, (279/1000)⟩, ⟨areaIndex (4,5,1), true, (180425170621/1000000000000)⟩, ⟨areaIndex (3,6,8), true, (93/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (41998557571/62500000000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,6), true, (2236785439/12500000000)⟩, ⟨areaIndex (3,4,1), true, (661969/1000000)⟩, ⟨areaIndex (2,6,7), true, (93/1000)⟩, ⟨areaIndex (2,5,8), true, (347/500)⟩, ⟨areaIndex (2,5,1), true, (480798919333/1000000000000)⟩, ⟨areaIndex (2,4,6), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (661969/1000000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,6), true, (1036103463/10000000000)⟩, ⟨areaIndex (2,3,5), true, (119601/250000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,5,8), true, (347/500)⟩, ⟨areaIndex (0,5,6), true, (30567279687/125000000000)⟩, ⟨areaIndex (0,4,7), true, (93/1000)⟩, ⟨areaIndex (0,3,8), true, (13632315939/125000000000)⟩, ⟨areaIndex (0,3,5), true, (22113977483/31250000000)⟩, ⟨areaIndex (0,3,4), true, (519134492569/1000000000000)⟩, ⟨areaIndex (0,2,7), true, (2091161399/15625000000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,5), true, (24058297543/125000000000)⟩, ⟨areaIndex (0,2,4), true, (47945889431/250000000000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,6,8) true (57656437651/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 true
              [(1,[6, 11]), (-1,[6]), (-1,[4, 11]), (-1,[7, 10]), (1,[4, 7]), (1,[10])] ((57656437651/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,6) true (616454128773/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 true
              [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6])] ((616454128773/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,6) true (335763150021/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 true
              [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), (1,[]), (1,[3, 6])] ((335763150021/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,6) true (4053444337/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 true
              [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2])] ((4053444337/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,7) true (71243351943/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 true
              [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3])] ((71243351943/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,6) true (47017112141/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 6 true
              [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3])] ((47017112141/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (100941702457/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((100941702457/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,6) false (12358204509/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 6 false
              [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1])] ((12358204509/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (18405968783/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((18405968783/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (519201080667/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((519201080667/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (80587009331/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((80587009331/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (93487/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((93487/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (4662103203/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((4662103203/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (738021/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((738021/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,6) false (203340283941/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 6 false
              [(1,[5, 6]), (-1,[0, 6])] ((203340283941/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (109501/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((109501/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (84239/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((84239/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (738021/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((738021/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (519883903287/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((519883903287/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (161240614017/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((161240614017/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (454608474059/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-454608474059/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (5,1,6) true (47906616031/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-47906616031/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (180425170621/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-180425170621/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (41998557571/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-41998557571/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,6) true (2236785439/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 6 false
              [(-1,[7]), (1,[2, 7]), (1,[3, 6]), (-1,[2, 3])] ((-2236785439/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (661969/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-661969/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (480798919333/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-480798919333/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (661969/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-661969/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,6) true (1036103463/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 6 false
              [(-1,[2, 7]), (1,[1, 7])] ((-1036103463/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,3,5) true (119601/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 false
              [(-1,[2]), (1,[1])] ((-119601/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,6) false (30567279687/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 6 true
              [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6])] ((-30567279687/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,8) true (13632315939/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-13632315939/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (22113977483/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-22113977483/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (519134492569/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-519134492569/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,7) true (2091161399/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-2091161399/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (24058297543/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-24058297543/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (47945889431/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-47945889431/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,3,5,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,4,1,6,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,0,3,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,2,5,1,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,6,7,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨6,3,5,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨8,0,5,1,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C10

namespace C11
def rel : Relation := Relation.six 0 8 2 4 5 6
def clause : Clause := [(rel.index facts false).getD []]
end C11

namespace C12
def rel : Relation := Relation.six 0 8 2 4 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C12

namespace C13
def rel : Relation := Relation.six 0 8 3 4 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C13

namespace C14
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C14

namespace C15
def rel : Relation := Relation.six 2 3 0 5 6 8
def clause : Clause := [(rel.index facts true).getD []]
end C15

namespace C16
def rel : Relation := Relation.six 2 4 0 3 6 8
def clause : Clause := [(rel.index facts false).getD []]
end C16

namespace C17
def rel : Relation := Relation.six 2 4 0 5 6 8
def clause : Clause := [(rel.index facts true).getD []]
end C17

namespace C18
def rel : Relation := Relation.six 2 4 0 1 6 8
def clause : Clause := [(rel.index facts true).getD []]
end C18

namespace C19
def rel : Relation := Relation.six 2 4 5 6 7 8
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.six 2 5 3 1 6 8
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [(rel.index facts false).getD []]
end C21

namespace C22
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [(rel.index facts false).getD []]
end C22

namespace C23
def rel : Relation := Relation.six 4 6 0 2 3 5
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def rel : Relation := Relation.six 5 6 0 4 1 7
def clause : Clause := [(rel.index facts false).getD []]
end C24

namespace C25
def rel : Relation := Relation.six 5 8 0 2 4 7
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.six 6 7 2 4 5 1
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [(rel.index facts false).getD []]
end C35

namespace C36
def rel : Relation := Relation.supportPent (5,0,2,6,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C40

namespace C41
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C41

namespace C42
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨6,0,2,4,5⟩
def clause : Clause := [(rel.index facts false).getD []]
end C44

namespace C45
def rel : Relation := Relation.six 0 4 5 6 7 8
def clause : Clause := [(rel.index facts true).getD []]
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨6,0,2,5,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C47

namespace C48
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C48

namespace C49
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨6,2,4,5,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨7,2,5,6,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C51

namespace C52
def rel : Relation := Relation.six 0 8 2 5 6 7
def clause : Clause := [(rel.index facts false).getD []]
end C52

namespace C53
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [(rel.index facts false).getD []]
end C53

namespace C54
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [(rel.index facts false).getD []]
end C55

namespace C56
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [(rel.index facts false).getD []]
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨6,0,2,5,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨6,2,5,7,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C59

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause]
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
    equation_clause hs C7.rel false (by decide) (by decide +kernel),
    equation_clause hs C8.rel false (by decide) (by decide +kernel),
    equation_clause hs C9.rel false (by decide) (by decide +kernel),
    equation_clause hs C10.rel true (by decide) (by decide +kernel),
    equation_clause hs C11.rel false (by decide) (by decide +kernel),
    equation_clause hs C12.rel false (by decide) (by decide +kernel),
    equation_clause hs C13.rel false (by decide) (by decide +kernel),
    equation_clause hs C14.rel false (by decide) (by decide +kernel),
    equation_clause hs C15.rel true (by decide) (by decide +kernel),
    equation_clause hs C16.rel false (by decide) (by decide +kernel),
    equation_clause hs C17.rel true (by decide) (by decide +kernel),
    equation_clause hs C18.rel true (by decide) (by decide +kernel),
    equation_clause hs C19.rel true (by decide) (by decide +kernel),
    equation_clause hs C20.rel true (by decide) (by decide +kernel),
    equation_clause hs C21.rel false (by decide) (by decide +kernel),
    equation_clause hs C22.rel false (by decide) (by decide +kernel),
    equation_clause hs C23.rel true (by decide) (by decide +kernel),
    equation_clause hs C24.rel false (by decide) (by decide +kernel),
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
    equation_clause hs C35.rel false (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (5,0,2,6,4) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    equation_clause hs C38.rel true (by decide) (by decide +kernel),
    equation_clause hs C39.rel true (by decide) (by decide +kernel),
    equation_clause hs C40.rel false (by decide) (by decide +kernel),
    equation_clause hs C41.rel false (by decide) (by decide +kernel),
    equation_clause hs C42.rel true (by decide) (by decide +kernel),
    equation_clause hs C43.rel true (by decide) (by decide +kernel),
    equation_clause hs C44.rel false (by decide) (by decide +kernel),
    equation_clause hs C45.rel true (by decide) (by decide +kernel),
    equation_clause hs C46.rel true (by decide) (by decide +kernel),
    equation_clause hs C47.rel false (by decide) (by decide +kernel),
    equation_clause hs C48.rel false (by decide) (by decide +kernel),
    equation_clause hs C49.rel false (by decide) (by decide +kernel),
    equation_clause hs C50.rel false (by decide) (by decide +kernel),
    equation_clause hs C51.rel false (by decide) (by decide +kernel),
    equation_clause hs C52.rel false (by decide) (by decide +kernel),
    equation_clause hs C53.rel false (by decide) (by decide +kernel),
    equation_clause hs C54.rel true (by decide) (by decide +kernel),
    equation_clause hs C55.rel false (by decide) (by decide +kernel),
    equation_clause hs C56.rel false (by decide) (by decide +kernel),
    equation_clause hs C57.rel true (by decide) (by decide +kernel),
    equation_clause hs C58.rel true (by decide) (by decide +kernel),
    equation_clause hs C59.rel true (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [43, 40, 35], ⟨areaIndex (2,3,4), true, (375553/1000000)⟩⟩, ⟨.polynomial 1, [51, 46, 50, 48, 16], ⟨areaIndex (0,3,6), true, (10557/100000)⟩⟩, ⟨.polynomial 2, [59, 40, 57, 44, 13], ⟨areaIndex (0,2,8), true, (110231/1000000)⟩⟩, ⟨.polynomial 3, [53, 35, 1, 36, 6], ⟨areaIndex (0,3,1), true, (337371/1000000)⟩⟩, ⟨.polynomial 4, [40, 35, 38, 36, 9], ⟨areaIndex (3,1,8), true, (93333/500000)⟩⟩, ⟨.polynomial 5, [61, 31, 53, 46, 22], ⟨areaIndex (2,4,7), true, (107583/1000000)⟩⟩, ⟨.polynomial 6, [57, 32, 54, 42, 10], ⟨areaIndex (0,4,1), true, (48181/125000)⟩⟩, ⟨.polynomial 7, [48, 36, 47, 37, 8], ⟨areaIndex (2,4,5), true, (163409/500000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (2,4,5), true, (163409/500000)⟩, ⟨areaIndex (0,4,1), true, (48181/125000)⟩, ⟨areaIndex (2,4,7), true, (107583/1000000)⟩, ⟨areaIndex (3,1,8), true, (93333/500000)⟩, ⟨areaIndex (0,3,1), true, (337371/1000000)⟩, ⟨areaIndex (0,2,8), true, (110231/1000000)⟩, ⟨areaIndex (0,3,6), true, (10557/100000)⟩, ⟨areaIndex (2,3,4), true, (375553/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [49, 37, 48, 38, 17], ⟨areaIndex (4,1,6), true, (97009/250000)⟩⟩, ⟨.polynomial 8, [56, 29, 55, 31, 9], ⟨areaIndex (0,5,7), true, (189233/1000000)⟩⟩, ⟨.polynomial 9, [42, 31, 41, 34, 13], ⟨areaIndex (1,6,8), true, (151943/1000000)⟩⟩, ⟨.polynomial 10, [57, 0, 56, 34, 11], ⟨areaIndex (0,1,8), true, (160137/500000)⟩⟩, ⟨.polynomial 11, [4, 57, 41, 9, 52, 58, 28], ⟨areaIndex (2,5,6), true, (46627/250000)⟩⟩, ⟨.polynomial 11, [5, 58, 42, 10, 53, 59, 20], ⟨areaIndex (0,4,8), true, (50853/125000)⟩⟩, ⟨.polynomial 12, [55, 59, 5, 11, 54, 2, 30], ⟨areaIndex (2,1,6), true, (9951/50000)⟩⟩, ⟨.polynomial 13, [51, 60, 6, 64, 47, 1, 28], ⟨areaIndex (3,4,6), true, (96011/500000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (3,4,6), true, (96011/500000)⟩, ⟨areaIndex (2,1,6), true, (9951/50000)⟩, ⟨areaIndex (0,4,8), true, (50853/125000)⟩, ⟨areaIndex (2,5,6), true, (46627/250000)⟩, ⟨areaIndex (0,1,8), true, (160137/500000)⟩, ⟨areaIndex (1,6,8), true, (151943/1000000)⟩, ⟨areaIndex (0,5,7), true, (189233/1000000)⟩, ⟨areaIndex (4,1,6), true, (97009/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 14, [49, 61, 40, 65, 48, 62, 29], ⟨areaIndex (3,5,6), true, (57191/250000)⟩⟩, ⟨.polynomial 14, [50, 62, 41, 66, 49, 63, 20], ⟨areaIndex (0,1,8), true, (416517/1000000)⟩⟩, ⟨.polynomial 15, [65, 60, 39, 75, 63, 62, 33], ⟨areaIndex (2,3,6), true, (106369/1000000)⟩⟩, ⟨.polynomial 16, [50, 75, 64, 18, 68, 59, 27], ⟨areaIndex (0,3,6), true, (267/2500)⟩⟩, ⟨.polynomial 17, [41, 76, 65, 12, 66, 60, 28], ⟨areaIndex (0,5,6), true, (25203/100000)⟩⟩, ⟨.polynomial 18, [10, 77, 66, 62, 3, 61, 29], ⟨areaIndex (0,1,6), true, (54941/250000)⟩⟩, ⟨.polynomial 18, [11, 78, 67, 63, 4, 62, 36], ⟨areaIndex (2,4,8), true, (159141/500000)⟩⟩, ⟨.polynomial 19, [45, 0, 43, 63, 44, 17, 32], ⟨areaIndex (6,7,8), true, (3287/25000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (6,7,8), true, (3287/25000)⟩, ⟨areaIndex (2,4,8), true, (159141/500000)⟩, ⟨areaIndex (0,1,6), true, (54941/250000)⟩, ⟨areaIndex (0,5,6), true, (25203/100000)⟩, ⟨areaIndex (0,3,6), true, (267/2500)⟩, ⟨areaIndex (2,3,6), true, (106369/1000000)⟩, ⟨areaIndex (0,1,8), true, (416517/1000000)⟩, ⟨areaIndex (3,5,6), true, (57191/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 20, [56, 62, 55, 63, 19, 11, 35], ⟨areaIndex (1,6,8), true, (38527/200000)⟩⟩, ⟨.polynomial 21, [81, 57, 65, 21, 78, 61, 35], ⟨areaIndex (0,4,6), true, (10739/62500)⟩⟩, ⟨.polynomial 22, [0, 21, 71, 62, 12, 58, 45], ⟨areaIndex (4,6,8), true, (203843/1000000)⟩⟩, ⟨.polynomial 23, [84, 56, 77, 67, 82, 11, 38], ⟨areaIndex (0,4,6), true, (21513/125000)⟩⟩, ⟨.polynomial 24, [21, 50, 54, 7, 76, 52, 30], ⟨areaIndex (0,1,7), true, (282723/1000000)⟩⟩, ⟨.polynomial 25, [85, 49, 77, 67, 81, 56, 44], ⟨areaIndex (2,4,7), true, (54123/500000)⟩⟩, ⟨.polynomial 26, [60, 67, 69, 55, 71, 52, 39], ⟨areaIndex (1,6,7), true, (59253/250000)⟩⟩, ⟨.polynomial 27, [11, 9, 63], ⟨areaIndex (0,3,1), true, (104891/250000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (0,3,1), true, (104891/250000)⟩, ⟨areaIndex (1,6,7), true, (59253/250000)⟩, ⟨areaIndex (2,4,7), true, (54123/500000)⟩, ⟨areaIndex (0,1,7), true, (282723/1000000)⟩, ⟨areaIndex (0,4,6), true, (21513/125000)⟩, ⟨areaIndex (4,6,8), true, (203843/1000000)⟩, ⟨areaIndex (0,4,6), true, (10739/62500)⟩, ⟨areaIndex (1,6,8), true, (38527/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 28, [80, 22, 60], ⟨areaIndex (0,4,5), true, (375233/1000000)⟩⟩, ⟨.polynomial 29, [81, 4, 59], ⟨areaIndex (0,4,1), true, (468723/1000000)⟩⟩, ⟨.polynomial 30, [6, 79, 7], ⟨areaIndex (0,4,8), true, (468947/1000000)⟩⟩, ⟨.polynomial 31, [16, 75, 19], ⟨areaIndex (2,3,4), true, (391391/1000000)⟩⟩, ⟨.polynomial 32, [17, 23, 19], ⟨areaIndex (2,3,5), true, (521641/1000000)⟩⟩, ⟨.polynomial 33, [18, 22, 69], ⟨areaIndex (2,3,1), true, (398389/1000000)⟩⟩, ⟨.polynomial 34, [64, 63, 7], ⟨areaIndex (4,1,6), true, (105753/250000)⟩⟩, ⟨.polynomial 35, [61, 59, 15], ⟨areaIndex (5,6,8), true, (7937/25000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (5,6,8), true, (7937/25000)⟩, ⟨areaIndex (4,1,6), true, (105753/250000)⟩, ⟨areaIndex (2,3,1), true, (398389/1000000)⟩, ⟨areaIndex (2,3,5), true, (521641/1000000)⟩, ⟨areaIndex (2,3,4), true, (391391/1000000)⟩, ⟨areaIndex (0,4,8), true, (468947/1000000)⟩, ⟨areaIndex (0,4,1), true, (468723/1000000)⟩, ⟨areaIndex (0,4,5), true, (375233/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 36, [7, 42], ⟨areaIndex (0,5,6), true, (63019/250000)⟩⟩, ⟨.polynomial 37, [7, 59], ⟨areaIndex (0,5,1), true, (5763/25000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [57, 2, 87, 1, 99, 5, 84], ⟨areaIndex (2,3,6), true, (27701/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [55, 27, 83, 0, 98, 93, 10], ⟨areaIndex (0,5,6), true, (157587/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [56, 28, 84, 1, 98, 12, 10], ⟨areaIndex (0,1,6), true, (115549/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, true⟩, [57, 29, 85, 2, 7, 86], ⟨areaIndex (2,1,6), true, (215729/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,4, true⟩, [58, 30, 86, 3, 58], ⟨areaIndex (3,4,6), false, (73049/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,4, false⟩, [57, 79, 1, 4, 11, 83], ⟨areaIndex (3,4,6), true, (7947/40000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (3,4,6), true, (7947/40000)⟩, ⟨areaIndex (3,4,6), false, (73049/200000)⟩, ⟨areaIndex (2,1,6), true, (215729/1000000)⟩, ⟨areaIndex (0,1,6), true, (115549/500000)⟩, ⟨areaIndex (0,5,6), true, (157587/500000)⟩, ⟨areaIndex (2,3,6), true, (27701/200000)⟩, ⟨areaIndex (0,5,1), true, (5763/25000)⟩, ⟨areaIndex (0,5,6), true, (63019/250000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 0,2, false⟩, [50, 70, 73, 76, 104, 103, 101], ⟨areaIndex (0,2,7), true, (147911/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [51, 71, 74, 77, 15, 7, 4], ⟨areaIndex (0,1,7), true, (296657/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 6,8, false⟩, [52, 72, 75, 78, 23, 10], ⟨areaIndex (6,7,8), true, (36099/250000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,5, true⟩, [51, 0, 71, 73, 38, 89], ⟨areaIndex (2,5,7), true, (44383/250000)⟩⟩, ⟨.polynomial 38, [32, 7, 84], ⟨areaIndex (0,3,1), true, (215449/500000)⟩⟩, ⟨.polynomial 39, [101, 3, 79], ⟨areaIndex (0,4,1), true, (482657/1000000)⟩⟩, ⟨.polynomial 40, [10, 99, 14], ⟨areaIndex (0,5,8), true, (362827/500000)⟩⟩, ⟨.polynomial 41, [10, 100, 30], ⟨areaIndex (0,1,8), true, (516733/1000000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (0,1,8), true, (516733/1000000)⟩, ⟨areaIndex (0,5,8), true, (362827/500000)⟩, ⟨areaIndex (0,4,1), true, (482657/1000000)⟩, ⟨areaIndex (0,3,1), true, (215449/500000)⟩, ⟨areaIndex (2,5,7), true, (44383/250000)⟩, ⟨areaIndex (6,7,8), true, (36099/250000)⟩, ⟨areaIndex (0,1,7), true, (296657/1000000)⟩, ⟨areaIndex (0,2,7), true, (147911/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 0, [13, 96, 8], ⟨areaIndex (2,3,4), true, (21509/50000)⟩⟩, ⟨.polynomial 42, [27, 5, 85], ⟨areaIndex (2,4,5), true, (189389/500000)⟩⟩, ⟨.polynomial 43, [80, 78, 7], ⟨areaIndex (5,6,8), true, (82599/250000)⟩⟩, ⟨.polynomial 4, [95, 90, 93, 91, 12], ⟨areaIndex (3,1,8), true, (24029/125000)⟩⟩, ⟨.polynomial 8, [16, 80, 5, 82, 60], ⟨areaIndex (0,5,7), true, (209857/1000000)⟩⟩, ⟨.polynomial 44, [114, 90, 17, 101, 68], ⟨areaIndex (0,4,6), true, (35771/200000)⟩⟩, ⟨.polynomial 45, [84, 27, 82, 0, 3, 110, 80], ⟨areaIndex (6,7,8), true, (87493/500000)⟩⟩, ⟨.polynomial 11, [5, 108, 92, 60, 103, 8, 79], ⟨areaIndex (2,5,6), true, (198047/1000000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (2,5,6), true, (198047/1000000)⟩, ⟨areaIndex (6,7,8), true, (87493/500000)⟩, ⟨areaIndex (0,4,6), true, (35771/200000)⟩, ⟨areaIndex (0,5,7), true, (209857/1000000)⟩, ⟨areaIndex (3,1,8), true, (24029/125000)⟩, ⟨areaIndex (5,6,8), true, (82599/250000)⟩, ⟨areaIndex (2,4,5), true, (189389/500000)⟩, ⟨areaIndex (2,3,4), true, (21509/50000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 13, [100, 109, 25, 113, 96, 29, 77], ⟨areaIndex (3,4,6), true, (102509/500000)⟩⟩, ⟨.polynomial 14, [98, 110, 89, 114, 97, 10, 78], ⟨areaIndex (3,5,6), true, (232753/1000000)⟩⟩, ⟨.polynomial 16, [97, 122, 111, 9, 115, 106, 74], ⟨areaIndex (0,3,6), true, (57713/500000)⟩⟩, ⟨.polynomial 18, [42, 123, 112, 108, 11, 107, 75], ⟨areaIndex (0,1,6), true, (124419/500000)⟩⟩, ⟨.polynomial 21, [124, 100, 108, 15, 121, 104, 78], ⟨areaIndex (0,4,6), true, (46329/250000)⟩⟩, ⟨.polynomial 22, [0, 9, 114, 105, 34, 101, 88], ⟨areaIndex (4,6,8), true, (43661/200000)⟩⟩, ⟨.polynomial 24, [16, 92, 96, 26, 118, 94, 72], ⟨areaIndex (0,1,7), true, (327137/1000000)⟩⟩, ⟨.polynomial 25, [127, 91, 119, 109, 22, 98, 86], ⟨areaIndex (2,4,7), true, (5487/50000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (2,4,7), true, (5487/50000)⟩, ⟨areaIndex (0,1,7), true, (327137/1000000)⟩, ⟨areaIndex (4,6,8), true, (43661/200000)⟩, ⟨areaIndex (0,4,6), true, (46329/250000)⟩, ⟨areaIndex (0,1,6), true, (124419/500000)⟩, ⟨areaIndex (0,3,6), true, (57713/500000)⟩, ⟨areaIndex (3,5,6), true, (232753/1000000)⟩, ⟨areaIndex (3,4,6), true, (102509/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 27, [5, 4, 104], ⟨areaIndex (0,3,1), true, (28579/62500)⟩⟩, ⟨.polynomial 28, [121, 12, 101], ⟨areaIndex (0,4,5), true, (395857/1000000)⟩⟩, ⟨.polynomial 29, [122, 3, 100], ⟨areaIndex (0,4,1), true, (513137/1000000)⟩⟩, ⟨.polynomial 30, [6, 120, 5], ⟨areaIndex (0,4,8), true, (496621/1000000)⟩⟩, ⟨.polynomial 32, [33, 12, 10], ⟨areaIndex (2,3,5), true, (113861/200000)⟩⟩, ⟨.polynomial 35, [99, 97, 14], ⟨areaIndex (5,6,8), true, (180493/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [93, 0, 123, 34, 93], ⟨areaIndex (0,5,6), false, (211011/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [94, 1, 124, 35, 136, 2, 121], ⟨areaIndex (2,3,6), true, (71783/500000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (2,3,6), true, (71783/500000)⟩, ⟨areaIndex (0,5,6), false, (211011/500000)⟩, ⟨areaIndex (5,6,8), true, (180493/500000)⟩, ⟨areaIndex (2,3,5), true, (113861/200000)⟩, ⟨areaIndex (0,4,8), true, (496621/1000000)⟩, ⟨areaIndex (0,4,1), true, (513137/1000000)⟩, ⟨areaIndex (0,4,5), true, (395857/1000000)⟩, ⟨areaIndex (0,3,1), true, (28579/62500)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [92, 15, 120, 0, 135, 130, 6], ⟨areaIndex (0,5,6), true, (160843/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [93, 16, 121, 1, 135, 8, 6], ⟨areaIndex (0,1,6), true, (50169/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,4, true⟩, [94, 17, 122, 2, 94], ⟨areaIndex (3,4,6), false, (45023/125000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,5, true⟩, [83, 20, 103, 105, 19, 121], ⟨areaIndex (2,5,7), true, (179859/1000000)⟩⟩, ⟨.polynomial 38, [17, 2, 116], ⟨areaIndex (0,3,1), true, (459271/1000000)⟩⟩, ⟨.polynomial 40, [4, 130, 7], ⟨areaIndex (0,5,8), true, (96959/125000)⟩⟩, ⟨.polynomial 42, [14, 2, 114], ⟨areaIndex (2,4,5), true, (382599/1000000)⟩⟩, ⟨.polynomial 4, [123, 118, 121, 119, 4], ⟨areaIndex (3,1,8), true, (97467/500000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (3,1,8), true, (97467/500000)⟩, ⟨areaIndex (2,4,5), true, (382599/1000000)⟩, ⟨areaIndex (0,5,8), true, (96959/125000)⟩, ⟨areaIndex (0,3,1), true, (459271/1000000)⟩, ⟨areaIndex (2,5,7), true, (179859/1000000)⟩, ⟨areaIndex (3,4,6), false, (45023/125000)⟩, ⟨areaIndex (0,1,6), true, (50169/200000)⟩, ⟨areaIndex (0,5,6), true, (160843/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 8, [7, 108, 2, 110, 88], ⟨areaIndex (0,5,7), true, (44251/200000)⟩⟩, ⟨.polynomial 46, [142, 11, 134, 25, 10], ⟨areaIndex (2,6,8), true, (15399/125000)⟩⟩, ⟨.polynomial 45, [112, 14, 110, 21, 12, 138, 108], ⟨areaIndex (6,7,8), true, (46641/250000)⟩⟩, ⟨.polynomial 11, [4, 136, 120, 88, 131, 5, 107], ⟨areaIndex (2,5,6), true, (205477/1000000)⟩⟩, ⟨.polynomial 21, [148, 124, 132, 7, 145, 128, 102], ⟨areaIndex (0,4,6), true, (5919/31250)⟩⟩, ⟨.polynomial 22, [0, 5, 138, 129, 17, 125, 112], ⟨areaIndex (4,6,8), true, (224309/1000000)⟩⟩, ⟨.polynomial 28, [142, 5, 122], ⟨areaIndex (0,4,5), true, (81451/200000)⟩⟩, ⟨.polynomial 30, [2, 140, 1], ⟨areaIndex (0,4,8), true, (506717/1000000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (0,4,8), true, (506717/1000000)⟩, ⟨areaIndex (0,4,5), true, (81451/200000)⟩, ⟨areaIndex (4,6,8), true, (224309/1000000)⟩, ⟨areaIndex (0,4,6), true, (5919/31250)⟩, ⟨areaIndex (2,5,6), true, (205477/1000000)⟩, ⟨areaIndex (6,7,8), true, (46641/250000)⟩, ⟨areaIndex (2,6,8), true, (15399/125000)⟩, ⟨areaIndex (0,5,7), true, (44251/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 35, [118, 116, 5], ⟨areaIndex (5,6,8), true, (93141/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [115, 125, 8, 145, 150, 137, 5], ⟨areaIndex (2,6,7), true, (707/6250)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,4, false⟩, [113, 1, 143, 17, 3, 114], ⟨areaIndex (0,4,6), false, (272519/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [114, 2, 144, 18, 114], ⟨areaIndex (0,5,6), false, (102611/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,8, true⟩, [115, 3, 145, 19, 115], ⟨areaIndex (0,6,8), false, (90879/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,5, false⟩, [116, 4, 146, 20, 156, 107], ⟨areaIndex (2,5,6), false, (148253/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 4,8, true⟩, [117, 5, 147, 21, 6, 129], ⟨areaIndex (4,6,8), true, (112689/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [111, 0, 13, 143, 158, 8, 17], ⟨areaIndex (0,5,6), true, (329477/1000000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (0,5,6), true, (329477/1000000)⟩, ⟨areaIndex (4,6,8), true, (112689/500000)⟩, ⟨areaIndex (2,5,6), false, (148253/500000)⟩, ⟨areaIndex (0,6,8), false, (90879/500000)⟩, ⟨areaIndex (0,5,6), false, (102611/250000)⟩, ⟨areaIndex (0,4,6), false, (272519/1000000)⟩, ⟨areaIndex (2,6,7), true, (707/6250)⟩, ⟨areaIndex (5,6,8), true, (93141/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 0,8, true⟩, [104, 13, 124, 126, 119, 3], ⟨areaIndex (0,7,8), false, (111881/200000)⟩⟩, ⟨.polynomial 47, [12, 150, 2], ⟨areaIndex (0,4,8), true, (253893/500000)⟩⟩, ⟨.polynomial 40, [2, 151, 9], ⟨areaIndex (0,5,8), true, (795041/1000000)⟩⟩, ⟨.polynomial 40, [122, 3, 152], ⟨areaIndex (5,6,8), false, (453531/1000000)⟩⟩, ⟨.polynomial 48, [16, 18, 11], ⟨areaIndex (2,5,8), true, (701233/1000000)⟩⟩, ⟨.polynomial 49, [11, 19, 18], ⟨areaIndex (2,7,8), true, (105719/250000)⟩⟩, ⟨.polynomial 43, [2, 132, 130], ⟨areaIndex (6,7,8), false, (267531/1000000)⟩⟩, ⟨.polynomial 2, [168, 2, 166, 153, 122], ⟨areaIndex (0,2,8), true, (11113/100000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (0,2,8), true, (11113/100000)⟩, ⟨areaIndex (6,7,8), false, (267531/1000000)⟩, ⟨areaIndex (2,7,8), true, (105719/250000)⟩, ⟨areaIndex (2,5,8), true, (701233/1000000)⟩, ⟨areaIndex (5,6,8), false, (453531/1000000)⟩, ⟨areaIndex (0,5,8), true, (795041/1000000)⟩, ⟨areaIndex (0,4,8), true, (253893/500000)⟩, ⟨areaIndex (0,7,8), false, (111881/200000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 8, [8, 132, 5, 134, 4], ⟨areaIndex (0,5,7), true, (230591/1000000)⟩⟩, ⟨.polynomial 44, [166, 142, 9, 153, 11], ⟨areaIndex (0,4,6), true, (3817/20000)⟩⟩, ⟨.polynomial 44, [167, 143, 10, 154, 15], ⟨areaIndex (2,5,6), true, (207649/1000000)⟩⟩, ⟨.polynomial 46, [168, 18, 160, 0, 15], ⟨areaIndex (2,6,8), true, (65733/500000)⟩⟩, ⟨.polynomial 50, [156, 19, 0, 145, 14], ⟨areaIndex (4,6,8), true, (240559/1000000)⟩⟩, ⟨.polynomial 51, [19, 137, 7, 139, 6], ⟨areaIndex (2,5,7), true, (46581/250000)⟩⟩, ⟨.polynomial 45, [140, 12, 138, 4, 21, 166, 136], ⟨areaIndex (6,7,8), true, (95811/500000)⟩⟩, ⟨.polynomial 52, [141, 7, 21, 12, 1, 164, 14], ⟨areaIndex (2,5,6), true, (10511/50000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (2,5,6), true, (10511/50000)⟩, ⟨areaIndex (6,7,8), true, (95811/500000)⟩, ⟨areaIndex (2,5,7), true, (46581/250000)⟩, ⟨areaIndex (4,6,8), true, (240559/1000000)⟩, ⟨areaIndex (2,6,8), true, (65733/500000)⟩, ⟨areaIndex (2,5,6), true, (207649/1000000)⟩, ⟨areaIndex (0,4,6), true, (3817/20000)⟩, ⟨areaIndex (0,5,7), true, (230591/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 28, [168, 7, 148], ⟨areaIndex (0,4,5), true, (416591/1000000)⟩⟩, ⟨.polynomial 30, [7, 166, 4], ⟨areaIndex (0,4,8), true, (524409/1000000)⟩⟩, ⟨.polynomial 35, [144, 142, 3], ⟨areaIndex (5,6,8), true, (188811/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [141, 151, 10, 171, 176, 163, 3], ⟨areaIndex (2,6,7), true, (113969/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,4, false⟩, [139, 1, 169, 20, 3, 140], ⟨areaIndex (0,4,6), false, (267637/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [140, 2, 170, 21, 140], ⟨areaIndex (0,5,6), false, (202693/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,5, false⟩, [141, 3, 171, 22, 181, 132], ⟨areaIndex (2,5,6), false, (72683/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [135, 10, 11, 167, 182, 6, 20], ⟨areaIndex (0,5,6), true, (337637/1000000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (0,5,6), true, (337637/1000000)⟩, ⟨areaIndex (2,5,6), false, (72683/250000)⟩, ⟨areaIndex (0,5,6), false, (202693/500000)⟩, ⟨areaIndex (0,4,6), false, (267637/1000000)⟩, ⟨areaIndex (2,6,7), true, (113969/1000000)⟩, ⟨areaIndex (5,6,8), true, (188811/500000)⟩, ⟨areaIndex (0,4,8), true, (524409/1000000)⟩, ⟨areaIndex (0,4,5), true, (416591/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 0,5, true⟩, [20, 9, 148, 150, 0, 21], ⟨areaIndex (0,5,7), true, (29033/125000)⟩⟩, ⟨.polynomial 40, [1, 174, 6], ⟨areaIndex (0,5,8), true, (808259/1000000)⟩⟩, ⟨.polynomial 40, [145, 2, 175], ⟨areaIndex (5,6,8), false, (445371/1000000)⟩⟩, ⟨.polynomial 53, [146, 2, 151], ⟨areaIndex (0,7,8), false, (68843/125000)⟩⟩, ⟨.polynomial 48, [12, 16, 9], ⟨areaIndex (2,5,8), true, (179827/250000)⟩⟩, ⟨.polynomial 49, [9, 17, 14], ⟨areaIndex (2,7,8), true, (437057/1000000)⟩⟩, ⟨.polynomial 43, [3, 156, 154], ⟨areaIndex (6,7,8), false, (259371/1000000)⟩⟩, ⟨.polynomial 2, [192, 2, 190, 177, 146], ⟨areaIndex (0,2,8), true, (56689/500000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (0,2,8), true, (56689/500000)⟩, ⟨areaIndex (6,7,8), false, (259371/1000000)⟩, ⟨areaIndex (2,7,8), true, (437057/1000000)⟩, ⟨areaIndex (2,5,8), true, (179827/250000)⟩, ⟨areaIndex (0,7,8), false, (68843/125000)⟩, ⟨areaIndex (5,6,8), false, (445371/1000000)⟩, ⟨areaIndex (0,5,8), true, (808259/1000000)⟩, ⟨areaIndex (0,5,7), true, (29033/125000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 8, [8, 156, 6, 158, 5], ⟨areaIndex (0,5,7), true, (239279/1000000)⟩⟩, ⟨.polynomial 44, [190, 166, 9, 177, 10], ⟨areaIndex (0,4,6), true, (197251/1000000)⟩⟩, ⟨.polynomial 44, [191, 167, 10, 178, 13], ⟨areaIndex (2,5,6), true, (3348/15625)⟩⟩, ⟨.polynomial 46, [192, 16, 184, 0, 13], ⟨areaIndex (2,6,8), true, (67893/500000)⟩⟩, ⟨.polynomial 50, [180, 17, 0, 169, 13], ⟨areaIndex (4,6,8), true, (251101/1000000)⟩⟩, ⟨.polynomial 51, [17, 161, 7, 163, 6], ⟨areaIndex (2,5,7), true, (7903/40000)⟩⟩, ⟨.polynomial 45, [164, 20, 162, 4, 19, 190, 160], ⟨areaIndex (6,7,8), true, (98323/500000)⟩⟩, ⟨.polynomial 52, [165, 7, 19, 13, 1, 188, 11], ⟨areaIndex (2,5,6), true, (109883/500000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (2,5,6), true, (109883/500000)⟩, ⟨areaIndex (6,7,8), true, (98323/500000)⟩, ⟨areaIndex (2,5,7), true, (7903/40000)⟩, ⟨areaIndex (4,6,8), true, (251101/1000000)⟩, ⟨areaIndex (2,6,8), true, (67893/500000)⟩, ⟨areaIndex (2,5,6), true, (3348/15625)⟩, ⟨areaIndex (0,4,6), true, (197251/1000000)⟩, ⟨areaIndex (0,5,7), true, (239279/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 28, [192, 7, 172], ⟨areaIndex (0,4,5), true, (425279/1000000)⟩⟩, ⟨.polynomial 30, [7, 190, 4], ⟨areaIndex (0,4,8), true, (67669/125000)⟩⟩, ⟨.polynomial 54, [2, 6, 23], ⟨areaIndex (2,5,8), true, (366587/500000)⟩⟩, ⟨.polynomial 55, [23, 7, 4], ⟨areaIndex (2,7,8), true, (446401/1000000)⟩⟩, ⟨.polynomial 35, [170, 168, 5], ⟨areaIndex (5,6,8), true, (191323/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [167, 177, 12, 197, 202, 189, 5], ⟨areaIndex (2,6,7), true, (28919/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [165, 1, 195, 22, 165], ⟨areaIndex (0,5,6), false, (200181/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,5, false⟩, [166, 2, 196, 23, 206, 157], ⟨areaIndex (2,5,6), false, (284997/1000000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (2,5,6), false, (284997/1000000)⟩, ⟨areaIndex (0,5,6), false, (200181/500000)⟩, ⟨areaIndex (2,6,7), true, (28919/250000)⟩, ⟨areaIndex (5,6,8), true, (191323/500000)⟩, ⟨areaIndex (2,7,8), true, (446401/1000000)⟩, ⟨areaIndex (2,5,8), true, (366587/500000)⟩, ⟨areaIndex (0,4,8), true, (67669/125000)⟩, ⟨areaIndex (0,4,5), true, (425279/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [160, 11, 12, 192, 207, 7, 22], ⟨areaIndex (0,5,6), true, (34337/100000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,5, true⟩, [22, 10, 173, 175, 0, 23], ⟨areaIndex (0,5,7), true, (240477/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,6, true⟩, [23, 11, 174, 176, 3, 199], ⟨areaIndex (0,6,7), false, (10687/50000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,5, true⟩, [24, 12, 175, 177, 11, 8], ⟨areaIndex (2,5,7), true, (198987/1000000)⟩⟩, ⟨.polynomial 40, [3, 201, 7], ⟨areaIndex (0,5,8), true, (102377/125000)⟩⟩, ⟨.polynomial 40, [172, 4, 202], ⟨areaIndex (5,6,8), false, (219819/500000)⟩⟩, ⟨.polynomial 53, [173, 4, 178], ⟨areaIndex (0,7,8), false, (542531/1000000)⟩⟩, ⟨.polynomial 56, [3, 11, 179], ⟨areaIndex (2,5,8), true, (184597/250000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (2,5,8), true, (184597/250000)⟩, ⟨areaIndex (0,7,8), false, (542531/1000000)⟩, ⟨areaIndex (5,6,8), false, (219819/500000)⟩, ⟨areaIndex (0,5,8), true, (102377/125000)⟩, ⟨areaIndex (2,5,7), true, (198987/1000000)⟩, ⟨areaIndex (0,6,7), false, (10687/50000)⟩, ⟨areaIndex (0,5,7), true, (240477/1000000)⟩, ⟨areaIndex (0,5,6), true, (34337/100000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 49, [10, 20, 17], ⟨areaIndex (2,7,8), true, (112027/250000)⟩⟩, ⟨.polynomial 43, [3, 183, 181], ⟨areaIndex (6,7,8), false, (126819/500000)⟩⟩, ⟨.polynomial 2, [219, 2, 217, 204, 173], ⟨areaIndex (0,2,8), true, (463/4000)⟩⟩, ⟨.polynomial 8, [10, 183, 6, 185, 5], ⟨areaIndex (0,5,7), true, (3842/15625)⟩⟩, ⟨.polynomial 44, [217, 193, 11, 204, 12], ⟨areaIndex (0,4,6), true, (203091/1000000)⟩⟩, ⟨.polynomial 57, [218, 187, 12, 15, 10], ⟨areaIndex (2,5,6), true, (28287/125000)⟩⟩, ⟨.polynomial 46, [219, 17, 211, 0, 15], ⟨areaIndex (2,6,8), true, (141451/1000000)⟩⟩, ⟨.polynomial 51, [17, 187, 6, 189, 5], ⟨areaIndex (2,5,7), true, (206719/1000000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (2,5,7), true, (206719/1000000)⟩, ⟨areaIndex (2,6,8), true, (141451/1000000)⟩, ⟨areaIndex (2,5,6), true, (28287/125000)⟩, ⟨areaIndex (0,4,6), true, (203091/1000000)⟩, ⟨areaIndex (0,5,7), true, (3842/15625)⟩, ⟨areaIndex (0,2,8), true, (463/4000)⟩, ⟨areaIndex (6,7,8), false, (126819/500000)⟩, ⟨areaIndex (2,7,8), true, (112027/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 45, [190, 22, 188, 3, 19, 216, 186], ⟨areaIndex (6,7,8), true, (10081/50000)⟩⟩, ⟨.polynomial 52, [191, 6, 19, 12, 1, 214, 10], ⟨areaIndex (2,5,6), true, (14369/62500)⟩⟩, ⟨.polynomial 54, [0, 176, 3], ⟨areaIndex (5,6,8), false, (436179/1000000)⟩⟩, ⟨.polynomial 58, [3, 177, 191], ⟨areaIndex (2,7,8), false, (101563/200000)⟩⟩, ⟨.polynomial 35, [194, 1, 3], ⟨areaIndex (5,7,8), false, (141559/1000000)⟩⟩, ⟨.polynomial 35, [195, 193, 4], ⟨areaIndex (5,6,8), true, (19381/50000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [192, 202, 10, 222, 227, 214, 4], ⟨areaIndex (2,6,7), true, (11749/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [190, 1, 220, 22, 190], ⟨areaIndex (0,5,6), false, (98847/250000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (0,5,6), false, (98847/250000)⟩, ⟨areaIndex (2,6,7), true, (11749/100000)⟩, ⟨areaIndex (5,6,8), true, (19381/50000)⟩, ⟨areaIndex (5,7,8), false, (141559/1000000)⟩, ⟨areaIndex (2,7,8), false, (101563/200000)⟩, ⟨areaIndex (5,6,8), false, (436179/1000000)⟩, ⟨areaIndex (2,5,6), true, (14369/62500)⟩, ⟨areaIndex (6,7,8), true, (10081/50000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,8,5), 6, 2,5, false⟩, [182, 2, 9, 6, 182], ⟨areaIndex (2,5,6), false, (278463/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,5, true⟩, [5, 8, 10, 2, 232, 13, 20], ⟨areaIndex (0,5,6), true, (352307/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 2,8, true⟩, [6, 9, 11, 3, 6], ⟨areaIndex (2,6,8), false, (37741/200000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 5,8, false⟩, [7, 10, 12, 4, 185, 6], ⟨areaIndex (5,6,8), false, (217597/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,6, true⟩, [0, 11, 200, 202, 4, 225], ⟨areaIndex (0,6,7), false, (3227/15625)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,8, true⟩, [1, 12, 201, 203, 187, 2], ⟨areaIndex (2,7,8), false, (125681/250000)⟩⟩, ⟨.polynomial 40, [4, 227, 8], ⟨areaIndex (0,5,8), true, (832927/1000000)⟩⟩, ⟨.polynomial 40, [198, 5, 228], ⟨areaIndex (5,6,8), false, (430701/1000000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (5,6,8), false, (430701/1000000)⟩, ⟨areaIndex (0,5,8), true, (832927/1000000)⟩, ⟨areaIndex (2,7,8), false, (125681/250000)⟩, ⟨areaIndex (0,6,7), false, (3227/15625)⟩, ⟨areaIndex (5,6,8), false, (217597/500000)⟩, ⟨areaIndex (2,6,8), false, (37741/200000)⟩, ⟨areaIndex (0,5,6), true, (352307/1000000)⟩, ⟨areaIndex (2,5,6), false, (278463/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 49, [9, 17, 15], ⟨areaIndex (2,7,8), true, (460561/1000000)⟩⟩, ⟨.polynomial 49, [3, 10, 18], ⟨areaIndex (6,7,8), false, (243783/1000000)⟩⟩, ⟨.polynomial 8, [8, 206, 3, 208, 2], ⟨areaIndex (0,5,7), true, (63981/250000)⟩⟩, ⟨.polynomial 57, [240, 209, 9, 12, 6], ⟨areaIndex (2,5,6), true, (242299/1000000)⟩⟩, ⟨.polynomial 46, [241, 14, 233, 0, 12], ⟨areaIndex (2,6,8), true, (37041/250000)⟩⟩, ⟨.polynomial 59, [14, 15, 0, 211, 3], ⟨areaIndex (2,5,6), true, (121667/500000)⟩⟩, ⟨.polynomial 59, [15, 16, 1, 212, 13], ⟨areaIndex (6,7,8), true, (213029/1000000)⟩⟩, ⟨.polynomial 51, [16, 211, 6, 213, 5], ⟨areaIndex (2,5,7), true, (110259/500000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (2,5,7), true, (110259/500000)⟩, ⟨areaIndex (6,7,8), true, (213029/1000000)⟩, ⟨areaIndex (2,5,6), true, (121667/500000)⟩, ⟨areaIndex (2,6,8), true, (37041/250000)⟩, ⟨areaIndex (2,5,6), true, (242299/1000000)⟩, ⟨areaIndex (0,5,7), true, (63981/250000)⟩, ⟨areaIndex (6,7,8), false, (243783/1000000)⟩, ⟨areaIndex (2,7,8), true, (460561/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 58, [0, 198, 212], ⟨areaIndex (2,7,8), false, (7719/15625)⟩⟩, ⟨.polynomial 35, [215, 213, 2], ⟨areaIndex (5,6,8), true, (399029/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [212, 222, 7, 242, 247, 234, 4], ⟨areaIndex (2,6,7), true, (29973/250000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 2,7, false⟩, [201, 1, 6, 5, 3, 2], ⟨areaIndex (2,6,7), false, (59403/500000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (2,6,7), false, (59403/500000)⟩, ⟨areaIndex (2,6,7), true, (29973/250000)⟩, ⟨areaIndex (5,6,8), true, (399029/1000000)⟩, ⟨areaIndex (2,7,8), false, (7719/15625)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8))) : False := by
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
  exact false_of_endpoints (index := areaIndex (2,6,7))
    (l := 1) (u := 0) (low := (29973/250000)) (high := (59403/500000))
    hstate24 (by decide +kernel) (by decide +kernel) (by norm_num)

end Stage1

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8))) : False := by
  have hbox := Stage0.phaseOne_box p hc hEHQ hACP hAEP hAEQ hAPR
  exact Stage1.excluded p hc hbox hEHQ hACP hAEP hAEQ hAPR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_EF.Rppmpm
