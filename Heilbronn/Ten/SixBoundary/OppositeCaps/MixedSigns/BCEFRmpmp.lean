module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCEF
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal

/-! The scalar contradiction of the BC/EF route rmpmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_EF.Rmpmp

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

def facts : List SFact := [Bracket.fact (0,4,6) false, Bracket.fact (2,4,6) false, Bracket.fact (6,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,9,2) true, Bracket.fact (7,9,0) true, Bracket.fact (6,9,2) true, Bracket.fact (6,9,0) true, Bracket.fact (6,5,8) false, Bracket.fact (6,5,3) false, Bracket.fact (7,8,1) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (4,6,1) false, Bracket.fact (7,2,4) true, Bracket.fact (7,2,1) false, Bracket.fact (7,0,4) true, Bracket.fact (7,0,3) true, Bracket.fact (7,0,5) false, Bracket.fact (6,0,5) false, Bracket.fact (2,6,8) false, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) false, Bracket.fact (3,5,7) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) false :: Bracket.fact (3,5,7) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, base_holds p hc⟩⟩⟩⟩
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
  have hf4 : SFact.Holds W (Bracket.fact (7,0,4) true) := by
    have hout : ¬ InTriangle (W 4) (W 0) (W 7) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 4 (j := 1) (k := 4) (by decide) (by decide)) ((hQ 4).le) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 7 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,1,4)) (sg := true) ht4 (by decide)) (Bracket.read_sound (b := (1,0,4)) (sg := true) ht4 (by decide))
    apply Bracket.fact_intro (7,0,4) true
    change 0 < sarea (W 7) (W 0) (W 4)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb5 := (Bracket.fact (7,0,4) true) :: tb4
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
  have hf7 : SFact.Holds W (Bracket.fact (4,6,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 4) (W 6) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 7 (j := 1) (k := 5) (by decide) (by decide)) ((hP 7).le) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 4 6 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,1)) (sg := true) ht7 (by decide)) (Bracket.read_sound (b := (3,4,1)) (sg := true) ht7 (by decide))
    apply Bracket.fact_intro (4,6,1) false
    exact h
  let tb8 := (Bracket.fact (4,6,1) false) :: tb7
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
  have hf14 : SFact.Holds W (Bracket.fact (6,5,8) false) := by
    have hout : ¬ InTriangle (W 8) (W 6) (W 5) (W 1) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hP 3)) (p.vertex_edge_nonneg 3 5) (p.vertex_edge_nonneg 3 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 5 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,1,8)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (1,6,8)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (6,5,8) false
    exact h
  let tb15 := (Bracket.fact (6,5,8) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (6,9,0) true) := by
    have hout : ¬ InTriangle (W 0) (W 9) (W 6) (W 5) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 6) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,5,0)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (5,9,0)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (6,9,0) true
    change 0 < sarea (W 6) (W 9) (W 0)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb16 := (Bracket.fact (6,9,0) true) :: tb15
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
  have hf17 : SFact.Holds W (Bracket.fact (7,9,0) true) := by
    have hout : ¬ InTriangle (W 0) (W 9) (W 7) (W 5) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 0).le) (p.vertex_edge_nonneg 0 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 7 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,0)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (5,9,0)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (7,9,0) true
    change 0 < sarea (W 7) (W 9) (W 0)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb18 := (Bracket.fact (7,9,0) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (7,9,2) true) := by
    have hout : ¬ InTriangle (W 2) (W 9) (W 7) (W 5) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 1 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 1).le) (p.vertex_edge_nonneg 1 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 7 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,2)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (5,9,2)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (7,9,2) true
    change 0 < sarea (W 7) (W 9) (W 2)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb19 := (Bracket.fact (7,9,2) true) :: tb18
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
  have hf23 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    have hp : InTriangle (W 7) (W 0) (W 4) (W 5) := ⟨Bracket.read_sound (b := (0,4,7)) (sg := true) ht23 (by decide), Bracket.read_sound (b := (4,5,7)) (sg := true) ht23 (by decide), Bracket.read_sound (b := (5,0,7)) (sg := true) ht23 (by decide)⟩
    have hout : ¬ InTriangle (W 6) (W 0) (W 4) (W 5) := by
      intro hq
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hq hp
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht23 (by decide)) (Bracket.read_sound (b := (5,0,6)) (sg := true) ht23 (by decide))
    apply Bracket.fact_intro (0,4,6) false
    exact h
  let tb24 := (Bracket.fact (0,4,6) false) :: tb23
  have ht24 : AllHold (SFact.Holds W) tb24 :=
    List.forall_mem_cons.mpr ⟨hf23,ht23⟩
  exact ht24

def seeds : List Endpoint := [⟨areaIndex (5,1,8), false, (2908323117/3465055000)⟩, ⟨areaIndex (4,5,1), false, (31657/55000)⟩, ⟨areaIndex (2,5,8), false, (2908323117/3465055000)⟩, ⟨areaIndex (2,4,5), false, (69/100)⟩, ⟨areaIndex (2,3,5), false, (189/251)⟩, ⟨areaIndex (2,3,4), false, (41580/63001)⟩, ⟨areaIndex (0,5,8), false, (220/251)⟩, ⟨areaIndex (0,4,8), false, (189/251)⟩, ⟨areaIndex (0,3,5), false, (220/251)⟩, ⟨areaIndex (5,6,8), true, (279/1000)⟩, ⟨areaIndex (5,6,7), true, (93/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,8), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,6), true, (279/1000)⟩, ⟨areaIndex (4,5,1), true, (279/1000)⟩, ⟨areaIndex (3,6,8), true, (93/1000)⟩, ⟨areaIndex (3,5,8), true, (93/1000)⟩, ⟨areaIndex (3,5,7), true, (93/1000)⟩, ⟨areaIndex (3,5,6), true, (279/1000)⟩, ⟨areaIndex (3,5,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,5), true, (31/251)⟩, ⟨areaIndex (2,5,8), true, (347/500)⟩, ⟨areaIndex (2,5,7), true, (93/1000)⟩, ⟨areaIndex (2,5,6), true, (93/1000)⟩, ⟨areaIndex (2,5,1), true, (190743992899/759275000000)⟩, ⟨areaIndex (2,4,6), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (23343/55000)⟩, ⟨areaIndex (2,4,5), true, (279/1000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (2,3,5), true, (347/500)⟩, ⟨areaIndex (0,7,8), true, (279/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,1,8), true, (279/1000)⟩, ⟨areaIndex (0,5,8), true, (347/500)⟩, ⟨areaIndex (0,3,5), true, (347/500)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,5), true, (556731883/3465055000)⟩, ⟨areaIndex (0,2,4), true, (556731883/3465055000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((2908323117/3465055000))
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
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (5,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,3,5,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,3,4,5,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,2,4,5,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,2,5,1,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,2,3,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,2,3,1,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,2,3,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,2,3,7,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,2,4,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,3,1,6,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨8,0,2,5,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C13

namespace C14
def rel : Relation := Relation.six 0 6 2 3 5 8
def clause : Clause := [(rel.index facts true).getD []]
end C14

namespace C15
def rel : Relation := Relation.six 0 8 2 4 5 6
def clause : Clause := [(rel.index facts false).getD []]
end C15

namespace C16
def rel : Relation := Relation.six 0 8 2 4 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C16

namespace C17
def rel : Relation := Relation.six 0 8 2 5 1 7
def clause : Clause := [(rel.index facts false).getD []]
end C17

namespace C18
def rel : Relation := Relation.six 0 8 3 4 5 6
def clause : Clause := [(rel.index facts false).getD []]
end C18

namespace C19
def rel : Relation := Relation.six 2 3 0 5 6 8
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.six 2 4 0 3 5 6
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def rel : Relation := Relation.six 2 5 0 3 6 8
def clause : Clause := [(rel.index facts false).getD []]
end C21

namespace C22
def rel : Relation := Relation.six 2 6 4 5 1 8
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def rel : Relation := Relation.six 3 5 0 2 4 6
def clause : Clause := [(rel.index facts false).getD []]
end C23

namespace C24
def rel : Relation := Relation.six 3 5 2 4 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C24

namespace C25
def rel : Relation := Relation.six 4 1 2 3 5 7
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.six 4 1 3 5 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def rel : Relation := Relation.six 4 1 5 6 7 8
def clause : Clause := [(rel.index facts false).getD []]
end C27

namespace C28
def rel : Relation := Relation.six 5 8 2 4 1 7
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [(rel.index facts false).getD []]
end C34

namespace C35
def rel : Relation := Relation.supportPent (5,4,8,3,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C36

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel true (by decide) (by decide +kernel),
    equation_clause hs C2.rel false (by decide) (by decide +kernel),
    equation_clause hs C3.rel false (by decide) (by decide +kernel),
    equation_clause hs C4.rel true (by decide) (by decide +kernel),
    equation_clause hs C5.rel true (by decide) (by decide +kernel),
    equation_clause hs C6.rel false (by decide) (by decide +kernel),
    equation_clause hs C7.rel true (by decide) (by decide +kernel),
    equation_clause hs C8.rel true (by decide) (by decide +kernel),
    equation_clause hs C9.rel false (by decide) (by decide +kernel),
    equation_clause hs C10.rel true (by decide) (by decide +kernel),
    equation_clause hs C11.rel true (by decide) (by decide +kernel),
    equation_clause hs C12.rel true (by decide) (by decide +kernel),
    equation_clause hs C13.rel false (by decide) (by decide +kernel),
    equation_clause hs C14.rel true (by decide) (by decide +kernel),
    equation_clause hs C15.rel false (by decide) (by decide +kernel),
    equation_clause hs C16.rel false (by decide) (by decide +kernel),
    equation_clause hs C17.rel false (by decide) (by decide +kernel),
    equation_clause hs C18.rel false (by decide) (by decide +kernel),
    equation_clause hs C19.rel true (by decide) (by decide +kernel),
    equation_clause hs C20.rel true (by decide) (by decide +kernel),
    equation_clause hs C21.rel false (by decide) (by decide +kernel),
    equation_clause hs C22.rel true (by decide) (by decide +kernel),
    equation_clause hs C23.rel false (by decide) (by decide +kernel),
    equation_clause hs C24.rel false (by decide) (by decide +kernel),
    equation_clause hs C25.rel true (by decide) (by decide +kernel),
    equation_clause hs C26.rel true (by decide) (by decide +kernel),
    equation_clause hs C27.rel false (by decide) (by decide +kernel),
    equation_clause hs C28.rel true (by decide) (by decide +kernel),
    equation_clause hs C29.rel true (by decide) (by decide +kernel),
    equation_clause hs C30.rel true (by decide) (by decide +kernel),
    equation_clause hs C31.rel true (by decide) (by decide +kernel),
    equation_clause hs C32.rel true (by decide) (by decide +kernel),
    equation_clause hs C33.rel true (by decide) (by decide +kernel),
    equation_clause hs C34.rel false (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (5,4,8,3,6) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C36.terms (by simpa [C36.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [4, 32, 19], ⟨areaIndex (2,5,6), false, (380989/1000000)⟩⟩, ⟨.polynomial 0, [5, 33, 27], ⟨areaIndex (3,5,6), false, (566989/1000000)⟩⟩, ⟨.polynomial 1, [6, 27, 20], ⟨areaIndex (2,3,7), false, (566989/1000000)⟩⟩, ⟨.polynomial 2, [45, 27, 43, 34, 7], ⟨areaIndex (0,2,8), true, (52779/500000)⟩⟩, ⟨.polynomial 3, [37, 32, 36, 34, 9], ⟨areaIndex (2,5,6), true, (68553/500000)⟩⟩, ⟨.polynomial 4, [47, 22, 43, 36, 9], ⟨areaIndex (0,3,8), true, (243/2500)⟩⟩, ⟨.polynomial 5, [39, 27, 37, 29, 11], ⟨areaIndex (3,5,8), true, (23039/200000)⟩⟩, ⟨.polynomial 6, [36, 21, 35, 22, 10], ⟨areaIndex (4,1,6), true, (3269/15625)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (4,1,6), true, (3269/15625)⟩, ⟨areaIndex (3,5,8), true, (23039/200000)⟩, ⟨areaIndex (0,3,8), true, (243/2500)⟩, ⟨areaIndex (2,5,6), true, (68553/500000)⟩, ⟨areaIndex (0,2,8), true, (52779/500000)⟩, ⟨areaIndex (2,3,7), false, (566989/1000000)⟩, ⟨areaIndex (3,5,6), false, (566989/1000000)⟩, ⟨areaIndex (2,5,6), false, (380989/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [48, 27, 46, 3, 12], ⟨areaIndex (0,5,6), true, (185897/1000000)⟩⟩, ⟨.polynomial 8, [36, 28, 4, 29, 13], ⟨areaIndex (5,1,6), true, (170361/1000000)⟩⟩, ⟨.polynomial 9, [43, 20, 5, 28, 8], ⟨areaIndex (2,5,7), true, (136321/1000000)⟩⟩, ⟨.polynomial 10, [0, 4, 35, 29, 15], ⟨areaIndex (5,7,8), true, (106569/1000000)⟩⟩, ⟨.polynomial 11, [39, 24, 36, 27, 15], ⟨areaIndex (5,1,8), true, (314477/1000000)⟩⟩, ⟨.polynomial 12, [33, 23, 31, 3, 11], ⟨areaIndex (5,1,7), true, (48779/500000)⟩⟩, ⟨.polynomial 13, [10, 23, 49, 38, 20], ⟨areaIndex (2,6,8), true, (107237/1000000)⟩⟩, ⟨.polynomial 14, [48, 50, 8, 54, 46, 6, 17], ⟨areaIndex (0,3,6), true, (55129/500000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (0,3,6), true, (55129/500000)⟩, ⟨areaIndex (2,6,8), true, (107237/1000000)⟩, ⟨areaIndex (5,1,7), true, (48779/500000)⟩, ⟨areaIndex (5,1,8), true, (314477/1000000)⟩, ⟨areaIndex (5,7,8), true, (106569/1000000)⟩, ⟨areaIndex (2,5,7), true, (136321/1000000)⟩, ⟨areaIndex (5,1,6), true, (170361/1000000)⟩, ⟨areaIndex (0,5,6), true, (185897/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [46, 51, 30, 12, 44, 53, 23], ⟨areaIndex (2,5,6), true, (39821/250000)⟩⟩, ⟨.polynomial 15, [47, 52, 31, 13, 45, 54, 16], ⟨areaIndex (0,4,8), true, (314811/1000000)⟩⟩, ⟨.polynomial 16, [47, 53, 10, 14, 46, 54, 25], ⟨areaIndex (2,1,6), true, (58103/500000)⟩⟩, ⟨.polynomial 17, [46, 53, 5, 15, 8, 55, 25], ⟨areaIndex (2,1,7), true, (33777/250000)⟩⟩, ⟨.polynomial 18, [43, 55, 34, 14, 39, 2, 26], ⟨areaIndex (3,4,6), true, (144253/1000000)⟩⟩, ⟨.polynomial 19, [12, 52, 30, 63, 56, 54, 27], ⟨areaIndex (2,3,6), true, (30741/250000)⟩⟩, ⟨.polynomial 20, [60, 50, 41, 63, 6, 52, 27], ⟨areaIndex (0,5,6), true, (212323/1000000)⟩⟩, ⟨.polynomial 21, [39, 63, 58, 56, 17, 6, 25], ⟨areaIndex (0,3,6), true, (22629/200000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (0,3,6), true, (22629/200000)⟩, ⟨areaIndex (0,5,6), true, (212323/1000000)⟩, ⟨areaIndex (2,3,6), true, (30741/250000)⟩, ⟨areaIndex (3,4,6), true, (144253/1000000)⟩, ⟨areaIndex (2,1,7), true, (33777/250000)⟩, ⟨areaIndex (2,1,6), true, (58103/500000)⟩, ⟨areaIndex (0,4,8), true, (314811/1000000)⟩, ⟨areaIndex (2,5,6), true, (39821/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 22, [39, 9, 11, 52, 36, 5, 23], ⟨areaIndex (4,1,8), true, (9183/50000)⟩⟩, ⟨.polynomial 23, [66, 44, 53, 63, 64, 48, 29], ⟨areaIndex (0,4,6), true, (321/2000)⟩⟩, ⟨.polynomial 24, [55, 45, 7, 49, 54, 46, 30], ⟨areaIndex (4,1,6), true, (3574/15625)⟩⟩, ⟨.polynomial 25, [60, 38, 45, 56, 16, 49, 24], ⟨areaIndex (4,5,1), true, (28549/100000)⟩⟩, ⟨.polynomial 26, [47, 39, 38, 50, 46, 1, 29], ⟨areaIndex (3,6,7), true, (150613/1000000)⟩⟩, ⟨.polynomial 27, [39, 4, 17, 2, 38, 40, 30], ⟨areaIndex (6,7,8), true, (23421/200000)⟩⟩, ⟨.polynomial 28, [59, 18, 41, 54, 10, 42, 30], ⟨areaIndex (2,4,7), true, (29151/200000)⟩⟩, ⟨.polynomial 29, [7, 5, 10], ⟨areaIndex (0,3,4), true, (208949/500000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (0,3,4), true, (208949/500000)⟩, ⟨areaIndex (2,4,7), true, (29151/200000)⟩, ⟨areaIndex (6,7,8), true, (23421/200000)⟩, ⟨areaIndex (3,6,7), true, (150613/1000000)⟩, ⟨areaIndex (4,5,1), true, (28549/100000)⟩, ⟨areaIndex (4,1,6), true, (3574/15625)⟩, ⟨areaIndex (0,4,6), true, (321/2000)⟩, ⟨areaIndex (4,1,8), true, (9183/50000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 30, [10, 60, 11], ⟨areaIndex (2,3,4), true, (360217/1000000)⟩⟩, ⟨.polynomial 31, [37, 11, 16], ⟨areaIndex (3,5,6), false, (470741/1000000)⟩⟩, ⟨.polynomial 32, [3, 23, 47], ⟨areaIndex (2,4,5), true, (93769/250000)⟩⟩, ⟨.polynomial 33, [53, 6, 45], ⟨areaIndex (3,5,6), true, (336613/1000000)⟩⟩, ⟨.polynomial 34, [46, 24, 6], ⟨areaIndex (5,6,8), true, (158337/500000)⟩⟩, ⟨.polynomial 35, [51, 3], ⟨areaIndex (3,4,5), true, (18827/125000)⟩⟩, ⟨.polynomial 36, [5], ⟨areaIndex (2,3,1), true, (360217/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,4, false⟩, [47, 3, 16, 15, 7, 1], ⟨areaIndex (3,4,6), true, (89967/500000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (3,4,6), true, (89967/500000)⟩, ⟨areaIndex (2,3,1), true, (360217/1000000)⟩, ⟨areaIndex (3,4,5), true, (18827/125000)⟩, ⟨areaIndex (5,6,8), true, (158337/500000)⟩, ⟨areaIndex (3,5,6), true, (336613/1000000)⟩, ⟨areaIndex (2,4,5), true, (93769/250000)⟩, ⟨areaIndex (3,5,6), false, (470741/1000000)⟩, ⟨areaIndex (2,3,4), true, (360217/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [46, 3, 75, 17, 82, 73, 71], ⟨areaIndex (2,3,6), true, (4899/31250)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,5, true⟩, [46, 1, 69, 0, 74, 6], ⟨areaIndex (2,5,6), true, (46721/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, true⟩, [47, 2, 70, 1, 3, 71], ⟨areaIndex (2,1,6), true, (151571/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [48, 3, 71, 2, 70, 63, 15], ⟨areaIndex (5,1,6), true, (70941/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 2,5, false⟩, [48, 8, 2, 3, 48], ⟨areaIndex (2,5,6), false, (32451/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 3,5, true⟩, [49, 9, 3, 4, 49], ⟨areaIndex (3,5,6), false, (409337/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 2,6, true⟩, [0, 56, 17, 64, 5, 1], ⟨areaIndex (2,6,7), false, (106027/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,5, false⟩, [1, 57, 18, 65, 9, 61], ⟨areaIndex (4,5,7), true, (97607/1000000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (4,5,7), true, (97607/1000000)⟩, ⟨areaIndex (2,6,7), false, (106027/1000000)⟩, ⟨areaIndex (3,5,6), false, (409337/1000000)⟩, ⟨areaIndex (2,5,6), false, (32451/125000)⟩, ⟨areaIndex (5,1,6), true, (70941/250000)⟩, ⟨areaIndex (2,1,6), true, (151571/1000000)⟩, ⟨areaIndex (2,5,6), true, (46721/250000)⟩, ⟨areaIndex (2,3,6), true, (4899/31250)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [2, 58, 19, 66, 68, 4], ⟨areaIndex (5,1,7), true, (2514/15625)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [50, 0, 60, 1, 77, 7, 6], ⟨areaIndex (2,6,7), true, (118101/1000000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (2,6,7), true, (118101/1000000)⟩, ⟨areaIndex (5,1,7), true, (2514/15625)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7))) : False := by
  have hs := signs_hold p hc hEHQ hACP hAPR hCFQ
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
  exact false_of_endpoints (index := areaIndex (2,6,7))
    (l := 0) (u := 3) (low := (118101/1000000)) (high := (106027/1000000))
    hstate6 (by decide +kernel) (by decide +kernel) (by norm_num)

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_EF.Rmpmp
