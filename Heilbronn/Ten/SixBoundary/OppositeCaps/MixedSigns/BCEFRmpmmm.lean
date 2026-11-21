module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCEF
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal

/-! The scalar contradiction of the BC/EF route rmpmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_EF.Rmpmmm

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

def facts : List SFact := [Bracket.fact (0,4,6) false, Bracket.fact (2,4,6) false, Bracket.fact (6,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,9,3) true, Bracket.fact (7,9,2) true, Bracket.fact (7,9,0) true, Bracket.fact (6,9,2) true, Bracket.fact (6,9,0) true, Bracket.fact (6,5,8) false, Bracket.fact (6,5,3) false, Bracket.fact (7,8,1) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,1) true, Bracket.fact (4,6,1) false, Bracket.fact (7,2,4) true, Bracket.fact (7,2,1) false, Bracket.fact (7,0,4) true, Bracket.fact (7,0,3) true, Bracket.fact (7,0,5) false, Bracket.fact (6,0,5) false, Bracket.fact (2,6,8) false, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) false, Bracket.fact (3,5,7) false, Bracket.fact (4,7,9) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) false :: Bracket.fact (3,5,7) false :: Bracket.fact (4,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, base_holds p hc⟩⟩⟩⟩⟩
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
  have hf9 : SFact.Holds W (Bracket.fact (7,8,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        ((hQ 0)) (p.vertex_edge_nonneg 0 3) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,0)) (sg := true) ht9 (by decide)) (Bracket.read_sound (b := (4,7,0)) (sg := true) ht9 (by decide))
    apply Bracket.fact_intro (7,8,0) false
    exact h
  let tb10 := (Bracket.fact (7,8,0) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (7,8,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hQ 1)) (p.vertex_edge_nonneg 1 3) (p.vertex_edge_nonneg 1 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,2)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (4,7,2)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (7,8,2) false
    exact h
  let tb11 := (Bracket.fact (7,8,2) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (7,8,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hQ 7)) (p.vertex_edge_nonneg 7 3) (p.vertex_edge_nonneg 7 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,1)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (4,7,1)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (7,8,1) false
    exact h
  let tb12 := (Bracket.fact (7,8,1) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (6,5,3) false) := by
    have hout : ¬ InTriangle (W 3) (W 6) (W 5) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        ((hP 2)) (p.vertex_edge_nonneg 2 5) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 5 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,1,3)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (1,6,3)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (6,5,3) false
    exact h
  let tb13 := (Bracket.fact (6,5,3) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (6,5,8) false) := by
    have hout : ¬ InTriangle (W 8) (W 6) (W 5) (W 1) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hP 3)) (p.vertex_edge_nonneg 3 5) (p.vertex_edge_nonneg 3 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 5 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,1,8)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (1,6,8)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (6,5,8) false
    exact h
  let tb14 := (Bracket.fact (6,5,8) false) :: tb13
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

def seeds : List Endpoint := [⟨areaIndex (4,8,9), false, (1990252117/2772044000)⟩, ⟨areaIndex (4,1,9), false, (31657/55000)⟩, ⟨areaIndex (4,5,8), false, (27134527/55220000)⟩, ⟨areaIndex (4,5,1), false, (31657/55000)⟩, ⟨areaIndex (3,1,9), false, (69/100)⟩, ⟨areaIndex (3,4,9), false, (2908323117/3465055000)⟩, ⟨areaIndex (3,4,1), false, (220/251)⟩, ⟨areaIndex (3,4,5), false, (31657/55000)⟩, ⟨areaIndex (2,4,9), false, (220/251)⟩, ⟨areaIndex (2,4,8), false, (41580/63001)⟩, ⟨areaIndex (2,4,1), false, (220/251)⟩, ⟨areaIndex (2,4,5), false, (69/100)⟩, ⟨areaIndex (2,3,1), false, (41580/63001)⟩, ⟨areaIndex (2,3,5), false, (189/251)⟩, ⟨areaIndex (2,3,4), false, (41580/63001)⟩, ⟨areaIndex (0,1,8), false, (189/251)⟩, ⟨areaIndex (0,5,8), false, (220/251)⟩, ⟨areaIndex (0,5,1), false, (41580/63001)⟩, ⟨areaIndex (0,4,9), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,4,8), false, (189/251)⟩, ⟨areaIndex (0,4,1), false, (189/251)⟩, ⟨areaIndex (0,4,5), false, (69/100)⟩, ⟨areaIndex (0,3,1), false, (41580/63001)⟩, ⟨areaIndex (5,7,9), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (4,7,9), true, (93/1000)⟩, ⟨areaIndex (4,7,8), true, (93/1000)⟩, ⟨areaIndex (4,6,9), true, (279/1000)⟩, ⟨areaIndex (4,1,9), true, (279/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,9), true, (93/1000)⟩, ⟨areaIndex (4,5,8), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,6), true, (279/1000)⟩, ⟨areaIndex (4,5,1), true, (279/1000)⟩, ⟨areaIndex (3,6,9), true, (93/1000)⟩, ⟨areaIndex (3,6,8), true, (93/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,7), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,5), true, (279/1000)⟩, ⟨areaIndex (2,6,8), true, (93/1000)⟩, ⟨areaIndex (2,1,9), true, (93/1000)⟩, ⟨areaIndex (2,5,1), true, (190743992899/759275000000)⟩, ⟨areaIndex (2,4,9), true, (279/1000)⟩, ⟨areaIndex (2,4,8), true, (279/1000)⟩, ⟨areaIndex (2,4,6), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (23343/55000)⟩, ⟨areaIndex (2,4,5), true, (279/1000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (2,3,1), true, (279/1000)⟩, ⟨areaIndex (2,3,4), true, (279/1000)⟩, ⟨areaIndex (0,8,9), true, (279/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,1,8), true, (279/1000)⟩, ⟨areaIndex (0,5,9), true, (93/1000)⟩, ⟨areaIndex (0,4,9), true, (279/1000)⟩, ⟨areaIndex (0,4,8), true, (279/1000)⟩, ⟨areaIndex (0,4,7), true, (93/1000)⟩, ⟨areaIndex (0,4,5), true, (279/1000)⟩, ⟨areaIndex (0,3,9), true, (279/1000)⟩, ⟨areaIndex (0,3,8), true, (93/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,1), true, (279/1000)⟩, ⟨areaIndex (0,3,5), true, (23343/55000)⟩, ⟨areaIndex (0,2,9), true, (93/1000)⟩, ⟨areaIndex (0,2,8), true, (93/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,5), true, (556731883/3465055000)⟩, ⟨areaIndex (0,2,4), true, (556731883/3465055000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,8,9) false (1990252117/2772044000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((1990252117/2772044000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((31657/55000))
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
    cap_seed hs (4,5,1) true (31657/55000) (by decide) (by decide +kernel) (by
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
    cap_seed hs (3,4,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((2908323117/3465055000))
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
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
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
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (190743992899/759275000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-190743992899/759275000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C1

namespace C2
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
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
def rel : Relation := Relation.plucker ⟨5,3,1,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C12

namespace C13
def rel : Relation := Relation.six 0 8 2 4 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C13

namespace C14
def rel : Relation := Relation.six 0 8 2 4 6 9
def clause : Clause := [(rel.index facts true).getD []]
end C14

namespace C15
def rel : Relation := Relation.six 0 8 3 4 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C15

namespace C16
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C16

namespace C17
def rel : Relation := Relation.six 2 4 0 3 6 9
def clause : Clause := [(rel.index facts false).getD []]
end C17

namespace C18
def rel : Relation := Relation.six 2 4 3 1 6 8
def clause : Clause := [(rel.index facts true).getD []]
end C18

namespace C19
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C19

namespace C20
def rel : Relation := Relation.six 3 5 0 4 7 9
def clause : Clause := [(rel.index facts false).getD []]
end C20

namespace C21
def rel : Relation := Relation.six 3 5 4 1 7 9
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [(rel.index facts false).getD []]
end C22

namespace C23
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [(rel.index facts false).getD []]
end C23

namespace C24
def rel : Relation := Relation.six 4 1 3 5 7 9
def clause : Clause := [(rel.index facts false).getD []]
end C24

namespace C25
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C27

namespace C28
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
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
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C36

namespace C37
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def rel : Relation := Relation.supportPent (5,6,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def terms : SignedPoly := earSupportTerms (9,1,0,8,4) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C45

namespace C46
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C46

namespace C47
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C48

namespace C49
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C49

namespace C50
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C50

namespace C51
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C54

namespace C55
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [(rel.index facts false).getD []]
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨3,2,4,8,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨4,3,1,7,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C59

namespace C60
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C60

namespace C61
def rel : Relation := Relation.six 2 6 3 4 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C61

namespace C62
def rel : Relation := Relation.six 3 6 0 4 1 9
def clause : Clause := [(rel.index facts false).getD []]
end C62

namespace C63
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C63

namespace C64
def rel : Relation := Relation.six 4 7 2 3 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C64

namespace C65
def rel : Relation := Relation.six 5 7 0 3 4 1
def clause : Clause := [(rel.index facts true).getD []]
end C65

namespace C66
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C66

namespace C67
def rel : Relation := Relation.six 6 8 3 4 1 9
def clause : Clause := [(rel.index facts true).getD []]
end C67

namespace C68
def rel : Relation := Relation.six 7 9 2 3 4 1
def clause : Clause := [(rel.index facts false).getD []]
end C68

namespace C69
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C69

namespace C70
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C70

namespace C71
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [(rel.index facts true).getD []]
end C71

namespace C72
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C72

namespace C73
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C73

namespace C74
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨2,3,4,1,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨3,2,4,1,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C80

namespace C81
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [(rel.index facts false).getD []]
end C81

namespace C82
def rel : Relation := Relation.six 4 9 0 3 5 7
def clause : Clause := [(rel.index facts false).getD []]
end C82

namespace C83
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C83

namespace C84
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨3,2,4,5,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨5,2,3,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C87

namespace C88
def rel : Relation := Relation.six 3 5 0 2 4 6
def clause : Clause := [(rel.index facts false).getD []]
end C88

namespace C89
def rel : Relation := Relation.six 4 7 0 1 8 9
def clause : Clause := [(rel.index facts false).getD []]
end C89

namespace C90
def rel : Relation := Relation.six 4 9 0 5 1 8
def clause : Clause := [(rel.index facts false).getD []]
end C90

namespace C91
def rel : Relation := Relation.six 4 9 2 5 1 7
def clause : Clause := [(rel.index facts false).getD []]
end C91

namespace C92
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨5,2,3,7,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C93

namespace C94
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨9,0,3,4,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C95

namespace C96
def terms : SignedPoly := earSupportTerms (1,5,4,6,2) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C96

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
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
    equation_clause hs C14.rel true (by decide) (by decide +kernel),
    equation_clause hs C15.rel false (by decide) (by decide +kernel),
    equation_clause hs C16.rel true (by decide) (by decide +kernel),
    equation_clause hs C17.rel false (by decide) (by decide +kernel),
    equation_clause hs C18.rel true (by decide) (by decide +kernel),
    equation_clause hs C19.rel false (by decide) (by decide +kernel),
    equation_clause hs C20.rel false (by decide) (by decide +kernel),
    equation_clause hs C21.rel true (by decide) (by decide +kernel),
    equation_clause hs C22.rel false (by decide) (by decide +kernel),
    equation_clause hs C23.rel false (by decide) (by decide +kernel),
    equation_clause hs C24.rel false (by decide) (by decide +kernel),
    equation_clause hs C25.rel true (by decide) (by decide +kernel),
    equation_clause hs C26.rel true (by decide) (by decide +kernel),
    equation_clause hs C27.rel false (by decide) (by decide +kernel),
    equation_clause hs C28.rel true (by decide) (by decide +kernel),
    equation_clause hs C29.rel true (by decide) (by decide +kernel),
    equation_clause hs C30.rel false (by decide) (by decide +kernel),
    equation_clause hs C31.rel true (by decide) (by decide +kernel),
    equation_clause hs C32.rel true (by decide) (by decide +kernel),
    equation_clause hs C33.rel true (by decide) (by decide +kernel),
    equation_clause hs C34.rel true (by decide) (by decide +kernel),
    equation_clause hs C35.rel true (by decide) (by decide +kernel),
    equation_clause hs C36.rel false (by decide) (by decide +kernel),
    equation_clause hs C37.rel true (by decide) (by decide +kernel),
    equation_clause hs C38.rel true (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (5,6,3,8,4) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C40.terms (by
      have h := p.upper_area.1
      norm_num [C40.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C41.terms (by
      have h := p.upper_area.2
      norm_num [C41.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 9 1 0 8 4 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (9,1,0) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,1,0) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,0,8) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,0,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,8,4) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,8,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    equation_clause hs C43.rel true (by decide) (by decide +kernel),
    equation_clause hs C44.rel true (by decide) (by decide +kernel),
    equation_clause hs C45.rel true (by decide) (by decide +kernel),
    equation_clause hs C46.rel false (by decide) (by decide +kernel),
    equation_clause hs C47.rel true (by decide) (by decide +kernel),
    equation_clause hs C48.rel false (by decide) (by decide +kernel),
    equation_clause hs C49.rel false (by decide) (by decide +kernel),
    equation_clause hs C50.rel false (by decide) (by decide +kernel),
    equation_clause hs C51.rel true (by decide) (by decide +kernel),
    equation_clause hs C52.rel true (by decide) (by decide +kernel),
    equation_clause hs C53.rel true (by decide) (by decide +kernel),
    equation_clause hs C54.rel false (by decide) (by decide +kernel),
    equation_clause hs C55.rel true (by decide) (by decide +kernel),
    equation_clause hs C56.rel false (by decide) (by decide +kernel),
    equation_clause hs C57.rel false (by decide) (by decide +kernel),
    equation_clause hs C58.rel false (by decide) (by decide +kernel),
    equation_clause hs C59.rel false (by decide) (by decide +kernel),
    equation_clause hs C60.rel false (by decide) (by decide +kernel),
    equation_clause hs C61.rel true (by decide) (by decide +kernel),
    equation_clause hs C62.rel false (by decide) (by decide +kernel),
    equation_clause hs C63.rel false (by decide) (by decide +kernel),
    equation_clause hs C64.rel false (by decide) (by decide +kernel),
    equation_clause hs C65.rel true (by decide) (by decide +kernel),
    equation_clause hs C66.rel false (by decide) (by decide +kernel),
    equation_clause hs C67.rel true (by decide) (by decide +kernel),
    equation_clause hs C68.rel false (by decide) (by decide +kernel),
    equation_clause hs C69.rel true (by decide) (by decide +kernel),
    equation_clause hs C70.rel false (by decide) (by decide +kernel),
    equation_clause hs C71.rel true (by decide) (by decide +kernel),
    signed_clause hs C72.terms (by simpa [C72.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    equation_clause hs C73.rel true (by decide) (by decide +kernel),
    equation_clause hs C74.rel true (by decide) (by decide +kernel),
    equation_clause hs C75.rel false (by decide) (by decide +kernel),
    equation_clause hs C76.rel true (by decide) (by decide +kernel),
    equation_clause hs C77.rel true (by decide) (by decide +kernel),
    equation_clause hs C78.rel true (by decide) (by decide +kernel),
    equation_clause hs C79.rel true (by decide) (by decide +kernel),
    equation_clause hs C80.rel false (by decide) (by decide +kernel),
    equation_clause hs C81.rel false (by decide) (by decide +kernel),
    equation_clause hs C82.rel false (by decide) (by decide +kernel),
    equation_clause hs C83.rel true (by decide) (by decide +kernel),
    equation_clause hs C84.rel true (by decide) (by decide +kernel),
    equation_clause hs C85.rel true (by decide) (by decide +kernel),
    equation_clause hs C86.rel true (by decide) (by decide +kernel),
    equation_clause hs C87.rel true (by decide) (by decide +kernel),
    equation_clause hs C88.rel false (by decide) (by decide +kernel),
    equation_clause hs C89.rel false (by decide) (by decide +kernel),
    equation_clause hs C90.rel false (by decide) (by decide +kernel),
    equation_clause hs C91.rel false (by decide) (by decide +kernel),
    equation_clause hs C92.rel true (by decide) (by decide +kernel),
    equation_clause hs C93.rel true (by decide) (by decide +kernel),
    equation_clause hs C94.rel true (by decide) (by decide +kernel),
    equation_clause hs C95.rel true (by decide) (by decide +kernel),
    ear_support_clause hs 1 5 4 6 2 false (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (1,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,6) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,6,2) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,6,2) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [14, 52, 48], ⟨areaIndex (3,4,6), false, (47399/100000)⟩⟩, ⟨.polynomial 1, [8, 39, 33], ⟨areaIndex (3,4,7), false, (194791/500000)⟩⟩, ⟨.polynomial 2, [5, 34, 31], ⟨areaIndex (5,1,7), false, (194791/500000)⟩⟩, ⟨.polynomial 3, [71, 40, 69, 42, 25], ⟨areaIndex (3,5,6), true, (11961/100000)⟩⟩, ⟨.polynomial 4, [45, 40, 44, 41, 3], ⟨areaIndex (3,1,8), true, (1269/12500)⟩⟩, ⟨.polynomial 5, [54, 38, 53, 39, 16], ⟨areaIndex (4,1,6), true, (3269/15625)⟩⟩, ⟨.polynomial 6, [56, 35, 55, 38, 9], ⟨areaIndex (2,4,7), true, (22731/200000)⟩⟩, ⟨.polynomial 7, [56, 38, 54, 41, 18], ⟨areaIndex (4,1,8), true, (170017/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (4,1,8), true, (170017/1000000)⟩, ⟨areaIndex (2,4,7), true, (22731/200000)⟩, ⟨areaIndex (4,1,6), true, (3269/15625)⟩, ⟨areaIndex (3,1,8), true, (1269/12500)⟩, ⟨areaIndex (3,5,6), true, (11961/100000)⟩, ⟨areaIndex (5,1,7), false, (194791/500000)⟩, ⟨areaIndex (3,4,7), false, (194791/500000)⟩, ⟨areaIndex (3,4,6), false, (47399/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [50, 37, 49, 40, 11], ⟨areaIndex (3,4,7), true, (22731/200000)⟩⟩, ⟨.polynomial 9, [77, 41, 72, 47, 16], ⟨areaIndex (0,5,7), true, (22731/200000)⟩⟩, ⟨.polynomial 10, [49, 42, 48, 44, 17], ⟨areaIndex (5,1,7), true, (22731/200000)⟩⟩, ⟨.polynomial 11, [50, 34, 49, 35, 8], ⟨areaIndex (3,5,9), true, (30879/250000)⟩⟩, ⟨.polynomial 12, [79, 40, 69, 53, 16], ⟨areaIndex (0,4,1), true, (170017/1000000)⟩⟩, ⟨.polynomial 12, [80, 41, 70, 54, 33], ⟨areaIndex (3,1,9), true, (31159/200000)⟩⟩, ⟨.polynomial 13, [63, 70, 8, 84, 62, 72, 33], ⟨areaIndex (2,1,6), true, (112717/1000000)⟩⟩, ⟨.polynomial 14, [63, 70, 42, 85, 61, 71, 34], ⟨areaIndex (2,6,9), true, (6461/62500)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (2,6,9), true, (6461/62500)⟩, ⟨areaIndex (2,1,6), true, (112717/1000000)⟩, ⟨areaIndex (3,1,9), true, (31159/200000)⟩, ⟨areaIndex (0,4,1), true, (170017/1000000)⟩, ⟨areaIndex (3,5,9), true, (30879/250000)⟩, ⟨areaIndex (5,1,7), true, (22731/200000)⟩, ⟨areaIndex (0,5,7), true, (22731/200000)⟩, ⟨areaIndex (3,4,7), true, (22731/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [57, 72, 10, 81, 53, 77, 31], ⟨areaIndex (3,4,6), true, (112717/1000000)⟩⟩, ⟨.polynomial 16, [84, 65, 54, 91, 83, 66, 31], ⟨areaIndex (0,1,6), true, (121759/1000000)⟩⟩, ⟨.polynomial 17, [84, 64, 53, 92, 82, 66, 32], ⟨areaIndex (0,6,9), true, (25317/250000)⟩⟩, ⟨.polynomial 18, [56, 66, 55, 68, 14, 67, 33], ⟨areaIndex (1,6,8), true, (7089/62500)⟩⟩, ⟨.polynomial 19, [62, 5, 54, 72, 59, 68, 26], ⟨areaIndex (2,5,6), true, (22103/200000)⟩⟩, ⟨.polynomial 20, [83, 9, 46, 89, 81, 59, 28], ⟨areaIndex (0,7,9), true, (33403/250000)⟩⟩, ⟨.polynomial 21, [51, 10, 47, 61, 50, 60, 29], ⟨areaIndex (1,7,9), true, (33403/250000)⟩⟩, ⟨.polynomial 22, [97, 60, 71, 90, 94, 64, 35], ⟨areaIndex (0,4,6), true, (121759/1000000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (0,4,6), true, (121759/1000000)⟩, ⟨areaIndex (1,7,9), true, (33403/250000)⟩, ⟨areaIndex (0,7,9), true, (33403/250000)⟩, ⟨areaIndex (2,5,6), true, (22103/200000)⟩, ⟨areaIndex (1,6,8), true, (7089/62500)⟩, ⟨areaIndex (0,6,9), true, (25317/250000)⟩, ⟨areaIndex (0,1,6), true, (121759/1000000)⟩, ⟨areaIndex (3,4,6), true, (112717/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [0, 19, 80, 65, 85, 61, 46], ⟨areaIndex (4,6,8), true, (14731/125000)⟩⟩, ⟨.polynomial 24, [63, 53, 48, 66, 13, 54, 28], ⟨areaIndex (3,7,9), true, (33403/250000)⟩⟩, ⟨.polynomial 25, [80, 15, 75, 64, 79, 58, 32], ⟨areaIndex (2,5,7), true, (110813/1000000)⟩⟩, ⟨.polynomial 26, [93, 9, 64], ⟨areaIndex (0,3,1), true, (307759/1000000)⟩⟩, ⟨.polynomial 27, [94, 9, 63], ⟨areaIndex (0,3,9), true, (71817/250000)⟩⟩, ⟨.polynomial 28, [91, 19, 61], ⟨areaIndex (0,4,5), true, (59931/200000)⟩⟩, ⟨.polynomial 29, [6, 86, 5], ⟨areaIndex (0,4,8), true, (332607/1000000)⟩⟩, ⟨.polynomial 30, [93, 9, 56], ⟨areaIndex (0,4,9), true, (79903/250000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (0,4,9), true, (79903/250000)⟩, ⟨areaIndex (0,4,8), true, (332607/1000000)⟩, ⟨areaIndex (0,4,5), true, (59931/200000)⟩, ⟨areaIndex (0,3,9), true, (71817/250000)⟩, ⟨areaIndex (0,3,1), true, (307759/1000000)⟩, ⟨areaIndex (2,5,7), true, (110813/1000000)⟩, ⟨areaIndex (3,7,9), true, (33403/250000)⟩, ⟨areaIndex (4,6,8), true, (14731/125000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [84, 80, 15], ⟨areaIndex (2,3,4), true, (298717/1000000)⟩⟩, ⟨.polynomial 32, [85, 12, 29], ⟨areaIndex (2,3,5), true, (517/1600)⟩⟩, ⟨.polynomial 33, [86, 19, 71], ⟨areaIndex (2,3,1), true, (298717/1000000)⟩⟩, ⟨.polynomial 34, [28, 8, 67], ⟨areaIndex (2,4,5), true, (79367/250000)⟩⟩, ⟨.polynomial 35, [27, 74, 68], ⟨areaIndex (3,4,5), true, (59931/200000)⟩⟩, ⟨.polynomial 36, [28, 11, 62], ⟨areaIndex (3,4,9), true, (340267/1000000)⟩⟩, ⟨.polynomial 37, [70, 67, 27], ⟨areaIndex (4,5,1), true, (59931/200000)⟩⟩, ⟨.polynomial 38, [68, 64, 16], ⟨areaIndex (4,1,9), true, (79903/250000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (4,1,9), true, (79903/250000)⟩, ⟨areaIndex (4,5,1), true, (59931/200000)⟩, ⟨areaIndex (3,4,9), true, (340267/1000000)⟩, ⟨areaIndex (3,4,5), true, (59931/200000)⟩, ⟨areaIndex (2,4,5), true, (79367/250000)⟩, ⟨areaIndex (2,3,1), true, (298717/1000000)⟩, ⟨areaIndex (2,3,5), true, (517/1600)⟩, ⟨areaIndex (2,3,4), true, (298717/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [73, 42], ⟨areaIndex (5,6,8), true, (18123/125000)⟩⟩, ⟨.polynomial 40, [2], ⟨areaIndex (3,4,1), false, (140069/200000)⟩⟩, ⟨.polynomial 41, [5], ⟨areaIndex (3,5,1), false, (140069/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [65, 80, 25, 109, 12, 83, 35], ⟨areaIndex (4,6,8), true, (27523/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [63, 0, 100, 20, 119, 11, 95], ⟨areaIndex (2,3,6), true, (118407/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [59, 28, 93, 0, 118, 113, 15], ⟨areaIndex (0,5,6), true, (22277/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [60, 29, 94, 1, 118, 18, 33], ⟨areaIndex (0,1,6), true, (137079/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [61, 30, 95, 2, 116, 18, 15], ⟨areaIndex (0,6,9), true, (16103/100000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (0,6,9), true, (16103/100000)⟩, ⟨areaIndex (0,1,6), true, (137079/1000000)⟩, ⟨areaIndex (0,5,6), true, (22277/100000)⟩, ⟨areaIndex (2,3,6), true, (118407/1000000)⟩, ⟨areaIndex (4,6,8), true, (27523/200000)⟩, ⟨areaIndex (3,5,1), false, (140069/200000)⟩, ⟨areaIndex (3,4,1), false, (140069/200000)⟩, ⟨areaIndex (5,6,8), true, (18123/125000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 2,1, true⟩, [62, 31, 96, 3, 13, 97], ⟨areaIndex (2,1,6), true, (29559/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,4, true⟩, [63, 32, 97, 4, 63], ⟨areaIndex (3,4,6), false, (448583/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,5, true⟩, [64, 33, 98, 5, 61, 57], ⟨areaIndex (4,5,6), false, (550087/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [65, 34, 99, 6, 96, 90, 12], ⟨areaIndex (5,1,6), true, (142157/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,9, true⟩, [66, 35, 100, 7, 96, 38, 12], ⟨areaIndex (1,6,9), true, (17813/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,4, false⟩, [65, 90, 4, 8, 20, 94], ⟨areaIndex (3,4,6), true, (29559/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,5, false⟩, [66, 91, 5, 9, 20, 93], ⟨areaIndex (3,5,6), true, (4867/40000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [67, 92, 6, 10, 19, 18, 16], ⟨areaIndex (4,5,6), true, (60433/200000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (4,5,6), true, (60433/200000)⟩, ⟨areaIndex (3,5,6), true, (4867/40000)⟩, ⟨areaIndex (3,4,6), true, (29559/250000)⟩, ⟨areaIndex (1,6,9), true, (17813/125000)⟩, ⟨areaIndex (5,1,6), true, (142157/500000)⟩, ⟨areaIndex (4,5,6), false, (550087/1000000)⟩, ⟨areaIndex (3,4,6), false, (448583/1000000)⟩, ⟨areaIndex (2,1,6), true, (29559/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [68, 93, 7, 11, 49, 47, 85], ⟨areaIndex (4,6,7), true, (9961/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,7, true⟩, [69, 94, 8, 12, 30, 95, 46], ⟨areaIndex (5,6,7), true, (19843/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [65, 90, 96, 49, 29, 26, 117], ⟨areaIndex (0,7,9), true, (161003/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,3, true⟩, [66, 91, 97, 50, 73, 72], ⟨areaIndex (2,3,7), false, (308149/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [67, 92, 98, 51, 99, 21], ⟨areaIndex (5,1,7), true, (1828/15625)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [64, 0, 90, 93, 135, 134, 133], ⟨areaIndex (0,2,7), true, (14711/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [65, 1, 91, 94, 38, 16, 15], ⟨areaIndex (0,6,7), true, (28111/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [66, 2, 92, 95, 19, 22, 43], ⟨areaIndex (6,7,8), true, (1543/12500)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (6,7,8), true, (1543/12500)⟩, ⟨areaIndex (0,6,7), true, (28111/200000)⟩, ⟨areaIndex (0,2,7), true, (14711/125000)⟩, ⟨areaIndex (5,1,7), true, (1828/15625)⟩, ⟨areaIndex (2,3,7), false, (308149/500000)⟩, ⟨areaIndex (0,7,9), true, (161003/1000000)⟩, ⟨areaIndex (5,6,7), true, (19843/200000)⟩, ⟨areaIndex (4,6,7), true, (9961/100000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 1,9, true⟩, [13, 6, 7, 96, 24, 88, 11], ⟨areaIndex (1,7,9), true, (142241/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [66, 0, 90, 94, 106, 27], ⟨areaIndex (3,4,7), true, (61777/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 5,1, true⟩, [67, 1, 91, 95, 69, 90], ⟨areaIndex (5,1,7), false, (93639/250000)⟩⟩, ⟨.polynomial 42, [27, 67], ⟨areaIndex (1,8,9), true, (39109/200000)⟩⟩, ⟨.polynomial 43, [134, 44, 14], ⟨areaIndex (0,3,4), true, (66599/200000)⟩⟩, ⟨.polynomial 44, [135, 23, 14], ⟨areaIndex (0,3,5), true, (87489/200000)⟩⟩, ⟨.polynomial 45, [136, 23, 107], ⟨areaIndex (0,3,1), true, (323079/1000000)⟩⟩, ⟨.polynomial 46, [47, 127, 27], ⟨areaIndex (0,4,8), true, (176187/500000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (0,4,8), true, (176187/500000)⟩, ⟨areaIndex (0,3,1), true, (323079/1000000)⟩, ⟨areaIndex (0,3,5), true, (87489/200000)⟩, ⟨areaIndex (0,3,4), true, (66599/200000)⟩, ⟨areaIndex (1,8,9), true, (39109/200000)⟩, ⟨areaIndex (5,1,7), false, (93639/250000)⟩, ⟨areaIndex (3,4,7), true, (61777/500000)⟩, ⟨areaIndex (1,7,9), true, (142241/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 47, [134, 13, 97], ⟨areaIndex (0,4,9), true, (347003/1000000)⟩⟩, ⟨.polynomial 48, [27, 129, 32], ⟨areaIndex (0,5,8), true, (230377/500000)⟩⟩, ⟨.polynomial 49, [27, 130, 54], ⟨areaIndex (0,1,8), true, (343503/1000000)⟩⟩, ⟨.polynomial 50, [12, 131, 11], ⟨areaIndex (0,7,8), true, (71399/200000)⟩⟩, ⟨.polynomial 0, [31, 124, 22], ⟨areaIndex (2,3,4), true, (329643/1000000)⟩⟩, ⟨.polynomial 51, [32, 56, 22], ⟨areaIndex (2,3,5), true, (350597/1000000)⟩⟩, ⟨.polynomial 52, [33, 29, 115], ⟨areaIndex (2,3,1), true, (329643/1000000)⟩⟩, ⟨.polynomial 53, [34, 63, 114], ⟨areaIndex (2,3,9), true, (314783/1000000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (2,3,9), true, (314783/1000000)⟩, ⟨areaIndex (2,3,1), true, (329643/1000000)⟩, ⟨areaIndex (2,3,5), true, (350597/1000000)⟩, ⟨areaIndex (2,3,4), true, (329643/1000000)⟩, ⟨areaIndex (0,7,8), true, (71399/200000)⟩, ⟨areaIndex (0,1,8), true, (343503/1000000)⟩, ⟨areaIndex (0,5,8), true, (230377/500000)⟩, ⟨areaIndex (0,4,9), true, (347003/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 54, [128, 123, 36], ⟨areaIndex (2,4,8), true, (64723/200000)⟩⟩, ⟨.polynomial 1, [15, 119, 113], ⟨areaIndex (3,4,5), true, (154777/500000)⟩⟩, ⟨.polynomial 55, [16, 56, 107], ⟨areaIndex (3,4,9), true, (175083/500000)⟩⟩, ⟨.polynomial 2, [115, 112, 22], ⟨areaIndex (4,5,1), true, (18937/62500)⟩⟩, ⟨.polynomial 56, [113, 109, 19], ⟨areaIndex (4,1,9), true, (328241/1000000)⟩⟩, ⟨.polynomial 57, [136, 2, 5, 125, 99], ⟨areaIndex (3,8,9), true, (46849/500000)⟩⟩, ⟨.polynomial 4, [127, 122, 126, 123, 36], ⟨areaIndex (3,1,8), true, (10727/100000)⟩⟩, ⟨.polynomial 5, [136, 31, 135, 3, 98], ⟨areaIndex (4,1,6), true, (226699/1000000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (4,1,6), true, (226699/1000000)⟩, ⟨areaIndex (3,1,8), true, (10727/100000)⟩, ⟨areaIndex (3,8,9), true, (46849/500000)⟩, ⟨areaIndex (4,1,9), true, (328241/1000000)⟩, ⟨areaIndex (4,5,1), true, (18937/62500)⟩, ⟨areaIndex (3,4,9), true, (175083/500000)⟩, ⟨areaIndex (3,4,5), true, (154777/500000)⟩, ⟨areaIndex (2,4,8), true, (64723/200000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 7, [137, 119, 7, 4, 99], ⟨areaIndex (4,1,8), true, (199309/1000000)⟩⟩, ⟨.polynomial 58, [130, 114, 6, 118, 90], ⟨areaIndex (3,4,7), true, (125153/1000000)⟩⟩, ⟨.polynomial 10, [129, 122, 128, 6, 97], ⟨areaIndex (5,1,7), true, (117531/1000000)⟩⟩, ⟨.polynomial 11, [130, 114, 129, 115, 24], ⟨areaIndex (3,5,9), true, (128471/1000000)⟩⟩, ⟨.polynomial 12, [21, 7, 149, 133, 96], ⟨areaIndex (0,4,1), true, (13181/62500)⟩⟩, ⟨.polynomial 12, [22, 8, 150, 134, 113], ⟨areaIndex (3,1,9), true, (96627/500000)⟩⟩, ⟨.polynomial 59, [23, 118, 151, 133, 98], ⟨areaIndex (0,5,1), true, (100749/1000000)⟩⟩, ⟨.polynomial 13, [144, 151, 7, 165, 143, 20, 114], ⟨areaIndex (2,1,6), true, (122843/1000000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (2,1,6), true, (122843/1000000)⟩, ⟨areaIndex (0,5,1), true, (100749/1000000)⟩, ⟨areaIndex (3,1,9), true, (96627/500000)⟩, ⟨areaIndex (0,4,1), true, (13181/62500)⟩, ⟨areaIndex (3,5,9), true, (128471/1000000)⟩, ⟨areaIndex (5,1,7), true, (117531/1000000)⟩, ⟨areaIndex (3,4,7), true, (125153/1000000)⟩, ⟨areaIndex (4,1,8), true, (199309/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 15, [137, 152, 8, 161, 133, 24, 111], ⟨areaIndex (3,4,6), true, (123939/1000000)⟩⟩, ⟨.polynomial 60, [136, 153, 45, 162, 134, 23, 112], ⟨areaIndex (3,5,6), true, (3611/25000)⟩⟩, ⟨.polynomial 18, [135, 17, 134, 147, 11, 146, 112], ⟨areaIndex (1,6,8), true, (120521/1000000)⟩⟩, ⟨.polynomial 19, [17, 3, 15, 54, 138, 147, 57], ⟨areaIndex (2,5,6), true, (80941/500000)⟩⟩, ⟨.polynomial 61, [15, 55, 6, 148, 17, 4, 58], ⟨areaIndex (2,6,9), true, (71289/500000)⟩⟩, ⟨.polynomial 21, [130, 9, 126, 140, 16, 139, 108], ⟨areaIndex (1,7,9), true, (142369/1000000)⟩⟩, ⟨.polynomial 62, [17, 168, 159, 5, 29, 139, 122], ⟨areaIndex (3,6,9), true, (19741/200000)⟩⟩, ⟨.polynomial 24, [141, 18, 126, 144, 11, 132, 106], ⟨areaIndex (3,7,9), true, (142369/1000000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (3,7,9), true, (142369/1000000)⟩, ⟨areaIndex (3,6,9), true, (19741/200000)⟩, ⟨areaIndex (1,7,9), true, (142369/1000000)⟩, ⟨areaIndex (2,6,9), true, (71289/500000)⟩, ⟨areaIndex (2,5,6), true, (80941/500000)⟩, ⟨areaIndex (1,6,8), true, (120521/1000000)⟩, ⟨areaIndex (3,5,6), true, (3611/25000)⟩, ⟨areaIndex (3,4,6), true, (123939/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 63, [34, 133, 9, 14, 33, 136, 61], ⟨areaIndex (0,4,7), true, (23799/200000)⟩⟩, ⟨.polynomial 64, [27, 134, 150, 15, 26, 137, 62], ⟨areaIndex (2,4,7), true, (135223/1000000)⟩⟩, ⟨.polynomial 65, [37, 15, 13, 144, 35, 138, 64], ⟨areaIndex (0,5,7), true, (12679/100000)⟩⟩, ⟨.polynomial 25, [30, 16, 156, 145, 28, 139, 65], ⟨areaIndex (2,5,7), true, (155453/1000000)⟩⟩, ⟨.polynomial 66, [26, 9, 24, 144, 147, 64, 66], ⟨areaIndex (5,6,8), true, (176901/1000000)⟩⟩, ⟨.polynomial 67, [24, 145, 15, 65, 26, 10, 67], ⟨areaIndex (6,8,9), true, (7091/50000)⟩⟩, ⟨.polynomial 68, [33, 8, 159, 6, 31, 135, 68], ⟨areaIndex (2,7,9), true, (98531/500000)⟩⟩, ⟨.polynomial 69, [177, 65, 13], ⟨areaIndex (0,3,5), true, (46021/100000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (0,3,5), true, (46021/100000)⟩, ⟨areaIndex (2,7,9), true, (98531/500000)⟩, ⟨areaIndex (6,8,9), true, (7091/50000)⟩, ⟨areaIndex (5,6,8), true, (176901/1000000)⟩, ⟨areaIndex (2,5,7), true, (155453/1000000)⟩, ⟨areaIndex (0,5,7), true, (12679/100000)⟩, ⟨areaIndex (2,4,7), true, (135223/1000000)⟩, ⟨areaIndex (0,4,7), true, (23799/200000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 27, [178, 64, 9], ⟨areaIndex (0,3,9), true, (70547/200000)⟩⟩, ⟨.polynomial 28, [8, 6, 145], ⟨areaIndex (0,4,5), true, (67757/200000)⟩⟩, ⟨.polynomial 30, [9, 55, 139], ⟨areaIndex (0,4,9), true, (186499/500000)⟩⟩, ⟨.polynomial 31, [70, 163, 18], ⟨areaIndex (2,3,4), true, (167673/500000)⟩⟩, ⟨.polynomial 32, [71, 16, 18], ⟨areaIndex (2,3,5), true, (424729/1000000)⟩⟩, ⟨.polynomial 70, [11, 6, 142], ⟨areaIndex (2,4,9), true, (85057/200000)⟩⟩, ⟨.polynomial 71, [161, 17, 8], ⟨areaIndex (2,8,9), true, (188699/500000)⟩⟩, ⟨.polynomial 35, [29, 157, 151], ⟨areaIndex (3,4,5), true, (311153/1000000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (3,4,5), true, (311153/1000000)⟩, ⟨areaIndex (2,8,9), true, (188699/500000)⟩, ⟨areaIndex (2,4,9), true, (85057/200000)⟩, ⟨areaIndex (2,3,5), true, (424729/1000000)⟩, ⟨areaIndex (2,3,4), true, (167673/500000)⟩, ⟨areaIndex (0,4,9), true, (186499/500000)⟩, ⟨areaIndex (0,4,5), true, (67757/200000)⟩, ⟨areaIndex (0,3,9), true, (70547/200000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 36, [30, 16, 145], ⟨areaIndex (3,4,9), true, (180261/500000)⟩⟩, ⟨.polynomial 37, [153, 150, 30], ⟨areaIndex (4,5,1), true, (303531/1000000)⟩⟩, ⟨.polynomial 38, [151, 147, 20], ⟨areaIndex (4,1,9), true, (328369/1000000)⟩⟩, ⟨.polynomial 72, [7], ⟨areaIndex (2,3,1), true, (167673/500000)⟩⟩, ⟨.polynomial 40, [2], ⟨areaIndex (3,4,1), false, (696469/1000000)⟩⟩, ⟨.polynomial 41, [5], ⟨areaIndex (3,5,1), false, (688847/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [142, 17, 182, 80, 201, 9, 177], ⟨areaIndex (2,3,6), true, (128197/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [141, 30, 175, 0, 200, 15, 13], ⟨areaIndex (0,5,6), true, (59369/250000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (0,5,6), true, (59369/250000)⟩, ⟨areaIndex (2,3,6), true, (128197/1000000)⟩, ⟨areaIndex (3,5,1), false, (688847/1000000)⟩, ⟨areaIndex (3,4,1), false, (696469/1000000)⟩, ⟨areaIndex (2,3,1), true, (167673/500000)⟩, ⟨areaIndex (4,1,9), true, (328369/1000000)⟩, ⟨areaIndex (4,5,1), true, (303531/1000000)⟩, ⟨areaIndex (3,4,9), true, (180261/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [142, 31, 176, 1, 200, 57, 35], ⟨areaIndex (0,1,6), true, (927/6250)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [143, 32, 177, 2, 198, 16, 14], ⟨areaIndex (0,6,9), true, (91993/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, true⟩, [144, 33, 178, 3, 6, 179], ⟨areaIndex (2,1,6), true, (129693/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,5, true⟩, [145, 34, 179, 4, 144, 11], ⟨areaIndex (3,5,6), false, (55023/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,5, true⟩, [146, 35, 180, 5, 143, 139], ⟨areaIndex (4,5,6), false, (539851/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [147, 36, 181, 6, 178, 172, 11], ⟨areaIndex (5,1,6), true, (57157/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,9, true⟩, [148, 37, 182, 7, 178, 40, 11], ⟨areaIndex (1,6,9), true, (30569/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,4, false⟩, [147, 172, 4, 8, 19, 176], ⟨areaIndex (3,4,6), true, (129693/1000000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (3,4,6), true, (129693/1000000)⟩, ⟨areaIndex (1,6,9), true, (30569/200000)⟩, ⟨areaIndex (5,1,6), true, (57157/200000)⟩, ⟨areaIndex (4,5,6), false, (539851/1000000)⟩, ⟨areaIndex (3,5,6), false, (55023/125000)⟩, ⟨areaIndex (2,1,6), true, (129693/1000000)⟩, ⟨areaIndex (0,6,9), true, (91993/500000)⟩, ⟨areaIndex (0,1,6), true, (927/6250)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [148, 173, 5, 9, 30, 46, 165], ⟨areaIndex (4,6,7), true, (26317/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [149, 174, 6, 10, 56, 177, 48], ⟨areaIndex (4,6,8), true, (29229/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,7, true⟩, [150, 175, 7, 11, 30, 176, 47], ⟨areaIndex (5,6,7), true, (21313/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [151, 176, 8, 12, 20, 53, 71], ⟨areaIndex (6,8,9), true, (153457/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [149, 2, 183, 188, 78, 35, 64], ⟨areaIndex (0,6,7), true, (151593/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [148, 173, 179, 51, 28, 26, 200], ⟨areaIndex (0,7,9), true, (180207/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [149, 174, 180, 52, 181, 20], ⟨areaIndex (5,1,7), true, (58809/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [146, 0, 172, 175, 7, 45, 180], ⟨areaIndex (3,6,7), true, (108809/1000000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (3,6,7), true, (108809/1000000)⟩, ⟨areaIndex (5,1,7), true, (58809/500000)⟩, ⟨areaIndex (0,7,9), true, (180207/1000000)⟩, ⟨areaIndex (0,6,7), true, (151593/1000000)⟩, ⟨areaIndex (6,8,9), true, (153457/1000000)⟩, ⟨areaIndex (5,6,7), true, (21313/200000)⟩, ⟨areaIndex (4,6,8), true, (29229/200000)⟩, ⟨areaIndex (4,6,7), true, (26317/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 1,9, true⟩, [11, 5, 7, 176, 21, 168, 9], ⟨areaIndex (1,7,9), true, (14977/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [146, 0, 170, 174, 194, 27], ⟨areaIndex (2,4,7), true, (137291/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [147, 1, 171, 175, 187, 25], ⟨areaIndex (3,4,7), true, (126827/1000000)⟩⟩, ⟨.polynomial 42, [24, 147], ⟨areaIndex (1,8,9), true, (200903/1000000)⟩⟩, ⟨.polynomial 44, [214, 20, 50], ⟨areaIndex (0,3,5), true, (118729/250000)⟩⟩, ⟨.polynomial 45, [215, 20, 186], ⟨areaIndex (0,3,1), true, (4179/12500)⟩⟩, ⟨.polynomial 73, [216, 9, 6], ⟨areaIndex (0,3,7), true, (176701/500000)⟩⟩, ⟨.polynomial 47, [46, 9, 176], ⟨areaIndex (0,4,9), true, (196101/500000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (0,4,9), true, (196101/500000)⟩, ⟨areaIndex (0,3,7), true, (176701/500000)⟩, ⟨areaIndex (0,3,1), true, (4179/12500)⟩, ⟨areaIndex (0,3,5), true, (118729/250000)⟩, ⟨areaIndex (1,8,9), true, (200903/1000000)⟩, ⟨areaIndex (3,4,7), true, (126827/1000000)⟩, ⟨areaIndex (2,4,7), true, (137291/1000000)⟩, ⟨areaIndex (1,7,9), true, (14977/100000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 48, [24, 208, 43], ⟨areaIndex (0,5,8), true, (507377/1000000)⟩⟩, ⟨.polynomial 0, [26, 201, 17], ⟨areaIndex (2,3,4), true, (35089/100000)⟩⟩, ⟨.polynomial 51, [27, 54, 56], ⟨areaIndex (2,3,5), true, (434519/1000000)⟩⟩, ⟨.polynomial 52, [28, 24, 192], ⟨areaIndex (2,3,1), true, (35089/100000)⟩⟩, ⟨.polynomial 53, [29, 55, 53], ⟨areaIndex (2,3,9), true, (9237/25000)⟩⟩, ⟨.polynomial 54, [205, 200, 19], ⟨areaIndex (2,4,8), true, (66429/200000)⟩⟩, ⟨.polynomial 74, [12, 47, 183], ⟨areaIndex (2,4,9), true, (427353/1000000)⟩⟩, ⟨.polynomial 1, [12, 197, 191], ⟨areaIndex (3,4,5), true, (312827/1000000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (3,4,5), true, (312827/1000000)⟩, ⟨areaIndex (2,4,9), true, (427353/1000000)⟩, ⟨areaIndex (2,4,8), true, (66429/200000)⟩, ⟨areaIndex (2,3,9), true, (9237/25000)⟩, ⟨areaIndex (2,3,1), true, (35089/100000)⟩, ⟨areaIndex (2,3,5), true, (434519/1000000)⟩, ⟨areaIndex (2,3,4), true, (35089/100000)⟩, ⟨areaIndex (0,5,8), true, (507377/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 55, [13, 56, 185], ⟨areaIndex (3,4,9), true, (90549/250000)⟩⟩, ⟨.polynomial 2, [193, 190, 18], ⟨areaIndex (4,5,1), true, (151809/500000)⟩⟩, ⟨.polynomial 56, [191, 187, 17], ⟨areaIndex (4,1,9), true, (33577/100000)⟩⟩, ⟨.polynomial 75, [7, 211, 36, 212, 177], ⟨areaIndex (2,1,6), true, (131883/1000000)⟩⟩, ⟨.polynomial 76, [10, 201, 37, 205, 176], ⟨areaIndex (3,4,6), true, (131883/1000000)⟩⟩, ⟨.polynomial 77, [9, 205, 216, 206, 179], ⟨areaIndex (3,1,8), true, (109249/1000000)⟩⟩, ⟨.polynomial 57, [217, 5, 9, 206, 180], ⟨areaIndex (3,8,9), true, (103101/1000000)⟩⟩, ⟨.polynomial 78, [7, 1, 207, 206, 42], ⟨areaIndex (3,5,8), true, (105743/1000000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (3,5,8), true, (105743/1000000)⟩, ⟨areaIndex (3,8,9), true, (103101/1000000)⟩, ⟨areaIndex (3,1,8), true, (109249/1000000)⟩, ⟨areaIndex (3,4,6), true, (131883/1000000)⟩, ⟨areaIndex (2,1,6), true, (131883/1000000)⟩, ⟨areaIndex (4,1,9), true, (33577/100000)⟩, ⟨areaIndex (4,5,1), true, (151809/500000)⟩, ⟨areaIndex (3,4,9), true, (90549/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 79, [207, 204, 0, 205, 36], ⟨areaIndex (3,1,8), true, (112009/1000000)⟩⟩, ⟨.polynomial 7, [218, 200, 11, 7, 180], ⟨areaIndex (4,1,8), true, (50839/250000)⟩⟩, ⟨.polynomial 58, [211, 195, 9, 199, 171], ⟨areaIndex (3,4,7), true, (127097/1000000)⟩⟩, ⟨.polynomial 10, [210, 203, 209, 9, 178], ⟨areaIndex (5,1,7), true, (1838/15625)⟩⟩, ⟨.polynomial 80, [244, 9, 229, 221, 192], ⟨areaIndex (2,1,9), true, (93889/1000000)⟩⟩, ⟨.polynomial 12, [23, 10, 230, 214, 177], ⟨areaIndex (0,4,1), true, (54973/250000)⟩⟩, ⟨.polynomial 12, [24, 11, 231, 215, 194], ⟨areaIndex (3,1,9), true, (201497/1000000)⟩⟩, ⟨.polynomial 59, [25, 199, 232, 214, 179], ⟨areaIndex (0,5,1), true, (12783/125000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (0,5,1), true, (12783/125000)⟩, ⟨areaIndex (3,1,9), true, (201497/1000000)⟩, ⟨areaIndex (0,4,1), true, (54973/250000)⟩, ⟨areaIndex (2,1,9), true, (93889/1000000)⟩, ⟨areaIndex (5,1,7), true, (1838/15625)⟩, ⟨areaIndex (3,4,7), true, (127097/1000000)⟩, ⟨areaIndex (4,1,8), true, (50839/250000)⟩, ⟨areaIndex (3,1,8), true, (112009/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 60, [215, 232, 42, 241, 213, 23, 191], ⟨areaIndex (3,5,6), true, (7519/50000)⟩⟩, ⟨.polynomial 18, [214, 19, 213, 226, 8, 225, 191], ⟨areaIndex (1,6,8), true, (122391/1000000)⟩⟩, ⟨.polynomial 19, [18, 14, 16, 51, 217, 226, 53], ⟨areaIndex (2,5,6), true, (34359/200000)⟩⟩, ⟨.polynomial 61, [16, 52, 4, 227, 18, 15, 54], ⟨areaIndex (2,6,9), true, (31459/200000)⟩⟩, ⟨.polynomial 22, [254, 217, 228, 30, 251, 221, 192], ⟨areaIndex (0,4,6), true, (25911/200000)⟩⟩, ⟨.polynomial 81, [18, 54, 8, 16, 22, 218, 191], ⟨areaIndex (3,6,9), true, (108581/1000000)⟩⟩, ⟨.polynomial 24, [220, 19, 205, 223, 90, 211, 185], ⟨areaIndex (3,7,9), true, (28717/200000)⟩⟩, ⟨.polynomial 63, [34, 212, 7, 12, 33, 215, 57], ⟨areaIndex (0,4,7), true, (128121/1000000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (0,4,7), true, (128121/1000000)⟩, ⟨areaIndex (3,7,9), true, (28717/200000)⟩, ⟨areaIndex (3,6,9), true, (108581/1000000)⟩, ⟨areaIndex (0,4,6), true, (25911/200000)⟩, ⟨areaIndex (2,6,9), true, (31459/200000)⟩, ⟨areaIndex (2,5,6), true, (34359/200000)⟩, ⟨areaIndex (1,6,8), true, (122391/1000000)⟩, ⟨areaIndex (3,5,6), true, (7519/50000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 64, [29, 213, 229, 13, 28, 216, 58], ⟨areaIndex (2,4,7), true, (38097/250000)⟩⟩, ⟨.polynomial 82, [36, 210, 223, 33, 34, 215, 190], ⟨areaIndex (0,5,7), true, (33809/250000)⟩⟩, ⟨.polynomial 25, [32, 14, 235, 224, 30, 218, 61], ⟨areaIndex (2,5,7), true, (162791/1000000)⟩⟩, ⟨.polynomial 66, [27, 9, 25, 223, 226, 49, 62], ⟨areaIndex (5,6,8), true, (92287/500000)⟩⟩, ⟨.polynomial 68, [34, 43, 237, 5, 32, 213, 63], ⟨areaIndex (2,7,9), true, (209809/1000000)⟩⟩, ⟨.polynomial 83, [255, 8, 24], ⟨areaIndex (0,3,4), true, (177219/500000)⟩⟩, ⟨.polynomial 69, [256, 62, 13], ⟨areaIndex (0,3,5), true, (60107/125000)⟩⟩, ⟨.polynomial 27, [257, 61, 9], ⟨areaIndex (0,3,9), true, (385567/1000000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (0,3,9), true, (385567/1000000)⟩, ⟨areaIndex (0,3,5), true, (60107/125000)⟩, ⟨areaIndex (0,3,4), true, (177219/500000)⟩, ⟨areaIndex (2,7,9), true, (209809/1000000)⟩, ⟨areaIndex (5,6,8), true, (92287/500000)⟩, ⟨areaIndex (2,5,7), true, (162791/1000000)⟩, ⟨areaIndex (0,5,7), true, (33809/250000)⟩, ⟨areaIndex (2,4,7), true, (38097/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 28, [8, 6, 224], ⟨areaIndex (0,4,5), true, (356357/1000000)⟩⟩, ⟨.polynomial 30, [9, 51, 218], ⟨areaIndex (0,4,9), true, (25083/62500)⟩⟩, ⟨.polynomial 31, [67, 242, 29], ⟨areaIndex (2,3,4), true, (8827/25000)⟩⟩, ⟨.polynomial 32, [68, 16, 18], ⟨areaIndex (2,3,5), true, (112593/250000)⟩⟩, ⟨.polynomial 33, [69, 32, 233], ⟨areaIndex (2,3,1), true, (8827/25000)⟩⟩, ⟨.polynomial 70, [12, 8, 222], ⟨areaIndex (2,4,9), true, (455197/1000000)⟩⟩, ⟨.polynomial 71, [241, 18, 58], ⟨areaIndex (2,8,9), true, (50469/125000)⟩⟩, ⟨.polynomial 35, [28, 237, 231], ⟨areaIndex (3,4,5), true, (313097/1000000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (3,4,5), true, (313097/1000000)⟩, ⟨areaIndex (2,8,9), true, (50469/125000)⟩, ⟨areaIndex (2,4,9), true, (455197/1000000)⟩, ⟨areaIndex (2,3,1), true, (8827/25000)⟩, ⟨areaIndex (2,3,5), true, (112593/250000)⟩, ⟨areaIndex (2,3,4), true, (8827/25000)⟩, ⟨areaIndex (0,4,9), true, (25083/62500)⟩, ⟨areaIndex (0,4,5), true, (356357/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 36, [29, 17, 225], ⟨areaIndex (3,4,9), true, (181841/500000)⟩⟩, ⟨.polynomial 37, [233, 230, 29], ⟨areaIndex (4,5,1), true, (18977/62500)⟩⟩, ⟨.polynomial 40, [0], ⟨areaIndex (3,4,1), false, (43523/62500)⟩⟩, ⟨.polynomial 41, [3], ⟨areaIndex (3,5,1), false, (686903/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [220, 16, 260, 76, 279, 8, 255], ⟨areaIndex (2,3,6), true, (65459/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [219, 40, 253, 0, 278, 14, 12], ⟨areaIndex (0,5,6), true, (48921/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [220, 41, 254, 1, 278, 56, 32], ⟨areaIndex (0,1,6), true, (6087/40000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [221, 42, 255, 2, 276, 15, 13], ⟨areaIndex (0,6,9), true, (195387/1000000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (0,6,9), true, (195387/1000000)⟩, ⟨areaIndex (0,1,6), true, (6087/40000)⟩, ⟨areaIndex (0,5,6), true, (48921/200000)⟩, ⟨areaIndex (2,3,6), true, (65459/500000)⟩, ⟨areaIndex (3,5,1), false, (686903/1000000)⟩, ⟨areaIndex (3,4,1), false, (43523/62500)⟩, ⟨areaIndex (4,5,1), true, (18977/62500)⟩, ⟨areaIndex (3,4,9), true, (181841/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 2,1, true⟩, [222, 43, 256, 3, 11, 257], ⟨areaIndex (2,1,6), true, (66971/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,5, true⟩, [223, 44, 257, 4, 222, 9], ⟨areaIndex (3,5,6), false, (435411/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,5, true⟩, [224, 45, 258, 5, 221, 217], ⟨areaIndex (4,5,6), false, (537007/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [225, 46, 259, 6, 256, 250, 9], ⟨areaIndex (5,1,6), true, (286021/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,9, true⟩, [226, 47, 260, 7, 39, 37, 49], ⟨areaIndex (1,6,9), true, (19629/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,4, false⟩, [225, 250, 4, 8, 18, 254], ⟨areaIndex (3,4,6), true, (66971/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [226, 251, 5, 9, 29, 43, 243], ⟨areaIndex (4,6,7), true, (1692/15625)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [227, 252, 6, 10, 57, 255, 45], ⟨areaIndex (4,6,8), true, (37147/250000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (4,6,8), true, (37147/250000)⟩, ⟨areaIndex (4,6,7), true, (1692/15625)⟩, ⟨areaIndex (3,4,6), true, (66971/500000)⟩, ⟨areaIndex (1,6,9), true, (19629/125000)⟩, ⟨areaIndex (5,1,6), true, (286021/1000000)⟩, ⟨areaIndex (4,5,6), false, (537007/1000000)⟩, ⟨areaIndex (3,5,6), false, (435411/1000000)⟩, ⟨areaIndex (2,1,6), true, (66971/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,7, true⟩, [228, 253, 7, 11, 29, 254, 44], ⟨areaIndex (5,6,7), true, (2693/25000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [229, 254, 8, 12, 18, 50, 69], ⟨areaIndex (6,8,9), true, (82433/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [225, 250, 256, 47, 26, 24, 277], ⟨areaIndex (0,7,9), true, (190089/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [226, 251, 257, 48, 22, 268, 264], ⟨areaIndex (2,1,7), true, (295661/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [227, 252, 258, 49, 259, 18], ⟨areaIndex (5,1,7), true, (23527/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [224, 0, 250, 253, 31, 30, 71], ⟨areaIndex (0,3,7), true, (90527/250000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,4, true⟩, [11, 5, 7, 254, 243, 41], ⟨areaIndex (0,4,7), false, (409659/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 1,9, true⟩, [12, 6, 8, 255, 60, 247, 10], ⟨areaIndex (1,7,9), true, (152787/1000000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (1,7,9), true, (152787/1000000)⟩, ⟨areaIndex (0,4,7), false, (409659/1000000)⟩, ⟨areaIndex (0,3,7), true, (90527/250000)⟩, ⟨areaIndex (5,1,7), true, (23527/200000)⟩, ⟨areaIndex (2,1,7), true, (295661/1000000)⟩, ⟨areaIndex (0,7,9), true, (190089/1000000)⟩, ⟨areaIndex (6,8,9), true, (82433/500000)⟩, ⟨areaIndex (5,6,7), true, (2693/25000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [225, 0, 249, 253, 265, 23], ⟨areaIndex (3,4,7), true, (127337/1000000)⟩⟩, ⟨.polynomial 44, [291, 19, 48], ⟨areaIndex (0,3,5), true, (97597/200000)⟩⟩, ⟨.polynomial 45, [292, 19, 263], ⟨areaIndex (0,3,1), true, (13527/40000)⟩⟩, ⟨.polynomial 47, [43, 8, 252], ⟨areaIndex (0,4,9), true, (41121/100000)⟩⟩, ⟨.polynomial 48, [22, 284, 40], ⟨areaIndex (0,5,8), true, (522179/1000000)⟩⟩, ⟨.polynomial 49, [22, 285, 51], ⟨areaIndex (0,1,8), true, (183783/500000)⟩⟩, ⟨.polynomial 84, [286, 22, 12], ⟨areaIndex (0,8,9), true, (453253/1000000)⟩⟩, ⟨.polynomial 0, [26, 279, 17], ⟨areaIndex (2,3,4), true, (17893/50000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (2,3,4), true, (17893/50000)⟩, ⟨areaIndex (0,8,9), true, (453253/1000000)⟩, ⟨areaIndex (0,1,8), true, (183783/500000)⟩, ⟨areaIndex (0,5,8), true, (522179/1000000)⟩, ⟨areaIndex (0,4,9), true, (41121/100000)⟩, ⟨areaIndex (0,3,1), true, (13527/40000)⟩, ⟨areaIndex (0,3,5), true, (97597/200000)⟩, ⟨areaIndex (3,4,7), true, (127337/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 51, [27, 53, 55], ⟨areaIndex (2,3,5), true, (453093/1000000)⟩⟩, ⟨.polynomial 52, [28, 24, 270], ⟨areaIndex (2,3,1), true, (17893/50000)⟩⟩, ⟨.polynomial 53, [29, 54, 52], ⟨areaIndex (2,3,9), true, (198397/500000)⟩⟩, ⟨.polynomial 54, [283, 278, 19], ⟨areaIndex (2,4,8), true, (83647/250000)⟩⟩, ⟨.polynomial 1, [11, 274, 268], ⟨areaIndex (3,4,5), true, (313337/1000000)⟩⟩, ⟨.polynomial 55, [12, 54, 262], ⟨areaIndex (3,4,9), true, (181961/500000)⟩⟩, ⟨.polynomial 2, [270, 267, 17], ⟨areaIndex (4,5,1), true, (60727/200000)⟩⟩, ⟨.polynomial 56, [268, 264, 15], ⟨areaIndex (4,1,9), true, (338787/1000000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (4,1,9), true, (338787/1000000)⟩, ⟨areaIndex (4,5,1), true, (60727/200000)⟩, ⟨areaIndex (3,4,9), true, (181961/500000)⟩, ⟨areaIndex (3,4,5), true, (313337/1000000)⟩, ⟨areaIndex (2,4,8), true, (83647/250000)⟩, ⟨areaIndex (2,3,9), true, (198397/500000)⟩, ⟨areaIndex (2,3,1), true, (17893/50000)⟩, ⟨areaIndex (2,3,5), true, (453093/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 75, [6, 288, 35, 289, 254], ⟨areaIndex (2,1,6), true, (26923/200000)⟩⟩, ⟨.polynomial 85, [8, 281, 292, 4, 255], ⟨areaIndex (3,5,8), true, (53999/500000)⟩⟩, ⟨.polynomial 76, [10, 279, 37, 283, 254], ⟨areaIndex (3,4,6), true, (26923/200000)⟩⟩, ⟨.polynomial 57, [294, 5, 8, 283, 257], ⟨areaIndex (3,8,9), true, (107193/1000000)⟩⟩, ⟨.polynomial 79, [283, 280, 2, 281, 34], ⟨areaIndex (3,1,8), true, (113719/1000000)⟩⟩, ⟨.polynomial 7, [294, 276, 9, 6, 256], ⟨areaIndex (4,1,8), true, (204439/1000000)⟩⟩, ⟨.polynomial 86, [10, 276, 48, 277, 257], ⟨areaIndex (4,8,9), true, (106449/1000000)⟩⟩, ⟨.polynomial 58, [288, 272, 9, 276, 248], ⟨areaIndex (3,4,7), true, (7961/62500)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (3,4,7), true, (7961/62500)⟩, ⟨areaIndex (4,8,9), true, (106449/1000000)⟩, ⟨areaIndex (4,1,8), true, (204439/1000000)⟩, ⟨areaIndex (3,1,8), true, (113719/1000000)⟩, ⟨areaIndex (3,8,9), true, (107193/1000000)⟩, ⟨areaIndex (3,4,6), true, (26923/200000)⟩, ⟨areaIndex (3,5,8), true, (53999/500000)⟩, ⟨areaIndex (2,1,6), true, (26923/200000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 87, [15, 272, 293, 156, 44], ⟨areaIndex (2,5,9), true, (108329/1000000)⟩⟩, ⟨.polynomial 80, [321, 9, 306, 298, 269], ⟨areaIndex (2,1,9), true, (94261/1000000)⟩⟩, ⟨.polynomial 12, [23, 10, 307, 291, 254], ⟨areaIndex (0,4,1), true, (111623/500000)⟩⟩, ⟨.polynomial 12, [24, 11, 308, 292, 271], ⟨areaIndex (3,1,9), true, (204571/1000000)⟩⟩, ⟨.polynomial 59, [25, 276, 309, 291, 256], ⟨areaIndex (0,5,1), true, (1606/15625)⟩⟩, ⟨.polynomial 60, [292, 309, 41, 318, 290, 24, 268], ⟨areaIndex (3,5,6), true, (76119/500000)⟩⟩, ⟨.polynomial 18, [291, 18, 290, 303, 9, 302, 268], ⟨areaIndex (1,6,8), true, (3843/31250)⟩⟩, ⟨.polynomial 19, [18, 14, 16, 50, 294, 303, 52], ⟨areaIndex (2,5,6), true, (2724/15625)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (2,5,6), true, (2724/15625)⟩, ⟨areaIndex (1,6,8), true, (3843/31250)⟩, ⟨areaIndex (3,5,6), true, (76119/500000)⟩, ⟨areaIndex (0,5,1), true, (1606/15625)⟩, ⟨areaIndex (3,1,9), true, (204571/1000000)⟩, ⟨areaIndex (0,4,1), true, (111623/500000)⟩, ⟨areaIndex (2,1,9), true, (94261/1000000)⟩, ⟨areaIndex (2,5,9), true, (108329/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 61, [16, 51, 4, 304, 18, 15, 53], ⟨areaIndex (2,6,9), true, (80681/500000)⟩⟩, ⟨.polynomial 88, [331, 3, 305, 31, 328, 20, 270], ⟨areaIndex (0,4,6), true, (131453/1000000)⟩⟩, ⟨.polynomial 81, [18, 53, 8, 15, 60, 295, 268], ⟨areaIndex (3,6,9), true, (56689/500000)⟩⟩, ⟨.polynomial 24, [297, 19, 282, 300, 167, 288, 262], ⟨areaIndex (3,7,9), true, (144073/1000000)⟩⟩, ⟨.polynomial 63, [34, 289, 7, 12, 33, 292, 56], ⟨areaIndex (0,4,7), true, (130913/1000000)⟩⟩, ⟨.polynomial 89, [31, 286, 30, 290, 318, 287, 38], ⟨areaIndex (1,8,9), true, (207453/1000000)⟩⟩, ⟨.polynomial 64, [29, 291, 307, 14, 28, 294, 58], ⟨areaIndex (2,4,7), true, (156379/1000000)⟩⟩, ⟨.polynomial 82, [37, 288, 301, 35, 41, 293, 268], ⟨areaIndex (0,5,7), true, (27951/200000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (0,5,7), true, (27951/200000)⟩, ⟨areaIndex (2,4,7), true, (156379/1000000)⟩, ⟨areaIndex (1,8,9), true, (207453/1000000)⟩, ⟨areaIndex (0,4,7), true, (130913/1000000)⟩, ⟨areaIndex (3,7,9), true, (144073/1000000)⟩, ⟨areaIndex (3,6,9), true, (56689/500000)⟩, ⟨areaIndex (0,4,6), true, (131453/1000000)⟩, ⟨areaIndex (2,6,9), true, (80681/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 90, [11, 17, 34, 294, 35, 24, 282], ⟨areaIndex (5,1,8), true, (52907/200000)⟩⟩, ⟨.polynomial 91, [310, 290, 45, 295, 78, 25, 273], ⟨areaIndex (5,1,7), true, (120949/1000000)⟩⟩, ⟨.polynomial 25, [34, 0, 315, 304, 32, 298, 63], ⟨areaIndex (2,5,7), true, (41657/250000)⟩⟩, ⟨.polynomial 66, [30, 12, 28, 303, 306, 51, 64], ⟨areaIndex (5,6,8), true, (37289/200000)⟩⟩, ⟨.polynomial 68, [36, 44, 317, 8, 34, 293, 65], ⟨areaIndex (2,7,9), true, (214117/1000000)⟩⟩, ⟨.polynomial 83, [335, 11, 26], ⟨areaIndex (0,3,4), true, (89767/250000)⟩⟩, ⟨.polynomial 69, [336, 64, 16], ⟨areaIndex (0,3,5), true, (489843/1000000)⟩⟩, ⟨.polynomial 27, [337, 63, 12], ⟨areaIndex (0,3,9), true, (80353/200000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (0,3,9), true, (80353/200000)⟩, ⟨areaIndex (0,3,5), true, (489843/1000000)⟩, ⟨areaIndex (0,3,4), true, (89767/250000)⟩, ⟨areaIndex (2,7,9), true, (214117/1000000)⟩, ⟨areaIndex (5,6,8), true, (37289/200000)⟩, ⟨areaIndex (2,5,7), true, (41657/250000)⟩, ⟨areaIndex (5,1,7), true, (120949/1000000)⟩, ⟨areaIndex (5,1,8), true, (52907/200000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 28, [11, 8, 304], ⟨areaIndex (0,4,5), true, (90917/250000)⟩⟩, ⟨.polynomial 30, [12, 54, 298], ⟨areaIndex (0,4,9), true, (207001/500000)⟩⟩, ⟨.polynomial 92, [68, 330, 6], ⟨areaIndex (0,5,8), true, (10481/20000)⟩⟩, ⟨.polynomial 31, [70, 323, 32], ⟨areaIndex (2,3,4), true, (358533/1000000)⟩⟩, ⟨.polynomial 32, [71, 20, 22], ⟨areaIndex (2,3,5), true, (114373/250000)⟩⟩, ⟨.polynomial 33, [72, 36, 314], ⟨areaIndex (2,3,1), true, (358533/1000000)⟩⟩, ⟨.polynomial 70, [15, 9, 303], ⟨areaIndex (2,4,9), true, (57937/125000)⟩⟩, ⟨.polynomial 71, [322, 22, 61], ⟨areaIndex (2,8,9), true, (104807/250000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (2,8,9), true, (104807/250000)⟩, ⟨areaIndex (2,4,9), true, (57937/125000)⟩, ⟨areaIndex (2,3,1), true, (358533/1000000)⟩, ⟨areaIndex (2,3,5), true, (114373/250000)⟩, ⟨areaIndex (2,3,4), true, (358533/1000000)⟩, ⟨areaIndex (0,5,8), true, (10481/20000)⟩, ⟨areaIndex (0,4,9), true, (207001/500000)⟩, ⟨areaIndex (0,4,5), true, (90917/250000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 35, [32, 318, 312], ⟨areaIndex (3,4,5), true, (9793/31250)⟩⟩, ⟨.polynomial 36, [33, 21, 306], ⟨areaIndex (3,4,9), true, (364449/1000000)⟩⟩, ⟨.polynomial 37, [314, 311, 16], ⟨areaIndex (4,5,1), true, (306949/1000000)⟩⟩, ⟨.polynomial 40, [0], ⟨areaIndex (3,4,1), false, (693051/1000000)⟩⟩, ⟨.polynomial 41, [3], ⟨areaIndex (3,5,1), false, (21457/31250)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [307, 322, 78, 351, 10, 43, 20], ⟨areaIndex (5,6,8), true, (94341/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [302, 0, 342, 80, 361, 9, 337], ⟨areaIndex (2,3,6), true, (65837/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [301, 44, 335, 0, 360, 16, 14], ⟨areaIndex (0,5,6), true, (123777/500000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (0,5,6), true, (123777/500000)⟩, ⟨areaIndex (2,3,6), true, (65837/500000)⟩, ⟨areaIndex (5,6,8), true, (94341/500000)⟩, ⟨areaIndex (3,5,1), false, (21457/31250)⟩, ⟨areaIndex (3,4,1), false, (693051/1000000)⟩, ⟨areaIndex (4,5,1), true, (306949/1000000)⟩, ⟨areaIndex (3,4,9), true, (364449/1000000)⟩, ⟨areaIndex (3,4,5), true, (9793/31250)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [302, 45, 336, 1, 360, 61, 37], ⟨areaIndex (0,1,6), true, (153533/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [303, 46, 337, 2, 358, 17, 15], ⟨areaIndex (0,6,9), true, (200551/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, true⟩, [304, 47, 338, 3, 12, 339], ⟨areaIndex (2,1,6), true, (33799/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,5, true⟩, [305, 48, 339, 4, 304, 10], ⟨areaIndex (3,5,6), false, (86827/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,5, true⟩, [306, 49, 340, 5, 303, 299], ⟨areaIndex (4,5,6), false, (67027/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [307, 50, 341, 6, 338, 332, 10], ⟨areaIndex (5,1,6), true, (286743/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,9, true⟩, [308, 51, 342, 7, 44, 42, 54], ⟨areaIndex (1,6,9), true, (15859/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,4, false⟩, [307, 332, 4, 8, 19, 336], ⟨areaIndex (3,4,6), true, (33799/250000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (3,4,6), true, (33799/250000)⟩, ⟨areaIndex (1,6,9), true, (15859/100000)⟩, ⟨areaIndex (5,1,6), true, (286743/1000000)⟩, ⟨areaIndex (4,5,6), false, (67027/125000)⟩, ⟨areaIndex (3,5,6), false, (86827/200000)⟩, ⟨areaIndex (2,1,6), true, (33799/250000)⟩, ⟨areaIndex (0,6,9), true, (200551/1000000)⟩, ⟨areaIndex (0,1,6), true, (153533/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [308, 333, 5, 9, 33, 48, 325], ⟨areaIndex (4,6,7), true, (27243/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [309, 334, 6, 10, 61, 337, 51], ⟨areaIndex (4,6,8), true, (5971/40000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,7, true⟩, [310, 335, 7, 11, 31, 336, 32], ⟨areaIndex (5,6,7), true, (108951/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [311, 336, 8, 12, 19, 55, 37], ⟨areaIndex (6,8,9), true, (34233/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [307, 332, 338, 52, 28, 26, 359], ⟨areaIndex (0,7,9), true, (38951/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [308, 333, 339, 53, 23, 350, 346], ⟨areaIndex (2,1,7), true, (148271/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [305, 36, 331, 334, 32, 31, 75], ⟨areaIndex (0,3,7), true, (367071/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,4, true⟩, [10, 4, 6, 335, 324, 45], ⟨areaIndex (0,4,7), false, (101833/250000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (0,4,7), false, (101833/250000)⟩, ⟨areaIndex (0,3,7), true, (367071/1000000)⟩, ⟨areaIndex (2,1,7), true, (148271/500000)⟩, ⟨areaIndex (0,7,9), true, (38951/200000)⟩, ⟨areaIndex (6,8,9), true, (34233/200000)⟩, ⟨areaIndex (5,6,7), true, (108951/1000000)⟩, ⟨areaIndex (4,6,8), true, (5971/40000)⟩, ⟨areaIndex (4,6,7), true, (27243/250000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 1,9, true⟩, [11, 5, 7, 336, 64, 328, 9], ⟨areaIndex (1,7,9), true, (30863/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,5, false⟩, [306, 0, 330, 334, 316, 350, 56], ⟨areaIndex (2,5,7), false, (102233/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [307, 1, 331, 335, 347, 24], ⟨areaIndex (3,4,7), true, (127461/1000000)⟩⟩, ⟨.polynomial 44, [373, 19, 53], ⟨areaIndex (0,3,5), true, (61599/125000)⟩⟩, ⟨.polynomial 45, [374, 19, 345], ⟨areaIndex (0,3,1), true, (339533/1000000)⟩⟩, ⟨.polynomial 47, [48, 8, 334], ⟨areaIndex (0,4,9), true, (104667/250000)⟩⟩, ⟨.polynomial 48, [22, 366, 24], ⟨areaIndex (0,5,8), true, (132309/250000)⟩⟩, ⟨.polynomial 49, [22, 367, 56], ⟨areaIndex (0,1,8), true, (369509/1000000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (0,1,8), true, (369509/1000000)⟩, ⟨areaIndex (0,5,8), true, (132309/250000)⟩, ⟨areaIndex (0,4,9), true, (104667/250000)⟩, ⟨areaIndex (0,3,1), true, (339533/1000000)⟩, ⟨areaIndex (0,3,5), true, (61599/125000)⟩, ⟨areaIndex (3,4,7), true, (127461/1000000)⟩, ⟨areaIndex (2,5,7), false, (102233/250000)⟩, ⟨areaIndex (1,7,9), true, (30863/200000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 84, [368, 22, 12], ⟨areaIndex (0,8,9), true, (116179/250000)⟩⟩, ⟨.polynomial 0, [26, 361, 17], ⟨areaIndex (2,3,4), true, (35987/100000)⟩⟩, ⟨.polynomial 51, [27, 58, 60], ⟨areaIndex (2,3,5), true, (57281/125000)⟩⟩, ⟨.polynomial 52, [28, 24, 352], ⟨areaIndex (2,3,1), true, (35987/100000)⟩⟩, ⟨.polynomial 53, [29, 59, 57], ⟨areaIndex (2,3,9), true, (203207/500000)⟩⟩, ⟨.polynomial 54, [365, 360, 19], ⟨areaIndex (2,4,8), true, (13411/40000)⟩⟩, ⟨.polynomial 1, [11, 356, 350], ⟨areaIndex (3,4,5), true, (313461/1000000)⟩⟩, ⟨.polynomial 55, [12, 59, 344], ⟨areaIndex (3,4,9), true, (182267/500000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (3,4,9), true, (182267/500000)⟩, ⟨areaIndex (3,4,5), true, (313461/1000000)⟩, ⟨areaIndex (2,4,8), true, (13411/40000)⟩, ⟨areaIndex (2,3,9), true, (203207/500000)⟩, ⟨areaIndex (2,3,1), true, (35987/100000)⟩, ⟨areaIndex (2,3,5), true, (57281/125000)⟩, ⟨areaIndex (2,3,4), true, (35987/100000)⟩, ⟨areaIndex (0,8,9), true, (116179/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 56, [349, 345, 15], ⟨areaIndex (4,1,9), true, (68063/200000)⟩⟩, ⟨.polynomial 75, [5, 369, 34, 370, 335], ⟨areaIndex (2,1,6), true, (27077/200000)⟩⟩, ⟨.polynomial 85, [7, 362, 373, 3, 336], ⟨areaIndex (3,5,8), true, (54371/500000)⟩⟩, ⟨.polynomial 76, [9, 360, 36, 364, 335], ⟨areaIndex (3,4,6), true, (27077/200000)⟩⟩, ⟨.polynomial 57, [375, 4, 7, 364, 338], ⟨areaIndex (3,8,9), true, (21727/200000)⟩⟩, ⟨.polynomial 79, [364, 361, 2, 362, 33], ⟨areaIndex (3,1,8), true, (114213/1000000)⟩⟩, ⟨.polynomial 7, [375, 357, 8, 43, 337], ⟨areaIndex (4,1,8), true, (12897/62500)⟩⟩, ⟨.polynomial 86, [9, 357, 48, 358, 338], ⟨areaIndex (4,8,9), true, (5383/50000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (4,8,9), true, (5383/50000)⟩, ⟨areaIndex (4,1,8), true, (12897/62500)⟩, ⟨areaIndex (3,1,8), true, (114213/1000000)⟩, ⟨areaIndex (3,8,9), true, (21727/200000)⟩, ⟨areaIndex (3,4,6), true, (27077/200000)⟩, ⟨areaIndex (3,5,8), true, (54371/500000)⟩, ⟨areaIndex (2,1,6), true, (27077/200000)⟩, ⟨areaIndex (4,1,9), true, (68063/200000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 58, [369, 353, 8, 357, 329], ⟨areaIndex (3,4,7), true, (5099/40000)⟩⟩, ⟨.polynomial 87, [14, 353, 374, 237, 44], ⟨areaIndex (2,5,9), true, (109071/1000000)⟩⟩, ⟨.polynomial 93, [15, 353, 0, 368, 24], ⟨areaIndex (3,5,9), true, (6451/50000)⟩⟩, ⟨.polynomial 80, [403, 10, 388, 380, 351], ⟨areaIndex (2,1,9), true, (1889/20000)⟩⟩, ⟨.polynomial 12, [23, 11, 389, 373, 336], ⟨areaIndex (0,4,1), true, (44933/200000)⟩⟩, ⟨.polynomial 12, [24, 12, 390, 374, 353], ⟨areaIndex (3,1,9), true, (205871/1000000)⟩⟩, ⟨.polynomial 59, [25, 358, 391, 373, 338], ⟨areaIndex (0,5,1), true, (102967/1000000)⟩⟩, ⟨.polynomial 60, [374, 391, 41, 400, 372, 24, 350], ⟨areaIndex (3,5,6), true, (76599/500000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (3,5,6), true, (76599/500000)⟩, ⟨areaIndex (0,5,1), true, (102967/1000000)⟩, ⟨areaIndex (3,1,9), true, (205871/1000000)⟩, ⟨areaIndex (0,4,1), true, (44933/200000)⟩, ⟨areaIndex (2,1,9), true, (1889/20000)⟩, ⟨areaIndex (3,5,9), true, (6451/50000)⟩, ⟨areaIndex (2,5,9), true, (109071/1000000)⟩, ⟨areaIndex (3,4,7), true, (5099/40000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 18, [373, 18, 372, 385, 10, 384, 350], ⟨areaIndex (1,6,8), true, (123143/1000000)⟩⟩, ⟨.polynomial 19, [18, 15, 54, 50, 376, 385, 53], ⟨areaIndex (2,5,6), true, (176503/1000000)⟩⟩, ⟨.polynomial 61, [17, 51, 4, 386, 18, 16, 54], ⟨areaIndex (2,6,9), true, (163493/1000000)⟩⟩, ⟨.polynomial 88, [413, 3, 387, 31, 410, 20, 352], ⟨areaIndex (0,4,6), true, (132267/1000000)⟩⟩, ⟨.polynomial 81, [19, 53, 8, 16, 61, 377, 350], ⟨areaIndex (3,6,9), true, (28723/250000)⟩⟩, ⟨.polynomial 24, [379, 20, 364, 382, 10, 370, 344], ⟨areaIndex (3,7,9), true, (18051/125000)⟩⟩, ⟨.polynomial 63, [34, 371, 7, 13, 33, 374, 57], ⟨areaIndex (0,4,7), true, (2637/20000)⟩⟩, ⟨.polynomial 89, [31, 368, 30, 372, 400, 369, 39], ⟨areaIndex (1,8,9), true, (211699/1000000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (1,8,9), true, (211699/1000000)⟩, ⟨areaIndex (0,4,7), true, (2637/20000)⟩, ⟨areaIndex (3,7,9), true, (18051/125000)⟩, ⟨areaIndex (3,6,9), true, (28723/250000)⟩, ⟨areaIndex (0,4,6), true, (132267/1000000)⟩, ⟨areaIndex (2,6,9), true, (163493/1000000)⟩, ⟨areaIndex (2,5,6), true, (176503/1000000)⟩, ⟨areaIndex (1,6,8), true, (123143/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 64, [29, 373, 389, 15, 28, 376, 59], ⟨areaIndex (2,4,7), true, (3149/20000)⟩⟩, ⟨.polynomial 82, [37, 370, 383, 35, 42, 375, 350], ⟨areaIndex (0,5,7), true, (4427/31250)⟩⟩, ⟨.polynomial 90, [11, 18, 34, 376, 35, 25, 364], ⟨areaIndex (5,1,8), true, (134367/500000)⟩⟩, ⟨.polynomial 91, [392, 372, 45, 377, 80, 26, 355], ⟨areaIndex (5,1,7), true, (1919/15625)⟩⟩, ⟨.polynomial 25, [34, 0, 397, 386, 32, 380, 64], ⟨areaIndex (2,5,7), true, (33803/200000)⟩⟩, ⟨.polynomial 68, [35, 44, 398, 7, 33, 374, 65], ⟨areaIndex (2,7,9), true, (216853/1000000)⟩⟩, ⟨.polynomial 83, [416, 10, 26], ⟨areaIndex (0,3,4), true, (90163/250000)⟩⟩, ⟨.polynomial 69, [417, 63, 15], ⟨areaIndex (0,3,5), true, (61719/125000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (0,3,5), true, (61719/125000)⟩, ⟨areaIndex (0,3,4), true, (90163/250000)⟩, ⟨areaIndex (2,7,9), true, (216853/1000000)⟩, ⟨areaIndex (2,5,7), true, (33803/200000)⟩, ⟨areaIndex (5,1,7), true, (1919/15625)⟩, ⟨areaIndex (5,1,8), true, (134367/500000)⟩, ⟨areaIndex (0,5,7), true, (4427/31250)⟩, ⟨areaIndex (2,4,7), true, (3149/20000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 27, [418, 62, 11], ⟨areaIndex (0,3,9), true, (408443/1000000)⟩⟩, ⟨.polynomial 28, [10, 7, 385], ⟨areaIndex (0,4,5), true, (183257/500000)⟩⟩, ⟨.polynomial 30, [11, 53, 379], ⟨areaIndex (0,4,9), true, (83921/200000)⟩⟩, ⟨.polynomial 31, [68, 403, 31], ⟨areaIndex (2,3,4), true, (360059/1000000)⟩⟩, ⟨.polynomial 32, [69, 18, 20], ⟨areaIndex (2,3,5), true, (3691/8000)⟩⟩, ⟨.polynomial 33, [70, 35, 394], ⟨areaIndex (2,3,1), true, (360059/1000000)⟩⟩, ⟨.polynomial 70, [13, 8, 383], ⟨areaIndex (2,4,9), true, (467303/1000000)⟩⟩, ⟨.polynomial 71, [402, 20, 59], ⟨areaIndex (2,8,9), true, (213829/500000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (2,8,9), true, (213829/500000)⟩, ⟨areaIndex (2,4,9), true, (467303/1000000)⟩, ⟨areaIndex (2,3,1), true, (360059/1000000)⟩, ⟨areaIndex (2,3,5), true, (3691/8000)⟩, ⟨areaIndex (2,3,4), true, (360059/1000000)⟩, ⟨areaIndex (0,4,9), true, (83921/200000)⟩, ⟨areaIndex (0,4,5), true, (183257/500000)⟩, ⟨areaIndex (0,3,9), true, (408443/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 35, [31, 398, 392], ⟨areaIndex (3,4,5), true, (12539/40000)⟩⟩, ⟨.polynomial 36, [32, 19, 386], ⟨areaIndex (3,4,9), true, (364883/1000000)⟩⟩, ⟨.polynomial 37, [394, 391, 14], ⟨areaIndex (4,5,1), true, (19301/62500)⟩⟩, ⟨.polynomial 40, [0], ⟨areaIndex (3,4,1), false, (43199/62500)⟩⟩, ⟨.polynomial 41, [3], ⟨areaIndex (3,5,1), false, (27461/40000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [387, 402, 76, 431, 54, 42, 18], ⟨areaIndex (5,6,8), true, (190539/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [382, 0, 422, 78, 441, 9, 417], ⟨areaIndex (2,3,6), true, (66043/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [381, 43, 415, 0, 440, 15, 13], ⟨areaIndex (0,5,6), true, (248801/1000000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (0,5,6), true, (248801/1000000)⟩, ⟨areaIndex (2,3,6), true, (66043/500000)⟩, ⟨areaIndex (5,6,8), true, (190539/1000000)⟩, ⟨areaIndex (3,5,1), false, (27461/40000)⟩, ⟨areaIndex (3,4,1), false, (43199/62500)⟩, ⟨areaIndex (4,5,1), true, (19301/62500)⟩, ⟨areaIndex (3,4,9), true, (364883/1000000)⟩, ⟨areaIndex (3,4,5), true, (12539/40000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [382, 44, 416, 1, 440, 59, 35], ⟨areaIndex (0,1,6), true, (154089/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [383, 45, 417, 2, 438, 16, 14], ⟨areaIndex (0,6,9), true, (101407/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, true⟩, [384, 46, 418, 3, 12, 419], ⟨areaIndex (2,1,6), true, (33919/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,5, true⟩, [385, 47, 419, 4, 384, 10], ⟨areaIndex (3,5,6), false, (433449/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,5, true⟩, [386, 48, 420, 5, 383, 379], ⟨areaIndex (4,5,6), false, (267893/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [387, 49, 421, 6, 418, 412, 10], ⟨areaIndex (5,1,6), true, (287151/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,9, true⟩, [388, 50, 422, 7, 42, 40, 53], ⟨areaIndex (1,6,9), true, (39839/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,4, false⟩, [387, 412, 4, 8, 19, 416], ⟨areaIndex (3,4,6), true, (33919/250000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (3,4,6), true, (33919/250000)⟩, ⟨areaIndex (1,6,9), true, (39839/250000)⟩, ⟨areaIndex (5,1,6), true, (287151/1000000)⟩, ⟨areaIndex (4,5,6), false, (267893/500000)⟩, ⟨areaIndex (3,5,6), false, (433449/1000000)⟩, ⟨areaIndex (2,1,6), true, (33919/250000)⟩, ⟨areaIndex (0,6,9), true, (101407/500000)⟩, ⟨areaIndex (0,1,6), true, (154089/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [388, 413, 5, 9, 31, 47, 405], ⟨areaIndex (4,6,7), true, (6823/62500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [389, 414, 6, 10, 59, 417, 50], ⟨areaIndex (4,6,8), true, (2341/15625)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,7, true⟩, [390, 415, 7, 11, 29, 416, 30], ⟨areaIndex (5,6,7), true, (54839/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [391, 416, 8, 12, 19, 54, 35], ⟨areaIndex (6,8,9), true, (34843/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [387, 412, 418, 51, 27, 25, 439], ⟨areaIndex (0,7,9), true, (196739/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [388, 413, 419, 52, 23, 430, 426], ⟨areaIndex (2,1,7), true, (296789/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [385, 34, 411, 414, 31, 30, 73], ⟨areaIndex (0,3,7), true, (368957/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [386, 35, 412, 415, 431, 45, 12], ⟨areaIndex (2,6,7), true, (113387/1000000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (2,6,7), true, (113387/1000000)⟩, ⟨areaIndex (0,3,7), true, (368957/1000000)⟩, ⟨areaIndex (2,1,7), true, (296789/1000000)⟩, ⟨areaIndex (0,7,9), true, (196739/1000000)⟩, ⟨areaIndex (6,8,9), true, (34843/200000)⟩, ⟨areaIndex (5,6,7), true, (54839/500000)⟩, ⟨areaIndex (4,6,8), true, (2341/15625)⟩, ⟨areaIndex (4,6,7), true, (6823/62500)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [387, 36, 413, 416, 8, 48, 421], ⟨areaIndex (3,6,7), true, (13979/125000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,4, true⟩, [12, 6, 8, 417, 406, 45], ⟨areaIndex (0,4,7), false, (101507/250000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 1,9, true⟩, [13, 7, 9, 418, 65, 410, 11], ⟨areaIndex (1,7,9), true, (19393/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,5, false⟩, [388, 0, 412, 416, 398, 432, 57], ⟨areaIndex (2,5,7), false, (102203/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [389, 1, 413, 417, 429, 26], ⟨areaIndex (3,4,7), true, (127531/1000000)⟩⟩, ⟨.polynomial 44, [455, 21, 53], ⟨areaIndex (0,3,5), true, (494999/1000000)⟩⟩, ⟨.polynomial 45, [456, 21, 427], ⟨areaIndex (0,3,1), true, (340089/1000000)⟩⟩, ⟨.polynomial 94, [457, 21, 50], ⟨areaIndex (0,3,9), true, (205353/500000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (0,3,9), true, (205353/500000)⟩, ⟨areaIndex (0,3,1), true, (340089/1000000)⟩, ⟨areaIndex (0,3,5), true, (494999/1000000)⟩, ⟨areaIndex (3,4,7), true, (127531/1000000)⟩, ⟨areaIndex (2,5,7), false, (102203/250000)⟩, ⟨areaIndex (1,7,9), true, (19393/125000)⟩, ⟨areaIndex (0,4,7), false, (101507/250000)⟩, ⟨areaIndex (3,6,7), true, (13979/125000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 47, [49, 11, 417], ⟨areaIndex (0,4,9), true, (421589/1000000)⟩⟩, ⟨.polynomial 48, [25, 449, 27], ⟨areaIndex (0,5,8), true, (26617/50000)⟩⟩, ⟨.polynomial 49, [25, 450, 57], ⟨areaIndex (0,1,8), true, (46279/125000)⟩⟩, ⟨.polynomial 84, [451, 25, 15], ⟨areaIndex (0,8,9), true, (470029/1000000)⟩⟩, ⟨.polynomial 0, [29, 444, 20], ⟨areaIndex (2,3,4), true, (180381/500000)⟩⟩, ⟨.polynomial 51, [30, 59, 61], ⟨areaIndex (2,3,5), true, (461787/1000000)⟩⟩, ⟨.polynomial 52, [31, 27, 435], ⟨areaIndex (2,3,1), true, (180381/500000)⟩⟩, ⟨.polynomial 53, [32, 60, 58], ⟨areaIndex (2,3,9), true, (410471/1000000)⟩⟩]
def state49 : List Endpoint := [⟨areaIndex (2,3,9), true, (410471/1000000)⟩, ⟨areaIndex (2,3,1), true, (180381/500000)⟩, ⟨areaIndex (2,3,5), true, (461787/1000000)⟩, ⟨areaIndex (2,3,4), true, (180381/500000)⟩, ⟨areaIndex (0,8,9), true, (470029/1000000)⟩, ⟨areaIndex (0,1,8), true, (46279/125000)⟩, ⟨areaIndex (0,5,8), true, (26617/50000)⟩, ⟨areaIndex (0,4,9), true, (421589/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 54, [448, 443, 22], ⟨areaIndex (2,4,8), true, (20989/62500)⟩⟩, ⟨.polynomial 1, [12, 439, 433], ⟨areaIndex (3,4,5), true, (313531/1000000)⟩⟩, ⟨.polynomial 55, [13, 60, 427], ⟨areaIndex (3,4,9), true, (364939/1000000)⟩⟩, ⟨.polynomial 56, [432, 428, 16], ⟨areaIndex (4,1,9), true, (42643/125000)⟩⟩, ⟨.polynomial 75, [5, 452, 37, 453, 418], ⟨areaIndex (2,1,6), true, (5431/40000)⟩⟩, ⟨.polynomial 85, [7, 445, 456, 3, 419], ⟨areaIndex (3,5,8), true, (109251/1000000)⟩⟩, ⟨.polynomial 76, [9, 443, 39, 447, 418], ⟨areaIndex (3,4,6), true, (5431/40000)⟩⟩, ⟨.polynomial 57, [458, 4, 7, 447, 421], ⟨areaIndex (3,8,9), true, (6829/62500)⟩⟩]
def state50 : List Endpoint := [⟨areaIndex (3,8,9), true, (6829/62500)⟩, ⟨areaIndex (3,4,6), true, (5431/40000)⟩, ⟨areaIndex (3,5,8), true, (109251/1000000)⟩, ⟨areaIndex (2,1,6), true, (5431/40000)⟩, ⟨areaIndex (4,1,9), true, (42643/125000)⟩, ⟨areaIndex (3,4,9), true, (364939/1000000)⟩, ⟨areaIndex (3,4,5), true, (313531/1000000)⟩, ⟨areaIndex (2,4,8), true, (20989/62500)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 79, [447, 444, 2, 445, 36], ⟨areaIndex (3,1,8), true, (114503/1000000)⟩⟩, ⟨.polynomial 7, [458, 440, 8, 46, 420], ⟨areaIndex (4,1,8), true, (41501/200000)⟩⟩, ⟨.polynomial 86, [9, 440, 51, 441, 421], ⟨areaIndex (4,8,9), true, (108247/1000000)⟩⟩, ⟨.polynomial 58, [452, 436, 8, 440, 412], ⟨areaIndex (3,4,7), true, (6377/50000)⟩⟩, ⟨.polynomial 87, [14, 436, 457, 81, 47], ⟨areaIndex (2,5,9), true, (109767/1000000)⟩⟩, ⟨.polynomial 93, [15, 436, 0, 451, 25], ⟨areaIndex (3,5,9), true, (130021/1000000)⟩⟩, ⟨.polynomial 80, [486, 10, 471, 463, 434], ⟨areaIndex (2,1,9), true, (94553/1000000)⟩⟩, ⟨.polynomial 12, [24, 11, 472, 456, 419], ⟨areaIndex (0,4,1), true, (56337/250000)⟩⟩]
def state51 : List Endpoint := [⟨areaIndex (0,4,1), true, (56337/250000)⟩, ⟨areaIndex (2,1,9), true, (94553/1000000)⟩, ⟨areaIndex (3,5,9), true, (130021/1000000)⟩, ⟨areaIndex (2,5,9), true, (109767/1000000)⟩, ⟨areaIndex (3,4,7), true, (6377/50000)⟩, ⟨areaIndex (4,8,9), true, (108247/1000000)⟩, ⟨areaIndex (4,1,8), true, (41501/200000)⟩, ⟨areaIndex (3,1,8), true, (114503/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 59, [25, 440, 473, 455, 420], ⟨areaIndex (0,5,1), true, (51521/500000)⟩⟩, ⟨.polynomial 95, [25, 13, 474, 14, 435], ⟨areaIndex (3,1,9), true, (103683/500000)⟩⟩, ⟨.polynomial 60, [457, 474, 44, 483, 455, 24, 433], ⟨areaIndex (3,5,6), true, (4801/31250)⟩⟩, ⟨.polynomial 18, [456, 18, 455, 468, 10, 467, 433], ⟨areaIndex (1,6,8), true, (123261/1000000)⟩⟩, ⟨.polynomial 19, [18, 15, 57, 53, 459, 468, 56], ⟨areaIndex (2,5,6), true, (17771/100000)⟩⟩, ⟨.polynomial 61, [17, 54, 3, 469, 18, 16, 57], ⟨areaIndex (2,6,9), true, (82391/500000)⟩⟩, ⟨.polynomial 88, [496, 3, 470, 32, 493, 20, 435], ⟨areaIndex (0,4,6), true, (132641/1000000)⟩⟩, ⟨.polynomial 81, [19, 56, 8, 16, 64, 460, 433], ⟨areaIndex (3,6,9), true, (115639/1000000)⟩⟩]
def state52 : List Endpoint := [⟨areaIndex (3,6,9), true, (115639/1000000)⟩, ⟨areaIndex (0,4,6), true, (132641/1000000)⟩, ⟨areaIndex (2,6,9), true, (82391/500000)⟩, ⟨areaIndex (2,5,6), true, (17771/100000)⟩, ⟨areaIndex (1,6,8), true, (123261/1000000)⟩, ⟨areaIndex (3,5,6), true, (4801/31250)⟩, ⟨areaIndex (3,1,9), true, (103683/500000)⟩, ⟨areaIndex (0,5,1), true, (51521/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 24, [462, 20, 447, 465, 10, 453, 427], ⟨areaIndex (3,7,9), true, (2261/15625)⟩⟩, ⟨.polynomial 63, [35, 454, 8, 13, 34, 457, 60], ⟨areaIndex (0,4,7), true, (132267/1000000)⟩⟩, ⟨.polynomial 89, [31, 451, 30, 455, 483, 452, 40], ⟨areaIndex (1,8,9), true, (213761/1000000)⟩⟩, ⟨.polynomial 64, [29, 456, 472, 15, 28, 459, 62], ⟨areaIndex (2,4,7), true, (9881/62500)⟩⟩, ⟨.polynomial 82, [38, 453, 466, 35, 45, 458, 433], ⟨areaIndex (0,5,7), true, (142441/1000000)⟩⟩, ⟨.polynomial 90, [12, 18, 34, 459, 35, 25, 447], ⟨areaIndex (5,1,8), true, (6767/25000)⟩⟩, ⟨.polynomial 91, [475, 455, 48, 460, 81, 26, 438], ⟨areaIndex (5,1,7), true, (123929/1000000)⟩⟩, ⟨.polynomial 25, [34, 0, 480, 469, 32, 463, 67], ⟨areaIndex (2,5,7), true, (170331/1000000)⟩⟩]
def state53 : List Endpoint := [⟨areaIndex (2,5,7), true, (170331/1000000)⟩, ⟨areaIndex (5,1,7), true, (123929/1000000)⟩, ⟨areaIndex (5,1,8), true, (6767/25000)⟩, ⟨areaIndex (0,5,7), true, (142441/1000000)⟩, ⟨areaIndex (2,4,7), true, (9881/62500)⟩, ⟨areaIndex (1,8,9), true, (213761/1000000)⟩, ⟨areaIndex (0,4,7), true, (132267/1000000)⟩, ⟨areaIndex (3,7,9), true, (2261/15625)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 68, [35, 45, 481, 7, 33, 457, 68], ⟨areaIndex (2,7,9), true, (218373/1000000)⟩⟩, ⟨.polynomial 83, [499, 10, 26], ⟨areaIndex (0,3,4), true, (45177/125000)⟩⟩, ⟨.polynomial 69, [500, 66, 15], ⟨areaIndex (0,3,5), true, (495433/1000000)⟩⟩, ⟨.polynomial 27, [501, 65, 11], ⟨areaIndex (0,3,9), true, (411453/1000000)⟩⟩, ⟨.polynomial 28, [10, 7, 468], ⟨areaIndex (0,4,5), true, (91927/250000)⟩⟩, ⟨.polynomial 30, [11, 56, 462], ⟨areaIndex (0,4,9), true, (211003/500000)⟩⟩, ⟨.polynomial 31, [71, 486, 31], ⟨areaIndex (2,3,4), true, (360861/1000000)⟩⟩, ⟨.polynomial 32, [72, 18, 20], ⟨areaIndex (2,3,5), true, (115857/250000)⟩⟩]
def state54 : List Endpoint := [⟨areaIndex (2,3,5), true, (115857/250000)⟩, ⟨areaIndex (2,3,4), true, (360861/1000000)⟩, ⟨areaIndex (0,4,9), true, (211003/500000)⟩, ⟨areaIndex (0,4,5), true, (91927/250000)⟩, ⟨areaIndex (0,3,9), true, (411453/1000000)⟩, ⟨areaIndex (0,3,5), true, (495433/1000000)⟩, ⟨areaIndex (0,3,4), true, (45177/125000)⟩, ⟨areaIndex (2,7,9), true, (218373/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 33, [73, 35, 477], ⟨areaIndex (2,3,1), true, (360861/1000000)⟩⟩, ⟨.polynomial 70, [13, 8, 466], ⟨areaIndex (2,4,9), true, (469469/1000000)⟩⟩, ⟨.polynomial 71, [485, 20, 62], ⟨areaIndex (2,8,9), true, (431997/1000000)⟩⟩, ⟨.polynomial 35, [31, 481, 475], ⟨areaIndex (3,4,5), true, (15677/50000)⟩⟩, ⟨.polynomial 36, [32, 19, 469], ⟨areaIndex (3,4,9), true, (91311/250000)⟩⟩, ⟨.polynomial 37, [477, 474, 14], ⟨areaIndex (4,5,1), true, (309929/1000000)⟩⟩, ⟨.polynomial 40, [0], ⟨areaIndex (3,4,1), false, (690071/1000000)⟩⟩, ⟨.polynomial 41, [3], ⟨areaIndex (3,5,1), false, (34323/50000)⟩⟩]
def state55 : List Endpoint := [⟨areaIndex (3,5,1), false, (34323/50000)⟩, ⟨areaIndex (3,4,1), false, (690071/1000000)⟩, ⟨areaIndex (4,5,1), true, (309929/1000000)⟩, ⟨areaIndex (3,4,9), true, (91311/250000)⟩, ⟨areaIndex (3,4,5), true, (15677/50000)⟩, ⟨areaIndex (2,8,9), true, (431997/1000000)⟩, ⟨areaIndex (2,4,9), true, (469469/1000000)⟩, ⟨areaIndex (2,3,1), true, (360861/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [470, 485, 79, 514, 54, 42, 18], ⟨areaIndex (5,6,8), true, (2994/15625)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [465, 0, 505, 81, 524, 9, 500], ⟨areaIndex (2,3,6), true, (8269/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [464, 43, 498, 0, 523, 15, 13], ⟨areaIndex (0,5,6), true, (49869/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [465, 44, 499, 1, 523, 60, 35], ⟨areaIndex (0,1,6), true, (38587/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [466, 45, 500, 2, 521, 16, 14], ⟨areaIndex (0,6,9), true, (203827/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, true⟩, [467, 46, 501, 3, 12, 502], ⟨areaIndex (2,1,6), true, (135929/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,5, true⟩, [468, 47, 502, 4, 465, 461], ⟨areaIndex (4,5,6), false, (267779/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [469, 48, 503, 5, 500, 494, 9], ⟨areaIndex (5,1,6), true, (287393/1000000)⟩⟩]
def state56 : List Endpoint := [⟨areaIndex (5,1,6), true, (287393/1000000)⟩, ⟨areaIndex (4,5,6), false, (267779/500000)⟩, ⟨areaIndex (2,1,6), true, (135929/1000000)⟩, ⟨areaIndex (0,6,9), true, (203827/1000000)⟩, ⟨areaIndex (0,1,6), true, (38587/250000)⟩, ⟨areaIndex (0,5,6), true, (49869/200000)⟩, ⟨areaIndex (2,3,6), true, (8269/62500)⟩, ⟨areaIndex (5,6,8), true, (2994/15625)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 1,9, true⟩, [470, 49, 504, 6, 41, 38, 52], ⟨areaIndex (1,6,9), true, (79941/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,4, false⟩, [469, 494, 3, 7, 18, 498], ⟨areaIndex (3,4,6), true, (135929/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [470, 495, 4, 8, 30, 46, 487], ⟨areaIndex (4,6,7), true, (54643/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [471, 496, 5, 9, 58, 499, 49], ⟨areaIndex (4,6,8), true, (15017/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,7, true⟩, [472, 497, 6, 10, 28, 498, 29], ⟨areaIndex (5,6,7), true, (6881/62500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [473, 498, 7, 11, 18, 53, 34], ⟨areaIndex (6,8,9), true, (21961/125000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 3,5, true⟩, [402, 77, 78, 12, 475, 500], ⟨areaIndex (3,5,6), false, (10821/25000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,4, true⟩, [474, 495, 31, 35, 537, 484], ⟨areaIndex (0,4,7), false, (202507/500000)⟩⟩]
def state57 : List Endpoint := [⟨areaIndex (0,4,7), false, (202507/500000)⟩, ⟨areaIndex (3,5,6), false, (10821/25000)⟩, ⟨areaIndex (6,8,9), true, (21961/125000)⟩, ⟨areaIndex (5,6,7), true, (6881/62500)⟩, ⟨areaIndex (4,6,8), true, (15017/100000)⟩, ⟨areaIndex (4,6,7), true, (54643/500000)⟩, ⟨areaIndex (3,4,6), true, (135929/1000000)⟩, ⟨areaIndex (1,6,9), true, (79941/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [471, 496, 502, 52, 28, 26, 523], ⟨areaIndex (0,7,9), true, (197613/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [472, 497, 503, 53, 24, 514, 510], ⟨areaIndex (2,1,7), true, (148459/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [469, 35, 495, 498, 32, 31, 75], ⟨areaIndex (0,3,7), true, (18489/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [470, 36, 496, 499, 515, 46, 13], ⟨areaIndex (2,6,7), true, (113623/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [471, 37, 497, 500, 10, 49, 505], ⟨areaIndex (3,6,7), true, (112039/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 1,9, true⟩, [14, 8, 10, 501, 65, 493, 12], ⟨areaIndex (1,7,9), true, (249/1600)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,5, false⟩, [471, 0, 495, 499, 481, 515, 57], ⟨areaIndex (2,5,7), false, (4087/10000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [472, 1, 496, 500, 512, 26], ⟨areaIndex (3,4,7), true, (12759/100000)⟩⟩]
def state58 : List Endpoint := [⟨areaIndex (3,4,7), true, (12759/100000)⟩, ⟨areaIndex (2,5,7), false, (4087/10000)⟩, ⟨areaIndex (1,7,9), true, (249/1600)⟩, ⟨areaIndex (3,6,7), true, (112039/1000000)⟩, ⟨areaIndex (2,6,7), true, (113623/1000000)⟩, ⟨areaIndex (0,3,7), true, (18489/50000)⟩, ⟨areaIndex (2,1,7), true, (148459/500000)⟩, ⟨areaIndex (0,7,9), true, (197613/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 44, [538, 21, 53], ⟨areaIndex (0,3,5), true, (495977/1000000)⟩⟩, ⟨.polynomial 45, [539, 21, 510], ⟨areaIndex (0,3,1), true, (85087/250000)⟩⟩, ⟨.polynomial 94, [540, 21, 50], ⟨areaIndex (0,3,9), true, (206233/500000)⟩⟩, ⟨.polynomial 47, [49, 10, 500], ⟨areaIndex (0,4,9), true, (2643/6250)⟩⟩, ⟨.polynomial 48, [25, 532, 27], ⟨areaIndex (0,5,8), true, (533961/1000000)⟩⟩, ⟨.polynomial 49, [25, 533, 57], ⟨areaIndex (0,1,8), true, (370609/1000000)⟩⟩, ⟨.polynomial 84, [534, 25, 16], ⟨areaIndex (0,8,9), true, (94503/200000)⟩⟩, ⟨.polynomial 0, [29, 527, 21], ⟨areaIndex (2,3,4), true, (361233/1000000)⟩⟩]
def state59 : List Endpoint := [⟨areaIndex (2,3,4), true, (361233/1000000)⟩, ⟨areaIndex (0,8,9), true, (94503/200000)⟩, ⟨areaIndex (0,1,8), true, (370609/1000000)⟩, ⟨areaIndex (0,5,8), true, (533961/1000000)⟩, ⟨areaIndex (0,4,9), true, (2643/6250)⟩, ⟨areaIndex (0,3,9), true, (206233/500000)⟩, ⟨areaIndex (0,3,1), true, (85087/250000)⟩, ⟨areaIndex (0,3,5), true, (495977/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 51, [30, 59, 61], ⟨areaIndex (2,3,5), true, (231823/500000)⟩⟩, ⟨.polynomial 52, [31, 27, 518], ⟨areaIndex (2,3,1), true, (361233/1000000)⟩⟩, ⟨.polynomial 53, [32, 60, 58], ⟨areaIndex (2,3,9), true, (16509/40000)⟩⟩, ⟨.polynomial 54, [531, 526, 23], ⟨areaIndex (2,4,8), true, (33617/100000)⟩⟩, ⟨.polynomial 1, [12, 522, 516], ⟨areaIndex (3,4,5), true, (31359/100000)⟩⟩, ⟨.polynomial 55, [13, 60, 510], ⟨areaIndex (3,4,9), true, (182647/500000)⟩⟩, ⟨.polynomial 56, [515, 511, 16], ⟨areaIndex (4,1,9), true, (2733/8000)⟩⟩, ⟨.polynomial 75, [5, 535, 37, 536, 501], ⟨areaIndex (2,1,6), true, (67991/500000)⟩⟩]
def state60 : List Endpoint := [⟨areaIndex (2,1,6), true, (67991/500000)⟩, ⟨areaIndex (4,1,9), true, (2733/8000)⟩, ⟨areaIndex (3,4,9), true, (182647/500000)⟩, ⟨areaIndex (3,4,5), true, (31359/100000)⟩, ⟨areaIndex (2,4,8), true, (33617/100000)⟩, ⟨areaIndex (2,3,9), true, (16509/40000)⟩, ⟨areaIndex (2,3,1), true, (361233/1000000)⟩, ⟨areaIndex (2,3,5), true, (231823/500000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 85, [7, 528, 539, 3, 502], ⟨areaIndex (3,5,8), true, (109521/1000000)⟩⟩, ⟨.polynomial 76, [9, 526, 39, 530, 501], ⟨areaIndex (3,4,6), true, (67991/500000)⟩⟩, ⟨.polynomial 57, [541, 4, 7, 530, 504], ⟨areaIndex (3,8,9), true, (109631/1000000)⟩⟩, ⟨.polynomial 79, [530, 527, 2, 528, 28], ⟨areaIndex (3,1,8), true, (57361/500000)⟩⟩, ⟨.polynomial 7, [541, 523, 8, 46, 503], ⟨areaIndex (4,1,8), true, (104101/500000)⟩⟩, ⟨.polynomial 86, [9, 523, 51, 524, 504], ⟨areaIndex (4,8,9), true, (54293/500000)⟩⟩, ⟨.polynomial 58, [535, 519, 8, 523, 495], ⟨areaIndex (3,4,7), true, (63799/500000)⟩⟩, ⟨.polynomial 87, [14, 519, 540, 81, 47], ⟨areaIndex (2,5,9), true, (27599/250000)⟩⟩]
def state61 : List Endpoint := [⟨areaIndex (2,5,9), true, (27599/250000)⟩, ⟨areaIndex (3,4,7), true, (63799/500000)⟩, ⟨areaIndex (4,8,9), true, (54293/500000)⟩, ⟨areaIndex (4,1,8), true, (104101/500000)⟩, ⟨areaIndex (3,1,8), true, (57361/500000)⟩, ⟨areaIndex (3,8,9), true, (109631/1000000)⟩, ⟨areaIndex (3,4,6), true, (67991/500000)⟩, ⟨areaIndex (3,5,8), true, (109521/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 93, [15, 519, 0, 534, 25], ⟨areaIndex (3,5,9), true, (130623/1000000)⟩⟩, ⟨.polynomial 80, [569, 10, 554, 546, 517], ⟨areaIndex (2,1,9), true, (23653/250000)⟩⟩, ⟨.polynomial 12, [24, 11, 555, 539, 502], ⟨areaIndex (0,4,1), true, (225713/1000000)⟩⟩, ⟨.polynomial 59, [25, 523, 556, 538, 503], ⟨areaIndex (0,5,1), true, (103077/1000000)⟩⟩, ⟨.polynomial 95, [25, 13, 557, 14, 518], ⟨areaIndex (3,1,9), true, (104179/500000)⟩⟩, ⟨.polynomial 60, [540, 557, 45, 566, 538, 24, 516], ⟨areaIndex (3,5,6), true, (76931/500000)⟩⟩, ⟨.polynomial 18, [539, 18, 538, 551, 10, 550, 516], ⟨areaIndex (1,6,8), true, (123341/1000000)⟩⟩, ⟨.polynomial 19, [18, 15, 57, 53, 542, 551, 56], ⟨areaIndex (2,5,6), true, (89207/500000)⟩⟩]
def state62 : List Endpoint := [⟨areaIndex (2,5,6), true, (89207/500000)⟩, ⟨areaIndex (1,6,8), true, (123341/1000000)⟩, ⟨areaIndex (3,5,6), true, (76931/500000)⟩, ⟨areaIndex (3,1,9), true, (104179/500000)⟩, ⟨areaIndex (0,5,1), true, (103077/1000000)⟩, ⟨areaIndex (0,4,1), true, (225713/1000000)⟩, ⟨areaIndex (2,1,9), true, (23653/250000)⟩, ⟨areaIndex (3,5,9), true, (130623/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 61, [17, 54, 3, 552, 18, 16, 57], ⟨areaIndex (2,6,9), true, (165561/1000000)⟩⟩, ⟨.polynomial 88, [579, 3, 553, 32, 576, 20, 518], ⟨areaIndex (0,4,6), true, (66409/500000)⟩⟩, ⟨.polynomial 81, [19, 56, 8, 16, 64, 543, 516], ⟨areaIndex (3,6,9), true, (58029/500000)⟩⟩, ⟨.polynomial 24, [545, 20, 530, 548, 10, 536, 510], ⟨areaIndex (3,7,9), true, (144879/1000000)⟩⟩, ⟨.polynomial 63, [35, 537, 8, 13, 34, 540, 60], ⟨areaIndex (0,4,7), true, (132463/1000000)⟩⟩, ⟨.polynomial 89, [31, 534, 30, 538, 566, 535, 45], ⟨areaIndex (1,8,9), true, (107477/500000)⟩⟩, ⟨.polynomial 64, [29, 539, 555, 15, 28, 542, 62], ⟨areaIndex (2,4,7), true, (9903/62500)⟩⟩, ⟨.polynomial 82, [38, 536, 549, 35, 44, 541, 516], ⟨areaIndex (0,5,7), true, (2231/15625)⟩⟩]
def state63 : List Endpoint := [⟨areaIndex (0,5,7), true, (2231/15625)⟩, ⟨areaIndex (2,4,7), true, (9903/62500)⟩, ⟨areaIndex (1,8,9), true, (107477/500000)⟩, ⟨areaIndex (0,4,7), true, (132463/1000000)⟩, ⟨areaIndex (3,7,9), true, (144879/1000000)⟩, ⟨areaIndex (3,6,9), true, (58029/500000)⟩, ⟨areaIndex (0,4,6), true, (66409/500000)⟩, ⟨areaIndex (2,6,9), true, (165561/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 90, [12, 18, 34, 542, 35, 25, 530], ⟨areaIndex (5,1,8), true, (271733/1000000)⟩⟩, ⟨.polynomial 91, [558, 538, 47, 543, 81, 26, 521], ⟨areaIndex (5,1,7), true, (31137/250000)⟩⟩, ⟨.polynomial 25, [34, 0, 563, 552, 32, 546, 67], ⟨areaIndex (2,5,7), true, (85539/500000)⟩⟩, ⟨.polynomial 68, [35, 45, 564, 7, 33, 540, 68], ⟨areaIndex (2,7,9), true, (109627/500000)⟩⟩, ⟨.polynomial 83, [582, 10, 26], ⟨areaIndex (0,3,4), true, (1809/5000)⟩⟩, ⟨.polynomial 69, [583, 66, 15], ⟨areaIndex (0,3,5), true, (496207/1000000)⟩⟩, ⟨.polynomial 27, [584, 65, 11], ⟨areaIndex (0,3,9), true, (82577/200000)⟩⟩, ⟨.polynomial 28, [10, 7, 551], ⟨areaIndex (0,4,5), true, (368247/1000000)⟩⟩]
def state64 : List Endpoint := [⟨areaIndex (0,4,5), true, (368247/1000000)⟩, ⟨areaIndex (0,3,9), true, (82577/200000)⟩, ⟨areaIndex (0,3,5), true, (496207/1000000)⟩, ⟨areaIndex (0,3,4), true, (1809/5000)⟩, ⟨areaIndex (2,7,9), true, (109627/500000)⟩, ⟨areaIndex (2,5,7), true, (85539/500000)⟩, ⟨areaIndex (5,1,7), true, (31137/250000)⟩, ⟨areaIndex (5,1,8), true, (271733/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 30, [11, 55, 545], ⟨areaIndex (0,4,9), true, (105769/250000)⟩⟩, ⟨.polynomial 31, [71, 569, 31], ⟨areaIndex (2,3,4), true, (180643/500000)⟩⟩, ⟨.polynomial 32, [72, 18, 20], ⟨areaIndex (2,3,5), true, (23229/50000)⟩⟩, ⟨.polynomial 33, [73, 35, 560], ⟨areaIndex (2,3,1), true, (180643/500000)⟩⟩, ⟨.polynomial 70, [13, 8, 549], ⟨areaIndex (2,4,9), true, (235351/500000)⟩⟩, ⟨.polynomial 71, [568, 20, 63], ⟨areaIndex (2,8,9), true, (434249/1000000)⟩⟩, ⟨.polynomial 35, [31, 564, 558], ⟨areaIndex (3,4,5), true, (156799/500000)⟩⟩, ⟨.polynomial 36, [32, 19, 552], ⟨areaIndex (3,4,9), true, (365477/1000000)⟩⟩]
def state65 : List Endpoint := [⟨areaIndex (3,4,9), true, (365477/1000000)⟩, ⟨areaIndex (3,4,5), true, (156799/500000)⟩, ⟨areaIndex (2,8,9), true, (434249/1000000)⟩, ⟨areaIndex (2,4,9), true, (235351/500000)⟩, ⟨areaIndex (2,3,1), true, (180643/500000)⟩, ⟨areaIndex (2,3,5), true, (23229/50000)⟩, ⟨areaIndex (2,3,4), true, (180643/500000)⟩, ⟨areaIndex (0,4,9), true, (105769/250000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 37, [560, 557, 14], ⟨areaIndex (4,5,1), true, (77637/250000)⟩⟩, ⟨.polynomial 40, [0], ⟨areaIndex (3,4,1), false, (172363/250000)⟩⟩, ⟨.polynomial 41, [3], ⟨areaIndex (3,5,1), false, (343201/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [553, 568, 79, 597, 54, 42, 18], ⟨areaIndex (5,6,8), true, (96093/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [548, 0, 588, 81, 607, 9, 583], ⟨areaIndex (2,3,6), true, (66213/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [547, 43, 581, 0, 606, 15, 13], ⟨areaIndex (0,5,6), true, (249601/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [548, 44, 582, 1, 606, 60, 35], ⟨areaIndex (0,1,6), true, (77241/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [549, 45, 583, 2, 604, 16, 14], ⟨areaIndex (0,6,9), true, (12769/62500)⟩⟩]
def state66 : List Endpoint := [⟨areaIndex (0,6,9), true, (12769/62500)⟩, ⟨areaIndex (0,1,6), true, (77241/500000)⟩, ⟨areaIndex (0,5,6), true, (249601/1000000)⟩, ⟨areaIndex (2,3,6), true, (66213/500000)⟩, ⟨areaIndex (5,6,8), true, (96093/500000)⟩, ⟨areaIndex (3,5,1), false, (343201/500000)⟩, ⟨areaIndex (3,4,1), false, (172363/250000)⟩, ⟨areaIndex (4,5,1), true, (77637/250000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 2,1, true⟩, [550, 46, 584, 3, 12, 585], ⟨areaIndex (2,1,6), true, (34017/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,5, true⟩, [551, 47, 585, 4, 548, 544], ⟨areaIndex (4,5,6), false, (53543/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [552, 48, 586, 5, 583, 577, 9], ⟨areaIndex (5,1,6), true, (35941/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,9, true⟩, [553, 49, 587, 6, 41, 38, 52], ⟨areaIndex (1,6,9), true, (80101/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,4, false⟩, [552, 577, 3, 7, 18, 581], ⟨areaIndex (3,4,6), true, (34017/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [553, 578, 4, 8, 30, 46, 570], ⟨areaIndex (4,6,7), true, (21871/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [554, 579, 5, 9, 58, 582, 49], ⟨areaIndex (4,6,8), true, (7519/50000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,7, true⟩, [555, 580, 6, 10, 28, 581, 29], ⟨areaIndex (5,6,7), true, (27583/250000)⟩⟩]
def state67 : List Endpoint := [⟨areaIndex (5,6,7), true, (27583/250000)⟩, ⟨areaIndex (4,6,8), true, (7519/50000)⟩, ⟨areaIndex (4,6,7), true, (21871/200000)⟩, ⟨areaIndex (3,4,6), true, (34017/250000)⟩, ⟨areaIndex (1,6,9), true, (80101/500000)⟩, ⟨areaIndex (5,1,6), true, (35941/125000)⟩, ⟨areaIndex (4,5,6), false, (53543/100000)⟩, ⟨areaIndex (2,1,6), true, (34017/250000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [556, 581, 7, 11, 18, 53, 34], ⟨areaIndex (6,8,9), true, (88253/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 3,5, true⟩, [485, 76, 77, 12, 558, 583], ⟨areaIndex (3,5,6), false, (86477/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,4, true⟩, [557, 578, 31, 35, 620, 567], ⟨areaIndex (0,4,7), false, (404267/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [554, 579, 585, 52, 28, 26, 606], ⟨areaIndex (0,7,9), true, (198017/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [555, 580, 586, 53, 24, 597, 593], ⟨areaIndex (2,1,7), true, (296987/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [552, 35, 578, 581, 32, 31, 75], ⟨areaIndex (0,3,7), true, (92543/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [553, 36, 579, 582, 598, 46, 13], ⟨areaIndex (2,6,7), true, (113759/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [554, 37, 580, 583, 10, 49, 588], ⟨areaIndex (3,6,7), true, (112153/1000000)⟩⟩]
def state68 : List Endpoint := [⟨areaIndex (3,6,7), true, (112153/1000000)⟩, ⟨areaIndex (2,6,7), true, (113759/1000000)⟩, ⟨areaIndex (0,3,7), true, (92543/250000)⟩, ⟨areaIndex (2,1,7), true, (296987/1000000)⟩, ⟨areaIndex (0,7,9), true, (198017/1000000)⟩, ⟨areaIndex (0,4,7), false, (404267/1000000)⟩, ⟨areaIndex (3,5,6), false, (86477/200000)⟩, ⟨areaIndex (6,8,9), true, (88253/500000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 1,9, true⟩, [14, 8, 10, 584, 65, 576, 12], ⟨areaIndex (1,7,9), true, (2436/15625)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,5, false⟩, [554, 0, 578, 582, 564, 598, 57], ⟨areaIndex (2,5,7), false, (204299/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [555, 1, 579, 583, 595, 26], ⟨areaIndex (3,4,7), true, (127627/1000000)⟩⟩, ⟨.polynomial 44, [621, 21, 53], ⟨areaIndex (0,3,5), true, (496463/1000000)⟩⟩, ⟨.polynomial 45, [622, 21, 593], ⟨areaIndex (0,3,1), true, (170241/500000)⟩⟩, ⟨.polynomial 94, [623, 21, 50], ⟨areaIndex (0,3,9), true, (206681/500000)⟩⟩, ⟨.polynomial 47, [49, 10, 583], ⟨areaIndex (0,4,9), true, (10587/25000)⟩⟩, ⟨.polynomial 48, [25, 615, 27], ⟨areaIndex (0,5,8), true, (534787/1000000)⟩⟩]
def state69 : List Endpoint := [⟨areaIndex (0,5,8), true, (534787/1000000)⟩, ⟨areaIndex (0,4,9), true, (10587/25000)⟩, ⟨areaIndex (0,3,9), true, (206681/500000)⟩, ⟨areaIndex (0,3,1), true, (170241/500000)⟩, ⟨areaIndex (0,3,5), true, (496463/1000000)⟩, ⟨areaIndex (3,4,7), true, (127627/1000000)⟩, ⟨areaIndex (2,5,7), false, (204299/500000)⟩, ⟨areaIndex (1,7,9), true, (2436/15625)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 49, [25, 616, 57], ⟨areaIndex (0,1,8), true, (370823/1000000)⟩⟩, ⟨.polynomial 84, [617, 25, 16], ⟨areaIndex (0,8,9), true, (47381/100000)⟩⟩, ⟨.polynomial 0, [29, 610, 21], ⟨areaIndex (2,3,4), true, (180747/500000)⟩⟩, ⟨.polynomial 51, [30, 59, 61], ⟨areaIndex (2,3,5), true, (232351/500000)⟩⟩, ⟨.polynomial 52, [31, 27, 601], ⟨areaIndex (2,3,1), true, (180747/500000)⟩⟩, ⟨.polynomial 53, [32, 60, 58], ⟨areaIndex (2,3,9), true, (82809/200000)⟩⟩, ⟨.polynomial 54, [614, 609, 23], ⟨areaIndex (2,4,8), true, (16819/50000)⟩⟩, ⟨.polynomial 1, [12, 605, 599], ⟨areaIndex (3,4,5), true, (313627/1000000)⟩⟩]
def state70 : List Endpoint := [⟨areaIndex (3,4,5), true, (313627/1000000)⟩, ⟨areaIndex (2,4,8), true, (16819/50000)⟩, ⟨areaIndex (2,3,9), true, (82809/200000)⟩, ⟨areaIndex (2,3,1), true, (180747/500000)⟩, ⟨areaIndex (2,3,5), true, (232351/500000)⟩, ⟨areaIndex (2,3,4), true, (180747/500000)⟩, ⟨areaIndex (0,8,9), true, (47381/100000)⟩, ⟨areaIndex (0,1,8), true, (370823/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 55, [13, 60, 593], ⟨areaIndex (3,4,9), true, (182753/500000)⟩⟩, ⟨.polynomial 56, [598, 594, 16], ⟨areaIndex (4,1,9), true, (21369/62500)⟩⟩, ⟨.polynomial 75, [5, 618, 37, 619, 584], ⟨areaIndex (2,1,6), true, (136097/1000000)⟩⟩, ⟨.polynomial 85, [7, 611, 622, 3, 585], ⟨areaIndex (3,5,8), true, (4387/40000)⟩⟩, ⟨.polynomial 76, [9, 609, 39, 613, 584], ⟨areaIndex (3,4,6), true, (136097/1000000)⟩⟩, ⟨.polynomial 57, [624, 4, 7, 613, 587], ⟨areaIndex (3,8,9), true, (109847/1000000)⟩⟩, ⟨.polynomial 79, [613, 610, 2, 611, 28], ⟨areaIndex (3,1,8), true, (28719/250000)⟩⟩, ⟨.polynomial 7, [624, 606, 8, 46, 586], ⟨areaIndex (4,1,8), true, (104299/500000)⟩⟩]
def state71 : List Endpoint := [⟨areaIndex (4,1,8), true, (104299/500000)⟩, ⟨areaIndex (3,1,8), true, (28719/250000)⟩, ⟨areaIndex (3,8,9), true, (109847/1000000)⟩, ⟨areaIndex (3,4,6), true, (136097/1000000)⟩, ⟨areaIndex (3,5,8), true, (4387/40000)⟩, ⟨areaIndex (2,1,6), true, (136097/1000000)⟩, ⟨areaIndex (4,1,9), true, (21369/62500)⟩, ⟨areaIndex (3,4,9), true, (182753/500000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 86, [9, 606, 51, 607, 587], ⟨areaIndex (4,8,9), true, (5439/50000)⟩⟩, ⟨.polynomial 58, [618, 602, 8, 606, 578], ⟨areaIndex (3,4,7), true, (7977/62500)⟩⟩, ⟨.polynomial 87, [14, 602, 623, 81, 47], ⟨areaIndex (2,5,9), true, (110769/1000000)⟩⟩, ⟨.polynomial 93, [15, 602, 0, 617, 25], ⟨areaIndex (3,5,9), true, (130981/1000000)⟩⟩, ⟨.polynomial 80, [652, 10, 637, 629, 600], ⟨areaIndex (2,1,9), true, (47323/500000)⟩⟩, ⟨.polynomial 12, [24, 11, 638, 622, 585], ⟨areaIndex (0,4,1), true, (225917/1000000)⟩⟩, ⟨.polynomial 59, [25, 606, 639, 621, 586], ⟨areaIndex (0,5,1), true, (20619/200000)⟩⟩, ⟨.polynomial 95, [25, 13, 640, 14, 601], ⟨areaIndex (3,1,9), true, (208883/1000000)⟩⟩]
def state72 : List Endpoint := [⟨areaIndex (3,1,9), true, (208883/1000000)⟩, ⟨areaIndex (0,5,1), true, (20619/200000)⟩, ⟨areaIndex (0,4,1), true, (225917/1000000)⟩, ⟨areaIndex (2,1,9), true, (47323/500000)⟩, ⟨areaIndex (3,5,9), true, (130981/1000000)⟩, ⟨areaIndex (2,5,9), true, (110769/1000000)⟩, ⟨areaIndex (3,4,7), true, (7977/62500)⟩, ⟨areaIndex (4,8,9), true, (5439/50000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 60, [623, 640, 45, 649, 621, 24, 599], ⟨areaIndex (3,5,6), true, (153981/1000000)⟩⟩, ⟨.polynomial 18, [622, 18, 621, 634, 10, 633, 599], ⟨areaIndex (1,6,8), true, (1928/15625)⟩⟩, ⟨.polynomial 19, [18, 15, 57, 53, 625, 634, 56], ⟨areaIndex (2,5,6), true, (178807/1000000)⟩⟩, ⟨.polynomial 61, [17, 54, 3, 635, 18, 16, 57], ⟨areaIndex (2,6,9), true, (165997/1000000)⟩⟩, ⟨.polynomial 88, [662, 3, 636, 32, 659, 20, 601], ⟨areaIndex (0,4,6), true, (33227/250000)⟩⟩, ⟨.polynomial 81, [19, 56, 8, 16, 64, 626, 599], ⟨areaIndex (3,6,9), true, (14537/125000)⟩⟩, ⟨.polynomial 24, [628, 20, 613, 631, 10, 619, 593], ⟨areaIndex (3,7,9), true, (72491/500000)⟩⟩, ⟨.polynomial 63, [35, 620, 8, 13, 34, 623, 60], ⟨areaIndex (0,4,7), true, (66283/500000)⟩⟩]
def state73 : List Endpoint := [⟨areaIndex (0,4,7), true, (66283/500000)⟩, ⟨areaIndex (3,7,9), true, (72491/500000)⟩, ⟨areaIndex (3,6,9), true, (14537/125000)⟩, ⟨areaIndex (0,4,6), true, (33227/250000)⟩, ⟨areaIndex (2,6,9), true, (165997/1000000)⟩, ⟨areaIndex (2,5,6), true, (178807/1000000)⟩, ⟨areaIndex (1,6,8), true, (1928/15625)⟩, ⟨areaIndex (3,5,6), true, (153981/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 89, [31, 617, 30, 621, 649, 618, 45], ⟨areaIndex (1,8,9), true, (107849/500000)⟩⟩, ⟨.polynomial 64, [29, 622, 638, 15, 28, 625, 62], ⟨areaIndex (2,4,7), true, (158653/1000000)⟩⟩, ⟨.polynomial 82, [38, 619, 632, 35, 44, 624, 599], ⟨areaIndex (0,5,7), true, (35737/250000)⟩⟩, ⟨.polynomial 90, [12, 18, 34, 625, 35, 25, 613], ⟨areaIndex (5,1,8), true, (272297/1000000)⟩⟩, ⟨.polynomial 91, [641, 621, 47, 626, 81, 26, 604], ⟨areaIndex (5,1,7), true, (124901/1000000)⟩⟩, ⟨.polynomial 25, [34, 0, 646, 635, 32, 629, 67], ⟨areaIndex (2,5,7), true, (171499/1000000)⟩⟩, ⟨.polynomial 68, [35, 45, 647, 7, 33, 623, 68], ⟨areaIndex (2,7,9), true, (109877/500000)⟩⟩, ⟨.polynomial 83, [665, 10, 26], ⟨areaIndex (0,3,4), true, (72401/200000)⟩⟩]
def state74 : List Endpoint := [⟨areaIndex (0,3,4), true, (72401/200000)⟩, ⟨areaIndex (2,7,9), true, (109877/500000)⟩, ⟨areaIndex (2,5,7), true, (171499/1000000)⟩, ⟨areaIndex (5,1,7), true, (124901/1000000)⟩, ⟨areaIndex (5,1,8), true, (272297/1000000)⟩, ⟨areaIndex (0,5,7), true, (35737/250000)⟩, ⟨areaIndex (2,4,7), true, (158653/1000000)⟩, ⟨areaIndex (1,8,9), true, (107849/500000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 69, [666, 66, 15], ⟨areaIndex (0,3,5), true, (248291/500000)⟩⟩, ⟨.polynomial 27, [667, 65, 11], ⟨areaIndex (0,3,9), true, (517/1250)⟩⟩, ⟨.polynomial 28, [10, 7, 634], ⟨areaIndex (0,4,5), true, (184257/500000)⟩⟩, ⟨.polynomial 30, [11, 55, 628], ⟨areaIndex (0,4,9), true, (423583/1000000)⟩⟩, ⟨.polynomial 31, [71, 652, 31], ⟨areaIndex (2,3,4), true, (361523/1000000)⟩⟩, ⟨.polynomial 32, [72, 18, 20], ⟨areaIndex (2,3,5), true, (232607/500000)⟩⟩, ⟨.polynomial 33, [73, 35, 643], ⟨areaIndex (2,3,1), true, (361523/1000000)⟩⟩, ⟨.polynomial 70, [13, 8, 632], ⟨areaIndex (2,4,9), true, (471407/1000000)⟩⟩]
def state75 : List Endpoint := [⟨areaIndex (2,4,9), true, (471407/1000000)⟩, ⟨areaIndex (2,3,1), true, (361523/1000000)⟩, ⟨areaIndex (2,3,5), true, (232607/500000)⟩, ⟨areaIndex (2,3,4), true, (361523/1000000)⟩, ⟨areaIndex (0,4,9), true, (423583/1000000)⟩, ⟨areaIndex (0,4,5), true, (184257/500000)⟩, ⟨areaIndex (0,3,9), true, (517/1250)⟩, ⟨areaIndex (0,3,5), true, (248291/500000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 71, [651, 20, 63], ⟨areaIndex (2,8,9), true, (435503/1000000)⟩⟩, ⟨.polynomial 35, [31, 647, 641], ⟨areaIndex (3,4,5), true, (9801/31250)⟩⟩, ⟨.polynomial 36, [32, 19, 635], ⟨areaIndex (3,4,9), true, (182807/500000)⟩⟩, ⟨.polynomial 37, [643, 640, 14], ⟨areaIndex (4,5,1), true, (310901/1000000)⟩⟩, ⟨.polynomial 40, [0], ⟨areaIndex (3,4,1), false, (689099/1000000)⟩⟩, ⟨.polynomial 41, [3], ⟨areaIndex (3,5,1), false, (21449/31250)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [636, 651, 79, 680, 54, 42, 18], ⟨areaIndex (5,6,8), true, (192493/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [631, 0, 671, 81, 690, 9, 666], ⟨areaIndex (2,3,6), true, (132493/1000000)⟩⟩]
def state76 : List Endpoint := [⟨areaIndex (2,3,6), true, (132493/1000000)⟩, ⟨areaIndex (5,6,8), true, (192493/1000000)⟩, ⟨areaIndex (3,5,1), false, (21449/31250)⟩, ⟨areaIndex (3,4,1), false, (689099/1000000)⟩, ⟨areaIndex (4,5,1), true, (310901/1000000)⟩, ⟨areaIndex (3,4,9), true, (182807/500000)⟩, ⟨areaIndex (3,4,5), true, (9801/31250)⟩, ⟨areaIndex (2,8,9), true, (435503/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [630, 43, 664, 0, 689, 15, 13], ⟨areaIndex (0,5,6), true, (3902/15625)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [631, 44, 665, 1, 689, 60, 35], ⟨areaIndex (0,1,6), true, (38639/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [632, 45, 666, 2, 687, 16, 14], ⟨areaIndex (0,6,9), true, (10227/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, true⟩, [633, 46, 667, 3, 12, 668], ⟨areaIndex (2,1,6), true, (8509/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,5, true⟩, [634, 47, 668, 4, 631, 627], ⟨areaIndex (4,5,6), false, (1673/3125)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [635, 48, 669, 5, 666, 660, 9], ⟨areaIndex (5,1,6), true, (57521/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,9, true⟩, [636, 49, 670, 6, 41, 38, 52], ⟨areaIndex (1,6,9), true, (8019/50000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,4, false⟩, [635, 660, 3, 7, 18, 664], ⟨areaIndex (3,4,6), true, (8509/62500)⟩⟩]
def state77 : List Endpoint := [⟨areaIndex (3,4,6), true, (8509/62500)⟩, ⟨areaIndex (1,6,9), true, (8019/50000)⟩, ⟨areaIndex (5,1,6), true, (57521/200000)⟩, ⟨areaIndex (4,5,6), false, (1673/3125)⟩, ⟨areaIndex (2,1,6), true, (8509/62500)⟩, ⟨areaIndex (0,6,9), true, (10227/50000)⟩, ⟨areaIndex (0,1,6), true, (38639/250000)⟩, ⟨areaIndex (0,5,6), true, (3902/15625)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [636, 661, 4, 8, 30, 46, 653], ⟨areaIndex (4,6,7), true, (21879/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [637, 662, 5, 9, 58, 665, 49], ⟨areaIndex (4,6,8), true, (150501/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,7, true⟩, [638, 663, 6, 10, 28, 664, 29], ⟨areaIndex (5,6,7), true, (22093/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [639, 664, 7, 11, 18, 53, 34], ⟨areaIndex (6,8,9), true, (35397/200000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 3,5, true⟩, [568, 76, 77, 12, 641, 666], ⟨areaIndex (3,5,6), false, (216063/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,4, true⟩, [640, 661, 31, 35, 703, 650], ⟨areaIndex (0,4,7), false, (201923/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [637, 662, 668, 52, 28, 26, 689], ⟨areaIndex (0,7,9), true, (39643/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [638, 663, 669, 53, 24, 680, 676], ⟨areaIndex (2,1,7), true, (11881/40000)⟩⟩]
def state78 : List Endpoint := [⟨areaIndex (2,1,7), true, (11881/40000)⟩, ⟨areaIndex (0,7,9), true, (39643/200000)⟩, ⟨areaIndex (0,4,7), false, (201923/500000)⟩, ⟨areaIndex (3,5,6), false, (216063/500000)⟩, ⟨areaIndex (6,8,9), true, (35397/200000)⟩, ⟨areaIndex (5,6,7), true, (22093/200000)⟩, ⟨areaIndex (4,6,8), true, (150501/1000000)⟩, ⟨areaIndex (4,6,7), true, (21879/200000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [635, 35, 661, 664, 32, 31, 75], ⟨areaIndex (0,3,7), true, (185187/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 1,9, true⟩, [12, 6, 8, 665, 63, 657, 10], ⟨areaIndex (1,7,9), true, (156063/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,5, false⟩, [635, 0, 659, 663, 645, 679, 55], ⟨areaIndex (2,5,7), false, (204269/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [636, 1, 660, 664, 676, 24], ⟨areaIndex (3,4,7), true, (127649/1000000)⟩⟩, ⟨.polynomial 44, [702, 19, 51], ⟨areaIndex (0,3,5), true, (496709/1000000)⟩⟩, ⟨.polynomial 45, [703, 19, 674], ⟨areaIndex (0,3,1), true, (85139/250000)⟩⟩, ⟨.polynomial 94, [704, 19, 48], ⟨areaIndex (0,3,9), true, (103459/250000)⟩⟩, ⟨.polynomial 47, [47, 8, 664], ⟨areaIndex (0,4,9), true, (423781/1000000)⟩⟩]
def state79 : List Endpoint := [⟨areaIndex (0,4,9), true, (423781/1000000)⟩, ⟨areaIndex (0,3,9), true, (103459/250000)⟩, ⟨areaIndex (0,3,1), true, (85139/250000)⟩, ⟨areaIndex (0,3,5), true, (496709/1000000)⟩, ⟨areaIndex (3,4,7), true, (127649/1000000)⟩, ⟨areaIndex (2,5,7), false, (204269/500000)⟩, ⟨areaIndex (1,7,9), true, (156063/1000000)⟩, ⟨areaIndex (0,3,7), true, (185187/500000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 48, [23, 696, 25], ⟨areaIndex (0,5,8), true, (535221/1000000)⟩⟩, ⟨.polynomial 49, [23, 697, 55], ⟨areaIndex (0,1,8), true, (92737/250000)⟩⟩, ⟨.polynomial 84, [698, 23, 14], ⟨areaIndex (0,8,9), true, (18981/40000)⟩⟩, ⟨.polynomial 0, [27, 691, 19], ⟨areaIndex (2,3,4), true, (361637/1000000)⟩⟩, ⟨.polynomial 51, [28, 57, 59], ⟨areaIndex (2,3,5), true, (465281/1000000)⟩⟩, ⟨.polynomial 52, [29, 25, 682], ⟨areaIndex (2,3,1), true, (361637/1000000)⟩⟩, ⟨.polynomial 53, [30, 58, 56], ⟨areaIndex (2,3,9), true, (207393/500000)⟩⟩, ⟨.polynomial 54, [695, 690, 21], ⟨areaIndex (2,4,8), true, (336501/1000000)⟩⟩]
def state80 : List Endpoint := [⟨areaIndex (2,4,8), true, (336501/1000000)⟩, ⟨areaIndex (2,3,9), true, (207393/500000)⟩, ⟨areaIndex (2,3,1), true, (361637/1000000)⟩, ⟨areaIndex (2,3,5), true, (465281/1000000)⟩, ⟨areaIndex (2,3,4), true, (361637/1000000)⟩, ⟨areaIndex (0,8,9), true, (18981/40000)⟩, ⟨areaIndex (0,1,8), true, (92737/250000)⟩, ⟨areaIndex (0,5,8), true, (535221/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 1, [12, 686, 680], ⟨areaIndex (3,4,5), true, (313649/1000000)⟩⟩, ⟨.polynomial 55, [13, 58, 674], ⟨areaIndex (3,4,9), true, (365631/1000000)⟩⟩, ⟨.polynomial 56, [679, 675, 16], ⟨areaIndex (4,1,9), true, (342063/1000000)⟩⟩, ⟨.polynomial 75, [5, 699, 35, 700, 665], ⟨areaIndex (2,1,6), true, (851/6250)⟩⟩, ⟨.polynomial 85, [7, 692, 703, 3, 666], ⟨areaIndex (3,5,8), true, (343/3125)⟩⟩, ⟨.polynomial 76, [9, 690, 37, 694, 665], ⟨areaIndex (3,4,6), true, (851/6250)⟩⟩, ⟨.polynomial 57, [705, 4, 7, 694, 668], ⟨areaIndex (3,8,9), true, (109969/1000000)⟩⟩, ⟨.polynomial 79, [694, 691, 2, 692, 26], ⟨areaIndex (3,1,8), true, (114963/1000000)⟩⟩]
def state81 : List Endpoint := [⟨areaIndex (3,1,8), true, (114963/1000000)⟩, ⟨areaIndex (3,8,9), true, (109969/1000000)⟩, ⟨areaIndex (3,4,6), true, (851/6250)⟩, ⟨areaIndex (3,5,8), true, (343/3125)⟩, ⟨areaIndex (2,1,6), true, (851/6250)⟩, ⟨areaIndex (4,1,9), true, (342063/1000000)⟩, ⟨areaIndex (3,4,9), true, (365631/1000000)⟩, ⟨areaIndex (3,4,5), true, (313649/1000000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 7, [705, 687, 8, 44, 667], ⟨areaIndex (4,1,8), true, (8353/40000)⟩⟩, ⟨.polynomial 86, [9, 687, 49, 688, 668], ⟨areaIndex (4,8,9), true, (108891/1000000)⟩⟩, ⟨.polynomial 58, [699, 683, 8, 687, 659], ⟨areaIndex (3,4,7), true, (31913/250000)⟩⟩, ⟨.polynomial 87, [14, 683, 704, 79, 45], ⟨areaIndex (2,5,9), true, (13873/125000)⟩⟩, ⟨.polynomial 93, [15, 683, 0, 698, 25], ⟨areaIndex (3,5,9), true, (131181/1000000)⟩⟩, ⟨.polynomial 80, [733, 10, 718, 710, 681], ⟨areaIndex (2,1,9), true, (47333/500000)⟩⟩, ⟨.polynomial 12, [24, 11, 719, 703, 666], ⟨areaIndex (0,4,1), true, (14127/62500)⟩⟩, ⟨.polynomial 59, [25, 687, 720, 702, 667], ⟨areaIndex (0,5,1), true, (20621/200000)⟩⟩]
def state82 : List Endpoint := [⟨areaIndex (0,5,1), true, (20621/200000)⟩, ⟨areaIndex (0,4,1), true, (14127/62500)⟩, ⟨areaIndex (2,1,9), true, (47333/500000)⟩, ⟨areaIndex (3,5,9), true, (131181/1000000)⟩, ⟨areaIndex (2,5,9), true, (13873/125000)⟩, ⟨areaIndex (3,4,7), true, (31913/250000)⟩, ⟨areaIndex (4,8,9), true, (108891/1000000)⟩, ⟨areaIndex (4,1,8), true, (8353/40000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 95, [25, 13, 721, 14, 682], ⟨areaIndex (3,1,9), true, (13073/62500)⟩⟩, ⟨.polynomial 60, [704, 721, 43, 730, 702, 24, 680], ⟨areaIndex (3,5,6), true, (38511/250000)⟩⟩, ⟨.polynomial 18, [703, 18, 702, 715, 10, 714, 680], ⟨areaIndex (1,6,8), true, (123421/1000000)⟩⟩, ⟨.polynomial 19, [18, 15, 55, 51, 706, 715, 54], ⟨areaIndex (2,5,6), true, (17903/100000)⟩⟩, ⟨.polynomial 61, [17, 52, 3, 716, 18, 16, 55], ⟨areaIndex (2,6,9), true, (166243/1000000)⟩⟩, ⟨.polynomial 81, [18, 53, 7, 15, 61, 706, 679], ⟨areaIndex (3,6,9), true, (116431/1000000)⟩⟩, ⟨.polynomial 24, [708, 19, 693, 711, 9, 699, 673], ⟨areaIndex (3,7,9), true, (1813/12500)⟩⟩, ⟨.polynomial 63, [34, 700, 7, 12, 33, 703, 57], ⟨areaIndex (0,4,7), true, (132621/1000000)⟩⟩]
def state83 : List Endpoint := [⟨areaIndex (0,4,7), true, (132621/1000000)⟩, ⟨areaIndex (3,7,9), true, (1813/12500)⟩, ⟨areaIndex (3,6,9), true, (116431/1000000)⟩, ⟨areaIndex (2,6,9), true, (166243/1000000)⟩, ⟨areaIndex (2,5,6), true, (17903/100000)⟩, ⟨areaIndex (1,6,8), true, (123421/1000000)⟩, ⟨areaIndex (3,5,6), true, (38511/250000)⟩, ⟨areaIndex (3,1,9), true, (13073/62500)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 89, [30, 697, 29, 701, 729, 698, 42], ⟨areaIndex (1,8,9), true, (216117/1000000)⟩⟩, ⟨.polynomial 64, [28, 702, 718, 14, 27, 705, 59], ⟨areaIndex (2,4,7), true, (79383/500000)⟩⟩, ⟨.polynomial 82, [37, 699, 712, 34, 41, 704, 679], ⟨areaIndex (0,5,7), true, (143031/1000000)⟩⟩, ⟨.polynomial 90, [11, 17, 33, 705, 34, 24, 693], ⟨areaIndex (5,1,8), true, (68151/250000)⟩⟩, ⟨.polynomial 91, [721, 701, 44, 706, 78, 25, 684], ⟨areaIndex (5,1,7), true, (1251/10000)⟩⟩, ⟨.polynomial 25, [33, 0, 726, 715, 31, 709, 64], ⟨areaIndex (2,5,7), true, (171737/1000000)⟩⟩, ⟨.polynomial 68, [34, 44, 727, 7, 32, 703, 65], ⟨areaIndex (2,7,9), true, (110019/500000)⟩⟩, ⟨.polynomial 69, [745, 62, 13], ⟨areaIndex (0,3,5), true, (124193/250000)⟩⟩]
def state84 : List Endpoint := [⟨areaIndex (0,3,5), true, (124193/250000)⟩, ⟨areaIndex (2,7,9), true, (110019/500000)⟩, ⟨areaIndex (2,5,7), true, (171737/1000000)⟩, ⟨areaIndex (5,1,7), true, (1251/10000)⟩, ⟨areaIndex (5,1,8), true, (68151/250000)⟩, ⟨areaIndex (0,5,7), true, (143031/1000000)⟩, ⟨areaIndex (2,4,7), true, (79383/500000)⟩, ⟨areaIndex (1,8,9), true, (216117/1000000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 27, [746, 61, 10], ⟨areaIndex (0,3,9), true, (413971/1000000)⟩⟩, ⟨.polynomial 28, [9, 6, 713], ⟨areaIndex (0,4,5), true, (92163/250000)⟩⟩, ⟨.polynomial 30, [10, 51, 707], ⟨areaIndex (0,4,9), true, (105959/250000)⟩⟩, ⟨.polynomial 31, [67, 731, 29], ⟨areaIndex (2,3,4), true, (361653/1000000)⟩⟩, ⟨.polynomial 32, [68, 16, 18], ⟨areaIndex (2,3,5), true, (465567/1000000)⟩⟩, ⟨.polynomial 33, [69, 33, 722], ⟨areaIndex (2,3,1), true, (361653/1000000)⟩⟩, ⟨.polynomial 70, [12, 7, 711], ⟨areaIndex (2,4,9), true, (117951/250000)⟩⟩, ⟨.polynomial 71, [730, 18, 59], ⟨areaIndex (2,8,9), true, (109057/250000)⟩⟩]
def state85 : List Endpoint := [⟨areaIndex (2,8,9), true, (109057/250000)⟩, ⟨areaIndex (2,4,9), true, (117951/250000)⟩, ⟨areaIndex (2,3,1), true, (361653/1000000)⟩, ⟨areaIndex (2,3,5), true, (465567/1000000)⟩, ⟨areaIndex (2,3,4), true, (361653/1000000)⟩, ⟨areaIndex (0,4,9), true, (105959/250000)⟩, ⟨areaIndex (0,4,5), true, (92163/250000)⟩, ⟨areaIndex (0,3,9), true, (413971/1000000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 35, [29, 726, 720], ⟨areaIndex (3,4,5), true, (78413/250000)⟩⟩, ⟨.polynomial 36, [30, 18, 714], ⟨areaIndex (3,4,9), true, (91423/250000)⟩⟩, ⟨.polynomial 37, [722, 719, 13], ⟨areaIndex (4,5,1), true, (3111/10000)⟩⟩, ⟨.polynomial 40, [0], ⟨areaIndex (3,4,1), false, (6889/10000)⟩⟩, ⟨.polynomial 41, [3], ⟨areaIndex (3,5,1), false, (171587/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [715, 730, 75, 759, 52, 40, 17], ⟨areaIndex (5,6,8), true, (96329/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [710, 0, 750, 77, 769, 9, 745], ⟨areaIndex (2,3,6), true, (132531/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [709, 41, 743, 0, 768, 15, 13], ⟨areaIndex (0,5,6), true, (49959/200000)⟩⟩]
def state86 : List Endpoint := [⟨areaIndex (0,5,6), true, (49959/200000)⟩, ⟨areaIndex (2,3,6), true, (132531/1000000)⟩, ⟨areaIndex (5,6,8), true, (96329/500000)⟩, ⟨areaIndex (3,5,1), false, (171587/250000)⟩, ⟨areaIndex (3,4,1), false, (6889/10000)⟩, ⟨areaIndex (4,5,1), true, (3111/10000)⟩, ⟨areaIndex (3,4,9), true, (91423/250000)⟩, ⟨areaIndex (3,4,5), true, (78413/250000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [710, 42, 744, 1, 768, 58, 33], ⟨areaIndex (0,1,6), true, (154597/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [711, 43, 745, 2, 766, 16, 14], ⟨areaIndex (0,6,9), true, (102331/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, true⟩, [712, 44, 746, 3, 12, 747], ⟨areaIndex (2,1,6), true, (136187/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,5, true⟩, [713, 45, 747, 4, 710, 706], ⟨areaIndex (4,5,6), false, (13383/25000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [714, 46, 748, 5, 745, 739, 9], ⟨areaIndex (5,1,6), true, (287649/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,9, true⟩, [715, 47, 749, 6, 39, 36, 50], ⟨areaIndex (1,6,9), true, (160479/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,4, false⟩, [714, 739, 3, 7, 18, 743], ⟨areaIndex (3,4,6), true, (136187/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [715, 740, 4, 8, 29, 44, 732], ⟨areaIndex (4,6,7), true, (109417/1000000)⟩⟩]
def state87 : List Endpoint := [⟨areaIndex (4,6,7), true, (109417/1000000)⟩, ⟨areaIndex (3,4,6), true, (136187/1000000)⟩, ⟨areaIndex (1,6,9), true, (160479/1000000)⟩, ⟨areaIndex (5,1,6), true, (287649/1000000)⟩, ⟨areaIndex (4,5,6), false, (13383/25000)⟩, ⟨areaIndex (2,1,6), true, (136187/1000000)⟩, ⟨areaIndex (0,6,9), true, (102331/500000)⟩, ⟨areaIndex (0,1,6), true, (154597/1000000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [716, 741, 5, 9, 56, 744, 47], ⟨areaIndex (4,6,8), true, (15057/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,7, true⟩, [717, 742, 6, 10, 27, 743, 28], ⟨areaIndex (5,6,7), true, (5527/50000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [718, 743, 7, 11, 18, 51, 33], ⟨areaIndex (6,8,9), true, (177257/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [714, 739, 745, 48, 21, 756, 752], ⟨areaIndex (2,1,7), true, (148523/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 1,9, true⟩, [8, 2, 4, 740, 57, 732, 6], ⟨areaIndex (1,7,9), true, (19519/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,5, false⟩, [710, 0, 734, 738, 720, 754, 49], ⟨areaIndex (2,5,7), false, (408503/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [711, 1, 735, 739, 751, 20], ⟨areaIndex (3,4,7), true, (63831/500000)⟩⟩, ⟨.polynomial 44, [777, 15, 45], ⟨areaIndex (0,3,5), true, (496839/1000000)⟩⟩]
def state88 : List Endpoint := [⟨areaIndex (0,3,5), true, (496839/1000000)⟩, ⟨areaIndex (3,4,7), true, (63831/500000)⟩, ⟨areaIndex (2,5,7), false, (408503/1000000)⟩, ⟨areaIndex (1,7,9), true, (19519/125000)⟩, ⟨areaIndex (2,1,7), true, (148523/500000)⟩, ⟨areaIndex (6,8,9), true, (177257/1000000)⟩, ⟨areaIndex (5,6,7), true, (5527/50000)⟩, ⟨areaIndex (4,6,8), true, (15057/100000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 45, [778, 15, 749], ⟨areaIndex (0,3,1), true, (340597/1000000)⟩⟩, ⟨.polynomial 48, [17, 769, 19], ⟨areaIndex (0,5,8), true, (535453/1000000)⟩⟩, ⟨.polynomial 49, [17, 770, 47], ⟨areaIndex (0,1,8), true, (185509/500000)⟩⟩, ⟨.polynomial 84, [771, 17, 8], ⟨areaIndex (0,8,9), true, (474919/1000000)⟩⟩, ⟨.polynomial 0, [21, 764, 13], ⟨areaIndex (2,3,4), true, (180859/500000)⟩⟩, ⟨.polynomial 51, [22, 49, 51], ⟨areaIndex (2,3,5), true, (93121/200000)⟩⟩, ⟨.polynomial 52, [23, 19, 755], ⟨areaIndex (2,3,1), true, (180859/500000)⟩⟩, ⟨.polynomial 54, [767, 762, 14], ⟨areaIndex (2,4,8), true, (33657/100000)⟩⟩]
def state89 : List Endpoint := [⟨areaIndex (2,4,8), true, (33657/100000)⟩, ⟨areaIndex (2,3,1), true, (180859/500000)⟩, ⟨areaIndex (2,3,5), true, (93121/200000)⟩, ⟨areaIndex (2,3,4), true, (180859/500000)⟩, ⟨areaIndex (0,8,9), true, (474919/1000000)⟩, ⟨areaIndex (0,1,8), true, (185509/500000)⟩, ⟨areaIndex (0,5,8), true, (535453/1000000)⟩, ⟨areaIndex (0,3,1), true, (340597/1000000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 1, [9, 758, 752], ⟨areaIndex (3,4,5), true, (156831/500000)⟩⟩, ⟨.polynomial 55, [10, 50, 746], ⟨areaIndex (3,4,9), true, (182851/500000)⟩⟩, ⟨.polynomial 56, [751, 747, 13], ⟨areaIndex (4,1,9), true, (42769/125000)⟩⟩, ⟨.polynomial 75, [4, 771, 28, 772, 737], ⟨areaIndex (2,1,6), true, (34049/250000)⟩⟩, ⟨.polynomial 85, [6, 764, 775, 3, 738], ⟨areaIndex (3,5,8), true, (109807/1000000)⟩⟩, ⟨.polynomial 76, [8, 762, 30, 766, 737], ⟨areaIndex (3,4,6), true, (34049/250000)⟩⟩, ⟨.polynomial 7, [775, 757, 6, 35, 737], ⟨areaIndex (4,1,8), true, (208953/1000000)⟩⟩, ⟨.polynomial 86, [7, 757, 40, 758, 738], ⟨areaIndex (4,8,9), true, (54477/500000)⟩⟩]
def state90 : List Endpoint := [⟨areaIndex (4,8,9), true, (54477/500000)⟩, ⟨areaIndex (4,1,8), true, (208953/1000000)⟩, ⟨areaIndex (3,4,6), true, (34049/250000)⟩, ⟨areaIndex (3,5,8), true, (109807/1000000)⟩, ⟨areaIndex (2,1,6), true, (34049/250000)⟩, ⟨areaIndex (4,1,9), true, (42769/125000)⟩, ⟨areaIndex (3,4,9), true, (182851/500000)⟩, ⟨areaIndex (3,4,5), true, (156831/500000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 58, [769, 753, 6, 757, 729], ⟨areaIndex (3,4,7), true, (7979/62500)⟩⟩, ⟨.polynomial 87, [11, 753, 774, 68, 36], ⟨areaIndex (2,5,9), true, (1736/15625)⟩⟩, ⟨.polynomial 93, [12, 753, 0, 768, 20], ⟨areaIndex (3,5,9), true, (131293/1000000)⟩⟩, ⟨.polynomial 12, [18, 8, 788, 772, 735], ⟨areaIndex (0,4,1), true, (14131/62500)⟩⟩, ⟨.polynomial 59, [19, 756, 789, 771, 736], ⟨areaIndex (0,5,1), true, (10311/100000)⟩⟩, ⟨.polynomial 60, [772, 789, 32, 798, 770, 19, 748], ⟨areaIndex (3,5,6), true, (77039/500000)⟩⟩, ⟨.polynomial 19, [13, 10, 43, 39, 773, 782, 42], ⟨areaIndex (2,5,6), true, (44789/250000)⟩⟩, ⟨.polynomial 88, [809, 1, 783, 23, 806, 14, 748], ⟨areaIndex (0,4,6), true, (6649/50000)⟩⟩]
def state91 : List Endpoint := [⟨areaIndex (0,4,6), true, (6649/50000)⟩, ⟨areaIndex (2,5,6), true, (44789/250000)⟩, ⟨areaIndex (3,5,6), true, (77039/500000)⟩, ⟨areaIndex (0,5,1), true, (10311/100000)⟩, ⟨areaIndex (0,4,1), true, (14131/62500)⟩, ⟨areaIndex (3,5,9), true, (131293/1000000)⟩, ⟨areaIndex (2,5,9), true, (1736/15625)⟩, ⟨areaIndex (3,4,7), true, (7979/62500)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 24, [774, 13, 759, 777, 5, 765, 739], ⟨areaIndex (3,7,9), true, (9067/62500)⟩⟩, ⟨.polynomial 64, [19, 766, 782, 8, 18, 769, 44], ⟨areaIndex (2,4,7), true, (158829/1000000)⟩⟩, ⟨.polynomial 90, [5, 10, 23, 768, 24, 15, 756], ⟨areaIndex (5,1,8), true, (272771/1000000)⟩⟩, ⟨.polynomial 91, [784, 764, 31, 769, 61, 16, 747], ⟨areaIndex (5,1,7), true, (125213/1000000)⟩⟩, ⟨.polynomial 25, [23, 0, 789, 778, 21, 772, 48], ⟨areaIndex (2,5,7), true, (171871/1000000)⟩⟩, ⟨.polynomial 68, [24, 32, 790, 4, 22, 766, 49], ⟨areaIndex (2,7,9), true, (220197/1000000)⟩⟩, ⟨.polynomial 29, [6, 798, 37], ⟨areaIndex (0,4,8), true, (7531/20000)⟩⟩, ⟨.polynomial 31, [48, 791, 17], ⟨areaIndex (2,3,4), true, (361727/1000000)⟩⟩]
def state92 : List Endpoint := [⟨areaIndex (2,3,4), true, (361727/1000000)⟩, ⟨areaIndex (0,4,8), true, (7531/20000)⟩, ⟨areaIndex (2,7,9), true, (220197/1000000)⟩, ⟨areaIndex (2,5,7), true, (171871/1000000)⟩, ⟨areaIndex (5,1,7), true, (125213/1000000)⟩, ⟨areaIndex (5,1,8), true, (272771/1000000)⟩, ⟨areaIndex (2,4,7), true, (158829/1000000)⟩, ⟨areaIndex (3,7,9), true, (9067/62500)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.polynomial 32, [49, 9, 10], ⟨areaIndex (2,3,5), true, (93153/200000)⟩⟩, ⟨.polynomial 33, [50, 21, 782], ⟨areaIndex (2,3,1), true, (361727/1000000)⟩⟩, ⟨.polynomial 34, [8, 5, 778], ⟨areaIndex (2,4,5), true, (4237/10000)⟩⟩, ⟨.polynomial 70, [9, 5, 772], ⟨areaIndex (2,4,9), true, (236013/500000)⟩⟩, ⟨.polynomial 35, [19, 786, 780], ⟨areaIndex (3,4,5), true, (4901/15625)⟩⟩, ⟨.polynomial 36, [20, 12, 774], ⟨areaIndex (3,4,9), true, (45717/125000)⟩⟩, ⟨.polynomial 37, [782, 779, 10], ⟨areaIndex (4,5,1), true, (311213/1000000)⟩⟩, ⟨.polynomial 40, [0], ⟨areaIndex (3,4,1), false, (688787/1000000)⟩⟩]
def state93 : List Endpoint := [⟨areaIndex (3,4,1), false, (688787/1000000)⟩, ⟨areaIndex (4,5,1), true, (311213/1000000)⟩, ⟨areaIndex (3,4,9), true, (45717/125000)⟩, ⟨areaIndex (3,4,5), true, (4901/15625)⟩, ⟨areaIndex (2,4,9), true, (236013/500000)⟩, ⟨areaIndex (2,4,5), true, (4237/10000)⟩, ⟨areaIndex (2,3,1), true, (361727/1000000)⟩, ⟨areaIndex (2,3,5), true, (93153/200000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.polynomial 41, [3], ⟨areaIndex (3,5,1), false, (10724/15625)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, true⟩, [775, 790, 56, 819, 770, 0], ⟨areaIndex (5,1,6), false, (585911/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [776, 791, 57, 820, 40, 29, 15], ⟨areaIndex (5,6,8), true, (48187/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [771, 0, 811, 59, 830, 10, 806], ⟨areaIndex (2,3,6), true, (16569/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [770, 30, 804, 0, 828, 43, 24], ⟨areaIndex (0,1,6), true, (7731/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, true⟩, [771, 31, 805, 1, 11, 806], ⟨areaIndex (2,1,6), true, (136211/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 2,1, false⟩, [770, 795, 0, 2, 770], ⟨areaIndex (2,1,6), false, (217219/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [771, 796, 1, 3, 12, 10, 8], ⟨areaIndex (4,5,6), true, (327569/1000000)⟩⟩]
def state94 : List Endpoint := [⟨areaIndex (4,5,6), true, (327569/1000000)⟩, ⟨areaIndex (2,1,6), false, (217219/500000)⟩, ⟨areaIndex (2,1,6), true, (136211/1000000)⟩, ⟨areaIndex (0,1,6), true, (7731/50000)⟩, ⟨areaIndex (2,3,6), true, (16569/125000)⟩, ⟨areaIndex (5,6,8), true, (48187/250000)⟩, ⟨areaIndex (5,1,6), false, (585911/1000000)⟩, ⟨areaIndex (3,5,1), false, (10724/15625)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [772, 797, 2, 4, 40, 800, 33], ⟨areaIndex (4,6,8), true, (150609/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [773, 798, 3, 5, 13, 11, 38], ⟨areaIndex (4,6,9), true, (9133/25000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,7, true⟩, [774, 799, 4, 6, 21, 800, 22], ⟨areaIndex (5,6,7), true, (110583/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [775, 800, 5, 7, 33, 32, 787], ⟨areaIndex (5,6,9), true, (51727/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [771, 796, 802, 35, 51, 32, 31], ⟨areaIndex (0,1,7), true, (161353/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [768, 25, 794, 797, 21, 20, 19], ⟨areaIndex (2,3,7), true, (378537/1000000)⟩⟩, ⟨.polynomial 96, [12, 7], ⟨areaIndex (2,5,1), false, (765779/1000000)⟩⟩]
def state95 : List Endpoint := [⟨areaIndex (2,5,1), false, (765779/1000000)⟩, ⟨areaIndex (2,3,7), true, (378537/1000000)⟩, ⟨areaIndex (0,1,7), true, (161353/1000000)⟩, ⟨areaIndex (5,6,9), true, (51727/500000)⟩, ⟨areaIndex (5,6,7), true, (110583/1000000)⟩, ⟨areaIndex (4,6,9), true, (9133/25000)⟩, ⟨areaIndex (4,6,8), true, (150609/1000000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-340597/1000000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-7531/20000),[])]
def factor2 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-474919/1000000),[])]
def factor3 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-361727/1000000),[])]
def factor4 : Polynomial := [(1,[2]), (-1,[1]), ((-93153/200000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-33657/100000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [((10724/15625),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor8 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((688787/1000000),[])]
def factor9 : Polynomial := [(-1,[4, 5]), (1,[2, 5]), (-1,[2]), ((10724/15625),[])]
def factor10 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-42769/125000),[])]
def factor11 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-16569/125000),[])]
def factor13 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-150609/1000000),[])]
def factor14 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-51727/500000),[])]
def factor15 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-7731/50000),[])]
def factor16 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-44789/250000),[])]
def factor18 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-378537/1000000),[])]
def factor19 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-161353/1000000),[])]
def factor20 : Polynomial := [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3]), ((194791/500000),[])]
def factor21 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-171871/1000000),[])]
def factor22 : Polynomial := [(1,[6, 9]), (-1,[6]), (-1,[4, 9]), (-1,[7, 8]), (1,[4, 7]), (1,[8]), ((-110583/1000000),[])]
def factor23 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor24 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor25 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor26 : Polynomial := [(-1,[8, 13]), (1,[3, 8]), (1,[13]), (1,[9, 12]), (-1,[9]), (-1,[3, 12]), ((-93/1000),[])]
def factor27 : Polynomial := [(-1,[6, 13]), (1,[3, 6]), (1,[13]), (1,[7, 12]), (-1,[7]), (-1,[3, 12]), ((-9133/25000),[])]
def factor28 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[5]),(-1,[3])]
def factor30 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[2]), (-1,[6]), ((-23343/110000),[])]
def factor35 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation36
def rel : Relation := Relation.quad (3,8,4,5) [7] false
end CoordinateRelation36
def factor36 : Polynomial := [((551/1000),[]), (-1,[2]), (-1,[3, 4]), (-1,[11]), (1,[2, 11]), (1,[3, 10])]
namespace CoordinateRelation37
def rel : Relation := Relation.quad (4,5,9,1) [7] false
end CoordinateRelation37
def factor37 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[12]), ((551/1000),[]), (1,[5, 12]), (-1,[5])]
namespace CoordinateRelation38
def terms : SignedPoly := earSupportTerms (1,2,3,7,5) true (9259849/4000000)
end CoordinateRelation38
def factor38 : Polynomial := [((-765779/1000000),[4, 9]), ((6196733/4000000),[5, 8]), ((-6196733/4000000),[4, 5]), ((765779/1000000),[8]), ((-9259849/4000000),[1]), ((9259849/4000000),[1, 9])]
def factor39 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor40 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor41 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor42 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor43 : Polynomial := [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), ((672431/1000000),[]), (1,[3, 6])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state95, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨areaIndex (0,3,1), true, (340597/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((340597/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,8), true, (7531/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((7531/20000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,8,9), true, (474919/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((474919/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,4), true, (361727/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((361727/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,5), true, (93153/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((93153/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,4,8), true, (33657/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((33657/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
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
  · have he := hb (⟨areaIndex (3,4,5), true, (4901/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((4901/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,1), false, (688787/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((688787/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,5,1), false, (10724/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((10724/15625):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,9), true, (42769/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((42769/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,6), true, (16569/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((16569/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,6,8), true, (150609/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((150609/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,6,9), true, (51727/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((51727/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,6), true, (7731/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((7731/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,1,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,6), true, (44789/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((44789/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,7), true, (378537/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((378537/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,7), true, (161353/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((161353/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,7), false, (194791/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,7)) ≤ (((194791/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,7), true, (171871/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((171871/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,6,7), true, (110583/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)
    change (((110583/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,6,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,5,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,7,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,9)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,6,9), true, (9133/25000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,9) false hs (by decide) (by decide +kernel)
    change (((9133/25000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,9)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,4,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := (p.lower_separation p.lowerP).1
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (3,8,4,5) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation36.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation36.rel.index facts true).getD [] = (CoordinateRelation36.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation36.rel.terms) hs (by decide +kernel) hr
    unfold factor36
    norm_num [CoordinateRelation36.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (4,5,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation37.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation37.rel.index facts true).getD [] = (CoordinateRelation37.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation37.rel.terms) hs (by decide +kernel) hr
    unfold factor37
    norm_num [CoordinateRelation37.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := ear_support_clause hs 1 2 3 7 5 true (3007/5000) (769/1250) (3049/10000) (9259849/4000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (1,2,3) true (3007/5000) (361727/1000000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (1,2,3), true, (361727/1000000)⟩) (by decide +kernel)))
      (square_floor hs (2,3,7) true (769/1250) (378537/1000000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (2,3,7), true, (378537/1000000)⟩) (by decide +kernel)))
      (square_floor hs (3,7,5) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (3,7,5), true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation38.terms) hs (by decide +kernel) hr
    have hU := hb (⟨areaIndex (2,5,1), false, (765779/1000000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (2,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (2,5,1)) ≤ (((765779/1000000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (5,1,7)) :=
      Bracket.read_sound (b := (5,1,7)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (5,1,7)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor38
    norm_num [CoordinateRelation38.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := hb (⟨areaIndex (0,2,3), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,2,1), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,5,6), true, (327569/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)
    change (((327569/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,6)) at he
    rw [← hsg] at he
    unfold factor43
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((32787/250000),(85519/200000)), ((132103/1000000),(282419/1000000)), ((170993/250000),(208931/250000)), ((152091/250000),(725947/1000000)), ((152091/250000),(343929/500000)), ((152091/250000),(22383/31250)), ((471763/1000000),(69431/125000)), ((43301/200000),(30019/100000)), ((568011/1000000),(220/251)), ((150267/250000),(164949/200000)), ((107127/125000),1), ((132173/1000000),(195509/500000)), ((132103/1000000),(450393/1000000)), ((237629/250000),1)]

def box0 : Box := [((31/251),(15247/31250)), ((31/251),(463797/1000000)), ((536203/1000000),(220/251)), ((100011/200000),(220/251)), ((23343/55000),(220/251)), ((16003/31250),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((23343/44000),1), ((31/251),(99989/200000)), ((31/251),(31657/55000)), ((74803/125000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(15247/31250)⟩, ⟨0,2,true,(452327/1000000)⟩, ⟨0,5,true,(16003/31250)⟩, ⟨1,3,true,(100011/200000)⟩, ⟨1,11,false,(99989/200000)⟩, ⟨2,13,true,(74803/125000)⟩, ⟨3,1,false,(463797/1000000)⟩, ⟨3,2,true,(536203/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(15247/31250)), ((31/251),(41073/100000)), ((58927/100000),(220/251)), ((507501/1000000),(101493/125000)), ((23343/55000),(780533/1000000)), ((16003/31250),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((3013/4000),1), ((31/251),(492499/1000000)), ((31/251),(31657/55000)), ((74803/125000),1)]
def cutGroup1 : List Cut := [⟨4,1,false,(41073/100000)⟩, ⟨4,2,true,(58927/100000)⟩, ⟨5,3,true,(507501/1000000)⟩, ⟨5,10,true,(631007/1000000)⟩, ⟨5,11,false,(492499/1000000)⟩, ⟨6,10,true,(3013/4000)⟩, ⟨7,4,false,(780533/1000000)⟩, ⟨8,3,false,(101493/125000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(15247/31250)), ((31/251),(41073/100000)), ((58927/100000),(220/251)), ((507501/1000000),(101493/125000)), ((23343/55000),(778817/1000000)), ((16003/31250),(858083/1000000)), ((26311/125000),(422447/500000)), ((88017/500000),(21589/25000)), ((31/251),(220/251)), ((31/251),(220/251)), ((3013/4000),1), ((31/251),(492499/1000000)), ((31/251),(31657/55000)), ((851603/1000000),1)]
def cutGroup2 : List Cut := [⟨9,4,false,(778817/1000000)⟩, ⟨10,5,false,(53859/62500)⟩, ⟨10,13,true,(851603/1000000)⟩, ⟨11,5,false,(858083/1000000)⟩, ⟨12,7,true,(88017/500000)⟩, ⟨13,6,false,(422447/500000)⟩, ⟨14,7,false,(21589/25000)⟩, ⟨15,6,true,(26311/125000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(15247/31250)), ((31/251),(101471/250000)), ((58927/100000),(220/251)), ((507501/1000000),(101493/125000)), ((23343/55000),(778817/1000000)), ((16003/31250),(858083/1000000)), ((22227/62500),(294151/500000)), ((88017/500000),(68239/125000)), ((446649/1000000),(220/251)), ((502713/1000000),(220/251)), ((3013/4000),1), ((31/251),(492499/1000000)), ((31/251),(31657/55000)), ((851603/1000000),1)]
def cutGroup3 : List Cut := [⟨16,6,false,(294151/500000)⟩, ⟨16,7,false,(68239/125000)⟩, ⟨17,1,false,(101471/250000)⟩, ⟨17,6,true,(22227/62500)⟩, ⟨18,9,true,(502713/1000000)⟩, ⟨19,8,true,(109827/500000)⟩, ⟨20,8,true,(228477/1000000)⟩, ⟨21,8,true,(446649/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(15247/31250)), ((31/251),(282419/1000000)), ((58927/100000),(220/251)), ((152091/250000),(101493/125000)), ((23343/55000),(778817/1000000)), ((16003/31250),(858083/1000000)), ((22227/62500),(294151/500000)), ((43301/200000),(2667/5000)), ((268889/500000),(220/251)), ((150267/250000),(164949/200000)), ((3013/4000),1), ((31/251),(492499/1000000)), ((31/251),(31657/55000)), ((851603/1000000),1)]
def cutGroup4 : List Cut := [⟨22,8,true,(517111/1000000)⟩, ⟨23,9,true,(150267/250000)⟩, ⟨24,7,true,(43301/200000)⟩, ⟨25,8,true,(268889/500000)⟩, ⟨26,9,false,(164949/200000)⟩, ⟨27,7,false,(2667/5000)⟩, ⟨28,1,false,(282419/1000000)⟩, ⟨28,3,true,(152091/250000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((31/251),(15247/31250)), ((126603/1000000),(282419/1000000)), ((170993/250000),(54057/62500)), ((152091/250000),(101493/125000)), ((23343/55000),(778817/1000000)), ((152091/250000),(858083/1000000)), ((471763/1000000),(294151/500000)), ((43301/200000),(162231/500000)), ((268889/500000),(220/251)), ((150267/250000),(164949/200000)), ((3013/4000),1), ((31/251),(492499/1000000)), ((126603/1000000),(67669/125000)), ((851603/1000000),1)]
def cutGroup5 : List Cut := [⟨28,6,true,(471763/1000000)⟩, ⟨28,7,false,(162231/500000)⟩, ⟨29,5,true,(152091/250000)⟩, ⟨30,2,false,(54057/62500)⟩, ⟨31,12,false,(67669/125000)⟩, ⟨32,12,true,(126603/1000000)⟩, ⟨33,1,true,(126603/1000000)⟩, ⟨34,2,true,(170993/250000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((32787/250000),(15247/31250)), ((132103/1000000),(282419/1000000)), ((170993/250000),(208931/250000)), ((152091/250000),(778817/1000000)), ((152091/250000),(778817/1000000)), ((152091/250000),(417571/500000)), ((471763/1000000),(294151/500000)), ((43301/200000),(162231/500000)), ((568011/1000000),(220/251)), ((150267/250000),(164949/200000)), ((25913/31250),1), ((31/251),(492499/1000000)), ((126603/1000000),(67669/125000)), ((851603/1000000),1)]
def cutGroup6 : List Cut := [⟨35,3,false,(778817/1000000)⟩, ⟨35,4,true,(152091/250000)⟩, ⟨36,2,false,(208931/250000)⟩, ⟨36,10,true,(25913/31250)⟩, ⟨37,5,false,(417571/500000)⟩, ⟨38,8,true,(568011/1000000)⟩, ⟨39,0,true,(32787/250000)⟩, ⟨40,1,true,(132103/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((32787/250000),(85519/200000)), ((132103/1000000),(282419/1000000)), ((170993/250000),(208931/250000)), ((152091/250000),(725947/1000000)), ((152091/250000),(343929/500000)), ((152091/250000),(417571/500000)), ((471763/1000000),(294151/500000)), ((43301/200000),(162231/500000)), ((568011/1000000),(220/251)), ((150267/250000),(164949/200000)), ((107127/125000),1), ((132173/1000000),(195509/500000)), ((132103/1000000),(67669/125000)), ((851603/1000000),1)]
def cutGroup7 : List Cut := [⟨0,0,false,(85519/200000)⟩, ⟨1,11,false,(402267/1000000)⟩, ⟨41,12,true,(132103/1000000)⟩, ⟨42,11,true,(132173/1000000)⟩, ⟨5,11,false,(195509/500000)⟩, ⟨6,10,true,(107127/125000)⟩, ⟨7,4,false,(343929/500000)⟩, ⟨8,3,false,(725947/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def cutGroup8 : List Cut := [⟨10,5,false,(22383/31250)⟩, ⟨10,13,true,(237629/250000)⟩, ⟨11,12,false,(450393/1000000)⟩, ⟨43,6,false,(69431/125000)⟩, ⟨43,7,false,(30019/100000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state95, e.Holds (areaVars W)) :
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

theorem coordinate_false (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state95, e.Holds (areaVars W)) : False := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hs hb
  exact factor16.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor16 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : False := by
  have hs := signs_hold p hc hEHQ hACP hAPR hCFQ hEQS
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
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  have hstate94 := replayWithCorners_sound hs hx hr hstate93 checked94
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  exact coordinate_false p hs hstate95

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_EF.Rmpmmm
