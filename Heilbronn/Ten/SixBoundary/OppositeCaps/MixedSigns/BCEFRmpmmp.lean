module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCEF
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal

/-! The scalar contradiction of the BC/EF route rmpmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_EF.Rmpmmp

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

def facts : List SFact := [Bracket.fact (0,4,6) false, Bracket.fact (2,4,6) false, Bracket.fact (6,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,9,2) true, Bracket.fact (7,9,0) true, Bracket.fact (6,9,2) true, Bracket.fact (6,9,0) true, Bracket.fact (6,5,8) false, Bracket.fact (6,5,3) false, Bracket.fact (7,8,1) false, Bracket.fact (7,8,9) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,1) true, Bracket.fact (7,3,9) false, Bracket.fact (4,6,1) false, Bracket.fact (7,2,4) true, Bracket.fact (7,2,1) false, Bracket.fact (7,0,4) true, Bracket.fact (7,0,3) true, Bracket.fact (7,0,5) false, Bracket.fact (6,0,5) false, Bracket.fact (2,6,8) false, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) false, Bracket.fact (3,5,7) false, Bracket.fact (4,7,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) false :: Bracket.fact (3,5,7) false :: Bracket.fact (4,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) true hEQS, base_holds p hc⟩⟩⟩⟩⟩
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
  have hf8 : SFact.Holds W (Bracket.fact (7,3,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 7) (W 3) (W 4) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        ((hQ 6)) (p.vertex_edge_nonneg 6 2) (p.vertex_edge_nonneg 6 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 3 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (3,4,9)) (sg := true) ht8 (by decide)) (Bracket.read_sound (b := (4,7,9)) (sg := true) ht8 (by decide))
    apply Bracket.fact_intro (7,3,9) false
    exact h
  let tb9 := (Bracket.fact (7,3,9) false) :: tb8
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
  have hf12 : SFact.Holds W (Bracket.fact (7,8,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        ((hQ 6)) (p.vertex_edge_nonneg 6 3) (p.vertex_edge_nonneg 6 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,9)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (4,7,9)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (7,8,9) false
    exact h
  let tb13 := (Bracket.fact (7,8,9) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (7,8,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hQ 7)) (p.vertex_edge_nonneg 7 3) (p.vertex_edge_nonneg 7 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,1)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (4,7,1)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (7,8,1) false
    exact h
  let tb14 := (Bracket.fact (7,8,1) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (6,5,3) false) := by
    have hout : ¬ InTriangle (W 3) (W 6) (W 5) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        ((hP 2)) (p.vertex_edge_nonneg 2 5) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 5 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,1,3)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (1,6,3)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (6,5,3) false
    exact h
  let tb15 := (Bracket.fact (6,5,3) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (6,5,8) false) := by
    have hout : ¬ InTriangle (W 8) (W 6) (W 5) (W 1) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hP 3)) (p.vertex_edge_nonneg 3 5) (p.vertex_edge_nonneg 3 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 5 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,1,8)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (1,6,8)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (6,5,8) false
    exact h
  let tb16 := (Bracket.fact (6,5,8) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (6,9,0) true) := by
    have hout : ¬ InTriangle (W 0) (W 9) (W 6) (W 5) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 6) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,5,0)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (5,9,0)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (6,9,0) true
    change 0 < sarea (W 6) (W 9) (W 0)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb17 := (Bracket.fact (6,9,0) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (6,9,2) true) := by
    have hout : ¬ InTriangle (W 2) (W 9) (W 6) (W 5) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 1 (j := 1) (k := 5) (by decide) (by decide)) ((hP 1).le) (p.vertex_edge_nonneg 1 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 6 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,5,2)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (5,9,2)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (6,9,2) true
    change 0 < sarea (W 6) (W 9) (W 2)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb18 := (Bracket.fact (6,9,2) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (7,9,0) true) := by
    have hout : ¬ InTriangle (W 0) (W 9) (W 7) (W 5) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 0).le) (p.vertex_edge_nonneg 0 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 7 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,0)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (5,9,0)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (7,9,0) true
    change 0 < sarea (W 7) (W 9) (W 0)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb19 := (Bracket.fact (7,9,0) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (7,9,2) true) := by
    have hout : ¬ InTriangle (W 2) (W 9) (W 7) (W 5) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 1 (j := 1) (k := 5) (by decide) (by decide)) ((hQ 1).le) (p.vertex_edge_nonneg 1 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 9 7 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,5,2)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (5,9,2)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (7,9,2) true
    change 0 < sarea (W 7) (W 9) (W 2)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb20 := (Bracket.fact (7,9,2) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (6,9,3) false) := by
    have hout : ¬ InTriangle (W 3) (W 6) (W 9) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        ((hP 2)) (p.vertex_edge_nonneg 2 6) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,3)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (1,6,3)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (6,9,3) false
    exact h
  let tb21 := (Bracket.fact (6,9,3) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (6,9,8) false) := by
    have hout : ¬ InTriangle (W 8) (W 6) (W 9) (W 1) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        ((hP 3)) (p.vertex_edge_nonneg 3 6) (p.vertex_edge_nonneg 3 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,8)) (sg := true) ht21 (by decide)) (Bracket.read_sound (b := (1,6,8)) (sg := true) ht21 (by decide))
    apply Bracket.fact_intro (6,9,8) false
    exact h
  let tb22 := (Bracket.fact (6,9,8) false) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  have hf22 : SFact.Holds W (Bracket.fact (6,9,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 6) (W 9) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        ((hP 4)) (p.vertex_edge_nonneg 4 6) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,4)) (sg := true) ht22 (by decide)) (Bracket.read_sound (b := (1,6,4)) (sg := true) ht22 (by decide))
    apply Bracket.fact_intro (6,9,4) false
    exact h
  let tb23 := (Bracket.fact (6,9,4) false) :: tb22
  have ht23 : AllHold (SFact.Holds W) tb23 :=
    List.forall_mem_cons.mpr ⟨hf22,ht22⟩
  have hf23 : SFact.Holds W (Bracket.fact (2,4,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 1) (V 4) (V 5) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 1) (j := 4) (k := 5) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht23 (by decide)) (Bracket.read_sound (b := (5,2,6)) (sg := true) ht23 (by decide))
    apply Bracket.fact_intro (2,4,6) false
    exact h
  let tb24 := (Bracket.fact (2,4,6) false) :: tb23
  have ht24 : AllHold (SFact.Holds W) tb24 :=
    List.forall_mem_cons.mpr ⟨hf23,ht23⟩
  have hf24 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    have hp : InTriangle (W 7) (W 0) (W 4) (W 5) := ⟨Bracket.read_sound (b := (0,4,7)) (sg := true) ht24 (by decide), Bracket.read_sound (b := (4,5,7)) (sg := true) ht24 (by decide), Bracket.read_sound (b := (5,0,7)) (sg := true) ht24 (by decide)⟩
    have hout : ¬ InTriangle (W 6) (W 0) (W 4) (W 5) := by
      intro hq
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hq hp
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht24 (by decide)) (Bracket.read_sound (b := (5,0,6)) (sg := true) ht24 (by decide))
    apply Bracket.fact_intro (0,4,6) false
    exact h
  let tb25 := (Bracket.fact (0,4,6) false) :: tb24
  have ht25 : AllHold (SFact.Holds W) tb25 :=
    List.forall_mem_cons.mpr ⟨hf24,ht24⟩
  exact ht25

def seeds : List Endpoint := [⟨areaIndex (5,8,9), false, (1990252117/2772044000)⟩, ⟨areaIndex (4,5,9), false, (27134527/55220000)⟩, ⟨areaIndex (4,5,8), false, (27134527/55220000)⟩, ⟨areaIndex (4,5,1), false, (31657/55000)⟩, ⟨areaIndex (3,1,9), false, (69/100)⟩, ⟨areaIndex (3,5,9), false, (189/251)⟩, ⟨areaIndex (3,5,1), false, (220/251)⟩, ⟨areaIndex (3,4,1), false, (220/251)⟩, ⟨areaIndex (3,4,5), false, (31657/55000)⟩, ⟨areaIndex (2,1,9), false, (31657/55000)⟩, ⟨areaIndex (2,5,8), false, (2908323117/3465055000)⟩, ⟨areaIndex (2,4,8), false, (41580/63001)⟩, ⟨areaIndex (2,4,5), false, (69/100)⟩, ⟨areaIndex (2,3,1), false, (41580/63001)⟩, ⟨areaIndex (2,3,5), false, (189/251)⟩, ⟨areaIndex (2,3,4), false, (41580/63001)⟩, ⟨areaIndex (0,8,9), false, (220/251)⟩, ⟨areaIndex (0,1,8), false, (189/251)⟩, ⟨areaIndex (0,5,9), false, (41580/63001)⟩, ⟨areaIndex (0,5,8), false, (220/251)⟩, ⟨areaIndex (0,5,1), false, (41580/63001)⟩, ⟨areaIndex (0,4,8), false, (189/251)⟩, ⟨areaIndex (0,4,5), false, (69/100)⟩, ⟨areaIndex (0,3,1), false, (41580/63001)⟩, ⟨areaIndex (0,3,5), false, (220/251)⟩, ⟨areaIndex (6,8,9), true, (93/1000)⟩, ⟨areaIndex (1,8,9), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (4,7,9), true, (93/1000)⟩, ⟨areaIndex (4,7,8), true, (93/1000)⟩, ⟨areaIndex (4,1,9), true, (93/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,9), true, (279/1000)⟩, ⟨areaIndex (4,5,8), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,6), true, (279/1000)⟩, ⟨areaIndex (4,5,1), true, (279/1000)⟩, ⟨areaIndex (3,8,9), true, (93/1000)⟩, ⟨areaIndex (3,6,9), true, (93/1000)⟩, ⟨areaIndex (3,6,8), true, (93/1000)⟩, ⟨areaIndex (3,1,6), true, (93/1000)⟩, ⟨areaIndex (3,5,7), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,5), true, (279/1000)⟩, ⟨areaIndex (2,6,8), true, (93/1000)⟩, ⟨areaIndex (2,5,1), true, (190743992899/759275000000)⟩, ⟨areaIndex (2,4,8), true, (279/1000)⟩, ⟨areaIndex (2,4,6), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (23343/55000)⟩, ⟨areaIndex (2,4,5), true, (279/1000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (2,3,1), true, (279/1000)⟩, ⟨areaIndex (2,3,4), true, (279/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,1,8), true, (279/1000)⟩, ⟨areaIndex (0,5,9), true, (93/1000)⟩, ⟨areaIndex (0,5,1), true, (93/1000)⟩, ⟨areaIndex (0,4,8), true, (279/1000)⟩, ⟨areaIndex (0,4,5), true, (279/1000)⟩, ⟨areaIndex (0,3,9), true, (279/1000)⟩, ⟨areaIndex (0,3,8), true, (93/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,1), true, (279/1000)⟩, ⟨areaIndex (0,3,5), true, (23343/55000)⟩, ⟨areaIndex (0,2,9), true, (93/1000)⟩, ⟨areaIndex (0,2,8), true, (93/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,5), true, (556731883/3465055000)⟩, ⟨areaIndex (0,2,4), true, (556731883/3465055000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (1990252117/2772044000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((1990252117/2772044000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,9) true (27134527/55220000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((27134527/55220000))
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
    cap_seed hs (2,1,9) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((31657/55000))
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
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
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
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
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
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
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
    cost_seed p.domain hs (6,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,4,1,6,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨4,2,5,1,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨4,2,5,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,2,5,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,2,5,1,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,3,5,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,3,4,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,3,4,1,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [(rel.index facts false).getD []]
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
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
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C14

namespace C15
def rel : Relation := Relation.six 2 4 0 3 6 9
def clause : Clause := [(rel.index facts false).getD []]
end C15

namespace C16
def rel : Relation := Relation.six 2 4 3 1 6 8
def clause : Clause := [(rel.index facts true).getD []]
end C16

namespace C17
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C17

namespace C18
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [(rel.index facts false).getD []]
end C18

namespace C19
def rel : Relation := Relation.six 3 1 0 4 5 9
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [(rel.index facts false).getD []]
end C20

namespace C21
def rel : Relation := Relation.six 4 7 0 3 5 9
def clause : Clause := [(rel.index facts false).getD []]
end C21

namespace C22
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C23

namespace C24
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def rel : Relation := Relation.supportPent (5,6,3,8,4) true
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
def terms : SignedPoly := [((249/1000),[]), (-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def terms : SignedPoly := [((249/1000),[]), (-1,[(8,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def terms : SignedPoly := [((249/1000),[]), (-1,[(1,0,2)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def terms : SignedPoly := earSupportTerms (5,1,0,8,4) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def terms : SignedPoly := earSupportTerms (2,4,5,9,1) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C45

namespace C46
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [(rel.index facts false).getD []]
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
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [(rel.index facts true).getD []]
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
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C53

namespace C54
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨2,3,4,1,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨4,2,3,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨4,2,5,6,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C61

namespace C62
def rel : Relation := Relation.six 0 8 2 4 6 9
def clause : Clause := [(rel.index facts true).getD []]
end C62

namespace C63
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C63

namespace C64
def rel : Relation := Relation.six 0 9 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C64

namespace C65
def rel : Relation := Relation.six 2 4 0 1 6 8
def clause : Clause := [(rel.index facts true).getD []]
end C65

namespace C66
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C66

namespace C67
def rel : Relation := Relation.six 4 7 2 3 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C67

namespace C68
def rel : Relation := Relation.six 5 7 0 3 4 1
def clause : Clause := [(rel.index facts true).getD []]
end C68

namespace C69
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C69

namespace C70
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C70

namespace C71
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [(rel.index facts false).getD []]
end C71

namespace C72
def rel : Relation := Relation.quad (0,8,4,5) [6, 7] true
def clause : Clause := [(rel.index facts true).getD []]
end C72

namespace C73
def rel : Relation := Relation.quad (2,8,4,5) [6, 7] true
def clause : Clause := [(rel.index facts true).getD []]
end C73

namespace C74
def rel : Relation := Relation.quad (3,8,4,5) [7] true
def clause : Clause := [(rel.index facts true).getD []]
end C74

namespace C75
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C75

namespace C76
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [(rel.index facts true).getD []]
end C76

namespace C77
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C77

namespace C78
def rel : Relation := Relation.fan (4,5,9) 7
def clause : Clause := [(rel.index facts true).getD []]
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨0,5,1,8,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨3,2,4,1,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨3,2,5,8,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨5,0,4,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨5,4,6,7,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C83

namespace C84
def rel : Relation := Relation.six 0 6 2 3 5 8
def clause : Clause := [(rel.index facts true).getD []]
end C84

namespace C85
def rel : Relation := Relation.six 0 8 2 5 6 9
def clause : Clause := [(rel.index facts true).getD []]
end C85

namespace C86
def rel : Relation := Relation.six 4 7 0 5 8 9
def clause : Clause := [(rel.index facts true).getD []]
end C86

namespace C87
def rel : Relation := Relation.six 1 6 2 3 5 8
def clause : Clause := [(rel.index facts true).getD []]
end C87

namespace C88
def rel : Relation := Relation.affine (4,5,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨5,2,3,4,9⟩
def clause : Clause := [(rel.index facts true).getD []]
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨5,4,1,6,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨7,2,3,4,5⟩
def clause : Clause := [(rel.index facts false).getD []]
end C91

namespace C92
def rel : Relation := Relation.six 3 5 0 2 4 6
def clause : Clause := [(rel.index facts false).getD []]
end C92

namespace C93
def rel : Relation := Relation.six 6 8 0 2 3 5
def clause : Clause := [(rel.index facts false).getD []]
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨9,0,5,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C95

namespace C96
def rel : Relation := Relation.six 0 8 3 4 5 6
def clause : Clause := [(rel.index facts false).getD []]
end C96

namespace C97
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C97

namespace C98
def rel : Relation := Relation.six 0 8 2 5 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C98

namespace C99
def rel : Relation := Relation.affine (2,4,5,8)
def clause : Clause := [(rel.index facts false).getD []]
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C100

namespace C101
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [(rel.index facts false).getD []]
end C101

namespace C102
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C102

namespace C103
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C103

namespace C104
def terms : SignedPoly := earSupportTerms (1,5,4,6,2) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C104

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel true (by decide) (by decide +kernel),
    equation_clause hs C2.rel true (by decide) (by decide +kernel),
    equation_clause hs C3.rel false (by decide) (by decide +kernel),
    equation_clause hs C4.rel false (by decide) (by decide +kernel),
    equation_clause hs C5.rel false (by decide) (by decide +kernel),
    equation_clause hs C6.rel false (by decide) (by decide +kernel),
    equation_clause hs C7.rel false (by decide) (by decide +kernel),
    equation_clause hs C8.rel true (by decide) (by decide +kernel),
    equation_clause hs C9.rel true (by decide) (by decide +kernel),
    equation_clause hs C10.rel false (by decide) (by decide +kernel),
    equation_clause hs C11.rel false (by decide) (by decide +kernel),
    equation_clause hs C12.rel false (by decide) (by decide +kernel),
    equation_clause hs C13.rel false (by decide) (by decide +kernel),
    equation_clause hs C14.rel true (by decide) (by decide +kernel),
    equation_clause hs C15.rel false (by decide) (by decide +kernel),
    equation_clause hs C16.rel true (by decide) (by decide +kernel),
    equation_clause hs C17.rel false (by decide) (by decide +kernel),
    equation_clause hs C18.rel false (by decide) (by decide +kernel),
    equation_clause hs C19.rel true (by decide) (by decide +kernel),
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
    support_pent_clause p.domain hs (5,6,3,8,4) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C35.terms (by
      have h := p.upper_area.1
      norm_num [C35.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C36.terms (by
      have h := p.upper_area.2
      norm_num [C36.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C37.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 0) (by decide) hO
      change sarea (W 0) (W 2) (W 3) < 249/1000 at hcap
      norm_num [C37.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C38.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 3) (by decide) hO
      change sarea (W 8) (W 4) (W 5) < 249/1000 at hcap
      norm_num [C38.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C39.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 7) (by decide) hO
      change sarea (W 1) (W 0) (W 2) < 249/1000 at hcap
      norm_num [C39.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 5 1 0 8 4 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (5,1,0) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,1,0) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,0,8) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,0,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,8,4) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,8,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 2 4 5 9 1 true (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    equation_clause hs C42.rel true (by decide) (by decide +kernel),
    equation_clause hs C43.rel true (by decide) (by decide +kernel),
    equation_clause hs C44.rel true (by decide) (by decide +kernel),
    equation_clause hs C45.rel true (by decide) (by decide +kernel),
    equation_clause hs C46.rel true (by decide) (by decide +kernel),
    equation_clause hs C47.rel false (by decide) (by decide +kernel),
    equation_clause hs C48.rel false (by decide) (by decide +kernel),
    equation_clause hs C49.rel false (by decide) (by decide +kernel),
    equation_clause hs C50.rel true (by decide) (by decide +kernel),
    equation_clause hs C51.rel true (by decide) (by decide +kernel),
    equation_clause hs C52.rel true (by decide) (by decide +kernel),
    equation_clause hs C53.rel false (by decide) (by decide +kernel),
    equation_clause hs C54.rel true (by decide) (by decide +kernel),
    equation_clause hs C55.rel true (by decide) (by decide +kernel),
    equation_clause hs C56.rel false (by decide) (by decide +kernel),
    equation_clause hs C57.rel false (by decide) (by decide +kernel),
    equation_clause hs C58.rel true (by decide) (by decide +kernel),
    equation_clause hs C59.rel true (by decide) (by decide +kernel),
    equation_clause hs C60.rel true (by decide) (by decide +kernel),
    equation_clause hs C61.rel true (by decide) (by decide +kernel),
    equation_clause hs C62.rel true (by decide) (by decide +kernel),
    equation_clause hs C63.rel false (by decide) (by decide +kernel),
    equation_clause hs C64.rel false (by decide) (by decide +kernel),
    equation_clause hs C65.rel true (by decide) (by decide +kernel),
    equation_clause hs C66.rel false (by decide) (by decide +kernel),
    equation_clause hs C67.rel false (by decide) (by decide +kernel),
    equation_clause hs C68.rel true (by decide) (by decide +kernel),
    equation_clause hs C69.rel true (by decide) (by decide +kernel),
    equation_clause hs C70.rel true (by decide) (by decide +kernel),
    equation_clause hs C71.rel false (by decide) (by decide +kernel),
    quad_cost_clause p.domain hs (0,8,4,5) [6, 7] true (by decide +kernel),
    quad_cost_clause p.domain hs (2,8,4,5) [6, 7] true (by decide +kernel),
    quad_cost_clause p.domain hs (3,8,4,5) [7] true (by decide +kernel),
    signed_clause hs C75.terms (by simpa [C75.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    equation_clause hs C76.rel true (by decide) (by decide +kernel),
    equation_clause hs C77.rel false (by decide) (by decide +kernel),
    equation_clause hs C78.rel true (by decide) (by decide +kernel),
    equation_clause hs C79.rel true (by decide) (by decide +kernel),
    equation_clause hs C80.rel true (by decide) (by decide +kernel),
    equation_clause hs C81.rel false (by decide) (by decide +kernel),
    equation_clause hs C82.rel true (by decide) (by decide +kernel),
    equation_clause hs C83.rel true (by decide) (by decide +kernel),
    equation_clause hs C84.rel true (by decide) (by decide +kernel),
    equation_clause hs C85.rel true (by decide) (by decide +kernel),
    equation_clause hs C86.rel true (by decide) (by decide +kernel),
    equation_clause hs C87.rel true (by decide) (by decide +kernel),
    equation_clause hs C88.rel false (by decide) (by decide +kernel),
    equation_clause hs C89.rel true (by decide) (by decide +kernel),
    equation_clause hs C90.rel true (by decide) (by decide +kernel),
    equation_clause hs C91.rel false (by decide) (by decide +kernel),
    equation_clause hs C92.rel false (by decide) (by decide +kernel),
    equation_clause hs C93.rel false (by decide) (by decide +kernel),
    equation_clause hs C94.rel false (by decide) (by decide +kernel),
    equation_clause hs C95.rel true (by decide) (by decide +kernel),
    equation_clause hs C96.rel false (by decide) (by decide +kernel),
    equation_clause hs C97.rel true (by decide) (by decide +kernel),
    equation_clause hs C98.rel false (by decide) (by decide +kernel),
    equation_clause hs C99.rel false (by decide) (by decide +kernel),
    equation_clause hs C100.rel false (by decide) (by decide +kernel),
    equation_clause hs C101.rel false (by decide) (by decide +kernel),
    equation_clause hs C102.rel true (by decide) (by decide +kernel),
    equation_clause hs C103.rel true (by decide) (by decide +kernel),
    ear_support_clause hs 1 5 4 6 2 false (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (1,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,6) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,6,2) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,6,2) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [15, 53, 49], ⟨areaIndex (3,4,6), false, (47399/100000)⟩⟩, ⟨.polynomial 1, [68, 41, 66, 43, 24], ⟨areaIndex (3,5,6), true, (11961/100000)⟩⟩, ⟨.polynomial 2, [46, 41, 45, 42, 1], ⟨areaIndex (3,1,8), true, (1269/12500)⟩⟩, ⟨.polynomial 3, [53, 38, 52, 39, 15], ⟨areaIndex (4,1,6), true, (3269/15625)⟩⟩, ⟨.polynomial 4, [55, 35, 54, 38, 7], ⟨areaIndex (2,4,7), true, (22731/200000)⟩⟩, ⟨.polynomial 5, [55, 38, 53, 41, 17], ⟨areaIndex (4,1,8), true, (170017/1000000)⟩⟩, ⟨.polynomial 6, [57, 36, 56, 38, 9], ⟨areaIndex (2,4,9), true, (125403/500000)⟩⟩, ⟨.polynomial 7, [52, 38, 51, 41, 10], ⟨areaIndex (3,4,7), true, (22731/200000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (3,4,7), true, (22731/200000)⟩, ⟨areaIndex (2,4,9), true, (125403/500000)⟩, ⟨areaIndex (4,1,8), true, (170017/1000000)⟩, ⟨areaIndex (2,4,7), true, (22731/200000)⟩, ⟨areaIndex (4,1,6), true, (3269/15625)⟩, ⟨areaIndex (3,1,8), true, (1269/12500)⟩, ⟨areaIndex (3,5,6), true, (11961/100000)⟩, ⟨areaIndex (3,4,6), false, (47399/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [75, 42, 70, 49, 16], ⟨areaIndex (0,5,7), true, (22731/200000)⟩⟩, ⟨.polynomial 9, [51, 43, 50, 45, 17], ⟨areaIndex (5,1,7), true, (22731/200000)⟩⟩, ⟨.polynomial 10, [76, 46, 70, 54, 16], ⟨areaIndex (0,4,1), true, (66921/500000)⟩⟩, ⟨.polynomial 11, [77, 38, 68, 53, 15], ⟨areaIndex (0,5,1), true, (11851/125000)⟩⟩, ⟨.polynomial 11, [78, 39, 69, 54, 32], ⟨areaIndex (3,1,9), true, (99119/1000000)⟩⟩, ⟨.polynomial 12, [63, 69, 9, 82, 62, 71, 34], ⟨areaIndex (2,1,6), true, (112717/1000000)⟩⟩, ⟨.polynomial 13, [58, 70, 10, 78, 54, 75, 31], ⟨areaIndex (3,4,6), true, (112717/1000000)⟩⟩, ⟨.polynomial 14, [81, 64, 55, 88, 80, 65, 30], ⟨areaIndex (0,1,6), true, (121759/1000000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (0,1,6), true, (121759/1000000)⟩, ⟨areaIndex (3,4,6), true, (112717/1000000)⟩, ⟨areaIndex (2,1,6), true, (112717/1000000)⟩, ⟨areaIndex (3,1,9), true, (99119/1000000)⟩, ⟨areaIndex (0,5,1), true, (11851/125000)⟩, ⟨areaIndex (0,4,1), true, (66921/500000)⟩, ⟨areaIndex (5,1,7), true, (22731/200000)⟩, ⟨areaIndex (0,5,7), true, (22731/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [81, 9, 54, 89, 79, 65, 31], ⟨areaIndex (0,6,9), true, (19459/200000)⟩⟩, ⟨.polynomial 16, [57, 65, 56, 67, 14, 66, 32], ⟨areaIndex (1,6,8), true, (7089/62500)⟩⟩, ⟨.polynomial 17, [63, 4, 54, 71, 60, 67, 25], ⟨areaIndex (2,5,6), true, (22103/200000)⟩⟩, ⟨.polynomial 18, [92, 59, 68, 85, 89, 63, 32], ⟨areaIndex (0,4,6), true, (121759/1000000)⟩⟩, ⟨.polynomial 19, [82, 7, 52, 86, 79, 64, 26], ⟨areaIndex (0,4,9), true, (165393/1000000)⟩⟩, ⟨.polynomial 20, [1, 18, 77, 65, 82, 61, 44], ⟨areaIndex (4,6,8), true, (14731/125000)⟩⟩, ⟨.polynomial 21, [89, 50, 81, 14, 85, 56, 27], ⟨areaIndex (0,4,7), true, (20183/200000)⟩⟩, ⟨.polynomial 22, [78, 13, 73, 64, 77, 57, 30], ⟨areaIndex (2,5,7), true, (110813/1000000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (2,5,7), true, (110813/1000000)⟩, ⟨areaIndex (0,4,7), true, (20183/200000)⟩, ⟨areaIndex (4,6,8), true, (14731/125000)⟩, ⟨areaIndex (0,4,9), true, (165393/1000000)⟩, ⟨areaIndex (0,4,6), true, (121759/1000000)⟩, ⟨areaIndex (2,5,6), true, (22103/200000)⟩, ⟨areaIndex (1,6,8), true, (7089/62500)⟩, ⟨areaIndex (0,6,9), true, (19459/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [89, 7, 62], ⟨areaIndex (0,3,9), true, (56659/200000)⟩⟩, ⟨.polynomial 24, [2, 16, 59], ⟨areaIndex (0,4,5), true, (30757/100000)⟩⟩, ⟨.polynomial 25, [6, 82, 4], ⟨areaIndex (0,4,8), true, (332607/1000000)⟩⟩, ⟨.polynomial 26, [11, 83, 9], ⟨areaIndex (0,1,8), true, (328183/1000000)⟩⟩, ⟨.polynomial 27, [84, 11, 53], ⟨areaIndex (0,8,9), true, (56659/200000)⟩⟩, ⟨.polynomial 28, [82, 78, 14], ⟨areaIndex (2,3,4), true, (298717/1000000)⟩⟩, ⟨.polynomial 29, [83, 11, 28], ⟨areaIndex (2,3,5), true, (517/1600)⟩⟩, ⟨.polynomial 30, [84, 17, 71], ⟨areaIndex (2,3,1), true, (298717/1000000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (2,3,1), true, (298717/1000000)⟩, ⟨areaIndex (2,3,5), true, (517/1600)⟩, ⟨areaIndex (2,3,4), true, (298717/1000000)⟩, ⟨areaIndex (0,8,9), true, (56659/200000)⟩, ⟨areaIndex (0,1,8), true, (328183/1000000)⟩, ⟨areaIndex (0,4,8), true, (332607/1000000)⟩, ⟨areaIndex (0,4,5), true, (30757/100000)⟩, ⟨areaIndex (0,3,9), true, (56659/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [27, 8, 66], ⟨areaIndex (2,4,5), true, (79367/250000)⟩⟩, ⟨.polynomial 32, [25, 74, 67], ⟨areaIndex (3,4,5), true, (59931/200000)⟩⟩, ⟨.polynomial 33, [68, 65, 24], ⟨areaIndex (4,5,1), true, (59931/200000)⟩⟩, ⟨.polynomial 34, [70, 37], ⟨areaIndex (5,6,8), true, (18123/125000)⟩⟩, ⟨.polynomial 35, [1], ⟨areaIndex (3,4,1), false, (140069/200000)⟩⟩, ⟨.polynomial 36, [3], ⟨areaIndex (3,5,1), false, (140069/200000)⟩⟩, ⟨.polynomial 37, [], ⟨areaIndex (0,2,3), false, (249/1000)⟩⟩, ⟨.polynomial 38, [], ⟨areaIndex (4,5,8), false, (249/1000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (4,5,8), false, (249/1000)⟩, ⟨areaIndex (0,2,3), false, (249/1000)⟩, ⟨areaIndex (3,5,1), false, (140069/200000)⟩, ⟨areaIndex (3,4,1), false, (140069/200000)⟩, ⟨areaIndex (5,6,8), true, (18123/125000)⟩, ⟨areaIndex (4,5,1), true, (59931/200000)⟩, ⟨areaIndex (3,4,5), true, (59931/200000)⟩, ⟨areaIndex (2,4,5), true, (79367/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [], ⟨areaIndex (0,2,1), false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 0,2, true⟩, [64, 81, 25, 106, 2, 0], ⟨areaIndex (0,2,6), false, (106957/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [65, 82, 26, 107, 15, 85, 36], ⟨areaIndex (4,6,8), true, (27523/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [66, 83, 27, 108, 14, 80, 69], ⟨areaIndex (6,8,9), true, (59907/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [65, 1, 100, 24, 118, 14, 96], ⟨areaIndex (2,3,6), true, (118407/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [60, 30, 94, 0, 117, 112, 19], ⟨areaIndex (0,5,6), true, (22419/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [61, 31, 95, 1, 114, 21, 25], ⟨areaIndex (0,6,9), true, (66401/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, true⟩, [62, 32, 96, 2, 15, 97], ⟨areaIndex (2,1,6), true, (29559/250000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (2,1,6), true, (29559/250000)⟩, ⟨areaIndex (0,6,9), true, (66401/500000)⟩, ⟨areaIndex (0,5,6), true, (22419/100000)⟩, ⟨areaIndex (2,3,6), true, (118407/1000000)⟩, ⟨areaIndex (6,8,9), true, (59907/500000)⟩, ⟨areaIndex (4,6,8), true, (27523/200000)⟩, ⟨areaIndex (0,2,6), false, (106957/500000)⟩, ⟨areaIndex (0,2,1), false, (249/1000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 3,4, true⟩, [63, 33, 97, 3, 63], ⟨areaIndex (3,4,6), false, (448583/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [64, 34, 98, 4, 96, 91, 14], ⟨areaIndex (5,1,6), true, (142157/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,4, false⟩, [63, 90, 2, 5, 20, 94], ⟨areaIndex (3,4,6), true, (29559/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,5, false⟩, [64, 91, 3, 6, 20, 93], ⟨areaIndex (3,5,6), true, (4867/40000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [65, 92, 4, 7, 19, 18, 17], ⟨areaIndex (4,5,6), true, (60433/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,1, true⟩, [64, 10, 99, 102, 124, 42, 25], ⟨areaIndex (0,1,6), true, (26379/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [62, 88, 95, 46, 121, 28], ⟨areaIndex (0,5,7), true, (118271/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [63, 89, 96, 47, 97, 20], ⟨areaIndex (5,1,7), true, (1828/15625)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (5,1,7), true, (1828/15625)⟩, ⟨areaIndex (0,5,7), true, (118271/1000000)⟩, ⟨areaIndex (0,1,6), true, (26379/200000)⟩, ⟨areaIndex (4,5,6), true, (60433/200000)⟩, ⟨areaIndex (3,5,6), true, (4867/40000)⟩, ⟨areaIndex (3,4,6), true, (29559/250000)⟩, ⟨areaIndex (5,1,6), true, (142157/500000)⟩, ⟨areaIndex (3,4,6), false, (448583/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [59, 0, 87, 90, 22, 100], ⟨areaIndex (3,4,7), true, (1828/15625)⟩⟩, ⟨.polynomial 40, [22, 17], ⟨areaIndex (5,1,8), true, (129657/500000)⟩⟩, ⟨.polynomial 41, [108, 67], ⟨areaIndex (2,4,9), true, (146171/500000)⟩⟩, ⟨.polynomial 42, [124, 39, 8], ⟨areaIndex (0,3,4), true, (66599/200000)⟩⟩, ⟨.polynomial 43, [125, 14, 8], ⟨areaIndex (0,3,5), true, (87773/200000)⟩⟩, ⟨.polynomial 44, [126, 7, 101], ⟨areaIndex (0,3,1), true, (63579/200000)⟩⟩, ⟨.polynomial 45, [127, 15, 100], ⟨areaIndex (0,3,9), true, (159401/500000)⟩⟩, ⟨.polynomial 46, [40, 8, 97], ⟨areaIndex (0,4,5), true, (156093/500000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (0,4,5), true, (156093/500000)⟩, ⟨areaIndex (0,3,9), true, (159401/500000)⟩, ⟨areaIndex (0,3,1), true, (63579/200000)⟩, ⟨areaIndex (0,3,5), true, (87773/200000)⟩, ⟨areaIndex (0,3,4), true, (66599/200000)⟩, ⟨areaIndex (2,4,9), true, (146171/500000)⟩, ⟨areaIndex (5,1,8), true, (129657/500000)⟩, ⟨areaIndex (3,4,7), true, (1828/15625)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 47, [44, 120, 21], ⟨areaIndex (0,4,8), true, (176187/500000)⟩⟩, ⟨.polynomial 48, [19, 121, 29], ⟨areaIndex (0,5,8), true, (231087/500000)⟩⟩, ⟨.polynomial 49, [12, 122, 48], ⟨areaIndex (0,1,8), true, (338319/1000000)⟩⟩, ⟨.polynomial 50, [123, 20, 23], ⟨areaIndex (0,8,9), true, (21601/62500)⟩⟩, ⟨.polynomial 0, [23, 117, 17], ⟨areaIndex (2,3,4), true, (329643/1000000)⟩⟩, ⟨.polynomial 51, [24, 50, 17], ⟨areaIndex (2,3,5), true, (350597/1000000)⟩⟩, ⟨.polynomial 52, [25, 22, 110], ⟨areaIndex (2,3,1), true, (329643/1000000)⟩⟩, ⟨.polynomial 53, [120, 117, 28], ⟨areaIndex (2,4,8), true, (64723/200000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (2,4,8), true, (64723/200000)⟩, ⟨areaIndex (2,3,1), true, (329643/1000000)⟩, ⟨areaIndex (2,3,5), true, (350597/1000000)⟩, ⟨areaIndex (2,3,4), true, (329643/1000000)⟩, ⟨areaIndex (0,8,9), true, (21601/62500)⟩, ⟨areaIndex (0,1,8), true, (338319/1000000)⟩, ⟨areaIndex (0,5,8), true, (231087/500000)⟩, ⟨areaIndex (0,4,8), true, (176187/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 54, [15, 113, 106], ⟨areaIndex (3,4,5), true, (18937/62500)⟩⟩, ⟨.polynomial 55, [107, 104, 17], ⟨areaIndex (4,5,1), true, (18937/62500)⟩⟩, ⟨.polynomial 56, [3, 123, 29, 124, 89], ⟨areaIndex (2,1,6), true, (61297/500000)⟩⟩, ⟨.polynomial 2, [119, 114, 118, 115, 26], ⟨areaIndex (3,1,8), true, (10727/100000)⟩⟩, ⟨.polynomial 57, [7, 2, 126, 3, 39], ⟨areaIndex (2,4,5), true, (326231/1000000)⟩⟩, ⟨.polynomial 3, [127, 24, 126, 3, 89], ⟨areaIndex (4,1,6), true, (226699/1000000)⟩⟩, ⟨.polynomial 5, [128, 111, 6, 4, 90], ⟨areaIndex (4,1,8), true, (199309/1000000)⟩⟩, ⟨.polynomial 58, [128, 111, 20, 26, 91], ⟨areaIndex (4,6,9), true, (82813/500000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (4,6,9), true, (82813/500000)⟩, ⟨areaIndex (4,1,8), true, (199309/1000000)⟩, ⟨areaIndex (4,1,6), true, (226699/1000000)⟩, ⟨areaIndex (2,4,5), true, (326231/1000000)⟩, ⟨areaIndex (3,1,8), true, (10727/100000)⟩, ⟨areaIndex (2,1,6), true, (61297/500000)⟩, ⟨areaIndex (4,5,1), true, (18937/62500)⟩, ⟨areaIndex (3,4,5), true, (18937/62500)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 7, [7, 111, 124, 114, 83], ⟨areaIndex (3,4,7), true, (117531/1000000)⟩⟩, ⟨.polynomial 59, [17, 108, 69, 113, 84], ⟨areaIndex (0,5,9), true, (96397/1000000)⟩⟩, ⟨.polynomial 60, [5, 109, 129, 114, 85], ⟨areaIndex (2,5,9), true, (174483/1000000)⟩⟩, ⟨.polynomial 9, [125, 117, 124, 9, 91], ⟨areaIndex (5,1,7), true, (117531/1000000)⟩⟩, ⟨.polynomial 61, [11, 111, 126, 116, 87], ⟨areaIndex (3,5,9), true, (254683/1000000)⟩⟩, ⟨.polynomial 10, [23, 11, 73, 129, 47], ⟨areaIndex (0,4,1), true, (97493/500000)⟩⟩, ⟨.polynomial 11, [24, 113, 143, 128, 90], ⟨areaIndex (0,5,1), true, (2001/20000)⟩⟩, ⟨.polynomial 62, [136, 19, 7, 156, 28, 143, 108], ⟨areaIndex (2,6,9), true, (99249/1000000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (2,6,9), true, (99249/1000000)⟩, ⟨areaIndex (0,5,1), true, (2001/20000)⟩, ⟨areaIndex (0,4,1), true, (97493/500000)⟩, ⟨areaIndex (3,5,9), true, (254683/1000000)⟩, ⟨areaIndex (5,1,7), true, (117531/1000000)⟩, ⟨areaIndex (2,5,9), true, (174483/1000000)⟩, ⟨areaIndex (0,5,9), true, (96397/1000000)⟩, ⟨areaIndex (3,4,7), true, (117531/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 13, [132, 144, 10, 152, 128, 23, 105], ⟨areaIndex (3,4,6), true, (123939/1000000)⟩⟩, ⟨.polynomial 63, [131, 145, 39, 153, 129, 23, 106], ⟨areaIndex (3,5,6), true, (18077/125000)⟩⟩, ⟨.polynomial 64, [17, 147, 16, 27, 134, 8, 52], ⟨areaIndex (0,4,9), true, (7393/31250)⟩⟩, ⟨.polynomial 65, [73, 164, 147, 141, 24, 140, 102], ⟨areaIndex (0,1,6), true, (13509/100000)⟩⟩, ⟨.polynomial 16, [132, 20, 131, 142, 16, 141, 107], ⟨areaIndex (1,6,8), true, (120521/1000000)⟩⟩, ⟨.polynomial 17, [20, 18, 19, 48, 135, 142, 56], ⟨areaIndex (2,5,6), true, (10039/62500)⟩⟩, ⟨.polynomial 66, [33, 125, 7, 13, 32, 128, 56], ⟨areaIndex (0,4,7), true, (117281/1000000)⟩⟩, ⟨.polynomial 67, [25, 126, 142, 14, 24, 129, 57], ⟨areaIndex (2,4,7), true, (132489/1000000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (2,4,7), true, (132489/1000000)⟩, ⟨areaIndex (0,4,7), true, (117281/1000000)⟩, ⟨areaIndex (2,5,6), true, (10039/62500)⟩, ⟨areaIndex (1,6,8), true, (120521/1000000)⟩, ⟨areaIndex (0,1,6), true, (13509/100000)⟩, ⟨areaIndex (0,4,9), true, (7393/31250)⟩, ⟨areaIndex (3,5,6), true, (18077/125000)⟩, ⟨areaIndex (3,4,6), true, (123939/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 68, [36, 12, 10, 137, 34, 130, 59], ⟨areaIndex (0,5,7), true, (123989/1000000)⟩⟩, ⟨.polynomial 22, [28, 13, 147, 138, 26, 131, 60], ⟨areaIndex (2,5,7), true, (155453/1000000)⟩⟩, ⟨.polynomial 69, [163, 52, 8], ⟨areaIndex (0,3,5), true, (230903/500000)⟩⟩, ⟨.polynomial 70, [164, 7, 139], ⟨areaIndex (0,3,1), true, (32109/100000)⟩⟩, ⟨.polynomial 24, [5, 3, 134], ⟨areaIndex (0,4,5), true, (33427/100000)⟩⟩, ⟨.polynomial 28, [56, 150, 12], ⟨areaIndex (2,3,4), true, (167673/500000)⟩⟩, ⟨.polynomial 29, [57, 8, 12], ⟨areaIndex (2,3,5), true, (423647/1000000)⟩⟩, ⟨.polynomial 71, [58, 15, 141], ⟨areaIndex (2,3,9), true, (4854/15625)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (2,3,9), true, (4854/15625)⟩, ⟨areaIndex (2,3,5), true, (423647/1000000)⟩, ⟨areaIndex (2,3,4), true, (167673/500000)⟩, ⟨areaIndex (0,4,5), true, (33427/100000)⟩, ⟨areaIndex (0,3,1), true, (32109/100000)⟩, ⟨areaIndex (0,3,5), true, (230903/500000)⟩, ⟨areaIndex (2,5,7), true, (155453/1000000)⟩, ⟨areaIndex (0,5,7), true, (123989/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 31, [8, 6, 138], ⟨areaIndex (2,4,5), true, (190471/500000)⟩⟩, ⟨.polynomial 32, [24, 146, 139], ⟨areaIndex (3,4,5), true, (303531/1000000)⟩⟩, ⟨.polynomial 33, [140, 137, 22], ⟨areaIndex (4,5,1), true, (303531/1000000)⟩⟩, ⟨.polynomial 72, [67], ⟨areaIndex (0,5,8), true, (99/200)⟩⟩, ⟨.polynomial 73, [68], ⟨areaIndex (2,5,8), true, (99/200)⟩⟩, ⟨.polynomial 74, [69], ⟨areaIndex (3,5,8), true, (1/5)⟩⟩, ⟨.polynomial 75, [8], ⟨areaIndex (2,3,1), true, (167673/500000)⟩⟩, ⟨.polynomial 35, [4], ⟨areaIndex (3,4,1), false, (696469/1000000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (3,4,1), false, (696469/1000000)⟩, ⟨areaIndex (2,3,1), true, (167673/500000)⟩, ⟨areaIndex (3,5,8), true, (1/5)⟩, ⟨areaIndex (2,5,8), true, (99/200)⟩, ⟨areaIndex (0,5,8), true, (99/200)⟩, ⟨areaIndex (4,5,1), true, (303531/1000000)⟩, ⟨areaIndex (3,4,5), true, (303531/1000000)⟩, ⟨areaIndex (2,4,5), true, (190471/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 36, [6], ⟨areaIndex (3,5,1), false, (696469/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [136, 153, 21, 178, 5, 3, 55], ⟨areaIndex (5,6,8), true, (124963/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [137, 154, 22, 179, 46, 151, 140], ⟨areaIndex (6,8,9), true, (32149/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [134, 1, 171, 69, 189, 12, 167], ⟨areaIndex (2,3,6), true, (128083/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 4,5, true⟩, [135, 2, 172, 70, 138, 76], ⟨areaIndex (4,5,6), false, (503989/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [132, 28, 166, 1, 189, 18, 16], ⟨areaIndex (0,5,6), true, (118397/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [133, 29, 167, 2, 189, 18, 32], ⟨areaIndex (0,1,6), true, (36233/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [134, 30, 168, 3, 187, 56, 28], ⟨areaIndex (0,6,9), true, (152681/1000000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (0,6,9), true, (152681/1000000)⟩, ⟨areaIndex (0,1,6), true, (36233/250000)⟩, ⟨areaIndex (0,5,6), true, (118397/500000)⟩, ⟨areaIndex (4,5,6), false, (503989/1000000)⟩, ⟨areaIndex (2,3,6), true, (128083/1000000)⟩, ⟨areaIndex (6,8,9), true, (32149/250000)⟩, ⟨areaIndex (5,6,8), true, (124963/500000)⟩, ⟨areaIndex (3,5,1), false, (696469/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 2,1, true⟩, [135, 31, 169, 4, 9, 170], ⟨areaIndex (2,1,6), true, (6481/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,9, true⟩, [136, 32, 170, 5, 17, 62], ⟨areaIndex (2,6,9), true, (100509/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [137, 33, 171, 6, 169, 164, 15], ⟨areaIndex (5,1,6), true, (17861/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [138, 34, 172, 7, 40, 38, 155], ⟨areaIndex (5,6,9), true, (206067/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,4, false⟩, [137, 164, 3, 8, 22, 168], ⟨areaIndex (3,4,6), true, (6481/50000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [138, 165, 4, 9, 29, 44, 156], ⟨areaIndex (4,6,7), true, (51691/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [139, 166, 5, 10, 54, 169, 47], ⟨areaIndex (4,6,8), true, (146127/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,7, true⟩, [140, 167, 6, 11, 29, 168, 43], ⟨areaIndex (5,6,7), true, (106561/1000000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (5,6,7), true, (106561/1000000)⟩, ⟨areaIndex (4,6,8), true, (146127/1000000)⟩, ⟨areaIndex (4,6,7), true, (51691/500000)⟩, ⟨areaIndex (3,4,6), true, (6481/50000)⟩, ⟨areaIndex (5,6,9), true, (206067/1000000)⟩, ⟨areaIndex (5,1,6), true, (17861/62500)⟩, ⟨areaIndex (2,6,9), true, (100509/1000000)⟩, ⟨areaIndex (2,1,6), true, (6481/50000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [141, 168, 7, 12, 19, 18, 70], ⟨areaIndex (5,6,8), true, (253079/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [137, 163, 170, 48, 30, 28], ⟨areaIndex (0,5,7), true, (64313/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [138, 164, 171, 49, 172, 23], ⟨areaIndex (5,1,7), true, (58809/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [134, 0, 162, 165, 25, 175], ⟨areaIndex (3,4,7), true, (58809/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 5,9, false⟩, [15, 4, 6, 166, 164, 8], ⟨areaIndex (5,7,9), true, (19403/200000)⟩⟩, ⟨.polynomial 43, [198, 15, 43], ⟨areaIndex (0,3,5), true, (47441/100000)⟩⟩, ⟨.polynomial 44, [199, 15, 174], ⟨areaIndex (0,3,1), true, (82733/250000)⟩⟩, ⟨.polynomial 45, [200, 15, 173], ⟨areaIndex (0,3,9), true, (338681/1000000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (0,3,9), true, (338681/1000000)⟩, ⟨areaIndex (0,3,1), true, (82733/250000)⟩, ⟨areaIndex (0,3,5), true, (47441/100000)⟩, ⟨areaIndex (5,7,9), true, (19403/200000)⟩, ⟨areaIndex (3,4,7), true, (58809/500000)⟩, ⟨areaIndex (5,1,7), true, (58809/500000)⟩, ⟨areaIndex (0,5,7), true, (64313/500000)⟩, ⟨areaIndex (5,6,8), true, (253079/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 46, [41, 6, 170], ⟨areaIndex (0,4,5), true, (338907/1000000)⟩⟩, ⟨.polynomial 48, [19, 193, 8], ⟨areaIndex (0,5,8), true, (582873/1000000)⟩⟩, ⟨.polynomial 49, [19, 194, 45], ⟨areaIndex (0,1,8), true, (358453/1000000)⟩⟩, ⟨.polynomial 50, [195, 19, 24], ⟨areaIndex (0,8,9), true, (374277/1000000)⟩⟩, ⟨.polynomial 0, [24, 189, 15], ⟨areaIndex (2,3,4), true, (350703/1000000)⟩⟩, ⟨.polynomial 51, [25, 47, 51], ⟨areaIndex (2,3,5), true, (433323/1000000)⟩⟩, ⟨.polynomial 52, [26, 21, 182], ⟨areaIndex (2,3,1), true, (350703/1000000)⟩⟩, ⟨.polynomial 76, [27, 21, 181], ⟨areaIndex (2,3,9), true, (40199/125000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (2,3,9), true, (40199/125000)⟩, ⟨areaIndex (2,3,1), true, (350703/1000000)⟩, ⟨areaIndex (2,3,5), true, (433323/1000000)⟩, ⟨areaIndex (2,3,4), true, (350703/1000000)⟩, ⟨areaIndex (0,8,9), true, (374277/1000000)⟩, ⟨areaIndex (0,1,8), true, (358453/1000000)⟩, ⟨areaIndex (0,5,8), true, (582873/1000000)⟩, ⟨areaIndex (0,4,5), true, (338907/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 53, [193, 190, 17], ⟨areaIndex (2,4,8), true, (332127/1000000)⟩⟩, ⟨.polynomial 77, [51, 191, 16], ⟨areaIndex (2,5,8), true, (506703/1000000)⟩⟩, ⟨.polynomial 54, [14, 187, 180], ⟨areaIndex (3,4,5), true, (151809/500000)⟩⟩, ⟨.polynomial 55, [181, 178, 16], ⟨areaIndex (4,5,1), true, (151809/500000)⟩⟩, ⟨.polynomial 78, [182, 176, 15], ⟨areaIndex (4,5,9), true, (56603/200000)⟩⟩, ⟨.polynomial 79, [11, 206, 67, 10, 165], ⟨areaIndex (0,5,1), true, (25317/250000)⟩⟩, ⟨.polynomial 56, [7, 199, 34, 200, 165], ⟨areaIndex (2,1,6), true, (16473/125000)⟩⟩, ⟨.polynomial 80, [10, 191, 35, 195, 164], ⟨areaIndex (3,4,6), true, (16473/125000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (3,4,6), true, (16473/125000)⟩, ⟨areaIndex (2,1,6), true, (16473/125000)⟩, ⟨areaIndex (0,5,1), true, (25317/250000)⟩, ⟨areaIndex (4,5,9), true, (56603/200000)⟩, ⟨areaIndex (4,5,1), true, (151809/500000)⟩, ⟨areaIndex (3,4,5), true, (151809/500000)⟩, ⟨areaIndex (2,5,8), true, (506703/1000000)⟩, ⟨areaIndex (2,4,8), true, (332127/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 81, [204, 67, 8, 42, 166], ⟨areaIndex (3,8,9), true, (14609/125000)⟩⟩, ⟨.polynomial 5, [203, 186, 8, 5, 165], ⟨areaIndex (4,1,8), true, (50837/250000)⟩⟩, ⟨.polynomial 7, [7, 185, 198, 188, 157], ⟨areaIndex (3,4,7), true, (1838/15625)⟩⟩, ⟨.polynomial 8, [21, 189, 18, 196, 163], ⟨areaIndex (0,5,7), true, (32853/250000)⟩⟩, ⟨.polynomial 82, [6, 189, 18, 8, 178], ⟨areaIndex (5,1,8), true, (16883/62500)⟩⟩, ⟨.polynomial 59, [20, 184, 7, 8, 160], ⟨areaIndex (0,5,9), true, (13069/125000)⟩⟩, ⟨.polynomial 60, [53, 185, 205, 9, 161], ⟨areaIndex (2,5,9), true, (7403/40000)⟩⟩, ⟨.polynomial 9, [201, 193, 200, 11, 167], ⟨areaIndex (5,1,7), true, (1838/15625)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (5,1,7), true, (1838/15625)⟩, ⟨areaIndex (2,5,9), true, (7403/40000)⟩, ⟨areaIndex (0,5,9), true, (13069/125000)⟩, ⟨areaIndex (5,1,8), true, (16883/62500)⟩, ⟨areaIndex (0,5,7), true, (32853/250000)⟩, ⟨areaIndex (3,4,7), true, (1838/15625)⟩, ⟨areaIndex (4,1,8), true, (50837/250000)⟩, ⟨areaIndex (3,8,9), true, (14609/125000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 61, [13, 187, 202, 11, 163], ⟨areaIndex (3,5,9), true, (16109/62500)⟩⟩, ⟨.polynomial 83, [195, 37, 12, 33, 44], ⟨areaIndex (5,7,9), true, (12233/125000)⟩⟩, ⟨.polynomial 11, [27, 189, 219, 204, 166], ⟨areaIndex (0,5,1), true, (6363/62500)⟩⟩, ⟨.polynomial 84, [21, 219, 53, 233, 215, 45, 173], ⟨areaIndex (0,3,6), true, (96411/1000000)⟩⟩, ⟨.polynomial 85, [70, 24, 40, 233, 5, 220, 183], ⟨areaIndex (2,6,9), true, (11009/100000)⟩⟩, ⟨.polynomial 63, [207, 221, 42, 229, 205, 27, 182], ⟨areaIndex (3,5,6), true, (19963/125000)⟩⟩, ⟨.polynomial 64, [19, 223, 18, 30, 210, 8, 53], ⟨areaIndex (0,4,9), true, (251899/1000000)⟩⟩, ⟨.polynomial 17, [20, 16, 19, 51, 209, 216, 55], ⟨areaIndex (2,5,6), true, (169959/1000000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (2,5,6), true, (169959/1000000)⟩, ⟨areaIndex (0,4,9), true, (251899/1000000)⟩, ⟨areaIndex (3,5,6), true, (19963/125000)⟩, ⟨areaIndex (2,6,9), true, (11009/100000)⟩, ⟨areaIndex (0,3,6), true, (96411/1000000)⟩, ⟨areaIndex (0,5,1), true, (6363/62500)⟩, ⟨areaIndex (5,7,9), true, (12233/125000)⟩, ⟨areaIndex (3,5,9), true, (16109/62500)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 86, [30, 196, 28, 202, 10, 197, 168], ⟨areaIndex (0,4,7), true, (137523/1000000)⟩⟩, ⟨.polynomial 67, [27, 200, 216, 14, 26, 203, 56], ⟨areaIndex (2,4,7), true, (147121/1000000)⟩⟩, ⟨.polynomial 22, [29, 10, 220, 211, 27, 204, 58], ⟨areaIndex (2,5,7), true, (32547/200000)⟩⟩, ⟨.polynomial 87, [61, 20, 25, 211, 223, 48, 185], ⟨areaIndex (1,6,8), true, (1661/12500)⟩⟩, ⟨.polynomial 69, [8, 54, 6], ⟨areaIndex (0,3,5), true, (492909/1000000)⟩⟩, ⟨.polynomial 23, [9, 53, 211], ⟨areaIndex (0,3,9), true, (85523/250000)⟩⟩, ⟨.polynomial 24, [5, 18, 208], ⟨areaIndex (0,4,5), true, (72387/200000)⟩⟩, ⟨.polynomial 26, [56, 231, 3], ⟨areaIndex (0,1,8), true, (92703/250000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (0,1,8), true, (92703/250000)⟩, ⟨areaIndex (0,4,5), true, (72387/200000)⟩, ⟨areaIndex (0,3,9), true, (85523/250000)⟩, ⟨areaIndex (0,3,5), true, (492909/1000000)⟩, ⟨areaIndex (1,6,8), true, (1661/12500)⟩, ⟨areaIndex (2,5,7), true, (32547/200000)⟩, ⟨areaIndex (2,4,7), true, (147121/1000000)⟩, ⟨areaIndex (0,4,7), true, (137523/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 28, [60, 225, 24], ⟨areaIndex (2,3,4), true, (352867/1000000)⟩⟩, ⟨.polynomial 29, [61, 9, 11], ⟨areaIndex (2,3,5), true, (228873/500000)⟩⟩, ⟨.polynomial 30, [62, 27, 218], ⟨areaIndex (2,3,1), true, (352867/1000000)⟩⟩, ⟨.polynomial 31, [9, 8, 213], ⟨areaIndex (2,4,5), true, (50357/125000)⟩⟩, ⟨.polynomial 32, [25, 221, 214], ⟨areaIndex (3,4,5), true, (18977/62500)⟩⟩, ⟨.polynomial 33, [215, 212, 21], ⟨areaIndex (4,5,1), true, (18977/62500)⟩⟩, ⟨.polynomial 88, [216, 210, 20], ⟨areaIndex (4,5,9), true, (35483/125000)⟩⟩, ⟨.polynomial 35, [1], ⟨areaIndex (3,4,1), false, (43523/62500)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (3,4,1), false, (43523/62500)⟩, ⟨areaIndex (4,5,9), true, (35483/125000)⟩, ⟨areaIndex (4,5,1), true, (18977/62500)⟩, ⟨areaIndex (3,4,5), true, (18977/62500)⟩, ⟨areaIndex (2,4,5), true, (50357/125000)⟩, ⟨areaIndex (2,3,1), true, (352867/1000000)⟩, ⟨areaIndex (2,3,5), true, (228873/500000)⟩, ⟨areaIndex (2,3,4), true, (352867/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 36, [3], ⟨areaIndex (3,5,1), false, (43523/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [208, 225, 66, 21, 47, 75, 28], ⟨areaIndex (5,6,8), true, (52839/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [209, 226, 67, 22, 46, 33, 212], ⟨areaIndex (6,8,9), true, (137877/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [206, 1, 243, 69, 261, 9, 239], ⟨areaIndex (2,3,6), true, (131701/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 4,5, true⟩, [207, 2, 244, 70, 210, 148], ⟨areaIndex (4,5,6), false, (31103/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [204, 37, 238, 1, 257, 15, 22], ⟨areaIndex (0,6,9), true, (2497/15625)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, true⟩, [205, 38, 239, 2, 11, 240], ⟨areaIndex (2,1,6), true, (26883/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [206, 39, 240, 3, 238, 233, 9], ⟨areaIndex (5,1,6), true, (286083/1000000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (5,1,6), true, (286083/1000000)⟩, ⟨areaIndex (2,1,6), true, (26883/200000)⟩, ⟨areaIndex (0,6,9), true, (2497/15625)⟩, ⟨areaIndex (4,5,6), false, (31103/62500)⟩, ⟨areaIndex (2,3,6), true, (131701/1000000)⟩, ⟨areaIndex (6,8,9), true, (137877/1000000)⟩, ⟨areaIndex (5,6,8), true, (52839/200000)⟩, ⟨areaIndex (3,5,1), false, (43523/62500)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [207, 40, 241, 4, 33, 31, 9], ⟨areaIndex (5,6,9), true, (53757/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,4, false⟩, [206, 233, 2, 5, 16, 237], ⟨areaIndex (3,4,6), true, (26883/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [207, 234, 3, 6, 24, 39, 225], ⟨areaIndex (4,6,7), true, (52821/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [208, 235, 4, 7, 50, 238, 41], ⟨areaIndex (4,6,8), true, (29743/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,7, true⟩, [209, 236, 5, 8, 25, 237, 36], ⟨areaIndex (5,6,7), true, (107741/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [208, 1, 243, 246, 269, 22, 59], ⟨areaIndex (0,5,6), true, (62131/250000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,1, true⟩, [208, 12, 244, 30, 269, 35, 22], ⟨areaIndex (0,1,6), true, (150231/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [207, 233, 240, 44, 26, 24], ⟨areaIndex (0,5,7), true, (138121/1000000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (0,5,7), true, (138121/1000000)⟩, ⟨areaIndex (0,1,6), true, (150231/1000000)⟩, ⟨areaIndex (0,5,6), true, (62131/250000)⟩, ⟨areaIndex (5,6,7), true, (107741/1000000)⟩, ⟨areaIndex (4,6,8), true, (29743/200000)⟩, ⟨areaIndex (4,6,7), true, (52821/500000)⟩, ⟨areaIndex (3,4,6), true, (26883/200000)⟩, ⟨areaIndex (5,6,9), true, (53757/250000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [208, 234, 241, 45, 242, 18], ⟨areaIndex (5,1,7), true, (23527/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [204, 0, 232, 235, 24, 23, 22], ⟨areaIndex (2,3,7), true, (92453/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [205, 1, 233, 236, 21, 246], ⟨areaIndex (3,4,7), true, (23527/200000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 5,1, false⟩, [14, 6, 8, 237, 21, 11], ⟨areaIndex (5,1,7), true, (119199/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 5,9, false⟩, [15, 7, 9, 238, 21, 11], ⟨areaIndex (5,7,9), true, (2541/25000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,5, false⟩, [206, 0, 233, 239, 217, 46], ⟨areaIndex (2,5,7), false, (98449/250000)⟩⟩, ⟨.polynomial 43, [42, 8, 40], ⟨areaIndex (0,3,5), true, (504639/1000000)⟩⟩, ⟨.polynomial 44, [43, 8, 247], ⟨areaIndex (0,3,1), true, (169821/500000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (0,3,1), true, (169821/500000)⟩, ⟨areaIndex (0,3,5), true, (504639/1000000)⟩, ⟨areaIndex (2,5,7), false, (98449/250000)⟩, ⟨areaIndex (5,7,9), true, (2541/25000)⟩, ⟨areaIndex (5,1,7), true, (119199/1000000)⟩, ⟨areaIndex (3,4,7), true, (23527/200000)⟩, ⟨areaIndex (2,3,7), true, (92453/250000)⟩, ⟨areaIndex (5,1,7), true, (23527/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 46, [39, 8, 242], ⟨areaIndex (0,4,5), true, (92161/250000)⟩⟩, ⟨.polynomial 48, [11, 265, 23], ⟨areaIndex (0,5,8), true, (605719/1000000)⟩⟩, ⟨.polynomial 49, [11, 266, 38], ⟨areaIndex (0,1,8), true, (376111/1000000)⟩⟩, ⟨.polynomial 50, [267, 21, 24], ⟨areaIndex (0,8,9), true, (78137/200000)⟩⟩, ⟨.polynomial 0, [24, 261, 18], ⟨areaIndex (2,3,4), true, (89779/250000)⟩⟩, ⟨.polynomial 51, [25, 45, 47], ⟨areaIndex (2,3,5), true, (115341/250000)⟩⟩, ⟨.polynomial 52, [26, 23, 254], ⟨areaIndex (2,3,1), true, (89779/250000)⟩⟩, ⟨.polynomial 76, [27, 50, 253], ⟨areaIndex (2,3,9), true, (334791/1000000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (2,3,9), true, (334791/1000000)⟩, ⟨areaIndex (2,3,1), true, (89779/250000)⟩, ⟨areaIndex (2,3,5), true, (115341/250000)⟩, ⟨areaIndex (2,3,4), true, (89779/250000)⟩, ⟨areaIndex (0,8,9), true, (78137/200000)⟩, ⟨areaIndex (0,1,8), true, (376111/1000000)⟩, ⟨areaIndex (0,5,8), true, (605719/1000000)⟩, ⟨areaIndex (0,4,5), true, (92161/250000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 53, [265, 262, 20], ⟨areaIndex (2,4,8), true, (66943/200000)⟩⟩, ⟨.polynomial 77, [49, 263, 31], ⟨areaIndex (2,5,8), true, (263577/500000)⟩⟩, ⟨.polynomial 54, [15, 259, 252], ⟨areaIndex (3,4,5), true, (60727/200000)⟩⟩, ⟨.polynomial 55, [253, 250, 15], ⟨areaIndex (4,5,1), true, (305199/1000000)⟩⟩, ⟨.polynomial 78, [254, 248, 15], ⟨areaIndex (4,5,9), true, (7191/25000)⟩⟩, ⟨.polynomial 79, [11, 278, 63, 10, 237], ⟨areaIndex (0,5,1), true, (109133/1000000)⟩⟩, ⟨.polynomial 56, [7, 271, 34, 272, 237], ⟨areaIndex (2,1,6), true, (2114/15625)⟩⟩, ⟨.polynomial 80, [10, 263, 35, 267, 236], ⟨areaIndex (3,4,6), true, (2114/15625)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (3,4,6), true, (2114/15625)⟩, ⟨areaIndex (2,1,6), true, (2114/15625)⟩, ⟨areaIndex (0,5,1), true, (109133/1000000)⟩, ⟨areaIndex (4,5,9), true, (7191/25000)⟩, ⟨areaIndex (4,5,1), true, (305199/1000000)⟩, ⟨areaIndex (3,4,5), true, (60727/200000)⟩, ⟨areaIndex (2,5,8), true, (263577/500000)⟩, ⟨areaIndex (2,4,8), true, (66943/200000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 81, [276, 63, 8, 114, 238], ⟨areaIndex (3,8,9), true, (30189/250000)⟩⟩, ⟨.polynomial 5, [275, 258, 8, 5, 237], ⟨areaIndex (4,1,8), true, (102627/500000)⟩⟩, ⟨.polynomial 8, [19, 260, 17, 267, 234], ⟨areaIndex (0,5,7), true, (141101/1000000)⟩⟩, ⟨.polynomial 82, [5, 260, 17, 7, 249], ⟨areaIndex (5,1,8), true, (282629/1000000)⟩⟩, ⟨.polynomial 59, [19, 255, 6, 7, 231], ⟨areaIndex (0,5,9), true, (114101/1000000)⟩⟩, ⟨.polynomial 89, [15, 8, 70, 10, 241], ⟨areaIndex (3,5,9), true, (27377/100000)⟩⟩, ⟨.polynomial 60, [50, 257, 277, 9, 233], ⟨areaIndex (2,5,9), true, (38127/200000)⟩⟩, ⟨.polynomial 90, [11, 34, 265, 39, 42], ⟨areaIndex (5,1,7), true, (59769/500000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (5,1,7), true, (59769/500000)⟩, ⟨areaIndex (2,5,9), true, (38127/200000)⟩, ⟨areaIndex (3,5,9), true, (27377/100000)⟩, ⟨areaIndex (0,5,9), true, (114101/1000000)⟩, ⟨areaIndex (5,1,8), true, (282629/1000000)⟩, ⟨areaIndex (0,5,7), true, (141101/1000000)⟩, ⟨areaIndex (4,1,8), true, (102627/500000)⟩, ⟨areaIndex (3,8,9), true, (30189/250000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 83, [266, 39, 11, 35, 43], ⟨areaIndex (5,7,9), true, (51229/500000)⟩⟩, ⟨.polynomial 11, [25, 260, 290, 275, 253], ⟨areaIndex (3,1,9), true, (6729/62500)⟩⟩, ⟨.polynomial 91, [32, 268, 64, 275, 28], ⟨areaIndex (3,4,7), true, (763/6250)⟩⟩, ⟨.polynomial 84, [21, 291, 125, 305, 287, 37, 245], ⟨areaIndex (0,3,6), true, (50409/500000)⟩⟩, ⟨.polynomial 85, [68, 24, 43, 305, 5, 292, 255], ⟨areaIndex (2,6,9), true, (118799/1000000)⟩⟩, ⟨.polynomial 63, [279, 293, 45, 301, 277, 27, 254], ⟨areaIndex (3,5,6), true, (162563/1000000)⟩⟩, ⟨.polynomial 17, [19, 15, 18, 50, 280, 287, 54], ⟨areaIndex (2,5,6), true, (86697/500000)⟩⟩, ⟨.polynomial 92, [312, 1, 288, 32, 309, 20, 253], ⟨areaIndex (0,4,6), true, (26903/200000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (0,4,6), true, (26903/200000)⟩, ⟨areaIndex (2,5,6), true, (86697/500000)⟩, ⟨areaIndex (3,5,6), true, (162563/1000000)⟩, ⟨areaIndex (2,6,9), true, (118799/1000000)⟩, ⟨areaIndex (0,3,6), true, (50409/500000)⟩, ⟨areaIndex (3,4,7), true, (763/6250)⟩, ⟨areaIndex (3,1,9), true, (6729/62500)⟩, ⟨areaIndex (5,7,9), true, (51229/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 19, [31, 6, 19, 32, 11, 284, 55], ⟨areaIndex (0,4,9), true, (66707/250000)⟩⟩, ⟨.polynomial 86, [31, 269, 29, 275, 12, 270, 241], ⟨areaIndex (0,4,7), true, (28769/200000)⟩⟩, ⟨.polynomial 67, [28, 273, 289, 7, 27, 276, 57], ⟨areaIndex (2,4,7), true, (9601/62500)⟩⟩, ⟨.polynomial 22, [30, 11, 293, 284, 28, 277, 59], ⟨areaIndex (2,5,7), true, (83143/500000)⟩⟩, ⟨.polynomial 87, [134, 21, 26, 284, 296, 52, 258], ⟨areaIndex (1,6,8), true, (17047/125000)⟩⟩, ⟨.polynomial 93, [319, 59, 31, 301, 317, 284, 269], ⟨areaIndex (2,6,8), true, (5877/62500)⟩⟩, ⟨.polynomial 69, [10, 48, 8], ⟨areaIndex (0,3,5), true, (102381/200000)⟩⟩, ⟨.polynomial 23, [11, 57, 285], ⟨areaIndex (0,3,9), true, (176813/500000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (0,3,9), true, (176813/500000)⟩, ⟨areaIndex (0,3,5), true, (102381/200000)⟩, ⟨areaIndex (2,6,8), true, (5877/62500)⟩, ⟨areaIndex (1,6,8), true, (17047/125000)⟩, ⟨areaIndex (2,5,7), true, (83143/500000)⟩, ⟨areaIndex (2,4,7), true, (9601/62500)⟩, ⟨areaIndex (0,4,7), true, (28769/200000)⟩, ⟨areaIndex (0,4,9), true, (66707/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 24, [6, 21, 282], ⟨areaIndex (0,4,5), true, (188973/500000)⟩⟩, ⟨.polynomial 25, [9, 305, 53], ⟨areaIndex (0,4,8), true, (37623/100000)⟩⟩, ⟨.polynomial 26, [51, 306, 5], ⟨areaIndex (0,1,8), true, (379607/1000000)⟩⟩, ⟨.polynomial 28, [63, 300, 27], ⟨areaIndex (2,3,4), true, (359997/1000000)⟩⟩, ⟨.polynomial 29, [64, 13, 14], ⟨areaIndex (2,3,5), true, (233829/500000)⟩⟩, ⟨.polynomial 30, [65, 30, 293], ⟨areaIndex (2,3,1), true, (359997/1000000)⟩⟩, ⟨.polynomial 31, [11, 10, 288], ⟨areaIndex (2,4,5), true, (206451/500000)⟩⟩, ⟨.polynomial 32, [20, 296, 289], ⟨areaIndex (3,4,5), true, (3851/12500)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (3,4,5), true, (3851/12500)⟩, ⟨areaIndex (2,4,5), true, (206451/500000)⟩, ⟨areaIndex (2,3,1), true, (359997/1000000)⟩, ⟨areaIndex (2,3,5), true, (233829/500000)⟩, ⟨areaIndex (2,3,4), true, (359997/1000000)⟩, ⟨areaIndex (0,1,8), true, (379607/1000000)⟩, ⟨areaIndex (0,4,8), true, (37623/100000)⟩, ⟨areaIndex (0,4,5), true, (188973/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 33, [290, 287, 24], ⟨areaIndex (4,5,1), true, (152769/500000)⟩⟩, ⟨.polynomial 88, [291, 285, 24], ⟨areaIndex (4,5,9), true, (144229/500000)⟩⟩, ⟨.polynomial 35, [1], ⟨areaIndex (3,4,1), false, (347231/500000)⟩⟩, ⟨.polynomial 36, [3], ⟨areaIndex (3,5,1), false, (8649/12500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [283, 300, 61, 24, 10, 303, 34], ⟨areaIndex (4,6,8), true, (150057/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [284, 301, 62, 25, 51, 151, 33], ⟨areaIndex (5,6,8), true, (8431/31250)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [285, 302, 63, 26, 50, 37, 288], ⟨areaIndex (6,8,9), true, (28253/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [282, 1, 319, 65, 337, 10, 315], ⟨areaIndex (2,3,6), true, (8297/62500)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (2,3,6), true, (8297/62500)⟩, ⟨areaIndex (6,8,9), true, (28253/200000)⟩, ⟨areaIndex (5,6,8), true, (8431/31250)⟩, ⟨areaIndex (4,6,8), true, (150057/1000000)⟩, ⟨areaIndex (3,5,1), false, (8649/12500)⟩, ⟨areaIndex (3,4,1), false, (347231/500000)⟩, ⟨areaIndex (4,5,9), true, (144229/500000)⟩, ⟨areaIndex (4,5,1), true, (152769/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 4,5, true⟩, [283, 2, 320, 66, 286, 224], ⟨areaIndex (4,5,6), false, (245873/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [280, 41, 314, 1, 333, 17, 24], ⟨areaIndex (0,6,9), true, (164689/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, true⟩, [281, 42, 315, 2, 12, 316], ⟨areaIndex (2,1,6), true, (4253/31250)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [282, 43, 316, 3, 314, 309, 10], ⟨areaIndex (5,1,6), true, (5731/20000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [283, 44, 317, 4, 37, 38, 10], ⟨areaIndex (5,6,9), true, (111013/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,4, false⟩, [282, 309, 2, 5, 17, 313], ⟨areaIndex (3,4,6), true, (4253/31250)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [283, 310, 3, 6, 15, 14, 13], ⟨areaIndex (4,5,6), true, (32119/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [284, 311, 4, 7, 28, 36, 302], ⟨areaIndex (4,6,7), true, (53769/500000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (4,6,7), true, (53769/500000)⟩, ⟨areaIndex (4,5,6), true, (32119/100000)⟩, ⟨areaIndex (3,4,6), true, (4253/31250)⟩, ⟨areaIndex (5,6,9), true, (111013/500000)⟩, ⟨areaIndex (5,1,6), true, (5731/20000)⟩, ⟨areaIndex (2,1,6), true, (4253/31250)⟩, ⟨areaIndex (0,6,9), true, (164689/1000000)⟩, ⟨areaIndex (4,5,6), false, (245873/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,7, true⟩, [285, 312, 5, 8, 28, 313, 40], ⟨areaIndex (5,6,7), true, (13583/125000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [284, 12, 27, 322, 345, 24, 63], ⟨areaIndex (0,5,6), true, (254339/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,1, true⟩, [284, 12, 28, 35, 345, 52, 23], ⟨areaIndex (0,1,6), true, (4813/31250)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [283, 309, 316, 40, 28, 26], ⟨areaIndex (0,5,7), true, (71889/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [279, 44, 307, 310, 24, 23, 22], ⟨areaIndex (2,3,7), true, (23587/62500)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 5,1, false⟩, [12, 4, 5, 311, 20, 9], ⟨areaIndex (5,1,7), true, (121709/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 5,9, false⟩, [13, 5, 6, 312, 20, 9], ⟨areaIndex (5,7,9), true, (26433/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,5, false⟩, [280, 0, 307, 313, 291, 48], ⟨areaIndex (2,5,7), false, (392743/1000000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (2,5,7), false, (392743/1000000)⟩, ⟨areaIndex (5,7,9), true, (26433/250000)⟩, ⟨areaIndex (5,1,7), true, (121709/1000000)⟩, ⟨areaIndex (2,3,7), true, (23587/62500)⟩, ⟨areaIndex (0,5,7), true, (71889/500000)⟩, ⟨areaIndex (0,1,6), true, (4813/31250)⟩, ⟨areaIndex (0,5,6), true, (254339/1000000)⟩, ⟨areaIndex (5,6,7), true, (13583/125000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 43, [44, 6, 42], ⟨areaIndex (0,3,5), true, (12943/25000)⟩⟩, ⟨.polynomial 44, [45, 6, 321], ⟨areaIndex (0,3,1), true, (173917/500000)⟩⟩, ⟨.polynomial 46, [40, 6, 316], ⟨areaIndex (0,4,5), true, (380623/1000000)⟩⟩, ⟨.polynomial 47, [43, 339, 22], ⟨areaIndex (0,4,8), true, (94393/250000)⟩⟩, ⟨.polynomial 48, [10, 340, 22], ⟨areaIndex (0,5,8), true, (617131/1000000)⟩⟩, ⟨.polynomial 49, [10, 341, 40], ⟨areaIndex (0,1,8), true, (11981/31250)⟩⟩, ⟨.polynomial 50, [342, 20, 23], ⟨areaIndex (0,8,9), true, (199477/500000)⟩⟩, ⟨.polynomial 0, [23, 336, 17], ⟨areaIndex (2,3,4), true, (45231/125000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (2,3,4), true, (45231/125000)⟩, ⟨areaIndex (0,8,9), true, (199477/500000)⟩, ⟨areaIndex (0,1,8), true, (11981/31250)⟩, ⟨areaIndex (0,5,8), true, (617131/1000000)⟩, ⟨areaIndex (0,4,8), true, (94393/250000)⟩, ⟨areaIndex (0,4,5), true, (380623/1000000)⟩, ⟨areaIndex (0,3,1), true, (173917/500000)⟩, ⟨areaIndex (0,3,5), true, (12943/25000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 51, [24, 49, 50], ⟨areaIndex (2,3,5), true, (468709/1000000)⟩⟩, ⟨.polynomial 52, [25, 22, 329], ⟨areaIndex (2,3,1), true, (45231/125000)⟩⟩, ⟨.polynomial 76, [26, 53, 328], ⟨areaIndex (2,3,9), true, (344551/1000000)⟩⟩, ⟨.polynomial 53, [340, 45, 30], ⟨areaIndex (2,4,8), true, (337089/1000000)⟩⟩, ⟨.polynomial 77, [53, 46, 30], ⟨areaIndex (2,5,8), true, (268609/500000)⟩⟩, ⟨.polynomial 55, [327, 324, 15], ⟨areaIndex (4,5,1), true, (307709/1000000)⟩⟩, ⟨.polynomial 78, [328, 322, 15], ⟨areaIndex (4,5,9), true, (72933/250000)⟩⟩, ⟨.polynomial 79, [10, 352, 66, 9, 311], ⟨areaIndex (0,5,1), true, (115389/1000000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (0,5,1), true, (115389/1000000)⟩, ⟨areaIndex (4,5,9), true, (72933/250000)⟩, ⟨areaIndex (4,5,1), true, (307709/1000000)⟩, ⟨areaIndex (2,5,8), true, (268609/500000)⟩, ⟨areaIndex (2,4,8), true, (337089/1000000)⟩, ⟨areaIndex (2,3,9), true, (344551/1000000)⟩, ⟨areaIndex (2,3,1), true, (45231/125000)⟩, ⟨areaIndex (2,3,5), true, (468709/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 56, [6, 345, 32, 346, 311], ⟨areaIndex (2,1,6), true, (136357/1000000)⟩⟩, ⟨.polynomial 81, [349, 67, 6, 187, 311], ⟨areaIndex (3,8,9), true, (7833/62500)⟩⟩, ⟨.polynomial 5, [348, 331, 6, 4, 310], ⟨areaIndex (4,1,8), true, (20753/100000)⟩⟩, ⟨.polynomial 8, [18, 333, 16, 340, 307], ⟨areaIndex (0,5,7), true, (2903/20000)⟩⟩, ⟨.polynomial 82, [4, 333, 15, 6, 322], ⟨areaIndex (5,1,8), true, (58153/200000)⟩⟩, ⟨.polynomial 59, [18, 328, 5, 6, 304], ⟨areaIndex (0,5,9), true, (119983/1000000)⟩⟩, ⟨.polynomial 94, [17, 7, 0, 335, 324], ⟨areaIndex (5,8,9), true, (138547/500000)⟩⟩, ⟨.polynomial 89, [14, 8, 72, 47, 315], ⟨areaIndex (3,5,9), true, (283287/1000000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (3,5,9), true, (283287/1000000)⟩, ⟨areaIndex (5,8,9), true, (138547/500000)⟩, ⟨areaIndex (0,5,9), true, (119983/1000000)⟩, ⟨areaIndex (5,1,8), true, (58153/200000)⟩, ⟨areaIndex (0,5,7), true, (2903/20000)⟩, ⟨areaIndex (4,1,8), true, (20753/100000)⟩, ⟨areaIndex (3,8,9), true, (7833/62500)⟩, ⟨areaIndex (2,1,6), true, (136357/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 60, [49, 331, 351, 9, 307], ⟨areaIndex (2,5,9), true, (48511/250000)⟩⟩, ⟨.polynomial 90, [11, 32, 339, 37, 40], ⟨areaIndex (5,1,7), true, (122189/1000000)⟩⟩, ⟨.polynomial 83, [340, 37, 11, 33, 41], ⟨areaIndex (5,7,9), true, (21291/200000)⟩⟩, ⟨.polynomial 11, [25, 334, 364, 349, 327], ⟨areaIndex (3,1,9), true, (108819/1000000)⟩⟩, ⟨.polynomial 91, [31, 342, 65, 349, 28], ⟨areaIndex (3,4,7), true, (6287/50000)⟩⟩, ⟨.polynomial 95, [366, 6, 22, 336, 327], ⟨areaIndex (1,8,9), true, (47631/500000)⟩⟩, ⟨.polynomial 84, [21, 366, 200, 380, 362, 36, 320], ⟨areaIndex (0,3,6), true, (25569/250000)⟩⟩, ⟨.polynomial 85, [72, 24, 42, 380, 6, 367, 330], ⟨areaIndex (2,6,9), true, (12307/100000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (2,6,9), true, (12307/100000)⟩, ⟨areaIndex (0,3,6), true, (25569/250000)⟩, ⟨areaIndex (1,8,9), true, (47631/500000)⟩, ⟨areaIndex (3,4,7), true, (6287/50000)⟩, ⟨areaIndex (3,1,9), true, (108819/1000000)⟩, ⟨areaIndex (5,7,9), true, (21291/200000)⟩, ⟨areaIndex (5,1,7), true, (122189/1000000)⟩, ⟨areaIndex (2,5,9), true, (48511/250000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 96, [56, 368, 41, 376, 74, 28, 331], ⟨areaIndex (3,4,6), true, (34199/250000)⟩⟩, ⟨.polynomial 63, [355, 369, 45, 377, 353, 28, 330], ⟨areaIndex (3,5,6), true, (16403/100000)⟩⟩, ⟨.polynomial 17, [58, 17, 20, 50, 356, 363, 55], ⟨areaIndex (2,5,6), true, (44037/250000)⟩⟩, ⟨.polynomial 92, [388, 1, 364, 34, 385, 59, 329], ⟨areaIndex (0,4,6), true, (136993/1000000)⟩⟩, ⟨.polynomial 19, [33, 8, 21, 34, 14, 360, 56], ⟨areaIndex (0,4,9), true, (280113/1000000)⟩⟩, ⟨.polynomial 86, [32, 345, 30, 351, 15, 346, 317], ⟨areaIndex (0,4,7), true, (36789/250000)⟩⟩, ⟨.polynomial 67, [29, 349, 365, 9, 28, 352, 58], ⟨areaIndex (2,4,7), true, (157287/1000000)⟩⟩, ⟨.polynomial 22, [31, 13, 369, 360, 29, 353, 60], ⟨areaIndex (2,5,7), true, (528/3125)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (2,5,7), true, (528/3125)⟩, ⟨areaIndex (2,4,7), true, (157287/1000000)⟩, ⟨areaIndex (0,4,7), true, (36789/250000)⟩, ⟨areaIndex (0,4,9), true, (280113/1000000)⟩, ⟨areaIndex (0,4,6), true, (136993/1000000)⟩, ⟨areaIndex (2,5,6), true, (44037/250000)⟩, ⟨areaIndex (3,5,6), true, (16403/100000)⟩, ⟨areaIndex (3,4,6), true, (34199/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 87, [210, 23, 27, 360, 372, 52, 334], ⟨areaIndex (1,6,8), true, (137959/1000000)⟩⟩, ⟨.polynomial 93, [395, 59, 32, 377, 393, 360, 345], ⟨areaIndex (2,6,8), true, (47703/500000)⟩⟩, ⟨.polynomial 69, [11, 48, 8], ⟨areaIndex (0,3,5), true, (104129/200000)⟩⟩, ⟨.polynomial 70, [12, 48, 363], ⟨areaIndex (0,3,1), true, (87323/250000)⟩⟩, ⟨.polynomial 23, [13, 58, 362], ⟨areaIndex (0,3,9), true, (71993/200000)⟩⟩, ⟨.polynomial 24, [7, 25, 359], ⟨areaIndex (0,4,5), true, (192653/500000)⟩⟩, ⟨.polynomial 25, [10, 382, 65], ⟨areaIndex (0,4,8), true, (7601/20000)⟩⟩, ⟨.polynomial 28, [63, 376, 14], ⟨areaIndex (2,3,4), true, (90637/250000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (2,3,4), true, (90637/250000)⟩, ⟨areaIndex (0,4,8), true, (7601/20000)⟩, ⟨areaIndex (0,4,5), true, (192653/500000)⟩, ⟨areaIndex (0,3,9), true, (71993/200000)⟩, ⟨areaIndex (0,3,1), true, (87323/250000)⟩, ⟨areaIndex (0,3,5), true, (104129/200000)⟩, ⟨areaIndex (2,6,8), true, (47703/500000)⟩, ⟨areaIndex (1,6,8), true, (137959/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 29, [64, 13, 14], ⟨areaIndex (2,3,5), true, (47293/100000)⟩⟩, ⟨.polynomial 31, [10, 9, 363], ⟨areaIndex (2,4,5), true, (419247/1000000)⟩⟩, ⟨.polynomial 32, [21, 371, 364], ⟨areaIndex (3,4,5), true, (15587/50000)⟩⟩, ⟨.polynomial 33, [365, 362, 25], ⟨areaIndex (4,5,1), true, (308189/1000000)⟩⟩, ⟨.polynomial 88, [366, 360, 25], ⟨areaIndex (4,5,9), true, (58491/200000)⟩⟩, ⟨.polynomial 75, [5], ⟨areaIndex (2,3,1), true, (90637/250000)⟩⟩, ⟨.polynomial 35, [2], ⟨areaIndex (3,4,1), false, (691811/1000000)⟩⟩, ⟨.polynomial 36, [4], ⟨areaIndex (3,5,1), false, (34413/50000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (3,5,1), false, (34413/50000)⟩, ⟨areaIndex (3,4,1), false, (691811/1000000)⟩, ⟨areaIndex (2,3,1), true, (90637/250000)⟩, ⟨areaIndex (4,5,9), true, (58491/200000)⟩, ⟨areaIndex (4,5,1), true, (308189/1000000)⟩, ⟨areaIndex (3,4,5), true, (15587/50000)⟩, ⟨areaIndex (2,4,5), true, (419247/1000000)⟩, ⟨areaIndex (2,3,5), true, (47293/100000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [359, 376, 61, 25, 9, 379, 37], ⟨areaIndex (4,6,8), true, (37799/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [360, 377, 62, 26, 52, 227, 36], ⟨areaIndex (5,6,8), true, (272843/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [361, 378, 63, 27, 51, 40, 28], ⟨areaIndex (6,8,9), true, (145071/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [358, 1, 395, 65, 413, 10, 391], ⟨areaIndex (2,3,6), true, (2083/15625)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 4,5, true⟩, [359, 2, 396, 66, 362, 300], ⟨areaIndex (4,5,6), false, (24441/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [356, 28, 390, 1, 409, 16, 24], ⟨areaIndex (0,6,9), true, (168413/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, true⟩, [357, 29, 391, 2, 8, 392], ⟨areaIndex (2,1,6), true, (27363/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [358, 30, 392, 3, 390, 385, 11], ⟨areaIndex (5,1,6), true, (287131/1000000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (5,1,6), true, (287131/1000000)⟩, ⟨areaIndex (2,1,6), true, (27363/200000)⟩, ⟨areaIndex (0,6,9), true, (168413/1000000)⟩, ⟨areaIndex (4,5,6), false, (24441/50000)⟩, ⟨areaIndex (2,3,6), true, (2083/15625)⟩, ⟨areaIndex (6,8,9), true, (145071/1000000)⟩, ⟨areaIndex (5,6,8), true, (272843/1000000)⟩, ⟨areaIndex (4,6,8), true, (37799/250000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [359, 31, 393, 4, 39, 40, 11], ⟨areaIndex (5,6,9), true, (226497/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [359, 31, 30, 5, 416, 21, 49], ⟨areaIndex (0,1,6), true, (78459/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,4, false⟩, [359, 386, 3, 6, 18, 390], ⟨areaIndex (3,4,6), true, (27363/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [360, 387, 4, 7, 17, 16, 15], ⟨areaIndex (4,5,6), true, (162287/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [361, 388, 5, 8, 29, 39, 379], ⟨areaIndex (4,6,7), true, (21769/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,7, true⟩, [362, 389, 6, 9, 29, 390, 43], ⟨areaIndex (5,6,7), true, (109599/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [361, 13, 28, 399, 422, 24, 65], ⟨areaIndex (0,5,6), true, (257463/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [359, 385, 392, 42, 28, 25], ⟨areaIndex (0,5,7), true, (146379/1000000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (0,5,7), true, (146379/1000000)⟩, ⟨areaIndex (0,5,6), true, (257463/1000000)⟩, ⟨areaIndex (5,6,7), true, (109599/1000000)⟩, ⟨areaIndex (4,6,7), true, (21769/200000)⟩, ⟨areaIndex (4,5,6), true, (162287/500000)⟩, ⟨areaIndex (3,4,6), true, (27363/200000)⟩, ⟨areaIndex (0,1,6), true, (78459/500000)⟩, ⟨areaIndex (5,6,9), true, (226497/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [355, 46, 383, 386, 24, 23, 18], ⟨areaIndex (2,3,7), true, (380383/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 5,1, false⟩, [12, 3, 4, 387, 21, 9], ⟨areaIndex (5,1,7), true, (123727/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 5,9, false⟩, [13, 4, 5, 388, 21, 9], ⟨areaIndex (5,7,9), true, (108663/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,5, false⟩, [356, 0, 383, 389, 367, 50], ⟨areaIndex (2,5,7), false, (196049/500000)⟩⟩, ⟨.polynomial 43, [45, 5, 42], ⟨areaIndex (0,3,5), true, (523769/1000000)⟩⟩, ⟨.polynomial 44, [46, 11, 397], ⟨areaIndex (0,3,1), true, (176097/500000)⟩⟩, ⟨.polynomial 46, [40, 6, 392], ⟨areaIndex (0,4,5), true, (77307/200000)⟩⟩, ⟨.polynomial 47, [43, 415, 22], ⟨areaIndex (0,4,8), true, (381189/1000000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (0,4,8), true, (381189/1000000)⟩, ⟨areaIndex (0,4,5), true, (77307/200000)⟩, ⟨areaIndex (0,3,1), true, (176097/500000)⟩, ⟨areaIndex (0,3,5), true, (523769/1000000)⟩, ⟨areaIndex (2,5,7), false, (196049/500000)⟩, ⟨areaIndex (5,7,9), true, (108663/1000000)⟩, ⟨areaIndex (5,1,7), true, (123727/1000000)⟩, ⟨areaIndex (2,3,7), true, (380383/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 48, [9, 416, 22], ⟨areaIndex (0,5,8), true, (311653/500000)⟩⟩, ⟨.polynomial 49, [15, 417, 40], ⟨areaIndex (0,1,8), true, (387877/1000000)⟩⟩, ⟨.polynomial 50, [418, 20, 23], ⟨areaIndex (0,8,9), true, (101621/250000)⟩⟩, ⟨.polynomial 0, [23, 412, 16], ⟨areaIndex (2,3,4), true, (363127/1000000)⟩⟩, ⟨.polynomial 51, [24, 49, 50], ⟨areaIndex (2,3,5), true, (47349/100000)⟩⟩, ⟨.polynomial 52, [25, 22, 405], ⟨areaIndex (2,3,1), true, (363127/1000000)⟩⟩, ⟨.polynomial 76, [26, 54, 404], ⟨areaIndex (2,3,9), true, (174691/500000)⟩⟩, ⟨.polynomial 53, [416, 45, 30], ⟨areaIndex (2,4,8), true, (169801/500000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (2,4,8), true, (169801/500000)⟩, ⟨areaIndex (2,3,9), true, (174691/500000)⟩, ⟨areaIndex (2,3,1), true, (363127/1000000)⟩, ⟨areaIndex (2,3,5), true, (47349/100000)⟩, ⟨areaIndex (2,3,4), true, (363127/1000000)⟩, ⟨areaIndex (0,8,9), true, (101621/250000)⟩, ⟨areaIndex (0,1,8), true, (387877/1000000)⟩, ⟨areaIndex (0,5,8), true, (311653/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 77, [53, 46, 30], ⟨areaIndex (2,5,8), true, (544397/1000000)⟩⟩, ⟨.polynomial 55, [403, 400, 15], ⟨areaIndex (4,5,1), true, (309727/1000000)⟩⟩, ⟨.polynomial 78, [404, 398, 15], ⟨areaIndex (4,5,9), true, (294663/1000000)⟩⟩, ⟨.polynomial 79, [10, 428, 69, 9, 387], ⟨areaIndex (0,5,1), true, (119231/1000000)⟩⟩, ⟨.polynomial 56, [6, 421, 32, 422, 387], ⟨areaIndex (2,1,6), true, (136897/1000000)⟩⟩, ⟨.polynomial 81, [425, 69, 6, 263, 387], ⟨areaIndex (3,8,9), true, (127787/1000000)⟩⟩, ⟨.polynomial 5, [424, 407, 6, 4, 386], ⟨areaIndex (4,1,8), true, (52411/250000)⟩⟩, ⟨.polynomial 8, [18, 409, 16, 416, 383], ⟨areaIndex (0,5,7), true, (73541/500000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (0,5,7), true, (73541/500000)⟩, ⟨areaIndex (4,1,8), true, (52411/250000)⟩, ⟨areaIndex (3,8,9), true, (127787/1000000)⟩, ⟨areaIndex (2,1,6), true, (136897/1000000)⟩, ⟨areaIndex (0,5,1), true, (119231/1000000)⟩, ⟨areaIndex (4,5,9), true, (294663/1000000)⟩, ⟨areaIndex (4,5,1), true, (309727/1000000)⟩, ⟨areaIndex (2,5,8), true, (544397/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 82, [4, 409, 15, 6, 398], ⟨areaIndex (5,1,8), true, (295859/1000000)⟩⟩, ⟨.polynomial 59, [18, 404, 5, 6, 380], ⟨areaIndex (0,5,9), true, (123493/1000000)⟩⟩, ⟨.polynomial 94, [17, 7, 0, 411, 400], ⟨areaIndex (5,8,9), true, (141413/500000)⟩⟩, ⟨.polynomial 89, [14, 8, 74, 48, 391], ⟨areaIndex (3,5,9), true, (289871/1000000)⟩⟩, ⟨.polynomial 60, [50, 407, 427, 9, 383], ⟨areaIndex (2,5,9), true, (49087/250000)⟩⟩, ⟨.polynomial 90, [11, 31, 415, 37, 40], ⟨areaIndex (5,1,7), true, (15509/125000)⟩⟩, ⟨.polynomial 83, [416, 37, 11, 32, 41], ⟨areaIndex (5,7,9), true, (54579/500000)⟩⟩, ⟨.polynomial 11, [25, 410, 440, 425, 403], ⟨areaIndex (3,1,9), true, (109433/1000000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (3,1,9), true, (109433/1000000)⟩, ⟨areaIndex (5,7,9), true, (54579/500000)⟩, ⟨areaIndex (5,1,7), true, (15509/125000)⟩, ⟨areaIndex (2,5,9), true, (49087/250000)⟩, ⟨areaIndex (3,5,9), true, (289871/1000000)⟩, ⟨areaIndex (5,8,9), true, (141413/500000)⟩, ⟨areaIndex (0,5,9), true, (123493/1000000)⟩, ⟨areaIndex (5,1,8), true, (295859/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 91, [31, 418, 65, 425, 28], ⟨areaIndex (3,4,7), true, (127527/1000000)⟩⟩, ⟨.polynomial 95, [442, 6, 22, 412, 403], ⟨areaIndex (1,8,9), true, (97131/1000000)⟩⟩, ⟨.polynomial 84, [21, 442, 276, 456, 438, 35, 396], ⟨areaIndex (0,3,6), true, (6447/62500)⟩⟩, ⟨.polynomial 85, [72, 24, 42, 456, 6, 443, 406], ⟨areaIndex (2,6,9), true, (31639/250000)⟩⟩, ⟨.polynomial 96, [57, 444, 40, 452, 74, 28, 407], ⟨areaIndex (3,4,6), true, (34713/250000)⟩⟩, ⟨.polynomial 63, [431, 445, 45, 453, 429, 28, 406], ⟨areaIndex (3,5,6), true, (32973/200000)⟩⟩, ⟨.polynomial 17, [59, 17, 20, 50, 432, 439, 55], ⟨areaIndex (2,5,6), true, (89213/500000)⟩⟩, ⟨.polynomial 92, [464, 1, 440, 34, 461, 60, 405], ⟨areaIndex (0,4,6), true, (13837/100000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (0,4,6), true, (13837/100000)⟩, ⟨areaIndex (2,5,6), true, (89213/500000)⟩, ⟨areaIndex (3,5,6), true, (32973/200000)⟩, ⟨areaIndex (3,4,6), true, (34713/250000)⟩, ⟨areaIndex (2,6,9), true, (31639/250000)⟩, ⟨areaIndex (0,3,6), true, (6447/62500)⟩, ⟨areaIndex (1,8,9), true, (97131/1000000)⟩, ⟨areaIndex (3,4,7), true, (127527/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 19, [33, 8, 21, 34, 14, 436, 56], ⟨areaIndex (0,4,9), true, (57679/200000)⟩⟩, ⟨.polynomial 86, [32, 421, 30, 427, 15, 422, 393], ⟨areaIndex (0,4,7), true, (74693/500000)⟩⟩, ⟨.polynomial 67, [29, 425, 441, 9, 28, 428, 58], ⟨areaIndex (2,4,7), true, (79797/500000)⟩⟩, ⟨.polynomial 22, [31, 13, 445, 436, 29, 429, 60], ⟨areaIndex (2,5,7), true, (85497/500000)⟩⟩, ⟨.polynomial 87, [286, 23, 27, 436, 448, 52, 410], ⟨areaIndex (1,6,8), true, (139061/1000000)⟩⟩, ⟨.polynomial 93, [471, 59, 32, 453, 469, 436, 421], ⟨areaIndex (2,6,8), true, (96237/1000000)⟩⟩, ⟨.polynomial 97, [11, 6, 9], ⟨areaIndex (0,3,4), true, (190187/500000)⟩⟩, ⟨.polynomial 69, [12, 48, 9], ⟨areaIndex (0,3,5), true, (13137/25000)⟩⟩]
def state49 : List Endpoint := [⟨areaIndex (0,3,5), true, (13137/25000)⟩, ⟨areaIndex (0,3,4), true, (190187/500000)⟩, ⟨areaIndex (2,6,8), true, (96237/1000000)⟩, ⟨areaIndex (1,6,8), true, (139061/1000000)⟩, ⟨areaIndex (2,5,7), true, (85497/500000)⟩, ⟨areaIndex (2,4,7), true, (79797/500000)⟩, ⟨areaIndex (0,4,7), true, (74693/500000)⟩, ⟨areaIndex (0,4,9), true, (57679/200000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 70, [13, 54, 440], ⟨areaIndex (0,3,1), true, (35307/100000)⟩⟩, ⟨.polynomial 23, [14, 59, 439], ⟨areaIndex (0,3,9), true, (72913/200000)⟩⟩, ⟨.polynomial 24, [8, 26, 436], ⟨areaIndex (0,4,5), true, (97367/250000)⟩⟩, ⟨.polynomial 25, [11, 459, 66], ⟨areaIndex (0,4,8), true, (191283/500000)⟩⟩, ⟨.polynomial 28, [64, 453, 15], ⟨areaIndex (2,3,4), true, (91291/250000)⟩⟩, ⟨.polynomial 29, [65, 14, 15], ⟨areaIndex (2,3,5), true, (476603/1000000)⟩⟩, ⟨.polynomial 31, [11, 10, 440], ⟨areaIndex (2,4,5), true, (105897/250000)⟩⟩, ⟨.polynomial 32, [22, 448, 441], ⟨areaIndex (3,4,5), true, (313527/1000000)⟩⟩]
def state50 : List Endpoint := [⟨areaIndex (3,4,5), true, (313527/1000000)⟩, ⟨areaIndex (2,4,5), true, (105897/250000)⟩, ⟨areaIndex (2,3,5), true, (476603/1000000)⟩, ⟨areaIndex (2,3,4), true, (91291/250000)⟩, ⟨areaIndex (0,4,8), true, (191283/500000)⟩, ⟨areaIndex (0,4,5), true, (97367/250000)⟩, ⟨areaIndex (0,3,9), true, (72913/200000)⟩, ⟨areaIndex (0,3,1), true, (35307/100000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 33, [442, 439, 26], ⟨areaIndex (4,5,1), true, (38759/125000)⟩⟩, ⟨.polynomial 88, [443, 437, 26], ⟨areaIndex (4,5,9), true, (147579/500000)⟩⟩, ⟨.polynomial 75, [5], ⟨areaIndex (2,3,1), true, (91291/250000)⟩⟩, ⟨.polynomial 35, [2], ⟨areaIndex (3,4,1), false, (86241/125000)⟩⟩, ⟨.polynomial 36, [4], ⟨areaIndex (3,5,1), false, (686473/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [436, 453, 67, 26, 9, 456, 38], ⟨areaIndex (4,6,8), true, (152033/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [437, 454, 68, 27, 53, 304, 37], ⟨areaIndex (5,6,8), true, (27463/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [438, 455, 69, 28, 52, 41, 29], ⟨areaIndex (6,8,9), true, (148011/1000000)⟩⟩]
def state51 : List Endpoint := [⟨areaIndex (6,8,9), true, (148011/1000000)⟩, ⟨areaIndex (5,6,8), true, (27463/100000)⟩, ⟨areaIndex (4,6,8), true, (152033/1000000)⟩, ⟨areaIndex (3,5,1), false, (686473/1000000)⟩, ⟨areaIndex (3,4,1), false, (86241/125000)⟩, ⟨areaIndex (2,3,1), true, (91291/250000)⟩, ⟨areaIndex (4,5,9), true, (147579/500000)⟩, ⟨areaIndex (4,5,1), true, (38759/125000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [435, 1, 472, 65, 490, 10, 468], ⟨areaIndex (2,3,6), true, (66851/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 4,5, true⟩, [436, 2, 473, 66, 439, 377], ⟨areaIndex (4,5,6), false, (30453/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [433, 29, 467, 1, 486, 16, 25], ⟨areaIndex (0,6,9), true, (3417/20000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, true⟩, [434, 30, 468, 2, 8, 469], ⟨areaIndex (2,1,6), true, (27487/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [435, 31, 469, 3, 467, 462, 11], ⟨areaIndex (5,1,6), true, (287547/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [436, 32, 470, 4, 40, 41, 11], ⟨areaIndex (5,6,9), true, (229543/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [436, 32, 31, 5, 493, 21, 50], ⟨areaIndex (0,1,6), true, (159283/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [436, 463, 3, 6, 16, 15, 14], ⟨areaIndex (4,5,6), true, (326787/1000000)⟩⟩]
def state52 : List Endpoint := [⟨areaIndex (4,5,6), true, (326787/1000000)⟩, ⟨areaIndex (0,1,6), true, (159283/1000000)⟩, ⟨areaIndex (5,6,9), true, (229543/1000000)⟩, ⟨areaIndex (5,1,6), true, (287547/1000000)⟩, ⟨areaIndex (2,1,6), true, (27487/200000)⟩, ⟨areaIndex (0,6,9), true, (3417/20000)⟩, ⟨areaIndex (4,5,6), false, (30453/62500)⟩, ⟨areaIndex (2,3,6), true, (66851/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [437, 464, 4, 7, 29, 39, 455], ⟨areaIndex (4,6,7), true, (109573/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,7, true⟩, [438, 465, 5, 8, 29, 466, 43], ⟨areaIndex (5,6,7), true, (27571/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [437, 12, 28, 475, 498, 23, 65], ⟨areaIndex (0,5,6), true, (259223/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [435, 461, 468, 42, 27, 24], ⟨areaIndex (0,5,7), true, (147833/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [431, 46, 459, 462, 23, 22, 17], ⟨areaIndex (2,3,7), true, (383169/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 5,1, false⟩, [11, 3, 4, 463, 20, 8], ⟨areaIndex (5,1,7), true, (25013/200000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 5,9, false⟩, [12, 4, 5, 464, 20, 8], ⟨areaIndex (5,7,9), true, (55309/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,5, false⟩, [432, 0, 459, 465, 443, 50], ⟨areaIndex (2,5,7), false, (195831/500000)⟩⟩]
def state53 : List Endpoint := [⟨areaIndex (2,5,7), false, (195831/500000)⟩, ⟨areaIndex (5,7,9), true, (55309/500000)⟩, ⟨areaIndex (5,1,7), true, (25013/200000)⟩, ⟨areaIndex (2,3,7), true, (383169/1000000)⟩, ⟨areaIndex (0,5,7), true, (147833/1000000)⟩, ⟨areaIndex (0,5,6), true, (259223/1000000)⟩, ⟨areaIndex (5,6,7), true, (27571/250000)⟩, ⟨areaIndex (4,6,7), true, (109573/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 43, [45, 5, 42], ⟨areaIndex (0,3,5), true, (13181/25000)⟩⟩, ⟨.polynomial 44, [46, 10, 473], ⟨areaIndex (0,3,1), true, (71087/200000)⟩⟩, ⟨.polynomial 46, [40, 6, 468], ⟨areaIndex (0,4,5), true, (390219/1000000)⟩⟩, ⟨.polynomial 47, [43, 491, 21], ⟨areaIndex (0,4,8), true, (383403/1000000)⟩⟩, ⟨.polynomial 48, [9, 492, 21], ⟨areaIndex (0,5,8), true, (626853/1000000)⟩⟩, ⟨.polynomial 49, [14, 493, 40], ⟨areaIndex (0,1,8), true, (24459/62500)⟩⟩, ⟨.polynomial 50, [494, 19, 22], ⟨areaIndex (0,8,9), true, (411861/1000000)⟩⟩, ⟨.polynomial 0, [22, 488, 50], ⟨areaIndex (2,3,4), true, (182777/500000)⟩⟩]
def state54 : List Endpoint := [⟨areaIndex (2,3,4), true, (182777/500000)⟩, ⟨areaIndex (0,8,9), true, (411861/1000000)⟩, ⟨areaIndex (0,1,8), true, (24459/62500)⟩, ⟨areaIndex (0,5,8), true, (626853/1000000)⟩, ⟨areaIndex (0,4,8), true, (383403/1000000)⟩, ⟨areaIndex (0,4,5), true, (390219/1000000)⟩, ⟨areaIndex (0,3,1), true, (71087/200000)⟩, ⟨areaIndex (0,3,5), true, (13181/25000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 51, [23, 49, 50], ⟨areaIndex (2,3,5), true, (476993/1000000)⟩⟩, ⟨.polynomial 76, [24, 53, 479], ⟨areaIndex (2,3,9), true, (176629/500000)⟩⟩, ⟨.polynomial 53, [491, 44, 28], ⟨areaIndex (2,4,8), true, (34127/100000)⟩⟩, ⟨.polynomial 77, [52, 45, 28], ⟨areaIndex (2,5,8), true, (549293/1000000)⟩⟩, ⟨.polynomial 55, [478, 475, 14], ⟨areaIndex (4,5,1), true, (62213/200000)⟩⟩, ⟨.polynomial 78, [479, 473, 14], ⟨areaIndex (4,5,9), true, (148309/500000)⟩⟩, ⟨.polynomial 79, [9, 503, 68, 8, 462], ⟨areaIndex (0,5,1), true, (2433/20000)⟩⟩, ⟨.polynomial 81, [499, 67, 5, 337, 461], ⟨areaIndex (3,8,9), true, (129629/1000000)⟩⟩]
def state55 : List Endpoint := [⟨areaIndex (3,8,9), true, (129629/1000000)⟩, ⟨areaIndex (0,5,1), true, (2433/20000)⟩, ⟨areaIndex (4,5,9), true, (148309/500000)⟩, ⟨areaIndex (4,5,1), true, (62213/200000)⟩, ⟨areaIndex (2,5,8), true, (549293/1000000)⟩, ⟨areaIndex (2,4,8), true, (34127/100000)⟩, ⟨areaIndex (2,3,9), true, (176629/500000)⟩, ⟨areaIndex (2,3,5), true, (476993/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 5, [498, 481, 5, 3, 460], ⟨areaIndex (4,1,8), true, (42211/200000)⟩⟩, ⟨.polynomial 82, [2, 482, 12, 4, 471], ⟨areaIndex (5,1,8), true, (298993/1000000)⟩⟩, ⟨.polynomial 59, [15, 477, 3, 4, 453], ⟨areaIndex (0,5,9), true, (6287/50000)⟩⟩, ⟨.polynomial 94, [14, 5, 0, 484, 473], ⟨areaIndex (5,8,9), true, (286419/1000000)⟩⟩, ⟨.polynomial 89, [11, 6, 71, 44, 464], ⟨areaIndex (3,5,9), true, (73567/250000)⟩⟩, ⟨.polynomial 60, [46, 480, 500, 7, 456], ⟨areaIndex (2,5,9), true, (197903/1000000)⟩⟩, ⟨.polynomial 90, [9, 28, 488, 33, 36], ⟨areaIndex (5,1,7), true, (12529/100000)⟩⟩, ⟨.polynomial 83, [489, 33, 9, 29, 37], ⟨areaIndex (5,7,9), true, (110949/1000000)⟩⟩]
def state56 : List Endpoint := [⟨areaIndex (5,7,9), true, (110949/1000000)⟩, ⟨areaIndex (5,1,7), true, (12529/100000)⟩, ⟨areaIndex (2,5,9), true, (197903/1000000)⟩, ⟨areaIndex (3,5,9), true, (73567/250000)⟩, ⟨areaIndex (5,8,9), true, (286419/1000000)⟩, ⟨areaIndex (0,5,9), true, (6287/50000)⟩, ⟨areaIndex (5,1,8), true, (298993/1000000)⟩, ⟨areaIndex (4,1,8), true, (42211/200000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 10, [22, 11, 9, 500, 43], ⟨areaIndex (0,4,1), true, (236271/1000000)⟩⟩, ⟨.polynomial 11, [23, 484, 514, 499, 477], ⟨areaIndex (3,1,9), true, (10989/100000)⟩⟩, ⟨.polynomial 91, [29, 492, 63, 499, 26], ⟨areaIndex (3,4,7), true, (64439/500000)⟩⟩, ⟨.polynomial 95, [516, 7, 20, 486, 477], ⟨areaIndex (1,8,9), true, (19679/200000)⟩⟩, ⟨.polynomial 84, [19, 516, 350, 530, 512, 33, 470], ⟨areaIndex (0,3,6), true, (20747/200000)⟩⟩, ⟨.polynomial 85, [70, 22, 39, 530, 7, 517, 480], ⟨areaIndex (2,6,9), true, (25839/200000)⟩⟩, ⟨.polynomial 96, [54, 518, 38, 526, 72, 26, 481], ⟨areaIndex (3,4,6), true, (17507/125000)⟩⟩, ⟨.polynomial 63, [505, 519, 42, 527, 503, 26, 480], ⟨areaIndex (3,5,6), true, (82677/500000)⟩⟩]
def state57 : List Endpoint := [⟨areaIndex (3,5,6), true, (82677/500000)⟩, ⟨areaIndex (3,4,6), true, (17507/125000)⟩, ⟨areaIndex (2,6,9), true, (25839/200000)⟩, ⟨areaIndex (0,3,6), true, (20747/200000)⟩, ⟨areaIndex (1,8,9), true, (19679/200000)⟩, ⟨areaIndex (3,4,7), true, (64439/500000)⟩, ⟨areaIndex (3,1,9), true, (10989/100000)⟩, ⟨areaIndex (0,4,1), true, (236271/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 17, [56, 44, 19, 47, 506, 513, 52], ⟨areaIndex (2,5,6), true, (179947/1000000)⟩⟩, ⟨.polynomial 92, [538, 1, 514, 32, 535, 57, 479], ⟨areaIndex (0,4,6), true, (34781/250000)⟩⟩, ⟨.polynomial 19, [31, 8, 20, 32, 15, 510, 53], ⟨areaIndex (0,4,9), true, (58757/200000)⟩⟩, ⟨.polynomial 86, [30, 495, 28, 501, 16, 496, 467], ⟨areaIndex (0,4,7), true, (150833/1000000)⟩⟩, ⟨.polynomial 67, [27, 499, 515, 9, 57, 502, 55], ⟨areaIndex (2,4,7), true, (80627/500000)⟩⟩, ⟨.polynomial 68, [70, 14, 12, 510, 35, 503, 57], ⟨areaIndex (0,5,7), true, (29767/200000)⟩⟩, ⟨.polynomial 22, [30, 15, 520, 511, 59, 504, 58], ⟨areaIndex (2,5,7), true, (172817/1000000)⟩⟩, ⟨.polynomial 87, [361, 51, 27, 511, 523, 50, 485], ⟨areaIndex (1,6,8), true, (6993/50000)⟩⟩]
def state58 : List Endpoint := [⟨areaIndex (1,6,8), true, (6993/50000)⟩, ⟨areaIndex (2,5,7), true, (172817/1000000)⟩, ⟨areaIndex (0,5,7), true, (29767/200000)⟩, ⟨areaIndex (2,4,7), true, (80627/500000)⟩, ⟨areaIndex (0,4,7), true, (150833/1000000)⟩, ⟨areaIndex (0,4,9), true, (58757/200000)⟩, ⟨areaIndex (0,4,6), true, (34781/250000)⟩, ⟨areaIndex (2,5,6), true, (179947/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 93, [546, 57, 31, 528, 544, 511, 496], ⟨areaIndex (2,6,8), true, (48399/500000)⟩⟩, ⟨.polynomial 97, [12, 7, 10], ⟨areaIndex (0,3,4), true, (76583/200000)⟩⟩, ⟨.polynomial 70, [13, 51, 514], ⟨areaIndex (0,3,1), true, (178009/500000)⟩⟩, ⟨.polynomial 23, [14, 56, 513], ⟨areaIndex (0,3,9), true, (73517/200000)⟩⟩, ⟨.polynomial 24, [8, 6, 510], ⟨areaIndex (0,4,5), true, (98167/250000)⟩⟩, ⟨.polynomial 25, [11, 533, 63], ⟨areaIndex (0,4,8), true, (384157/1000000)⟩⟩, ⟨.polynomial 28, [61, 527, 15], ⟨areaIndex (2,3,4), true, (183379/500000)⟩⟩, ⟨.polynomial 29, [62, 14, 15], ⟨areaIndex (2,3,5), true, (479003/1000000)⟩⟩]
def state59 : List Endpoint := [⟨areaIndex (2,3,5), true, (479003/1000000)⟩, ⟨areaIndex (2,3,4), true, (183379/500000)⟩, ⟨areaIndex (0,4,8), true, (384157/1000000)⟩, ⟨areaIndex (0,4,5), true, (98167/250000)⟩, ⟨areaIndex (0,3,9), true, (73517/200000)⟩, ⟨areaIndex (0,3,1), true, (178009/500000)⟩, ⟨areaIndex (0,3,4), true, (76583/200000)⟩, ⟨areaIndex (2,6,8), true, (48399/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 31, [11, 9, 514], ⟨areaIndex (2,4,5), true, (427071/1000000)⟩⟩, ⟨.polynomial 32, [22, 522, 515], ⟨areaIndex (3,4,5), true, (157439/500000)⟩⟩, ⟨.polynomial 33, [516, 513, 27], ⟨areaIndex (4,5,1), true, (31129/100000)⟩⟩, ⟨.polynomial 88, [517, 511, 27], ⟨areaIndex (4,5,9), true, (296949/1000000)⟩⟩, ⟨.polynomial 75, [5], ⟨areaIndex (2,3,1), true, (183379/500000)⟩⟩, ⟨.polynomial 35, [2], ⟨areaIndex (3,4,1), false, (68871/100000)⟩⟩, ⟨.polynomial 36, [4], ⟨areaIndex (3,5,1), false, (342561/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [510, 527, 64, 26, 9, 530, 38], ⟨areaIndex (4,6,8), true, (76291/500000)⟩⟩]
def state60 : List Endpoint := [⟨areaIndex (4,6,8), true, (76291/500000)⟩, ⟨areaIndex (3,5,1), false, (342561/500000)⟩, ⟨areaIndex (3,4,1), false, (68871/100000)⟩, ⟨areaIndex (2,3,1), true, (183379/500000)⟩, ⟨areaIndex (4,5,9), true, (296949/1000000)⟩, ⟨areaIndex (4,5,1), true, (31129/100000)⟩, ⟨areaIndex (3,4,5), true, (157439/500000)⟩, ⟨areaIndex (2,4,5), true, (427071/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [511, 528, 65, 27, 51, 378, 38], ⟨areaIndex (5,6,8), true, (275707/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [512, 529, 66, 28, 50, 41, 29], ⟨areaIndex (6,8,9), true, (150103/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [509, 1, 546, 63, 564, 10, 542], ⟨areaIndex (2,3,6), true, (33489/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 4,5, true⟩, [510, 2, 547, 64, 513, 451], ⟨areaIndex (4,5,6), false, (486363/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [507, 29, 541, 1, 560, 16, 25], ⟨areaIndex (0,6,9), true, (43111/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, true⟩, [508, 30, 542, 2, 8, 543], ⟨areaIndex (2,1,6), true, (137823/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [509, 31, 543, 3, 541, 536, 11], ⟨areaIndex (5,1,6), true, (35977/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [510, 32, 544, 4, 41, 42, 11], ⟨areaIndex (5,6,9), true, (7237/31250)⟩⟩]
def state61 : List Endpoint := [⟨areaIndex (5,6,9), true, (7237/31250)⟩, ⟨areaIndex (5,1,6), true, (35977/125000)⟩, ⟨areaIndex (2,1,6), true, (137823/1000000)⟩, ⟨areaIndex (0,6,9), true, (43111/250000)⟩, ⟨areaIndex (4,5,6), false, (486363/1000000)⟩, ⟨areaIndex (2,3,6), true, (33489/250000)⟩, ⟨areaIndex (6,8,9), true, (150103/1000000)⟩, ⟨areaIndex (5,6,8), true, (275707/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [510, 32, 31, 5, 567, 21, 49], ⟨areaIndex (0,1,6), true, (20119/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [510, 537, 3, 6, 16, 15, 14], ⟨areaIndex (4,5,6), true, (164177/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [511, 538, 4, 7, 29, 39, 529], ⟨areaIndex (4,6,7), true, (11011/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,7, true⟩, [512, 539, 5, 8, 28, 540, 44], ⟨areaIndex (5,6,7), true, (277/2500)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [511, 12, 27, 549, 572, 23, 63], ⟨areaIndex (0,5,6), true, (130193/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [504, 46, 532, 535, 22, 21, 16], ⟨areaIndex (2,3,7), true, (192447/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,4, true⟩, [10, 2, 3, 536, 524, 36], ⟨areaIndex (0,4,7), false, (93567/250000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 5,1, false⟩, [11, 3, 4, 537, 20, 8], ⟨areaIndex (5,1,7), true, (2519/20000)⟩⟩]
def state62 : List Endpoint := [⟨areaIndex (5,1,7), true, (2519/20000)⟩, ⟨areaIndex (0,4,7), false, (93567/250000)⟩, ⟨areaIndex (2,3,7), true, (192447/500000)⟩, ⟨areaIndex (0,5,6), true, (130193/500000)⟩, ⟨areaIndex (5,6,7), true, (277/2500)⟩, ⟨areaIndex (4,6,7), true, (11011/100000)⟩, ⟨areaIndex (4,5,6), true, (164177/500000)⟩, ⟨areaIndex (0,1,6), true, (20119/125000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 5,9, false⟩, [12, 4, 5, 538, 20, 8], ⟨areaIndex (5,7,9), true, (111931/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,5, false⟩, [506, 0, 533, 539, 517, 51], ⟨areaIndex (2,5,7), false, (48921/125000)⟩⟩, ⟨.polynomial 43, [45, 5, 42], ⟨areaIndex (0,3,5), true, (21179/40000)⟩⟩, ⟨.polynomial 44, [46, 10, 547], ⟨areaIndex (0,3,1), true, (357687/1000000)⟩⟩, ⟨.polynomial 47, [42, 564, 20], ⟨areaIndex (0,4,8), true, (192353/500000)⟩⟩, ⟨.polynomial 48, [8, 565, 20], ⟨areaIndex (0,5,8), true, (629093/1000000)⟩⟩, ⟨.polynomial 49, [13, 566, 38], ⟨areaIndex (0,1,8), true, (98453/250000)⟩⟩, ⟨.polynomial 50, [567, 18, 21], ⟨areaIndex (0,8,9), true, (415547/1000000)⟩⟩]
def state63 : List Endpoint := [⟨areaIndex (0,8,9), true, (415547/1000000)⟩, ⟨areaIndex (0,1,8), true, (98453/250000)⟩, ⟨areaIndex (0,5,8), true, (629093/1000000)⟩, ⟨areaIndex (0,4,8), true, (192353/500000)⟩, ⟨areaIndex (0,3,1), true, (357687/1000000)⟩, ⟨areaIndex (0,3,5), true, (21179/40000)⟩, ⟨areaIndex (2,5,7), false, (48921/125000)⟩, ⟨areaIndex (5,7,9), true, (111931/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 0, [21, 561, 49], ⟨areaIndex (2,3,4), true, (91753/250000)⟩⟩, ⟨.polynomial 51, [22, 48, 49], ⟨areaIndex (2,3,5), true, (479257/1000000)⟩⟩, ⟨.polynomial 76, [23, 52, 552], ⟨areaIndex (2,3,9), true, (356151/1000000)⟩⟩, ⟨.polynomial 53, [564, 42, 27], ⟨areaIndex (2,4,8), true, (17119/50000)⟩⟩, ⟨.polynomial 77, [51, 43, 27], ⟨areaIndex (2,5,8), true, (138113/250000)⟩⟩, ⟨.polynomial 55, [551, 548, 13], ⟨areaIndex (4,5,1), true, (6239/20000)⟩⟩, ⟨.polynomial 78, [552, 546, 13], ⟨areaIndex (4,5,9), true, (297931/1000000)⟩⟩, ⟨.polynomial 79, [9, 576, 68, 8, 535], ⟨areaIndex (0,5,1), true, (24649/200000)⟩⟩]
def state64 : List Endpoint := [⟨areaIndex (0,5,1), true, (24649/200000)⟩, ⟨areaIndex (4,5,9), true, (297931/1000000)⟩, ⟨areaIndex (4,5,1), true, (6239/20000)⟩, ⟨areaIndex (2,5,8), true, (138113/250000)⟩, ⟨areaIndex (2,4,8), true, (17119/50000)⟩, ⟨areaIndex (2,3,9), true, (356151/1000000)⟩, ⟨areaIndex (2,3,5), true, (479257/1000000)⟩, ⟨areaIndex (2,3,4), true, (91753/250000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 81, [572, 67, 5, 410, 534], ⟨areaIndex (3,8,9), true, (130941/1000000)⟩⟩, ⟨.polynomial 5, [571, 554, 5, 3, 533], ⟨areaIndex (4,1,8), true, (105997/500000)⟩⟩, ⟨.polynomial 82, [2, 555, 12, 4, 544], ⟨areaIndex (5,1,8), true, (12041/40000)⟩⟩, ⟨.polynomial 59, [46, 550, 3, 4, 526], ⟨areaIndex (0,5,9), true, (127239/1000000)⟩⟩, ⟨.polynomial 94, [14, 5, 0, 557, 546], ⟨areaIndex (5,8,9), true, (288781/1000000)⟩⟩, ⟨.polynomial 89, [11, 6, 71, 43, 537], ⟨areaIndex (3,5,9), true, (297247/1000000)⟩⟩, ⟨.polynomial 60, [45, 553, 573, 7, 529], ⟨areaIndex (2,5,9), true, (199039/1000000)⟩⟩, ⟨.polynomial 90, [9, 27, 561, 32, 35], ⟨areaIndex (5,1,7), true, (126101/1000000)⟩⟩]
def state65 : List Endpoint := [⟨areaIndex (5,1,7), true, (126101/1000000)⟩, ⟨areaIndex (2,5,9), true, (199039/1000000)⟩, ⟨areaIndex (3,5,9), true, (297247/1000000)⟩, ⟨areaIndex (5,8,9), true, (288781/1000000)⟩, ⟨areaIndex (0,5,9), true, (127239/1000000)⟩, ⟨areaIndex (5,1,8), true, (12041/40000)⟩, ⟨areaIndex (4,1,8), true, (105997/500000)⟩, ⟨areaIndex (3,8,9), true, (130941/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 83, [562, 32, 9, 28, 36], ⟨areaIndex (5,7,9), true, (22431/200000)⟩⟩, ⟨.polynomial 10, [21, 11, 9, 573, 42], ⟨areaIndex (0,4,1), true, (239209/1000000)⟩⟩, ⟨.polynomial 11, [22, 557, 587, 572, 550], ⟨areaIndex (3,1,9), true, (110207/1000000)⟩⟩, ⟨.polynomial 91, [29, 565, 62, 572, 25], ⟨areaIndex (3,4,7), true, (6489/50000)⟩⟩, ⟨.polynomial 95, [589, 7, 20, 559, 550], ⟨areaIndex (1,8,9), true, (99247/1000000)⟩⟩, ⟨.polynomial 84, [19, 589, 423, 603, 585, 32, 543], ⟨areaIndex (0,3,6), true, (20823/200000)⟩⟩, ⟨.polynomial 98, [581, 590, 39, 603, 69, 23, 553], ⟨areaIndex (2,1,6), true, (34511/250000)⟩⟩, ⟨.polynomial 85, [70, 23, 39, 604, 8, 591, 554], ⟨areaIndex (2,6,9), true, (32751/250000)⟩⟩]
def state66 : List Endpoint := [⟨areaIndex (2,6,9), true, (32751/250000)⟩, ⟨areaIndex (2,1,6), true, (34511/250000)⟩, ⟨areaIndex (0,3,6), true, (20823/200000)⟩, ⟨areaIndex (1,8,9), true, (99247/1000000)⟩, ⟨areaIndex (3,4,7), true, (6489/50000)⟩, ⟨areaIndex (3,1,9), true, (110207/1000000)⟩, ⟨areaIndex (0,4,1), true, (239209/1000000)⟩, ⟨areaIndex (5,7,9), true, (22431/200000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 96, [54, 592, 38, 600, 72, 27, 555], ⟨areaIndex (3,4,6), true, (70413/500000)⟩⟩, ⟨.polynomial 63, [579, 593, 42, 601, 577, 27, 554], ⟨areaIndex (3,5,6), true, (5177/31250)⟩⟩, ⟨.polynomial 17, [56, 3, 20, 47, 580, 587, 52], ⟨areaIndex (2,5,6), true, (1811/10000)⟩⟩, ⟨.polynomial 92, [612, 1, 588, 32, 609, 57, 553], ⟨areaIndex (0,4,6), true, (139633/1000000)⟩⟩, ⟨.polynomial 19, [63, 9, 21, 32, 16, 584, 53], ⟨areaIndex (0,4,9), true, (37191/125000)⟩⟩, ⟨.polynomial 86, [31, 569, 29, 575, 17, 570, 38], ⟨areaIndex (5,8,9), true, (145597/500000)⟩⟩, ⟨.polynomial 86, [32, 570, 30, 576, 18, 571, 542], ⟨areaIndex (0,4,7), true, (30359/200000)⟩⟩, ⟨.polynomial 67, [29, 574, 590, 11, 58, 577, 56], ⟨areaIndex (2,4,7), true, (162427/1000000)⟩⟩]
def state67 : List Endpoint := [⟨areaIndex (2,4,7), true, (162427/1000000)⟩, ⟨areaIndex (0,4,7), true, (30359/200000)⟩, ⟨areaIndex (5,8,9), true, (145597/500000)⟩, ⟨areaIndex (0,4,9), true, (37191/125000)⟩, ⟨areaIndex (0,4,6), true, (139633/1000000)⟩, ⟨areaIndex (2,5,6), true, (1811/10000)⟩, ⟨areaIndex (3,5,6), true, (5177/31250)⟩, ⟨areaIndex (3,4,6), true, (70413/500000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 68, [70, 16, 14, 585, 36, 578, 58], ⟨areaIndex (0,5,7), true, (18839/125000)⟩⟩, ⟨.polynomial 22, [32, 17, 595, 586, 60, 579, 59], ⟨areaIndex (2,5,7), true, (34807/200000)⟩⟩, ⟨.polynomial 87, [436, 11, 29, 586, 598, 51, 560], ⟨areaIndex (1,6,8), true, (28089/200000)⟩⟩, ⟨.polynomial 93, [621, 58, 33, 603, 619, 586, 571], ⟨areaIndex (2,6,8), true, (1518/15625)⟩⟩, ⟨.polynomial 97, [14, 8, 11], ⟨areaIndex (0,3,4), true, (192287/500000)⟩⟩, ⟨.polynomial 70, [15, 52, 589], ⟨areaIndex (0,3,1), true, (358067/1000000)⟩⟩, ⟨.polynomial 23, [16, 57, 588], ⟨areaIndex (0,3,9), true, (369559/1000000)⟩⟩, ⟨.polynomial 24, [8, 6, 585], ⟨areaIndex (0,4,5), true, (395507/1000000)⟩⟩]
def state68 : List Endpoint := [⟨areaIndex (0,4,5), true, (395507/1000000)⟩, ⟨areaIndex (0,3,9), true, (369559/1000000)⟩, ⟨areaIndex (0,3,1), true, (358067/1000000)⟩, ⟨areaIndex (0,3,4), true, (192287/500000)⟩, ⟨areaIndex (2,6,8), true, (1518/15625)⟩, ⟨areaIndex (1,6,8), true, (28089/200000)⟩, ⟨areaIndex (2,5,7), true, (34807/200000)⟩, ⟨areaIndex (0,5,7), true, (18839/125000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 25, [12, 608, 64], ⟨areaIndex (0,4,8), true, (77043/200000)⟩⟩, ⟨.polynomial 28, [62, 602, 16], ⟨areaIndex (2,3,4), true, (183891/500000)⟩⟩, ⟨.polynomial 29, [63, 15, 16], ⟨areaIndex (2,3,5), true, (6009/12500)⟩⟩, ⟨.polynomial 31, [11, 9, 589], ⟨areaIndex (2,4,5), true, (214731/500000)⟩⟩, ⟨.polynomial 99, [0, 566, 516], ⟨areaIndex (2,4,8), false, (164717/250000)⟩⟩, ⟨.polynomial 32, [25, 598, 591], ⟨areaIndex (3,4,5), true, (15789/50000)⟩⟩, ⟨.polynomial 33, [592, 589, 30], ⟨areaIndex (4,5,1), true, (312101/1000000)⟩⟩, ⟨.polynomial 88, [593, 587, 30], ⟨areaIndex (4,5,9), true, (59631/200000)⟩⟩]
def state69 : List Endpoint := [⟨areaIndex (4,5,9), true, (59631/200000)⟩, ⟨areaIndex (4,5,1), true, (312101/1000000)⟩, ⟨areaIndex (3,4,5), true, (15789/50000)⟩, ⟨areaIndex (2,4,8), false, (164717/250000)⟩, ⟨areaIndex (2,4,5), true, (214731/500000)⟩, ⟨areaIndex (2,3,5), true, (6009/12500)⟩, ⟨areaIndex (2,3,4), true, (183891/500000)⟩, ⟨areaIndex (0,4,8), true, (77043/200000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 75, [6], ⟨areaIndex (2,3,1), true, (183891/500000)⟩⟩, ⟨.polynomial 35, [2], ⟨areaIndex (3,4,1), false, (687899/1000000)⟩⟩, ⟨.polynomial 36, [4], ⟨areaIndex (3,5,1), false, (34211/50000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [586, 603, 66, 29, 10, 606, 41], ⟨areaIndex (4,6,8), true, (38237/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [587, 604, 67, 30, 54, 454, 41], ⟨areaIndex (5,6,8), true, (276401/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [588, 605, 68, 31, 53, 44, 32], ⟨areaIndex (6,8,9), true, (75773/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [585, 1, 622, 65, 640, 11, 618], ⟨areaIndex (2,3,6), true, (67069/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 4,5, true⟩, [586, 2, 623, 66, 589, 527], ⟨areaIndex (4,5,6), false, (242889/500000)⟩⟩]
def state70 : List Endpoint := [⟨areaIndex (4,5,6), false, (242889/500000)⟩, ⟨areaIndex (2,3,6), true, (67069/500000)⟩, ⟨areaIndex (6,8,9), true, (75773/500000)⟩, ⟨areaIndex (5,6,8), true, (276401/1000000)⟩, ⟨areaIndex (4,6,8), true, (38237/250000)⟩, ⟨areaIndex (3,5,1), false, (34211/50000)⟩, ⟨areaIndex (3,4,1), false, (687899/1000000)⟩, ⟨areaIndex (2,3,1), true, (183891/500000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [583, 31, 617, 1, 636, 17, 27], ⟨areaIndex (0,6,9), true, (173539/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, true⟩, [584, 32, 618, 2, 8, 619], ⟨areaIndex (2,1,6), true, (34521/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [585, 33, 619, 3, 617, 612, 11], ⟨areaIndex (5,1,6), true, (143999/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [586, 34, 620, 4, 44, 45, 11], ⟨areaIndex (5,6,9), true, (116511/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [586, 34, 33, 5, 643, 22, 52], ⟨areaIndex (0,1,6), true, (81069/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [586, 613, 3, 6, 17, 15, 14], ⟨areaIndex (4,5,6), true, (5147/15625)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [587, 614, 4, 7, 30, 42, 605], ⟨areaIndex (4,6,7), true, (55239/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,7, true⟩, [588, 615, 5, 8, 29, 616, 47], ⟨areaIndex (5,6,7), true, (55573/500000)⟩⟩]
def state71 : List Endpoint := [⟨areaIndex (5,6,7), true, (55573/500000)⟩, ⟨areaIndex (4,6,7), true, (55239/500000)⟩, ⟨areaIndex (4,5,6), true, (5147/15625)⟩, ⟨areaIndex (0,1,6), true, (81069/500000)⟩, ⟨areaIndex (5,6,9), true, (116511/500000)⟩, ⟨areaIndex (5,1,6), true, (143999/500000)⟩, ⟨areaIndex (2,1,6), true, (34521/250000)⟩, ⟨areaIndex (0,6,9), true, (173539/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [19, 12, 28, 625, 648, 24, 66], ⟨areaIndex (0,5,6), true, (32677/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [580, 49, 608, 611, 23, 22, 16], ⟨areaIndex (2,3,7), true, (38603/100000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 5,1, false⟩, [10, 2, 3, 612, 19, 7], ⟨areaIndex (5,1,7), true, (7909/62500)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 5,9, false⟩, [11, 3, 4, 613, 19, 7], ⟨areaIndex (5,7,9), true, (28207/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,5, false⟩, [581, 0, 608, 614, 592, 53], ⟨areaIndex (2,5,7), false, (391153/1000000)⟩⟩, ⟨.polynomial 43, [47, 4, 43], ⟨areaIndex (0,3,5), true, (106239/200000)⟩⟩, ⟨.polynomial 44, [48, 9, 622], ⟨areaIndex (0,3,1), true, (359253/1000000)⟩⟩, ⟨.polynomial 47, [43, 639, 19], ⟨areaIndex (0,4,8), true, (385581/1000000)⟩⟩]
def state72 : List Endpoint := [⟨areaIndex (0,4,8), true, (385581/1000000)⟩, ⟨areaIndex (0,3,1), true, (359253/1000000)⟩, ⟨areaIndex (0,3,5), true, (106239/200000)⟩, ⟨areaIndex (2,5,7), false, (391153/1000000)⟩, ⟨areaIndex (5,7,9), true, (28207/250000)⟩, ⟨areaIndex (5,1,7), true, (7909/62500)⟩, ⟨areaIndex (2,3,7), true, (38603/100000)⟩, ⟨areaIndex (0,5,6), true, (32677/125000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 48, [7, 640, 19], ⟨areaIndex (0,5,8), true, (630817/1000000)⟩⟩, ⟨.polynomial 49, [12, 641, 38], ⟨areaIndex (0,1,8), true, (395583/1000000)⟩⟩, ⟨.polynomial 50, [642, 17, 20], ⟨areaIndex (0,8,9), true, (83617/200000)⟩⟩, ⟨.polynomial 0, [20, 636, 50], ⟨areaIndex (2,3,4), true, (91991/250000)⟩⟩, ⟨.polynomial 51, [21, 49, 50], ⟨areaIndex (2,3,5), true, (240451/500000)⟩⟩, ⟨.polynomial 76, [22, 53, 627], ⟨areaIndex (2,3,9), true, (179071/500000)⟩⟩, ⟨.polynomial 53, [639, 42, 26], ⟨areaIndex (2,4,8), true, (3431/10000)⟩⟩, ⟨.polynomial 77, [52, 43, 26], ⟨areaIndex (2,5,8), true, (554653/1000000)⟩⟩]
def state73 : List Endpoint := [⟨areaIndex (2,5,8), true, (554653/1000000)⟩, ⟨areaIndex (2,4,8), true, (3431/10000)⟩, ⟨areaIndex (2,3,9), true, (179071/500000)⟩, ⟨areaIndex (2,3,5), true, (240451/500000)⟩, ⟨areaIndex (2,3,4), true, (91991/250000)⟩, ⟨areaIndex (0,8,9), true, (83617/200000)⟩, ⟨areaIndex (0,1,8), true, (395583/1000000)⟩, ⟨areaIndex (0,5,8), true, (630817/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 55, [626, 623, 13], ⟨areaIndex (4,5,1), true, (9767/31250)⟩⟩, ⟨.polynomial 78, [627, 621, 13], ⟨areaIndex (4,5,9), true, (74707/250000)⟩⟩, ⟨.polynomial 79, [9, 651, 70, 8, 610], ⟨areaIndex (0,5,1), true, (62179/500000)⟩⟩, ⟨.polynomial 81, [647, 69, 5, 485, 609], ⟨areaIndex (3,8,9), true, (131837/1000000)⟩⟩, ⟨.polynomial 5, [646, 629, 5, 3, 608], ⟨areaIndex (4,1,8), true, (42523/200000)⟩⟩, ⟨.polynomial 82, [2, 630, 12, 4, 619], ⟨areaIndex (5,1,8), true, (302497/1000000)⟩⟩, ⟨.polynomial 59, [46, 625, 3, 4, 601], ⟨areaIndex (0,5,9), true, (128467/1000000)⟩⟩, ⟨.polynomial 89, [10, 5, 72, 41, 611], ⟨areaIndex (3,5,9), true, (299361/1000000)⟩⟩]
def state74 : List Endpoint := [⟨areaIndex (3,5,9), true, (299361/1000000)⟩, ⟨areaIndex (0,5,9), true, (128467/1000000)⟩, ⟨areaIndex (5,1,8), true, (302497/1000000)⟩, ⟨areaIndex (4,1,8), true, (42523/200000)⟩, ⟨areaIndex (3,8,9), true, (131837/1000000)⟩, ⟨areaIndex (0,5,1), true, (62179/500000)⟩, ⟨areaIndex (4,5,9), true, (74707/250000)⟩, ⟨areaIndex (4,5,1), true, (9767/31250)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 60, [44, 627, 647, 6, 603], ⟨areaIndex (2,5,9), true, (199817/1000000)⟩⟩, ⟨.polynomial 90, [8, 25, 635, 30, 33], ⟨areaIndex (5,1,7), true, (25329/200000)⟩⟩, ⟨.polynomial 83, [636, 30, 8, 26, 34], ⟨areaIndex (5,7,9), true, (56491/500000)⟩⟩, ⟨.polynomial 10, [20, 10, 8, 647, 40], ⟨areaIndex (0,4,1), true, (241241/1000000)⟩⟩, ⟨.polynomial 11, [21, 631, 661, 646, 624], ⟨areaIndex (3,1,9), true, (27607/250000)⟩⟩, ⟨.polynomial 91, [27, 639, 61, 646, 24], ⟨areaIndex (3,4,7), true, (163/1250)⟩⟩, ⟨.polynomial 95, [663, 64, 19, 633, 624], ⟨areaIndex (1,8,9), true, (19989/200000)⟩⟩, ⟨.polynomial 84, [18, 663, 497, 677, 659, 30, 617], ⟨areaIndex (0,3,6), true, (104411/1000000)⟩⟩]
def state75 : List Endpoint := [⟨areaIndex (0,3,6), true, (104411/1000000)⟩, ⟨areaIndex (1,8,9), true, (19989/200000)⟩, ⟨areaIndex (3,4,7), true, (163/1250)⟩, ⟨areaIndex (3,1,9), true, (27607/250000)⟩, ⟨areaIndex (0,4,1), true, (241241/1000000)⟩, ⟨areaIndex (5,7,9), true, (56491/500000)⟩, ⟨areaIndex (5,1,7), true, (25329/200000)⟩, ⟨areaIndex (2,5,9), true, (199817/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 98, [655, 664, 37, 677, 69, 22, 627], ⟨areaIndex (2,1,6), true, (34737/250000)⟩⟩, ⟨.polynomial 96, [51, 665, 35, 673, 71, 25, 628], ⟨areaIndex (3,4,6), true, (28267/200000)⟩⟩, ⟨.polynomial 63, [652, 666, 39, 674, 650, 25, 627], ⟨areaIndex (3,5,6), true, (165899/1000000)⟩⟩, ⟨.polynomial 17, [53, 2, 18, 44, 653, 660, 49], ⟨areaIndex (2,5,6), true, (45527/250000)⟩⟩, ⟨.polynomial 92, [685, 1, 661, 30, 682, 54, 626], ⟨areaIndex (0,4,6), true, (140007/1000000)⟩⟩, ⟨.polynomial 19, [61, 8, 19, 30, 14, 657, 50], ⟨areaIndex (0,4,9), true, (15021/50000)⟩⟩, ⟨.polynomial 86, [29, 642, 27, 648, 15, 643, 614], ⟨areaIndex (0,4,7), true, (76253/500000)⟩⟩, ⟨.polynomial 67, [26, 646, 662, 9, 54, 649, 52], ⟨areaIndex (2,4,7), true, (163231/1000000)⟩⟩]
def state76 : List Endpoint := [⟨areaIndex (2,4,7), true, (163231/1000000)⟩, ⟨areaIndex (0,4,7), true, (76253/500000)⟩, ⟨areaIndex (0,4,9), true, (15021/50000)⟩, ⟨areaIndex (0,4,6), true, (140007/1000000)⟩, ⟨areaIndex (2,5,6), true, (45527/250000)⟩, ⟨areaIndex (3,5,6), true, (165899/1000000)⟩, ⟨areaIndex (3,4,6), true, (28267/200000)⟩, ⟨areaIndex (2,1,6), true, (34737/250000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 68, [67, 14, 12, 657, 33, 650, 54], ⟨areaIndex (0,5,7), true, (9499/62500)⟩⟩, ⟨.polynomial 22, [29, 15, 667, 658, 56, 651, 55], ⟨areaIndex (2,5,7), true, (43711/250000)⟩⟩, ⟨.polynomial 87, [508, 9, 26, 658, 670, 47, 632], ⟨areaIndex (1,6,8), true, (140979/1000000)⟩⟩, ⟨.polynomial 93, [693, 54, 30, 675, 691, 658, 643], ⟨areaIndex (2,6,8), true, (97401/1000000)⟩⟩, ⟨.polynomial 70, [12, 47, 660], ⟨areaIndex (0,3,1), true, (359549/1000000)⟩⟩, ⟨.polynomial 23, [13, 52, 659], ⟨areaIndex (0,3,9), true, (7419/20000)⟩⟩, ⟨.polynomial 24, [7, 5, 656], ⟨areaIndex (0,4,5), true, (39749/100000)⟩⟩, ⟨.polynomial 25, [10, 679, 59], ⟨areaIndex (0,4,8), true, (77191/200000)⟩⟩]
def state77 : List Endpoint := [⟨areaIndex (0,4,8), true, (77191/200000)⟩, ⟨areaIndex (0,4,5), true, (39749/100000)⟩, ⟨areaIndex (0,3,9), true, (7419/20000)⟩, ⟨areaIndex (0,3,1), true, (359549/1000000)⟩, ⟨areaIndex (2,6,8), true, (97401/1000000)⟩, ⟨areaIndex (1,6,8), true, (140979/1000000)⟩, ⟨areaIndex (2,5,7), true, (43711/250000)⟩, ⟨areaIndex (0,5,7), true, (9499/62500)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 28, [57, 673, 14], ⟨areaIndex (2,3,4), true, (368473/1000000)⟩⟩, ⟨.polynomial 29, [58, 13, 14], ⟨areaIndex (2,3,5), true, (96429/200000)⟩⟩, ⟨.polynomial 31, [10, 8, 660], ⟨areaIndex (2,4,5), true, (17243/40000)⟩⟩, ⟨.polynomial 99, [0, 637, 587], ⟨areaIndex (2,4,8), false, (131451/200000)⟩⟩, ⟨.polynomial 32, [22, 669, 662], ⟨areaIndex (3,4,5), true, (791/2500)⟩⟩, ⟨.polynomial 33, [663, 660, 27], ⟨areaIndex (4,5,1), true, (62529/200000)⟩⟩, ⟨.polynomial 88, [664, 658, 27], ⟨areaIndex (4,5,9), true, (149491/500000)⟩⟩, ⟨.polynomial 75, [6], ⟨areaIndex (2,3,1), true, (368473/1000000)⟩⟩]
def state78 : List Endpoint := [⟨areaIndex (2,3,1), true, (368473/1000000)⟩, ⟨areaIndex (4,5,9), true, (149491/500000)⟩, ⟨areaIndex (4,5,1), true, (62529/200000)⟩, ⟨areaIndex (3,4,5), true, (791/2500)⟩, ⟨areaIndex (2,4,8), false, (131451/200000)⟩, ⟨areaIndex (2,4,5), true, (17243/40000)⟩, ⟨areaIndex (2,3,5), true, (96429/200000)⟩, ⟨areaIndex (2,3,4), true, (368473/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 35, [2], ⟨areaIndex (3,4,1), false, (137471/200000)⟩⟩, ⟨.polynomial 36, [4], ⟨areaIndex (3,5,1), false, (1709/2500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [657, 674, 61, 26, 10, 677, 37], ⟨areaIndex (4,6,8), true, (153203/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [658, 675, 62, 27, 50, 525, 37], ⟨areaIndex (5,6,8), true, (138461/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [659, 676, 63, 28, 49, 40, 29], ⟨areaIndex (6,8,9), true, (152609/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [656, 1, 693, 60, 656], ⟨areaIndex (0,5,6), false, (506573/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [657, 2, 694, 61, 712, 12, 690], ⟨areaIndex (2,3,6), true, (13429/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 4,5, true⟩, [658, 3, 695, 62, 661, 599], ⟨areaIndex (4,5,6), false, (485259/1000000)⟩⟩]
def state79 : List Endpoint := [⟨areaIndex (4,5,6), false, (485259/1000000)⟩, ⟨areaIndex (2,3,6), true, (13429/100000)⟩, ⟨areaIndex (0,5,6), false, (506573/1000000)⟩, ⟨areaIndex (6,8,9), true, (152609/1000000)⟩, ⟨areaIndex (5,6,8), true, (138461/500000)⟩, ⟨areaIndex (4,6,8), true, (153203/1000000)⟩, ⟨areaIndex (3,5,1), false, (1709/2500)⟩, ⟨areaIndex (3,4,1), false, (137471/200000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [655, 30, 689, 1, 708, 18, 26], ⟨areaIndex (0,6,9), true, (17437/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [656, 31, 690, 2, 688, 683, 11], ⟨areaIndex (5,1,6), true, (144061/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [657, 32, 691, 3, 41, 42, 11], ⟨areaIndex (5,6,9), true, (234021/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [657, 32, 31, 4, 714, 22, 48], ⟨areaIndex (0,1,6), true, (10191/62500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [657, 684, 35, 5, 17, 15, 14], ⟨areaIndex (4,5,6), true, (330123/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [658, 685, 36, 6, 29, 39, 676], ⟨areaIndex (4,6,7), true, (11077/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,7, true⟩, [659, 686, 37, 7, 28, 687, 44], ⟨areaIndex (5,6,7), true, (55689/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [19, 12, 27, 696, 719, 24, 62], ⟨areaIndex (0,5,6), true, (26229/100000)⟩⟩]
def state80 : List Endpoint := [⟨areaIndex (0,5,6), true, (26229/100000)⟩, ⟨areaIndex (5,6,7), true, (55689/500000)⟩, ⟨areaIndex (4,6,7), true, (11077/100000)⟩, ⟨areaIndex (4,5,6), true, (330123/1000000)⟩, ⟨areaIndex (0,1,6), true, (10191/62500)⟩, ⟨areaIndex (5,6,9), true, (234021/1000000)⟩, ⟨areaIndex (5,1,6), true, (144061/500000)⟩, ⟨areaIndex (0,6,9), true, (17437/100000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [651, 46, 679, 682, 23, 22, 16], ⟨areaIndex (2,3,7), true, (386839/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 5,1, false⟩, [9, 2, 3, 683, 19, 7], ⟨areaIndex (5,1,7), true, (126977/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 5,9, false⟩, [10, 3, 4, 684, 19, 7], ⟨areaIndex (5,7,9), true, (113473/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,5, false⟩, [652, 0, 679, 685, 663, 50], ⟨areaIndex (2,5,7), false, (195503/500000)⟩⟩, ⟨.polynomial 43, [44, 4, 41], ⟨areaIndex (0,3,5), true, (2663/5000)⟩⟩, ⟨.polynomial 44, [45, 9, 693], ⟨areaIndex (0,3,1), true, (360467/1000000)⟩⟩, ⟨.polynomial 47, [41, 710, 19], ⟨areaIndex (0,4,8), true, (38621/100000)⟩⟩, ⟨.polynomial 48, [7, 711, 19], ⟨areaIndex (0,5,8), true, (158053/250000)⟩⟩]
def state81 : List Endpoint := [⟨areaIndex (0,5,8), true, (158053/250000)⟩, ⟨areaIndex (0,4,8), true, (38621/100000)⟩, ⟨areaIndex (0,3,1), true, (360467/1000000)⟩, ⟨areaIndex (0,3,5), true, (2663/5000)⟩, ⟨areaIndex (2,5,7), false, (195503/500000)⟩, ⟨areaIndex (5,7,9), true, (113473/1000000)⟩, ⟨areaIndex (5,1,7), true, (126977/1000000)⟩, ⟨areaIndex (2,3,7), true, (386839/1000000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 49, [12, 712, 37], ⟨areaIndex (0,1,8), true, (79407/200000)⟩⟩, ⟨.polynomial 50, [713, 16, 20], ⟨areaIndex (0,8,9), true, (419979/1000000)⟩⟩, ⟨.polynomial 0, [19, 707, 48], ⟨areaIndex (2,3,4), true, (2949/8000)⟩⟩, ⟨.polynomial 51, [20, 47, 48], ⟨areaIndex (2,3,5), true, (482297/1000000)⟩⟩, ⟨.polynomial 53, [709, 40, 25], ⟨areaIndex (2,4,8), true, (85901/250000)⟩⟩, ⟨.polynomial 55, [695, 692, 11], ⟨areaIndex (4,5,1), true, (312977/1000000)⟩⟩, ⟨.polynomial 78, [696, 690, 11], ⟨areaIndex (4,5,9), true, (299473/1000000)⟩⟩, ⟨.polynomial 79, [7, 720, 64, 6, 679], ⟨areaIndex (0,5,1), true, (125273/1000000)⟩⟩]
def state82 : List Endpoint := [⟨areaIndex (0,5,1), true, (125273/1000000)⟩, ⟨areaIndex (4,5,9), true, (299473/1000000)⟩, ⟨areaIndex (4,5,1), true, (312977/1000000)⟩, ⟨areaIndex (2,4,8), true, (85901/250000)⟩, ⟨areaIndex (2,3,5), true, (482297/1000000)⟩, ⟨areaIndex (2,3,4), true, (2949/8000)⟩, ⟨areaIndex (0,8,9), true, (419979/1000000)⟩, ⟨areaIndex (0,1,8), true, (79407/200000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 5, [714, 697, 3, 2, 676], ⟨areaIndex (4,1,8), true, (213059/1000000)⟩⟩, ⟨.polynomial 82, [1, 698, 9, 3, 687], ⟨areaIndex (5,1,8), true, (303649/1000000)⟩⟩, ⟨.polynomial 89, [6, 3, 65, 37, 678], ⟨areaIndex (3,5,9), true, (37619/125000)⟩⟩, ⟨.polynomial 60, [40, 694, 714, 4, 670], ⟨areaIndex (2,5,9), true, (200359/1000000)⟩⟩, ⟨.polynomial 90, [6, 21, 702, 26, 28], ⟨areaIndex (5,1,7), true, (63527/500000)⟩⟩, ⟨.polynomial 83, [703, 26, 6, 22, 29], ⟨areaIndex (5,7,9), true, (56793/500000)⟩⟩, ⟨.polynomial 10, [16, 8, 6, 714, 36], ⟨areaIndex (0,4,1), true, (242811/1000000)⟩⟩, ⟨.polynomial 11, [17, 698, 728, 713, 691], ⟨areaIndex (3,1,9), true, (110599/1000000)⟩⟩]
def state83 : List Endpoint := [⟨areaIndex (3,1,9), true, (110599/1000000)⟩, ⟨areaIndex (0,4,1), true, (242811/1000000)⟩, ⟨areaIndex (5,7,9), true, (56793/500000)⟩, ⟨areaIndex (5,1,7), true, (63527/500000)⟩, ⟨areaIndex (2,5,9), true, (200359/1000000)⟩, ⟨areaIndex (3,5,9), true, (37619/125000)⟩, ⟨areaIndex (5,1,8), true, (303649/1000000)⟩, ⟨areaIndex (4,1,8), true, (213059/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 100, [716, 699, 0, 10, 38], ⟨areaIndex (4,1,9), true, (13547/125000)⟩⟩, ⟨.polynomial 91, [24, 707, 57, 714, 21], ⟨areaIndex (3,4,7), true, (130833/1000000)⟩⟩, ⟨.polynomial 84, [14, 730, 564, 744, 726, 26, 684], ⟨areaIndex (0,3,6), true, (52331/500000)⟩⟩, ⟨.polynomial 98, [722, 731, 33, 744, 63, 18, 694], ⟨areaIndex (2,1,6), true, (139717/1000000)⟩⟩, ⟨.polynomial 96, [47, 732, 31, 740, 65, 21, 695], ⟨areaIndex (3,4,6), true, (141699/1000000)⟩⟩, ⟨.polynomial 63, [719, 733, 35, 741, 717, 21, 694], ⟨areaIndex (3,5,6), true, (166087/1000000)⟩⟩, ⟨.polynomial 17, [49, 2, 16, 39, 720, 727, 45], ⟨areaIndex (2,5,6), true, (36577/200000)⟩⟩, ⟨.polynomial 92, [752, 1, 728, 26, 749, 50, 693], ⟨areaIndex (0,4,6), true, (140297/1000000)⟩⟩]
def state84 : List Endpoint := [⟨areaIndex (0,4,6), true, (140297/1000000)⟩, ⟨areaIndex (2,5,6), true, (36577/200000)⟩, ⟨areaIndex (3,5,6), true, (166087/1000000)⟩, ⟨areaIndex (3,4,6), true, (141699/1000000)⟩, ⟨areaIndex (2,1,6), true, (139717/1000000)⟩, ⟨areaIndex (0,3,6), true, (52331/500000)⟩, ⟨areaIndex (3,4,7), true, (130833/1000000)⟩, ⟨areaIndex (4,1,9), true, (13547/125000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 22, [21, 11, 730, 721, 48, 714, 47], ⟨areaIndex (2,5,7), true, (175417/1000000)⟩⟩, ⟨.polynomial 93, [755, 45, 21, 737, 753, 720, 705], ⟨areaIndex (2,6,8), true, (24401/250000)⟩⟩, ⟨.polynomial 101, [640, 44, 3], ⟨areaIndex (0,2,5), false, (268801/500000)⟩⟩, ⟨.polynomial 70, [8, 39, 723], ⟨areaIndex (0,3,1), true, (180359/500000)⟩⟩, ⟨.polynomial 25, [4, 740, 49], ⟨areaIndex (0,4,8), true, (773/2000)⟩⟩, ⟨.polynomial 28, [46, 734, 8], ⟨areaIndex (2,3,4), true, (368989/1000000)⟩⟩, ⟨.polynomial 29, [47, 7, 8], ⟨areaIndex (2,3,5), true, (241631/500000)⟩⟩, ⟨.polynomial 102, [736, 5, 52], ⟨areaIndex (2,4,8), true, (343807/1000000)⟩⟩]
def state85 : List Endpoint := [⟨areaIndex (2,4,8), true, (343807/1000000)⟩, ⟨areaIndex (2,3,5), true, (241631/500000)⟩, ⟨areaIndex (2,3,4), true, (368989/1000000)⟩, ⟨areaIndex (0,4,8), true, (773/2000)⟩, ⟨areaIndex (0,3,1), true, (180359/500000)⟩, ⟨areaIndex (0,2,5), false, (268801/500000)⟩, ⟨areaIndex (2,6,8), true, (24401/250000)⟩, ⟨areaIndex (2,5,7), true, (175417/1000000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 103, [9, 6, 52], ⟨areaIndex (2,5,8), true, (557411/1000000)⟩⟩, ⟨.polynomial 32, [15, 730, 723], ⟨areaIndex (3,4,5), true, (316833/1000000)⟩⟩, ⟨.polynomial 33, [724, 721, 21], ⟨areaIndex (4,5,1), true, (156527/500000)⟩⟩, ⟨.polynomial 88, [725, 719, 21], ⟨areaIndex (4,5,9), true, (149793/500000)⟩⟩, ⟨.polynomial 75, [6], ⟨areaIndex (2,3,1), true, (368989/1000000)⟩⟩, ⟨.polynomial 35, [2], ⟨areaIndex (3,4,1), false, (343473/500000)⟩⟩, ⟨.polynomial 36, [4], ⟨areaIndex (3,5,1), false, (683167/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [718, 735, 51, 20, 10, 738, 30], ⟨areaIndex (4,6,8), true, (38349/250000)⟩⟩]
def state86 : List Endpoint := [⟨areaIndex (4,6,8), true, (38349/250000)⟩, ⟨areaIndex (3,5,1), false, (683167/1000000)⟩, ⟨areaIndex (3,4,1), false, (343473/500000)⟩, ⟨areaIndex (2,3,1), true, (368989/1000000)⟩, ⟨areaIndex (4,5,9), true, (149793/500000)⟩, ⟨areaIndex (4,5,1), true, (156527/500000)⟩, ⟨areaIndex (3,4,5), true, (316833/1000000)⟩, ⟨areaIndex (2,5,8), true, (557411/1000000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,1, true⟩, [719, 736, 52, 21, 716, 1], ⟨areaIndex (5,1,6), false, (142891/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [720, 737, 53, 22, 41, 587, 31], ⟨areaIndex (5,6,8), true, (13867/50000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [717, 0, 754, 50, 772, 11, 750], ⟨areaIndex (2,3,6), true, (16801/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [714, 22, 748, 0, 31, 32, 7], ⟨areaIndex (5,6,9), true, (234741/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [714, 22, 21, 1, 771, 16, 36], ⟨areaIndex (0,1,6), true, (163783/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 2,1, false⟩, [714, 741, 25, 2, 714], ⟨areaIndex (2,1,6), false, (216291/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,7, true⟩, [715, 742, 26, 3, 21, 743, 33], ⟨areaIndex (5,6,7), true, (27887/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [711, 737, 744, 29, 19, 32, 39], ⟨areaIndex (0,1,7), true, (91153/500000)⟩⟩]
def state87 : List Endpoint := [⟨areaIndex (0,1,7), true, (91153/500000)⟩, ⟨areaIndex (5,6,7), true, (27887/250000)⟩, ⟨areaIndex (2,1,6), false, (216291/500000)⟩, ⟨areaIndex (0,1,6), true, (163783/1000000)⟩, ⟨areaIndex (5,6,9), true, (234741/1000000)⟩, ⟨areaIndex (2,3,6), true, (16801/125000)⟩, ⟨areaIndex (5,6,8), true, (13867/50000)⟩, ⟨areaIndex (5,1,6), false, (142891/250000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [707, 35, 735, 738, 18, 17, 11], ⟨areaIndex (2,3,7), true, (96863/250000)⟩⟩, ⟨.polynomial 104, [8, 3], ⟨areaIndex (2,5,1), false, (746049/1000000)⟩⟩]
def state88 : List Endpoint := [⟨areaIndex (2,5,1), false, (746049/1000000)⟩, ⟨areaIndex (2,3,7), true, (96863/250000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-180359/500000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-773/2000),[])]
def factor2 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-158053/250000),[])]
def factor3 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-419979/1000000),[])]
def factor4 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-368989/1000000),[])]
def factor5 : Polynomial := [(1,[2]), (-1,[1]), ((-241631/500000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-343807/1000000),[])]
def factor7 : Polynomial := [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1]), ((-557411/1000000),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [((683167/1000000),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor10 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((343473/500000),[])]
def factor11 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-37619/125000),[])]
def factor12 : Polynomial := [(-1,[4, 5]), (1,[2, 5]), (-1,[2]), ((683167/1000000),[])]
def factor13 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), ((350207/500000),[]), (1,[3, 12])]
def factor14 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-13547/125000),[])]
def factor15 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-16801/125000),[])]
def factor17 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-38349/250000),[])]
def factor18 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-234741/1000000),[])]
def factor19 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-163783/1000000),[])]
def factor20 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor21 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-36577/200000),[])]
def factor22 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-96863/250000),[])]
def factor23 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-91153/500000),[])]
def factor24 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-175417/1000000),[])]
def factor25 : Polynomial := [(1,[6, 9]), (-1,[6]), (-1,[4, 9]), (-1,[7, 8]), (1,[4, 7]), (1,[8]), ((-27887/250000),[])]
def factor26 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor27 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor28 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12]), ((-93/1000),[])]
def factor30 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[5]),(-1,[3])]
def factor32 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[2]), (-1,[6]), ((-23343/110000),[])]
def factor36 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation37
def rel : Relation := Relation.quad (2,8,4,5) [6, 7] false
end CoordinateRelation37
def factor37 : Polynomial := [((32/125),[]), (-1,[1]), (-1,[3, 4]), (-1,[11]), (1,[1, 11]), (1,[3, 10])]
namespace CoordinateRelation38
def rel : Relation := Relation.quad (3,8,4,5) [7] false
end CoordinateRelation38
def factor38 : Polynomial := [((551/1000),[]), (-1,[2]), (-1,[3, 4]), (-1,[11]), (1,[2, 11]), (1,[3, 10])]
namespace CoordinateRelation39
def rel : Relation := Relation.quad (4,5,9,1) [7] false
end CoordinateRelation39
def factor39 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[12]), ((551/1000),[]), (1,[5, 12]), (-1,[5])]
namespace CoordinateRelation40
def terms : SignedPoly := earSupportTerms (0,2,3,7,5) true (37957921/25000000)
end CoordinateRelation40
def factor40 : Polynomial := [((-268801/500000),[4, 9]), ((-24517871/25000000),[0, 4]), ((268801/500000),[8]), ((24517871/25000000),[0, 8]), ((-37957921/25000000),[1]), ((37957921/25000000),[1, 9])]
namespace CoordinateRelation41
def terms : SignedPoly := earSupportTerms (1,2,3,7,5) true (235530409/100000000)
end CoordinateRelation41
def factor41 : Polynomial := [((-746049/1000000),[4, 9]), ((160925509/100000000),[5, 8]), ((-160925509/100000000),[4, 5]), ((746049/1000000),[8]), ((-235530409/100000000),[1]), ((235530409/100000000),[1, 9])]
def factor42 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor43 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor44 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor45 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44, factor45]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state88, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨areaIndex (0,3,1), true, (180359/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((180359/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,8), true, (773/2000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((773/2000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,5,8), true, (158053/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((158053/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,8,9), true, (419979/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((419979/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,4), true, (368989/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((368989/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,5), true, (241631/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((241631/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,4,8), true, (343807/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((343807/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,8), true, (557411/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)
    change (((557411/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,8)) at he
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
  · have he := hb (⟨areaIndex (3,4,5), true, (316833/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((316833/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,4,1), false, (343473/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((343473/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,5,9), true, (37619/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((37619/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,5,1), false, (683167/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((683167/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,5,9), true, (149793/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)
    change (((149793/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,9), true, (13547/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((13547/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,6), true, (16801/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((16801/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,6,8), true, (38349/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((38349/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,6,9), true, (234741/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((234741/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,6), true, (163783/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((163783/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,1,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,6), true, (36577/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((36577/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,7), true, (96863/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((96863/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,7), true, (91153/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((91153/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,7), true, (175417/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((175417/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,6,7), true, (27887/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)
    change (((27887/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,6,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,5,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,7,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,9)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,4,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := (p.lower_separation p.lowerP).1
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,8,4,5) [6, 7] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (3,8,4,5) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation38.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation38.rel.index facts true).getD [] = (CoordinateRelation38.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation38.rel.terms) hs (by decide +kernel) hr
    unfold factor38
    norm_num [CoordinateRelation38.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (4,5,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation39.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation39.rel.index facts true).getD [] = (CoordinateRelation39.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation39.rel.terms) hs (by decide +kernel) hr
    unfold factor39
    norm_num [CoordinateRelation39.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := ear_support_clause hs 0 2 3 7 5 true (3049/10000) (389/625) (3049/10000) (37957921/25000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (0,2,3) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (0,2,3), true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (2,3,7) true (389/625) (96863/250000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (2,3,7), true, (96863/250000)⟩) (by decide +kernel)))
      (square_floor hs (3,7,5) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (3,7,5), true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation40.terms) hs (by decide +kernel) hr
    have hU := hb (⟨areaIndex (0,2,5), false, (268801/500000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,2,5)) ≤ (((268801/500000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds false (Bracket.eval W (0,5,7)) :=
      Bracket.read_sound (b := (0,5,7)) (sg := false) hs (by decide +kernel)
    have hy : 0 ≤ sgArea false (Bracket.eval W (0,5,7)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor40
    norm_num [CoordinateRelation40.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have hr := ear_support_clause hs 1 2 3 7 5 true (3037/5000) (389/625) (3049/10000) (235530409/100000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (1,2,3) true (3037/5000) (368989/1000000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (1,2,3), true, (368989/1000000)⟩) (by decide +kernel)))
      (square_floor hs (2,3,7) true (389/625) (96863/250000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (2,3,7), true, (96863/250000)⟩) (by decide +kernel)))
      (square_floor hs (3,7,5) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨areaIndex (3,7,5), true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation41.terms) hs (by decide +kernel) hr
    have hU := hb (⟨areaIndex (2,5,1), false, (746049/1000000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (2,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (2,5,1)) ≤ (((746049/1000000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (5,1,7)) :=
      Bracket.read_sound (b := (5,1,7)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (5,1,7)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor41
    norm_num [CoordinateRelation41.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := hb (⟨areaIndex (0,2,3), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,2,1), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor43
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor44
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,3,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor45
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((134883/1000000),(374967/1000000)), ((13647/100000),(130769/500000)), ((173937/250000),(408621/500000)), ((19209/31250),(143709/200000)), ((19209/31250),(169741/250000)), ((19209/31250),(816351/1000000)), ((483539/1000000),(3647/6250)), ((43301/200000),(306093/1000000)), ((583143/1000000),(220/251)), ((652859/1000000),(220/251)), ((109409/125000),1), ((136609/1000000),(43927/125000)), ((13647/100000),(366991/1000000)), ((765329/1000000),1)]

def box0 : Box := [((31/251),(116237/250000)), ((31/251),(56939/125000)), ((59881/125000),(220/251)), ((102001/200000),(220/251)), ((23343/55000),(220/251)), ((133763/250000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((622257/1000000),1), ((31/251),(97999/200000)), ((31/251),(31657/55000)), ((135871/250000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(116237/250000)⟩, ⟨0,2,true,(59881/125000)⟩, ⟨0,5,true,(133763/250000)⟩, ⟨1,3,true,(102001/200000)⟩, ⟨1,11,false,(97999/200000)⟩, ⟨2,10,true,(622257/1000000)⟩, ⟨3,13,true,(135871/250000)⟩, ⟨4,1,false,(56939/125000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(116237/250000)), ((31/251),(393233/1000000)), ((606767/1000000),(220/251)), ((257879/500000),(220/251)), ((23343/55000),(220/251)), ((133763/250000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((768281/1000000),1), ((31/251),(242121/500000)), ((31/251),(31657/55000)), ((135871/250000),1)]
def cutGroup1 : List Cut := [⟨4,2,true,(68061/125000)⟩, ⟨5,1,false,(393233/1000000)⟩, ⟨5,2,true,(606767/1000000)⟩, ⟨6,3,true,(257879/500000)⟩, ⟨6,10,true,(19977/31250)⟩, ⟨6,11,false,(242121/500000)⟩, ⟨7,10,true,(718081/1000000)⟩, ⟨8,10,true,(768281/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(116237/250000)), ((31/251),(393233/1000000)), ((606767/1000000),(220/251)), ((257879/500000),(392693/500000)), ((23343/55000),(749557/1000000)), ((133763/250000),(17029/20000)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((768281/1000000),1), ((31/251),(242121/500000)), ((31/251),(366991/1000000)), ((147147/200000),1)]
def cutGroup2 : List Cut := [⟨9,4,false,(754899/1000000)⟩, ⟨10,3,false,(392693/500000)⟩, ⟨11,12,false,(254729/500000)⟩, ⟨12,4,false,(749557/1000000)⟩, ⟨13,12,false,(366991/1000000)⟩, ⟨14,13,true,(636347/1000000)⟩, ⟨15,5,false,(17029/20000)⟩, ⟨15,13,true,(147147/200000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(116237/250000)), ((31/251),(393233/1000000)), ((606767/1000000),(220/251)), ((257879/500000),(392693/500000)), ((23343/55000),(749557/1000000)), ((133763/250000),(17029/20000)), ((360103/1000000),(3647/6250)), ((178499/1000000),(263391/500000)), ((31/251),(220/251)), ((64319/125000),(220/251)), ((768281/1000000),1), ((31/251),(242121/500000)), ((31/251),(366991/1000000)), ((147147/200000),1)]
def cutGroup3 : List Cut := [⟨16,7,true,(178499/1000000)⟩, ⟨17,6,false,(822037/1000000)⟩, ⟨18,7,false,(16391/25000)⟩, ⟨19,6,true,(224993/1000000)⟩, ⟨20,6,false,(3647/6250)⟩, ⟨20,7,false,(263391/500000)⟩, ⟨21,6,true,(360103/1000000)⟩, ⟨22,9,true,(64319/125000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(116237/250000)), ((31/251),(130769/500000)), ((606767/1000000),(220/251)), ((257879/500000),(392693/500000)), ((23343/55000),(749557/1000000)), ((133763/250000),(17029/20000)), ((360103/1000000),(3647/6250)), ((43301/200000),(263391/500000)), ((539939/1000000),(220/251)), ((652859/1000000),(220/251)), ((768281/1000000),1), ((31/251),(242121/500000)), ((31/251),(366991/1000000)), ((147147/200000),1)]
def cutGroup4 : List Cut := [⟨23,8,true,(250439/1000000)⟩, ⟨24,8,true,(453757/1000000)⟩, ⟨25,8,true,(261099/500000)⟩, ⟨26,9,true,(30557/50000)⟩, ⟨27,7,true,(43301/200000)⟩, ⟨28,8,true,(539939/1000000)⟩, ⟨29,9,true,(652859/1000000)⟩, ⟨30,1,false,(130769/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((31/251),(116237/250000)), ((127757/1000000),(130769/500000)), ((173937/250000),(214873/250000)), ((19209/31250),(392693/500000)), ((23343/55000),(749557/1000000)), ((19209/31250),(17029/20000)), ((483539/1000000),(3647/6250)), ((43301/200000),(306093/1000000)), ((539939/1000000),(220/251)), ((652859/1000000),(220/251)), ((768281/1000000),1), ((31/251),(242121/500000)), ((127757/1000000),(366991/1000000)), ((147147/200000),1)]
def cutGroup5 : List Cut := [⟨30,3,true,(19209/31250)⟩, ⟨30,6,true,(483539/1000000)⟩, ⟨30,7,false,(306093/1000000)⟩, ⟨31,5,true,(19209/31250)⟩, ⟨32,2,false,(214873/250000)⟩, ⟨33,12,true,(127757/1000000)⟩, ⟨34,1,true,(127757/1000000)⟩, ⟨35,2,true,(173937/250000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((31/251),(116237/250000)), ((127757/1000000),(130769/500000)), ((173937/250000),(408621/500000)), ((19209/31250),(749557/1000000)), ((19209/31250),(749557/1000000)), ((19209/31250),(816351/1000000)), ((483539/1000000),(3647/6250)), ((43301/200000),(306093/1000000)), ((539939/1000000),(220/251)), ((652859/1000000),(220/251)), ((857931/1000000),1), ((31/251),(473507/1000000)), ((127757/1000000),(366991/1000000)), ((765329/1000000),1)]
def cutGroup6 : List Cut := [⟨36,3,false,(749557/1000000)⟩, ⟨36,4,true,(19209/31250)⟩, ⟨37,11,false,(478143/1000000)⟩, ⟨38,2,false,(408621/500000)⟩, ⟨38,10,true,(857931/1000000)⟩, ⟨38,11,false,(473507/1000000)⟩, ⟨39,5,false,(816351/1000000)⟩, ⟨39,13,true,(765329/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((134883/1000000),(374967/1000000)), ((13647/100000),(130769/500000)), ((173937/250000),(408621/500000)), ((19209/31250),(749557/1000000)), ((19209/31250),(749557/1000000)), ((19209/31250),(816351/1000000)), ((483539/1000000),(3647/6250)), ((43301/200000),(306093/1000000)), ((583143/1000000),(220/251)), ((652859/1000000),(220/251)), ((857931/1000000),1), ((31/251),(363057/1000000)), ((13647/100000),(366991/1000000)), ((765329/1000000),1)]
def cutGroup7 : List Cut := [⟨40,8,true,(542763/1000000)⟩, ⟨41,8,true,(583143/1000000)⟩, ⟨42,0,true,(134883/1000000)⟩, ⟨43,0,false,(460763/1000000)⟩, ⟨43,1,true,(13647/100000)⟩, ⟨0,0,false,(374967/1000000)⟩, ⟨1,11,false,(363057/1000000)⟩, ⟨44,12,true,(13647/100000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def cutGroup8 : List Cut := [⟨45,11,true,(136609/1000000)⟩, ⟨6,11,false,(43927/125000)⟩, ⟨8,10,true,(109409/125000)⟩, ⟨9,4,false,(169741/250000)⟩, ⟨10,3,false,(143709/200000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state88, e.Holds (areaVars W)) :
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
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state88, e.Holds (areaVars W)) : False := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hs hb
  exact factor13.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor13 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : False := by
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
  exact coordinate_false p hs hstate88

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_EF.Rmpmmp
