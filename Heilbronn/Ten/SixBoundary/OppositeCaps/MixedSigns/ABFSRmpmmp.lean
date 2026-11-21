module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABFS
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal

/-! The scalar contradiction of the AB/FS route rmpmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_FS.Rmpmmp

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

def facts : List SFact := [Bracket.fact (2,9,7) false, Bracket.fact (0,5,7) true, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (6,9,2) false, Bracket.fact (7,8,1) false, Bracket.fact (7,8,0) false, Bracket.fact (6,4,2) false, Bracket.fact (5,6,0) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,5) true, Bracket.fact (7,2,8) true, Bracket.fact (7,2,4) true, Bracket.fact (7,2,1) false, Bracket.fact (3,6,5) false, Bracket.fact (6,9,4) false, Bracket.fact (7,0,4) true, Bracket.fact (7,0,3) true, Bracket.fact (1,6,4) true, Bracket.fact (2,6,8) false, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,1,6) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,1,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) true hBHP, base_holds p hc⟩⟩⟩⟩⟩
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
  have hf1 : SFact.Holds W (Bracket.fact (1,6,4) true) := by
    have hout : ¬ InTriangle (W 4) (W 6) (W 1) (W 0) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        ((hP 4)) (p.vertex_edge_nonneg 4 7) (p.vertex_edge_nonneg 4 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 1 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (1,0,4)) (sg := true) ht1 (by decide)) (Bracket.read_sound (b := (0,6,4)) (sg := true) ht1 (by decide))
    apply Bracket.fact_intro (1,6,4) true
    change 0 < sarea (W 1) (W 6) (W 4)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb2 := (Bracket.fact (1,6,4) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (7,0,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 0) (W 7) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 2 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 2).le) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 7 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,1,3)) (sg := true) ht2 (by decide)) (Bracket.read_sound (b := (1,0,3)) (sg := true) ht2 (by decide))
    apply Bracket.fact_intro (7,0,3) true
    change 0 < sarea (W 7) (W 0) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb3 := (Bracket.fact (7,0,3) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (7,0,4) true) := by
    have hout : ¬ InTriangle (W 4) (W 0) (W 7) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 4 (j := 1) (k := 4) (by decide) (by decide)) ((hQ 4).le) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 7 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,1,4)) (sg := true) ht3 (by decide)) (Bracket.read_sound (b := (1,0,4)) (sg := true) ht3 (by decide))
    apply Bracket.fact_intro (7,0,4) true
    change 0 < sarea (W 7) (W 0) (W 4)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb4 := (Bracket.fact (7,0,4) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (6,9,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 6) (W 9) (W 0) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        ((hP 4)) (p.vertex_edge_nonneg 4 6) (p.vertex_edge_nonneg 4 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,0,4)) (sg := true) ht4 (by decide)) (Bracket.read_sound (b := (0,6,4)) (sg := true) ht4 (by decide))
    apply Bracket.fact_intro (6,9,4) false
    exact h
  let tb5 := (Bracket.fact (6,9,4) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (3,6,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 3) (W 6) (W 2) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 5) (by decide) (by decide)) ((hP 5).le) (p.vertex_edge_nonneg 5 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 3 6 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,5)) (sg := true) ht5 (by decide)) (Bracket.read_sound (b := (2,3,5)) (sg := true) ht5 (by decide))
    apply Bracket.fact_intro (3,6,5) false
    exact h
  let tb6 := (Bracket.fact (3,6,5) false) :: tb5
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
  have hf8 : SFact.Holds W (Bracket.fact (7,2,8) true) := by
    have hout : ¬ InTriangle (W 8) (W 2) (W 7) (W 6) :=
      outside_of_support (I := V 3) (J := V 4)
        (by change sarea (V 3) (V 4) (V 3) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 3 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 3).le) ((hP 3).le)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 2 7 8 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,6,8)) (sg := true) ht8 (by decide)) (Bracket.read_sound (b := (6,2,8)) (sg := true) ht8 (by decide))
    apply Bracket.fact_intro (7,2,8) true
    change 0 < sarea (W 7) (W 2) (W 8)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb9 := (Bracket.fact (7,2,8) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (6,8,5) true) := by
    have hout : ¬ InTriangle (W 5) (W 8) (W 6) (W 2) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 6) (by decide) (by decide)) ((hP 5).le) (p.vertex_edge_nonneg 5 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,5)) (sg := true) ht9 (by decide)) (Bracket.read_sound (b := (2,8,5)) (sg := true) ht9 (by decide))
    apply Bracket.fact_intro (6,8,5) true
    change 0 < sarea (W 6) (W 8) (W 5)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb10 := (Bracket.fact (6,8,5) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (6,8,1) true) := by
    have hout : ¬ InTriangle (W 1) (W 8) (W 6) (W 2) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 7 (j := 1) (k := 4) (by decide) (by decide)) ((hP 7).le) (p.vertex_edge_nonneg 7 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,1)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (2,8,1)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (6,8,1) true
    change 0 < sarea (W 6) (W 8) (W 1)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb11 := (Bracket.fact (6,8,1) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (7,8,5) true) := by
    have hout : ¬ InTriangle (W 5) (W 8) (W 7) (W 2) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 5).le) (p.vertex_edge_nonneg 5 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 7 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,2,5)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (2,8,5)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (7,8,5) true
    change 0 < sarea (W 7) (W 8) (W 5)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb12 := (Bracket.fact (7,8,5) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (5,6,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 5) (W 6) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 5) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 5 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,4,0)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (4,5,0)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (5,6,0) false
    exact h
  let tb13 := (Bracket.fact (5,6,0) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (6,4,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 6) (W 4) (W 5) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hP 1)) (p.vertex_edge_nonneg 1 4) (p.vertex_edge_nonneg 1 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 4 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,2)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (5,6,2)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (6,4,2) false
    exact h
  let tb14 := (Bracket.fact (6,4,2) false) :: tb13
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
  have hf19 : SFact.Holds W (Bracket.fact (0,5,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 5) (V 0) (V 1) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 5) (j := 0) (k := 1) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [← sarea_cycle (V 5) (V 0) (V 1)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (2,5,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (0,5,7) true
    change 0 < sarea (W 0) (W 5) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb20 := (Bracket.fact (0,5,7) true) :: tb19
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

def seeds : List Endpoint := [⟨areaIndex (4,5,1), false, (31657/55000)⟩, ⟨areaIndex (2,5,9), false, (189/251)⟩, ⟨areaIndex (2,5,1), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,1,8), false, (189/251)⟩, ⟨areaIndex (0,5,1), false, (41580/63001)⟩, ⟨areaIndex (0,4,8), false, (189/251)⟩, ⟨areaIndex (0,4,1), false, (189/251)⟩, ⟨areaIndex (0,4,5), false, (69/100)⟩, ⟨areaIndex (0,3,7), false, (48400/63001)⟩, ⟨areaIndex (0,3,1), false, (41580/63001)⟩, ⟨areaIndex (0,3,4), false, (2908323117/3465055000)⟩, ⟨areaIndex (0,2,7), false, (514555822101/759275000000)⟩, ⟨areaIndex (0,2,1), false, (5983173/13805000)⟩, ⟨areaIndex (0,2,5), false, (69/100)⟩, ⟨areaIndex (0,2,4), false, (69/100)⟩, ⟨areaIndex (1,7,9), true, (93/1000)⟩, ⟨areaIndex (1,7,8), true, (93/1000)⟩, ⟨areaIndex (5,7,9), true, (93/1000)⟩, ⟨areaIndex (5,1,9), true, (93/1000)⟩, ⟨areaIndex (5,1,8), true, (279/1000)⟩, ⟨areaIndex (5,1,7), true, (93/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,8), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,1), true, (279/1000)⟩, ⟨areaIndex (3,5,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,5), true, (31/251)⟩, ⟨areaIndex (2,7,9), true, (93/1000)⟩, ⟨areaIndex (2,6,8), true, (93/1000)⟩, ⟨areaIndex (2,1,9), true, (93/1000)⟩, ⟨areaIndex (2,1,6), true, (93/1000)⟩, ⟨areaIndex (2,5,1), true, (279/1000)⟩, ⟨areaIndex (2,4,1), true, (23343/55000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,7), true, (93/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (2,3,5), true, (93/1000)⟩, ⟨areaIndex (2,3,4), true, (93/1000)⟩, ⟨areaIndex (0,7,8), true, (279/1000)⟩, ⟨areaIndex (0,6,8), true, (93/1000)⟩, ⟨areaIndex (0,6,7), true, (93/1000)⟩, ⟨areaIndex (0,1,9), true, (93/1000)⟩, ⟨areaIndex (0,1,8), true, (279/1000)⟩, ⟨areaIndex (0,1,6), true, (93/1000)⟩, ⟨areaIndex (0,5,8), true, (279/1000)⟩, ⟨areaIndex (0,5,7), true, (93/1000)⟩, ⟨areaIndex (0,5,6), true, (93/1000)⟩, ⟨areaIndex (0,5,1), true, (279/1000)⟩, ⟨areaIndex (0,4,8), true, (279/1000)⟩, ⟨areaIndex (0,4,6), true, (93/1000)⟩, ⟨areaIndex (0,3,8), true, (93/1000)⟩, ⟨areaIndex (0,3,7), true, (279/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,1), true, (279/1000)⟩, ⟨areaIndex (0,3,5), true, (23343/55000)⟩, ⟨areaIndex (0,3,4), true, (279/1000)⟩, ⟨areaIndex (0,2,7), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (279/1000)⟩, ⟨areaIndex (0,2,4), true, (279/1000)⟩, ⟨areaIndex (0,2,3), true, (93/1000)⟩]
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
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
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
    cap_seed hs (0,3,4) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((2908323117/3465055000))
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
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨2,0,4,1,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,3,4,1,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C5

namespace C6
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C6

namespace C7
def rel : Relation := Relation.six 2 1 0 3 4 6
def clause : Clause := [(rel.index facts false).getD []]
end C7

namespace C8
def rel : Relation := Relation.six 2 1 0 3 4 8
def clause : Clause := [(rel.index facts false).getD []]
end C8

namespace C9
def rel : Relation := Relation.six 2 1 0 4 6 8
def clause : Clause := [(rel.index facts false).getD []]
end C9

namespace C10
def rel : Relation := Relation.six 2 1 0 5 6 8
def clause : Clause := [(rel.index facts false).getD []]
end C10

namespace C11
def rel : Relation := Relation.six 2 1 0 6 7 8
def clause : Clause := [(rel.index facts true).getD []]
end C11

namespace C12
def rel : Relation := Relation.six 3 7 0 2 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C12

namespace C13
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [(rel.index facts true).getD []]
end C13

namespace C14
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C14

namespace C15
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C15

namespace C16
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C16

namespace C17
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C17

namespace C18
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C18

namespace C19
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [(rel.index facts false).getD []]
end C20

namespace C21
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def rel : Relation := Relation.supportPent (5,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def rel : Relation := Relation.supportPent (1,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def rel : Relation := Relation.supportPent (7,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def rel : Relation := Relation.supportPent (2,7,9,1,0) true
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.supportPent (0,1,9,7,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C27

namespace C28
def terms : SignedPoly := [((249/1000),[]), (-1,[(4,5,9)])]
def clause : Clause := [(terms.index facts).getD []]
end C28

namespace C29
def terms : SignedPoly := earSupportTerms (8,4,5,1,0) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C29

namespace C30
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C32

namespace C33
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C33

namespace C34
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [(rel.index facts false).getD []]
end C34

namespace C35
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.six 0 5 2 1 6 8
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C38

namespace C39
def rel : Relation := Relation.six 2 8 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C39

namespace C40
def rel : Relation := Relation.six 5 7 0 3 4 1
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.six 5 7 0 4 1 8
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def rel : Relation := Relation.six 1 7 0 4 5 8
def clause : Clause := [(rel.index facts false).getD []]
end C42

namespace C43
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [(rel.index facts false).getD []]
end C45

namespace C46
def rel : Relation := Relation.quad (4,5,9,1) [7] false
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C47

namespace C48
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [(rel.index facts false).getD []]
end C49

namespace C50
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.six 7 9 0 2 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C52

namespace C53
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [(rel.index facts false).getD []]
end C53

namespace C54
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [(rel.index facts false).getD []]
end C54

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause]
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
    equation_clause hs C7.rel false (by decide) (by decide +kernel),
    equation_clause hs C8.rel false (by decide) (by decide +kernel),
    equation_clause hs C9.rel false (by decide) (by decide +kernel),
    equation_clause hs C10.rel false (by decide) (by decide +kernel),
    equation_clause hs C11.rel true (by decide) (by decide +kernel),
    equation_clause hs C12.rel true (by decide) (by decide +kernel),
    equation_clause hs C13.rel true (by decide) (by decide +kernel),
    equation_clause hs C14.rel true (by decide) (by decide +kernel),
    equation_clause hs C15.rel true (by decide) (by decide +kernel),
    equation_clause hs C16.rel true (by decide) (by decide +kernel),
    equation_clause hs C17.rel false (by decide) (by decide +kernel),
    equation_clause hs C18.rel true (by decide) (by decide +kernel),
    equation_clause hs C19.rel true (by decide) (by decide +kernel),
    equation_clause hs C20.rel false (by decide) (by decide +kernel),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (7,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,7,9,1,0) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,7,2) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C27.terms (by
      have h := p.upper_area.1
      norm_num [C27.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C28.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 4) (by decide) hO
      change sarea (W 4) (W 5) (W 9) < 249/1000 at hcap
      norm_num [C28.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 8 4 5 1 0 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (8,4,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,1) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,1,0) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,1,0) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    equation_clause hs C30.rel true (by decide) (by decide +kernel),
    equation_clause hs C31.rel true (by decide) (by decide +kernel),
    equation_clause hs C32.rel false (by decide) (by decide +kernel),
    equation_clause hs C33.rel false (by decide) (by decide +kernel),
    equation_clause hs C34.rel false (by decide) (by decide +kernel),
    equation_clause hs C35.rel true (by decide) (by decide +kernel),
    equation_clause hs C36.rel true (by decide) (by decide +kernel),
    equation_clause hs C37.rel true (by decide) (by decide +kernel),
    equation_clause hs C38.rel false (by decide) (by decide +kernel),
    equation_clause hs C39.rel false (by decide) (by decide +kernel),
    equation_clause hs C40.rel true (by decide) (by decide +kernel),
    equation_clause hs C41.rel true (by decide) (by decide +kernel),
    equation_clause hs C42.rel false (by decide) (by decide +kernel),
    equation_clause hs C43.rel true (by decide) (by decide +kernel),
    equation_clause hs C44.rel true (by decide) (by decide +kernel),
    equation_clause hs C45.rel false (by decide) (by decide +kernel),
    quad_cost_clause p.domain hs (4,5,9,1) [7] false (by decide +kernel),
    signed_clause hs C47.terms (by simpa [C47.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    equation_clause hs C48.rel true (by decide) (by decide +kernel),
    equation_clause hs C49.rel false (by decide) (by decide +kernel),
    equation_clause hs C50.rel true (by decide) (by decide +kernel),
    equation_clause hs C51.rel true (by decide) (by decide +kernel),
    equation_clause hs C52.rel false (by decide) (by decide +kernel),
    equation_clause hs C53.rel false (by decide) (by decide +kernel),
    equation_clause hs C54.rel false (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [14, 59, 51], ⟨areaIndex (2,4,6), false, (63/125)⟩⟩, ⟨.polynomial 1, [62, 33, 60, 35, 13], ⟨areaIndex (2,4,6), true, (75469/500000)⟩⟩, ⟨.polynomial 2, [41, 34, 39, 36, 1], ⟨areaIndex (2,3,1), true, (3819/40000)⟩⟩, ⟨.polynomial 3, [58, 21, 46, 28, 7], ⟨areaIndex (3,1,9), true, (99119/1000000)⟩⟩, ⟨.polynomial 4, [38, 24, 37, 25, 4], ⟨areaIndex (2,1,7), true, (22731/200000)⟩⟩, ⟨.polynomial 5, [32, 25, 30, 26, 5], ⟨areaIndex (3,1,7), true, (137151/1000000)⟩⟩, ⟨.polynomial 6, [3, 54, 38, 62, 43, 55, 19], ⟨areaIndex (3,1,6), true, (26919/250000)⟩⟩, ⟨.polynomial 7, [64, 39, 58, 4, 61, 41, 19], ⟨areaIndex (3,4,6), true, (6857/40000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (3,4,6), true, (6857/40000)⟩, ⟨areaIndex (3,1,6), true, (26919/250000)⟩, ⟨areaIndex (3,1,7), true, (137151/1000000)⟩, ⟨areaIndex (2,1,7), true, (22731/200000)⟩, ⟨areaIndex (3,1,9), true, (99119/1000000)⟩, ⟨areaIndex (2,3,1), true, (3819/40000)⟩, ⟨areaIndex (2,4,6), true, (75469/500000)⟩, ⟨areaIndex (2,4,6), false, (63/125)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [34, 68, 58, 5, 60, 42, 18], ⟨areaIndex (2,1,8), true, (109677/1000000)⟩⟩, ⟨.polynomial 9, [60, 0, 50, 43, 59, 41, 21], ⟨areaIndex (4,6,8), true, (174473/1000000)⟩⟩, ⟨.polynomial 10, [58, 1, 51, 43, 56, 42, 22], ⟨areaIndex (5,6,8), true, (143269/1000000)⟩⟩, ⟨.polynomial 11, [53, 2, 51, 43, 52, 6, 23], ⟨areaIndex (6,7,8), true, (10779/100000)⟩⟩, ⟨.polynomial 12, [44, 65, 57, 48, 71, 6, 24], ⟨areaIndex (3,6,7), true, (109253/1000000)⟩⟩, ⟨.polynomial 13, [74, 33, 47, 60, 73, 36, 19], ⟨areaIndex (2,5,7), true, (15167/125000)⟩⟩, ⟨.polynomial 14, [73, 65, 12], ⟨areaIndex (0,2,4), true, (168469/500000)⟩⟩, ⟨.polynomial 15, [69, 66, 7], ⟨areaIndex (0,3,4), true, (14297/40000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (0,3,4), true, (14297/40000)⟩, ⟨areaIndex (0,2,4), true, (168469/500000)⟩, ⟨areaIndex (2,5,7), true, (15167/125000)⟩, ⟨areaIndex (3,6,7), true, (109253/1000000)⟩, ⟨areaIndex (6,7,8), true, (10779/100000)⟩, ⟨areaIndex (5,6,8), true, (143269/1000000)⟩, ⟨areaIndex (4,6,8), true, (174473/1000000)⟩, ⟨areaIndex (2,1,8), true, (109677/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [70, 61, 9], ⟨areaIndex (0,3,1), true, (73419/250000)⟩⟩, ⟨.polynomial 17, [71, 59, 4], ⟨areaIndex (0,3,7), true, (295253/1000000)⟩⟩, ⟨.polynomial 18, [69, 59, 8], ⟨areaIndex (0,4,8), true, (360473/1000000)⟩⟩, ⟨.polynomial 19, [67, 60, 8], ⟨areaIndex (0,5,8), true, (329269/1000000)⟩⟩, ⟨.polynomial 20, [62, 61, 8], ⟨areaIndex (0,7,8), true, (29379/100000)⟩⟩, ⟨.polynomial 21, [2, 35], ⟨areaIndex (2,4,8), true, (58669/500000)⟩⟩, ⟨.polynomial 22, [2, 35], ⟨areaIndex (2,5,8), true, (107181/1000000)⟩⟩, ⟨.polynomial 23, [67, 35], ⟨areaIndex (2,1,8), true, (80399/500000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (2,1,8), true, (80399/500000)⟩, ⟨areaIndex (2,5,8), true, (107181/1000000)⟩, ⟨areaIndex (2,4,8), true, (58669/500000)⟩, ⟨areaIndex (0,7,8), true, (29379/100000)⟩, ⟨areaIndex (0,5,8), true, (329269/1000000)⟩, ⟨areaIndex (0,4,8), true, (360473/1000000)⟩, ⟨areaIndex (0,3,7), true, (295253/1000000)⟩, ⟨areaIndex (0,3,1), true, (73419/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [3, 35], ⟨areaIndex (2,7,8), true, (49583/500000)⟩⟩, ⟨.polynomial 25, [83, 37], ⟨areaIndex (2,1,7), true, (80399/500000)⟩⟩, ⟨.polynomial 26, [86, 37], ⟨areaIndex (0,1,7), true, (47087/500000)⟩⟩, ⟨.polynomial 27, [51], ⟨areaIndex (3,4,1), false, (721/1000)⟩⟩, ⟨.polynomial 28, [], ⟨areaIndex (4,5,9), false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,7, false⟩, [43, 27, 80, 88, 76, 15, 52], ⟨areaIndex (5,6,7), true, (96819/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,4, false⟩, [42, 62, 75, 89, 15, 64], ⟨areaIndex (2,4,6), true, (163371/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [43, 63, 76, 90, 15, 70, 58], ⟨areaIndex (3,4,6), true, (44171/200000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (3,4,6), true, (44171/200000)⟩, ⟨areaIndex (2,4,6), true, (163371/1000000)⟩, ⟨areaIndex (5,6,7), true, (96819/1000000)⟩, ⟨areaIndex (4,5,9), false, (249/1000)⟩, ⟨areaIndex (3,4,1), false, (721/1000)⟩, ⟨areaIndex (0,1,7), true, (47087/500000)⟩, ⟨areaIndex (2,1,7), true, (80399/500000)⟩, ⟨areaIndex (2,7,8), true, (49583/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [44, 64, 77, 91, 88, 70, 57], ⟨areaIndex (3,5,6), true, (23523/100000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [45, 65, 78, 92, 15, 69, 27], ⟨areaIndex (3,6,7), true, (145873/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [46, 66, 79, 93, 14, 11, 53], ⟨areaIndex (5,6,8), true, (38341/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 1,8, true⟩, [47, 67, 80, 94, 79, 11], ⟨areaIndex (1,6,8), true, (94371/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,8, true⟩, [48, 68, 81, 95, 15, 11, 52], ⟨areaIndex (6,7,8), true, (2147/15625)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [47, 5, 88, 91, 86, 62, 61], ⟨areaIndex (5,1,6), true, (36889/125000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [46, 4, 80, 92, 81, 34, 53], ⟨areaIndex (1,6,9), true, (4687/50000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 0,2, true⟩, [43, 59, 12, 86, 52, 51], ⟨areaIndex (0,2,7), false, (111323/200000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (0,2,7), false, (111323/200000)⟩, ⟨areaIndex (1,6,9), true, (4687/50000)⟩, ⟨areaIndex (5,1,6), true, (36889/125000)⟩, ⟨areaIndex (6,7,8), true, (2147/15625)⟩, ⟨areaIndex (1,6,8), true, (94371/1000000)⟩, ⟨areaIndex (5,6,8), true, (38341/200000)⟩, ⟨areaIndex (3,6,7), true, (145873/1000000)⟩, ⟨areaIndex (3,5,6), true, (23523/100000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [43, 4, 81, 85, 102, 37, 75], ⟨areaIndex (2,3,6), true, (18661/200000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [42, 58, 70, 27, 101, 90, 84], ⟨areaIndex (0,1,7), true, (2171/15625)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 1,6, false⟩, [43, 59, 71, 28, 74, 4, 3], ⟨areaIndex (1,6,7), true, (118081/1000000)⟩⟩, ⟨.polynomial 29, [24, 46], ⟨areaIndex (4,1,8), true, (213721/1000000)⟩⟩, ⟨.polynomial 0, [103, 95, 13], ⟨areaIndex (0,2,4), true, (349371/1000000)⟩⟩, ⟨.polynomial 30, [99, 96, 13], ⟨areaIndex (0,3,4), true, (81371/200000)⟩⟩, ⟨.polynomial 31, [93, 4, 66], ⟨areaIndex (0,5,1), true, (20309/62500)⟩⟩, ⟨.polynomial 32, [95, 88, 12], ⟨areaIndex (0,5,8), true, (75541/200000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (0,5,8), true, (75541/200000)⟩, ⟨areaIndex (0,5,1), true, (20309/62500)⟩, ⟨areaIndex (0,3,4), true, (81371/200000)⟩, ⟨areaIndex (0,2,4), true, (349371/1000000)⟩, ⟨areaIndex (4,1,8), true, (213721/1000000)⟩, ⟨areaIndex (1,6,7), true, (118081/1000000)⟩, ⟨areaIndex (0,1,7), true, (2171/15625)⟩, ⟨areaIndex (2,3,6), true, (18661/200000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 33, [93, 89, 12], ⟨areaIndex (0,1,8), true, (280371/1000000)⟩⟩, ⟨.polynomial 34, [91, 90, 12], ⟨areaIndex (0,7,8), true, (20213/62500)⟩⟩, ⟨.polynomial 35, [36, 24, 70], ⟨areaIndex (2,5,1), true, (187567/500000)⟩⟩, ⟨.polynomial 36, [71, 21, 8], ⟨areaIndex (5,1,6), true, (3079/10000)⟩⟩, ⟨.polynomial 1, [7, 84, 111, 86, 64], ⟨areaIndex (2,4,6), true, (166039/1000000)⟩⟩, ⟨.polynomial 2, [92, 85, 12, 87, 52], ⟨areaIndex (2,3,1), true, (23933/250000)⟩⟩, ⟨.polynomial 37, [86, 6, 84, 7, 30, 102, 67], ⟨areaIndex (1,6,8), true, (116377/1000000)⟩⟩, ⟨.polynomial 38, [83, 100, 79, 109, 80, 106, 27], ⟨areaIndex (0,5,6), true, (53331/500000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (0,5,6), true, (53331/500000)⟩, ⟨areaIndex (1,6,8), true, (116377/1000000)⟩, ⟨areaIndex (2,3,1), true, (23933/250000)⟩, ⟨areaIndex (2,4,6), true, (166039/1000000)⟩, ⟨areaIndex (5,1,6), true, (3079/10000)⟩, ⟨areaIndex (2,5,1), true, (187567/500000)⟩, ⟨areaIndex (0,7,8), true, (20213/62500)⟩, ⟨areaIndex (0,1,8), true, (280371/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 9, [107, 32, 97, 90, 37, 88, 68], ⟨areaIndex (4,6,8), true, (8117/40000)⟩⟩, ⟨.polynomial 10, [1, 33, 98, 6, 9, 89, 69], ⟨areaIndex (5,6,8), true, (50279/250000)⟩⟩, ⟨.polynomial 11, [100, 34, 8, 90, 99, 32, 70], ⟨areaIndex (6,7,8), true, (34601/250000)⟩⟩, ⟨.polynomial 39, [87, 35, 83, 94, 84, 37, 31], ⟨areaIndex (2,5,8), true, (132603/1000000)⟩⟩, ⟨.polynomial 13, [15, 80, 94, 107, 120, 83, 66], ⟨areaIndex (2,5,7), true, (130027/1000000)⟩⟩, ⟨.polynomial 40, [15, 81, 88, 108, 44, 84, 67], ⟨areaIndex (3,5,7), true, (6947/50000)⟩⟩, ⟨.polynomial 41, [18, 109, 13, 85, 43, 82, 68], ⟨areaIndex (5,7,8), true, (21109/200000)⟩⟩, ⟨.polynomial 42, [85, 21, 15, 84, 44, 83, 70], ⟨areaIndex (1,7,8), true, (5911/50000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (1,7,8), true, (5911/50000)⟩, ⟨areaIndex (5,7,8), true, (21109/200000)⟩, ⟨areaIndex (3,5,7), true, (6947/50000)⟩, ⟨areaIndex (2,5,7), true, (130027/1000000)⟩, ⟨areaIndex (2,5,8), true, (132603/1000000)⟩, ⟨areaIndex (6,7,8), true, (34601/250000)⟩, ⟨areaIndex (5,6,8), true, (50279/250000)⟩, ⟨areaIndex (4,6,8), true, (8117/40000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 14, [123, 115, 11], ⟨areaIndex (0,2,4), true, (352039/1000000)⟩⟩, ⟨.polynomial 43, [119, 9, 32], ⟨areaIndex (0,3,5), true, (108723/250000)⟩⟩, ⟨.polynomial 18, [117, 107, 9], ⟨areaIndex (0,4,8), true, (15557/40000)⟩⟩, ⟨.polynomial 19, [11, 108, 9], ⟨areaIndex (0,5,8), true, (200389/500000)⟩⟩, ⟨.polynomial 44, [113, 109, 13], ⟨areaIndex (0,1,8), true, (302377/1000000)⟩⟩, ⟨.polynomial 20, [111, 110, 10], ⟨areaIndex (0,7,8), true, (81101/250000)⟩⟩, ⟨.polynomial 45, [90, 7, 6], ⟨areaIndex (5,1,8), true, (63353/200000)⟩⟩, ⟨.polynomial 46, [42], ⟨areaIndex (4,1,9), true, (1/5)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (4,1,9), true, (1/5)⟩, ⟨areaIndex (5,1,8), true, (63353/200000)⟩, ⟨areaIndex (0,7,8), true, (81101/250000)⟩, ⟨areaIndex (0,1,8), true, (302377/1000000)⟩, ⟨areaIndex (0,5,8), true, (200389/500000)⟩, ⟨areaIndex (0,4,8), true, (15557/40000)⟩, ⟨areaIndex (0,3,5), true, (108723/250000)⟩, ⟨areaIndex (0,2,4), true, (352039/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 21, [5, 86], ⟨areaIndex (2,4,8), true, (633/5000)⟩⟩, ⟨.polynomial 23, [4, 85], ⟨areaIndex (2,1,8), true, (174271/1000000)⟩⟩, ⟨.polynomial 24, [4, 34], ⟨areaIndex (2,7,8), true, (29579/200000)⟩⟩, ⟨.polynomial 47, [28], ⟨areaIndex (0,3,1), true, (20309/62500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [90, 23, 127, 135, 119, 107, 4], ⟨areaIndex (1,6,9), true, (107421/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,4, false⟩, [89, 109, 122, 136, 12, 111], ⟨areaIndex (2,4,6), true, (166611/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [90, 110, 123, 137, 32, 117, 105], ⟨areaIndex (3,4,6), true, (115731/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [91, 111, 124, 138, 13, 117, 104], ⟨areaIndex (3,5,6), true, (118739/500000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (3,5,6), true, (118739/500000)⟩, ⟨areaIndex (3,4,6), true, (115731/500000)⟩, ⟨areaIndex (2,4,6), true, (166611/1000000)⟩, ⟨areaIndex (1,6,9), true, (107421/1000000)⟩, ⟨areaIndex (0,3,1), true, (20309/62500)⟩, ⟨areaIndex (2,7,8), true, (29579/200000)⟩, ⟨areaIndex (2,1,8), true, (174271/1000000)⟩, ⟨areaIndex (2,4,8), true, (633/5000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [92, 112, 125, 139, 12, 20, 9], ⟨areaIndex (5,6,8), true, (45933/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,8, true⟩, [93, 113, 126, 140, 11, 6, 17], ⟨areaIndex (6,7,8), true, (16883/100000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [92, 3, 133, 136, 129, 20, 105], ⟨areaIndex (5,6,7), true, (9809/100000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,4, true⟩, [88, 26, 124, 134, 97, 10], ⟨areaIndex (2,4,6), false, (503923/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [87, 29, 125, 129, 146, 30, 119], ⟨areaIndex (2,3,6), true, (93337/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [86, 102, 114, 24, 145, 38, 128], ⟨areaIndex (0,1,7), true, (144619/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 1,6, false⟩, [87, 103, 115, 25, 118, 34, 9], ⟨areaIndex (1,6,7), true, (7627/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [87, 107, 108, 110, 138, 31, 132], ⟨areaIndex (0,6,7), true, (95207/1000000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (0,6,7), true, (95207/1000000)⟩, ⟨areaIndex (1,6,7), true, (7627/62500)⟩, ⟨areaIndex (0,1,7), true, (144619/1000000)⟩, ⟨areaIndex (2,3,6), true, (93337/1000000)⟩, ⟨areaIndex (2,4,6), false, (503923/1000000)⟩, ⟨areaIndex (5,6,7), true, (9809/100000)⟩, ⟨areaIndex (6,7,8), true, (16883/100000)⟩, ⟨areaIndex (5,6,8), true, (45933/200000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 29, [21, 91], ⟨areaIndex (4,1,8), true, (23059/100000)⟩⟩, ⟨.polynomial 0, [148, 140, 11], ⟨areaIndex (0,2,4), true, (352611/1000000)⟩⟩, ⟨.polynomial 30, [144, 141, 11], ⟨areaIndex (0,3,4), true, (208731/500000)⟩⟩, ⟨.polynomial 48, [145, 35, 11], ⟨areaIndex (0,3,5), true, (21857/50000)⟩⟩, ⟨.polynomial 31, [139, 6, 112], ⟨areaIndex (0,5,1), true, (330619/1000000)⟩⟩, ⟨.polynomial 32, [37, 134, 12], ⟨areaIndex (0,5,8), true, (429327/1000000)⟩⟩, ⟨.polynomial 34, [6, 135, 12], ⟨areaIndex (0,7,8), true, (357037/1000000)⟩⟩, ⟨.polynomial 36, [115, 12, 8], ⟨areaIndex (5,1,6), true, (156561/500000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (5,1,6), true, (156561/500000)⟩, ⟨areaIndex (0,7,8), true, (357037/1000000)⟩, ⟨areaIndex (0,5,8), true, (429327/1000000)⟩, ⟨areaIndex (0,5,1), true, (330619/1000000)⟩, ⟨areaIndex (0,3,5), true, (21857/50000)⟩, ⟨areaIndex (0,3,4), true, (208731/500000)⟩, ⟨areaIndex (0,2,4), true, (352611/1000000)⟩, ⟨areaIndex (4,1,8), true, (23059/100000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 1, [6, 128, 155, 130, 108], ⟨areaIndex (2,4,6), true, (83367/500000)⟩⟩, ⟨.polynomial 2, [136, 129, 12, 131, 13], ⟨areaIndex (2,3,1), true, (47887/500000)⟩⟩, ⟨.polynomial 49, [158, 26, 141, 132, 104], ⟨areaIndex (2,1,9), true, (126523/1000000)⟩⟩, ⟨.polynomial 37, [131, 5, 129, 6, 25, 43, 112], ⟨areaIndex (1,6,8), true, (64683/500000)⟩⟩, ⟨.polynomial 9, [151, 26, 141, 134, 33, 132, 112], ⟨areaIndex (4,6,8), true, (211921/1000000)⟩⟩, ⟨.polynomial 39, [129, 27, 125, 136, 126, 28, 73], ⟨areaIndex (2,5,8), true, (140363/1000000)⟩⟩, ⟨.polynomial 13, [12, 122, 136, 149, 162, 125, 108], ⟨areaIndex (2,5,7), true, (130427/1000000)⟩⟩, ⟨.polynomial 40, [12, 123, 130, 150, 27, 126, 109], ⟨areaIndex (3,5,7), true, (9007/62500)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (3,5,7), true, (9007/62500)⟩, ⟨areaIndex (2,5,7), true, (130427/1000000)⟩, ⟨areaIndex (2,5,8), true, (140363/1000000)⟩, ⟨areaIndex (4,6,8), true, (211921/1000000)⟩, ⟨areaIndex (1,6,8), true, (64683/500000)⟩, ⟨areaIndex (2,1,9), true, (126523/1000000)⟩, ⟨areaIndex (2,3,1), true, (47887/500000)⟩, ⟨areaIndex (2,4,6), true, (83367/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 41, [15, 151, 35, 127, 37, 124, 110], ⟨areaIndex (5,7,8), true, (5693/50000)⟩⟩, ⟨.polynomial 42, [127, 19, 11, 126, 38, 125, 112], ⟨areaIndex (1,7,8), true, (64889/500000)⟩⟩, ⟨.polynomial 14, [165, 157, 9], ⟨areaIndex (0,2,4), true, (176367/500000)⟩⟩, ⟨.polynomial 18, [158, 148, 6], ⟨areaIndex (0,4,8), true, (397921/1000000)⟩⟩, ⟨.polynomial 44, [153, 149, 8], ⟨areaIndex (0,1,8), true, (157683/500000)⟩⟩, ⟨.polynomial 45, [129, 4, 3], ⟨areaIndex (5,1,8), true, (168319/500000)⟩⟩, ⟨.polynomial 21, [2, 124], ⟨areaIndex (2,4,8), true, (16191/125000)⟩⟩, ⟨.polynomial 23, [2, 123], ⟨areaIndex (2,1,8), true, (181757/1000000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (2,1,8), true, (181757/1000000)⟩, ⟨areaIndex (2,4,8), true, (16191/125000)⟩, ⟨areaIndex (5,1,8), true, (168319/500000)⟩, ⟨areaIndex (0,1,8), true, (157683/500000)⟩, ⟨areaIndex (0,4,8), true, (397921/1000000)⟩, ⟨areaIndex (0,2,4), true, (176367/500000)⟩, ⟨areaIndex (1,7,8), true, (64889/500000)⟩, ⟨areaIndex (5,7,8), true, (5693/50000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 24, [17, 72], ⟨areaIndex (2,7,8), true, (40693/250000)⟩⟩, ⟨.polynomial 47, [20], ⟨areaIndex (0,3,1), true, (330619/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [128, 17, 165, 173, 157, 15, 42], ⟨areaIndex (1,6,9), true, (5597/50000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,4, false⟩, [127, 147, 160, 174, 8, 149], ⟨areaIndex (2,4,6), true, (4169/25000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [128, 148, 161, 175, 25, 155, 143], ⟨areaIndex (3,4,6), true, (116869/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [129, 149, 162, 176, 25, 155, 142], ⟨areaIndex (3,5,6), true, (5949/25000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [130, 150, 163, 177, 24, 16, 8], ⟨areaIndex (5,6,8), true, (48897/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,8, true⟩, [131, 151, 164, 178, 24, 6, 13], ⟨areaIndex (6,7,8), true, (92811/500000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (6,7,8), true, (92811/500000)⟩, ⟨areaIndex (5,6,8), true, (48897/200000)⟩, ⟨areaIndex (3,5,6), true, (5949/25000)⟩, ⟨areaIndex (3,4,6), true, (116869/500000)⟩, ⟨areaIndex (2,4,6), true, (4169/25000)⟩, ⟨areaIndex (1,6,9), true, (5597/50000)⟩, ⟨areaIndex (0,3,1), true, (330619/1000000)⟩, ⟨areaIndex (2,7,8), true, (40693/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [130, 3, 171, 174, 167, 16, 143], ⟨areaIndex (5,6,7), true, (98663/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,4, true⟩, [126, 20, 162, 172, 135, 10], ⟨areaIndex (2,4,6), false, (251781/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [125, 22, 163, 167, 184, 24, 157], ⟨areaIndex (2,3,6), true, (46671/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [124, 140, 152, 20, 183, 30, 166], ⟨areaIndex (0,1,7), true, (3633/25000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 1,6, false⟩, [125, 141, 153, 21, 156, 28, 9], ⟨areaIndex (1,6,7), true, (123467/1000000)⟩⟩, ⟨.polynomial 29, [17, 128], ⟨areaIndex (4,1,8), true, (235923/1000000)⟩⟩, ⟨.polynomial 0, [185, 177, 10], ⟨areaIndex (0,2,4), true, (8819/25000)⟩⟩, ⟨.polynomial 30, [181, 178, 10], ⟨areaIndex (0,3,4), true, (209869/500000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (0,3,4), true, (209869/500000)⟩, ⟨areaIndex (0,2,4), true, (8819/25000)⟩, ⟨areaIndex (4,1,8), true, (235923/1000000)⟩, ⟨areaIndex (1,6,7), true, (123467/1000000)⟩, ⟨areaIndex (0,1,7), true, (3633/25000)⟩, ⟨areaIndex (2,3,6), true, (46671/500000)⟩, ⟨areaIndex (2,4,6), false, (251781/500000)⟩, ⟨areaIndex (5,6,7), true, (98663/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 48, [182, 72, 10], ⟨areaIndex (0,3,5), true, (218811/500000)⟩⟩, ⟨.polynomial 31, [176, 5, 149], ⟨areaIndex (0,5,1), true, (8283/25000)⟩⟩, ⟨.polynomial 32, [74, 171, 11], ⟨areaIndex (0,5,8), true, (444147/1000000)⟩⟩, ⟨.polynomial 34, [43, 172, 11], ⟨areaIndex (0,7,8), true, (373829/1000000)⟩⟩, ⟨.polynomial 36, [152, 11, 7], ⟨areaIndex (5,1,6), true, (31513/100000)⟩⟩, ⟨.polynomial 1, [6, 165, 192, 167, 145], ⟨areaIndex (2,4,6), true, (83383/500000)⟩⟩, ⟨.polynomial 2, [173, 166, 11, 168, 12], ⟨areaIndex (2,3,1), true, (95847/1000000)⟩⟩, ⟨.polynomial 37, [167, 4, 165, 5, 23, 79, 148], ⟨areaIndex (1,6,8), true, (26523/200000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (1,6,8), true, (26523/200000)⟩, ⟨areaIndex (2,3,1), true, (95847/1000000)⟩, ⟨areaIndex (2,4,6), true, (83383/500000)⟩, ⟨areaIndex (5,1,6), true, (31513/100000)⟩, ⟨areaIndex (0,7,8), true, (373829/1000000)⟩, ⟨areaIndex (0,5,8), true, (444147/1000000)⟩, ⟨areaIndex (0,5,1), true, (8283/25000)⟩, ⟨areaIndex (0,3,5), true, (218811/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 9, [187, 24, 177, 170, 28, 168, 148], ⟨areaIndex (4,6,8), true, (107729/500000)⟩⟩, ⟨.polynomial 13, [10, 157, 171, 184, 197, 160, 143], ⟨areaIndex (2,5,7), true, (65223/500000)⟩⟩, ⟨.polynomial 40, [10, 158, 165, 185, 24, 161, 144], ⟨areaIndex (3,5,7), true, (72547/500000)⟩⟩, ⟨.polynomial 41, [13, 186, 30, 162, 31, 159, 145], ⟨areaIndex (5,7,8), true, (58617/500000)⟩⟩, ⟨.polynomial 42, [162, 16, 9, 161, 32, 160, 147], ⟨areaIndex (1,7,8), true, (66541/500000)⟩⟩, ⟨.polynomial 14, [200, 192, 7], ⟨areaIndex (0,2,4), true, (176383/500000)⟩⟩, ⟨.polynomial 18, [193, 183, 5], ⟨areaIndex (0,4,8), true, (200729/500000)⟩⟩, ⟨.polynomial 44, [188, 184, 7], ⟨areaIndex (0,1,8), true, (63723/200000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (0,1,8), true, (63723/200000)⟩, ⟨areaIndex (0,4,8), true, (200729/500000)⟩, ⟨areaIndex (0,2,4), true, (176383/500000)⟩, ⟨areaIndex (1,7,8), true, (66541/500000)⟩, ⟨areaIndex (5,7,8), true, (58617/500000)⟩, ⟨areaIndex (3,5,7), true, (72547/500000)⟩, ⟨areaIndex (2,5,7), true, (65223/500000)⟩, ⟨areaIndex (4,6,8), true, (107729/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 45, [164, 4, 3], ⟨areaIndex (5,1,8), true, (85829/250000)⟩⟩, ⟨.polynomial 21, [2, 159], ⟨areaIndex (2,4,8), true, (130679/1000000)⟩⟩, ⟨.polynomial 22, [15, 159], ⟨areaIndex (2,5,8), true, (5783/40000)⟩⟩, ⟨.polynomial 23, [3, 159], ⟨areaIndex (2,1,8), true, (183629/1000000)⟩⟩, ⟨.polynomial 24, [16, 108], ⟨areaIndex (2,7,8), true, (42607/250000)⟩⟩, ⟨.polynomial 47, [19], ⟨areaIndex (0,3,1), true, (8283/25000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,4, false⟩, [162, 182, 195, 209, 8, 184], ⟨areaIndex (2,4,6), true, (166767/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [163, 183, 196, 210, 23, 190, 178], ⟨areaIndex (3,4,6), true, (117113/500000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (3,4,6), true, (117113/500000)⟩, ⟨areaIndex (2,4,6), true, (166767/1000000)⟩, ⟨areaIndex (0,3,1), true, (8283/25000)⟩, ⟨areaIndex (2,7,8), true, (42607/250000)⟩, ⟨areaIndex (2,1,8), true, (183629/1000000)⟩, ⟨areaIndex (2,5,8), true, (5783/40000)⟩, ⟨areaIndex (2,4,8), true, (130679/1000000)⟩, ⟨areaIndex (5,1,8), true, (85829/250000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [164, 184, 197, 211, 23, 190, 177], ⟨areaIndex (3,5,6), true, (14879/62500)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [165, 185, 198, 212, 22, 6, 8], ⟨areaIndex (5,6,8), true, (125751/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,8, true⟩, [166, 186, 199, 213, 22, 5, 13], ⟨areaIndex (6,7,8), true, (96377/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [165, 3, 206, 209, 202, 16, 178], ⟨areaIndex (5,6,7), true, (24693/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,4, true⟩, [161, 19, 197, 207, 170, 10], ⟨areaIndex (2,4,6), false, (25171/50000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [160, 21, 198, 202, 219, 22, 192], ⟨areaIndex (2,3,6), true, (93351/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [159, 175, 187, 20, 218, 28, 201], ⟨areaIndex (0,1,7), true, (72703/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 1,6, false⟩, [160, 176, 188, 21, 191, 26, 44], ⟨areaIndex (1,6,7), true, (24743/200000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (1,6,7), true, (24743/200000)⟩, ⟨areaIndex (0,1,7), true, (72703/500000)⟩, ⟨areaIndex (2,3,6), true, (93351/1000000)⟩, ⟨areaIndex (2,4,6), false, (25171/50000)⟩, ⟨areaIndex (5,6,7), true, (24693/250000)⟩, ⟨areaIndex (6,7,8), true, (96377/500000)⟩, ⟨areaIndex (5,6,8), true, (125751/500000)⟩, ⟨areaIndex (3,5,6), true, (14879/62500)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 29, [17, 163], ⟨areaIndex (4,1,8), true, (11901/50000)⟩⟩, ⟨.polynomial 0, [220, 212, 10], ⟨areaIndex (0,2,4), true, (352767/1000000)⟩⟩, ⟨.polynomial 30, [216, 213, 10], ⟨areaIndex (0,3,4), true, (210113/500000)⟩⟩, ⟨.polynomial 48, [217, 107, 10], ⟨areaIndex (0,3,5), true, (218863/500000)⟩⟩, ⟨.polynomial 31, [211, 5, 184], ⟨areaIndex (0,5,1), true, (165703/500000)⟩⟩, ⟨.polynomial 32, [109, 206, 11], ⟨areaIndex (0,5,8), true, (112791/250000)⟩⟩, ⟨.polynomial 34, [78, 207, 11], ⟨areaIndex (0,7,8), true, (380961/1000000)⟩⟩, ⟨.polynomial 36, [187, 11, 7], ⟨areaIndex (5,1,6), true, (315487/1000000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (5,1,6), true, (315487/1000000)⟩, ⟨areaIndex (0,7,8), true, (380961/1000000)⟩, ⟨areaIndex (0,5,8), true, (112791/250000)⟩, ⟨areaIndex (0,5,1), true, (165703/500000)⟩, ⟨areaIndex (0,3,5), true, (218863/500000)⟩, ⟨areaIndex (0,3,4), true, (210113/500000)⟩, ⟨areaIndex (0,2,4), true, (352767/1000000)⟩, ⟨areaIndex (4,1,8), true, (11901/50000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 2, [207, 200, 10, 202, 11], ⟨areaIndex (2,3,1), true, (95881/1000000)⟩⟩, ⟨.polynomial 37, [201, 3, 199, 4, 21, 113, 182], ⟨areaIndex (1,6,8), true, (66931/500000)⟩⟩, ⟨.polynomial 9, [221, 22, 211, 204, 27, 202, 182], ⟨areaIndex (4,6,8), true, (108309/500000)⟩⟩, ⟨.polynomial 50, [7, 203, 196, 230, 6, 13, 180], ⟨areaIndex (2,5,6), true, (4209/25000)⟩⟩, ⟨.polynomial 13, [10, 192, 206, 219, 232, 195, 178], ⟨areaIndex (2,5,7), true, (130447/1000000)⟩⟩, ⟨.polynomial 40, [10, 193, 200, 220, 23, 196, 179], ⟨areaIndex (3,5,7), true, (3631/25000)⟩⟩, ⟨.polynomial 41, [13, 221, 30, 197, 31, 194, 180], ⟨areaIndex (5,7,8), true, (29583/250000)⟩⟩, ⟨.polynomial 42, [197, 16, 9, 196, 32, 195, 182], ⟨areaIndex (1,7,8), true, (33629/250000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (1,7,8), true, (33629/250000)⟩, ⟨areaIndex (5,7,8), true, (29583/250000)⟩, ⟨areaIndex (3,5,7), true, (3631/25000)⟩, ⟨areaIndex (2,5,7), true, (130447/1000000)⟩, ⟨areaIndex (2,5,6), true, (4209/25000)⟩, ⟨areaIndex (4,6,8), true, (108309/500000)⟩, ⟨areaIndex (1,6,8), true, (66931/500000)⟩, ⟨areaIndex (2,3,1), true, (95881/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 51, [235, 120, 4], ⟨areaIndex (0,2,5), true, (184011/500000)⟩⟩, ⟨.polynomial 18, [228, 218, 6], ⟨areaIndex (0,4,8), true, (201309/500000)⟩⟩, ⟨.polynomial 44, [223, 219, 8], ⟨areaIndex (0,1,8), true, (159931/500000)⟩⟩, ⟨.polynomial 45, [199, 4, 3], ⟨areaIndex (5,1,8), true, (43231/125000)⟩⟩, ⟨.polynomial 21, [2, 194], ⟨areaIndex (2,4,8), true, (131057/1000000)⟩⟩, ⟨.polynomial 22, [15, 194], ⟨areaIndex (2,5,8), true, (146859/1000000)⟩⟩, ⟨.polynomial 23, [3, 194], ⟨areaIndex (2,1,8), true, (46087/250000)⟩⟩, ⟨.polynomial 24, [16, 143], ⟨areaIndex (2,7,8), true, (173679/1000000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (2,7,8), true, (173679/1000000)⟩, ⟨areaIndex (2,1,8), true, (46087/250000)⟩, ⟨areaIndex (2,5,8), true, (146859/1000000)⟩, ⟨areaIndex (2,4,8), true, (131057/1000000)⟩, ⟨areaIndex (5,1,8), true, (43231/125000)⟩, ⟨areaIndex (0,1,8), true, (159931/500000)⟩, ⟨areaIndex (0,4,8), true, (201309/500000)⟩, ⟨areaIndex (0,2,5), true, (184011/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 47, [19], ⟨areaIndex (0,3,1), true, (165703/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [197, 217, 230, 244, 22, 224, 212], ⟨areaIndex (3,4,6), true, (234331/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [198, 218, 231, 245, 22, 224, 211], ⟨areaIndex (3,5,6), true, (119043/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [199, 219, 232, 246, 21, 5, 7], ⟨areaIndex (5,6,8), true, (50971/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,8, true⟩, [200, 220, 233, 247, 21, 4, 12], ⟨areaIndex (6,7,8), true, (195801/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [199, 3, 240, 243, 236, 15, 212], ⟨areaIndex (5,6,7), true, (24697/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,4, true⟩, [195, 19, 231, 241, 204, 9], ⟨areaIndex (2,4,6), false, (503373/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [194, 21, 232, 236, 253, 22, 226], ⟨areaIndex (2,3,6), true, (18671/200000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (2,3,6), true, (18671/200000)⟩, ⟨areaIndex (2,4,6), false, (503373/1000000)⟩, ⟨areaIndex (5,6,7), true, (24697/250000)⟩, ⟨areaIndex (6,7,8), true, (195801/1000000)⟩, ⟨areaIndex (5,6,8), true, (50971/200000)⟩, ⟨areaIndex (3,5,6), true, (119043/500000)⟩, ⟨areaIndex (3,4,6), true, (234331/1000000)⟩, ⟨areaIndex (0,3,1), true, (165703/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [193, 209, 221, 19, 252, 27, 235], ⟨areaIndex (0,1,7), true, (145417/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 1,6, false⟩, [194, 210, 222, 20, 225, 25, 78], ⟨areaIndex (1,6,7), true, (1547/12500)⟩⟩, ⟨.polynomial 29, [16, 197], ⟨areaIndex (4,1,8), true, (59677/250000)⟩⟩, ⟨.polynomial 30, [249, 246, 9], ⟨areaIndex (0,3,4), true, (420331/1000000)⟩⟩, ⟨.polynomial 48, [250, 140, 9], ⟨areaIndex (0,3,5), true, (109437/250000)⟩⟩, ⟨.polynomial 31, [244, 4, 217], ⟨areaIndex (0,5,1), true, (331417/1000000)⟩⟩, ⟨.polynomial 32, [142, 239, 10], ⟨areaIndex (0,5,8), true, (454517/1000000)⟩⟩, ⟨.polynomial 34, [111, 240, 10], ⟨areaIndex (0,7,8), true, (48001/125000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (0,7,8), true, (48001/125000)⟩, ⟨areaIndex (0,5,8), true, (454517/1000000)⟩, ⟨areaIndex (0,5,1), true, (331417/1000000)⟩, ⟨areaIndex (0,3,5), true, (109437/250000)⟩, ⟨areaIndex (0,3,4), true, (420331/1000000)⟩, ⟨areaIndex (4,1,8), true, (59677/250000)⟩, ⟨areaIndex (1,6,7), true, (1547/12500)⟩, ⟨areaIndex (0,1,7), true, (145417/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 36, [220, 10, 6], ⟨areaIndex (5,1,6), true, (78887/250000)⟩⟩, ⟨.polynomial 2, [240, 233, 9, 235, 10], ⟨areaIndex (2,3,1), true, (47947/500000)⟩⟩, ⟨.polynomial 37, [234, 3, 232, 4, 19, 146, 215], ⟨areaIndex (1,6,8), true, (134427/1000000)⟩⟩, ⟨.polynomial 9, [254, 20, 244, 237, 25, 235, 215], ⟨areaIndex (4,6,8), true, (108511/500000)⟩⟩, ⟨.polynomial 50, [7, 236, 229, 263, 6, 12, 213], ⟨areaIndex (2,5,6), true, (168367/1000000)⟩⟩, ⟨.polynomial 40, [9, 225, 232, 252, 20, 228, 211], ⟨areaIndex (3,5,7), true, (9079/62500)⟩⟩, ⟨.polynomial 41, [11, 253, 27, 229, 28, 226, 212], ⟨areaIndex (5,7,8), true, (59357/500000)⟩⟩, ⟨.polynomial 42, [229, 14, 8, 228, 29, 227, 214], ⟨areaIndex (1,7,8), true, (67563/500000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (1,7,8), true, (67563/500000)⟩, ⟨areaIndex (5,7,8), true, (59357/500000)⟩, ⟨areaIndex (3,5,7), true, (9079/62500)⟩, ⟨areaIndex (2,5,6), true, (168367/1000000)⟩, ⟨areaIndex (4,6,8), true, (108511/500000)⟩, ⟨areaIndex (1,6,8), true, (134427/1000000)⟩, ⟨areaIndex (2,3,1), true, (47947/500000)⟩, ⟨areaIndex (5,1,6), true, (78887/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 52, [31, 223, 10, 237, 268, 225, 210], ⟨areaIndex (0,7,9), true, (108413/1000000)⟩⟩, ⟨.polynomial 51, [268, 153, 4], ⟨areaIndex (0,2,5), true, (368029/1000000)⟩⟩, ⟨.polynomial 18, [261, 251, 6], ⟨areaIndex (0,4,8), true, (201511/500000)⟩⟩, ⟨.polynomial 44, [256, 252, 8], ⟨areaIndex (0,1,8), true, (320427/1000000)⟩⟩, ⟨.polynomial 45, [232, 5, 4], ⟨areaIndex (5,1,8), true, (8671/25000)⟩⟩, ⟨.polynomial 22, [14, 226], ⟨areaIndex (2,5,8), true, (147951/1000000)⟩⟩, ⟨.polynomial 23, [2, 226], ⟨areaIndex (2,1,8), true, (92337/500000)⟩⟩, ⟨.polynomial 24, [15, 175], ⟨areaIndex (2,7,8), true, (43767/250000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (2,7,8), true, (43767/250000)⟩, ⟨areaIndex (2,1,8), true, (92337/500000)⟩, ⟨areaIndex (2,5,8), true, (147951/1000000)⟩, ⟨areaIndex (5,1,8), true, (8671/25000)⟩, ⟨areaIndex (0,1,8), true, (320427/1000000)⟩, ⟨areaIndex (0,4,8), true, (201511/500000)⟩, ⟨areaIndex (0,2,5), true, (368029/1000000)⟩, ⟨areaIndex (0,7,9), true, (108413/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 47, [18], ⟨areaIndex (0,3,1), true, (331417/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [229, 249, 262, 276, 21, 256, 244], ⟨areaIndex (3,4,6), true, (234353/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [230, 250, 263, 277, 21, 256, 243], ⟨areaIndex (3,5,6), true, (238091/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [231, 251, 264, 278, 20, 5, 6], ⟨areaIndex (5,6,8), true, (256411/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,8, true⟩, [232, 252, 265, 279, 20, 4, 12], ⟨areaIndex (6,7,8), true, (197101/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [233, 253, 266, 280, 12, 250, 236], ⟨areaIndex (6,7,9), true, (96307/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [232, 4, 273, 276, 269, 16, 245], ⟨areaIndex (5,6,7), true, (9879/100000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [226, 20, 264, 268, 285, 21, 258], ⟨areaIndex (2,3,6), true, (93357/1000000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (2,3,6), true, (93357/1000000)⟩, ⟨areaIndex (5,6,7), true, (9879/100000)⟩, ⟨areaIndex (6,7,9), true, (96307/1000000)⟩, ⟨areaIndex (6,7,8), true, (197101/1000000)⟩, ⟨areaIndex (5,6,8), true, (256411/1000000)⟩, ⟨areaIndex (3,5,6), true, (238091/1000000)⟩, ⟨areaIndex (3,4,6), true, (234353/1000000)⟩, ⟨areaIndex (0,3,1), true, (331417/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [225, 241, 253, 51, 284, 26, 267], ⟨areaIndex (0,1,7), true, (72709/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 1,6, false⟩, [226, 242, 254, 52, 257, 24, 110], ⟨areaIndex (1,6,7), true, (123767/1000000)⟩⟩, ⟨.polynomial 29, [15, 229], ⟨areaIndex (4,1,8), true, (59737/250000)⟩⟩, ⟨.polynomial 30, [281, 278, 9], ⟨areaIndex (0,3,4), true, (420353/1000000)⟩⟩, ⟨.polynomial 48, [282, 172, 9], ⟨areaIndex (0,3,5), true, (437753/1000000)⟩⟩, ⟨.polynomial 31, [276, 4, 249], ⟨areaIndex (0,5,1), true, (165709/500000)⟩⟩, ⟨.polynomial 32, [174, 271, 10], ⟨areaIndex (0,5,8), true, (456073/1000000)⟩⟩, ⟨.polynomial 34, [143, 272, 10], ⟨areaIndex (0,7,8), true, (96327/250000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (0,7,8), true, (96327/250000)⟩, ⟨areaIndex (0,5,8), true, (456073/1000000)⟩, ⟨areaIndex (0,5,1), true, (165709/500000)⟩, ⟨areaIndex (0,3,5), true, (437753/1000000)⟩, ⟨areaIndex (0,3,4), true, (420353/1000000)⟩, ⟨areaIndex (4,1,8), true, (59737/250000)⟩, ⟨areaIndex (1,6,7), true, (123767/1000000)⟩, ⟨areaIndex (0,1,7), true, (72709/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 36, [252, 9, 6], ⟨areaIndex (5,1,6), true, (315557/1000000)⟩⟩, ⟨.polynomial 37, [265, 2, 263, 3, 18, 177, 246], ⟨areaIndex (1,6,8), true, (134687/1000000)⟩⟩, ⟨.polynomial 9, [285, 19, 275, 268, 23, 266, 246], ⟨areaIndex (4,6,8), true, (108589/500000)⟩⟩, ⟨.polynomial 50, [6, 267, 260, 294, 5, 11, 244], ⟨areaIndex (2,5,6), true, (168369/1000000)⟩⟩, ⟨.polynomial 40, [8, 256, 263, 283, 19, 259, 242], ⟨areaIndex (3,5,7), true, (36317/250000)⟩⟩, ⟨.polynomial 41, [10, 284, 25, 260, 26, 257, 243], ⟨areaIndex (5,7,8), true, (118863/1000000)⟩⟩, ⟨.polynomial 42, [260, 13, 7, 259, 27, 258, 245], ⟨areaIndex (1,7,8), true, (13539/100000)⟩⟩, ⟨.polynomial 52, [29, 254, 9, 268, 299, 256, 241], ⟨areaIndex (0,7,9), true, (54207/500000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (0,7,9), true, (54207/500000)⟩, ⟨areaIndex (1,7,8), true, (13539/100000)⟩, ⟨areaIndex (5,7,8), true, (118863/1000000)⟩, ⟨areaIndex (3,5,7), true, (36317/250000)⟩, ⟨areaIndex (2,5,6), true, (168369/1000000)⟩, ⟨areaIndex (4,6,8), true, (108589/500000)⟩, ⟨areaIndex (1,6,8), true, (134687/1000000)⟩, ⟨areaIndex (5,1,6), true, (315557/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 51, [299, 184, 4], ⟨areaIndex (0,2,5), true, (368031/1000000)⟩⟩, ⟨.polynomial 18, [292, 282, 6], ⟨areaIndex (0,4,8), true, (201589/500000)⟩⟩, ⟨.polynomial 53, [289, 2, 259], ⟨areaIndex (0,5,9), true, (147207/500000)⟩⟩, ⟨.polynomial 44, [288, 284, 9], ⟨areaIndex (0,1,8), true, (320687/1000000)⟩⟩, ⟨.polynomial 45, [264, 6, 5], ⟨areaIndex (5,1,8), true, (347253/1000000)⟩⟩, ⟨.polynomial 21, [3, 259], ⟨areaIndex (2,4,8), true, (131239/1000000)⟩⟩, ⟨.polynomial 22, [15, 259], ⟨areaIndex (2,5,8), true, (148457/1000000)⟩⟩, ⟨.polynomial 23, [3, 259], ⟨areaIndex (2,1,8), true, (23103/125000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (2,1,8), true, (23103/125000)⟩, ⟨areaIndex (2,5,8), true, (148457/1000000)⟩, ⟨areaIndex (2,4,8), true, (131239/1000000)⟩, ⟨areaIndex (5,1,8), true, (347253/1000000)⟩, ⟨areaIndex (0,1,8), true, (320687/1000000)⟩, ⟨areaIndex (0,5,9), true, (147207/500000)⟩, ⟨areaIndex (0,4,8), true, (201589/500000)⟩, ⟨areaIndex (0,2,5), true, (368031/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 24, [16, 208], ⟨areaIndex (2,7,8), true, (175661/1000000)⟩⟩, ⟨.polynomial 47, [19], ⟨areaIndex (0,3,1), true, (165709/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [262, 282, 295, 309, 22, 289, 277], ⟨areaIndex (3,4,6), true, (117179/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [263, 283, 296, 310, 22, 289, 276], ⟨areaIndex (3,5,6), true, (59523/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [264, 284, 297, 311, 21, 5, 7], ⟨areaIndex (5,6,8), true, (128561/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,8, true⟩, [265, 285, 298, 312, 21, 4, 14], ⟨areaIndex (6,7,8), true, (98829/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [264, 3, 305, 308, 301, 17, 277], ⟨areaIndex (5,6,7), true, (98791/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,4, true⟩, [260, 20, 296, 306, 269, 9], ⟨areaIndex (2,4,6), false, (10067/20000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (2,4,6), false, (10067/20000)⟩, ⟨areaIndex (5,6,7), true, (98791/1000000)⟩, ⟨areaIndex (6,7,8), true, (98829/500000)⟩, ⟨areaIndex (5,6,8), true, (128561/500000)⟩, ⟨areaIndex (3,5,6), true, (59523/250000)⟩, ⟨areaIndex (3,4,6), true, (117179/500000)⟩, ⟨areaIndex (0,3,1), true, (165709/500000)⟩, ⟨areaIndex (2,7,8), true, (175661/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,5,9), 7, 1,6, false⟩, [257, 273, 285, 83, 288, 23, 141], ⟨areaIndex (1,6,7), true, (15471/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [257, 277, 278, 280, 95, 16, 317], ⟨areaIndex (0,2,7), true, (38163/125000)⟩⟩, ⟨.polynomial 29, [16, 261], ⟨areaIndex (4,1,8), true, (747/3125)⟩⟩, ⟨.polynomial 48, [313, 203, 7], ⟨areaIndex (0,3,5), true, (218877/500000)⟩⟩, ⟨.polynomial 32, [204, 301, 7], ⟨areaIndex (0,5,8), true, (28549/62500)⟩⟩, ⟨.polynomial 34, [173, 302, 7], ⟨areaIndex (0,7,8), true, (77173/200000)⟩⟩, ⟨.polynomial 36, [282, 7, 5], ⟨areaIndex (5,1,6), true, (315559/1000000)⟩⟩, ⟨.polynomial 54, [8, 280, 41], ⟨areaIndex (5,6,9), true, (144049/500000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (5,6,9), true, (144049/500000)⟩, ⟨areaIndex (5,1,6), true, (315559/1000000)⟩, ⟨areaIndex (0,7,8), true, (77173/200000)⟩, ⟨areaIndex (0,5,8), true, (28549/62500)⟩, ⟨areaIndex (0,3,5), true, (218877/500000)⟩, ⟨areaIndex (4,1,8), true, (747/3125)⟩, ⟨areaIndex (0,2,7), true, (38163/125000)⟩, ⟨areaIndex (1,6,7), true, (15471/125000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 2, [303, 296, 40, 298, 8], ⟨areaIndex (2,3,1), true, (959/10000)⟩⟩, ⟨.polynomial 37, [297, 4, 295, 35, 17, 209, 278], ⟨areaIndex (1,6,8), true, (67403/500000)⟩⟩, ⟨.polynomial 9, [317, 18, 307, 300, 24, 298, 278], ⟨areaIndex (4,6,8), true, (54311/250000)⟩⟩, ⟨.polynomial 41, [8, 314, 23, 290, 25, 287, 273], ⟨areaIndex (5,7,8), true, (59463/500000)⟩⟩, ⟨.polynomial 42, [290, 43, 7, 289, 26, 288, 275], ⟨areaIndex (1,7,8), true, (135507/1000000)⟩⟩, ⟨.polynomial 18, [320, 310, 2], ⟨areaIndex (0,4,8), true, (100811/250000)⟩⟩, ⟨.polynomial 44, [315, 311, 4], ⟨areaIndex (0,1,8), true, (160403/500000)⟩⟩, ⟨.polynomial 45, [291, 3, 2], ⟨areaIndex (5,1,8), true, (347433/1000000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (5,1,8), true, (347433/1000000)⟩, ⟨areaIndex (0,1,8), true, (160403/500000)⟩, ⟨areaIndex (0,4,8), true, (100811/250000)⟩, ⟨areaIndex (1,7,8), true, (135507/1000000)⟩, ⟨areaIndex (5,7,8), true, (59463/500000)⟩, ⟨areaIndex (4,6,8), true, (54311/250000)⟩, ⟨areaIndex (1,6,8), true, (67403/500000)⟩, ⟨areaIndex (2,3,1), true, (959/10000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 21, [2, 286], ⟨areaIndex (2,4,8), true, (131261/1000000)⟩⟩, ⟨.polynomial 22, [12, 286], ⟨areaIndex (2,5,8), true, (148689/1000000)⟩⟩, ⟨.polynomial 23, [3, 286], ⟨areaIndex (2,1,8), true, (46223/250000)⟩⟩, ⟨.polynomial 24, [13, 235], ⟨areaIndex (2,7,8), true, (35183/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [288, 308, 321, 335, 15, 2, 4], ⟨areaIndex (5,6,8), true, (128723/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,8, true⟩, [289, 309, 322, 336, 15, 1, 8], ⟨areaIndex (6,7,8), true, (197899/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,4, true⟩, [283, 11, 319, 329, 292, 5], ⟨areaIndex (2,4,6), false, (125837/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [282, 13, 320, 324, 341, 14, 314], ⟨areaIndex (2,3,6), true, (46679/500000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (2,3,6), true, (46679/500000)⟩, ⟨areaIndex (2,4,6), false, (125837/250000)⟩, ⟨areaIndex (6,7,8), true, (197899/1000000)⟩, ⟨areaIndex (5,6,8), true, (128723/500000)⟩, ⟨areaIndex (2,7,8), true, (35183/200000)⟩, ⟨areaIndex (2,1,8), true, (46223/250000)⟩, ⟨areaIndex (2,5,8), true, (148689/1000000)⟩, ⟨areaIndex (2,4,8), true, (131261/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 29, [10, 283], ⟨areaIndex (4,1,8), true, (239079/1000000)⟩⟩, ⟨.polynomial 32, [225, 322, 4], ⟨areaIndex (0,5,8), true, (114277/250000)⟩⟩, ⟨.polynomial 34, [194, 323, 4], ⟨areaIndex (0,7,8), true, (193053/500000)⟩⟩, ⟨.polynomial 2, [322, 315, 3, 317, 4], ⟨areaIndex (2,3,1), true, (95901/1000000)⟩⟩, ⟨.polynomial 6, [0, 228, 316, 24, 4, 54, 297], ⟨areaIndex (3,1,6), true, (118667/1000000)⟩⟩, ⟨.polynomial 37, [317, 3, 315, 55, 10, 229, 298], ⟨areaIndex (1,6,8), true, (6743/50000)⟩⟩, ⟨.polynomial 9, [337, 11, 327, 320, 16, 318, 298], ⟨areaIndex (4,6,8), true, (217273/1000000)⟩⟩, ⟨.polynomial 41, [6, 334, 16, 310, 17, 307, 293], ⟨areaIndex (5,7,8), true, (59477/500000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (5,7,8), true, (59477/500000)⟩, ⟨areaIndex (4,6,8), true, (217273/1000000)⟩, ⟨areaIndex (1,6,8), true, (6743/50000)⟩, ⟨areaIndex (3,1,6), true, (118667/1000000)⟩, ⟨areaIndex (2,3,1), true, (95901/1000000)⟩, ⟨areaIndex (0,7,8), true, (193053/500000)⟩, ⟨areaIndex (0,5,8), true, (114277/250000)⟩, ⟨areaIndex (4,1,8), true, (239079/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 42, [310, 63, 6, 309, 18, 308, 295], ⟨areaIndex (1,7,8), true, (3389/25000)⟩⟩, ⟨.polynomial 18, [340, 330, 2], ⟨areaIndex (0,4,8), true, (403273/1000000)⟩⟩, ⟨.polynomial 44, [335, 331, 4], ⟨areaIndex (0,1,8), true, (16043/50000)⟩⟩, ⟨.polynomial 45, [311, 3, 2], ⟨areaIndex (5,1,8), true, (173757/500000)⟩⟩, ⟨.polynomial 22, [10, 305], ⟨areaIndex (2,5,8), true, (74397/500000)⟩⟩, ⟨.polynomial 23, [2, 305], ⟨areaIndex (2,1,8), true, (184923/1000000)⟩⟩, ⟨.polynomial 24, [11, 254], ⟨areaIndex (2,7,8), true, (7041/40000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [307, 327, 340, 354, 13, 2, 3], ⟨areaIndex (5,6,8), true, (32199/125000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (5,6,8), true, (32199/125000)⟩, ⟨areaIndex (2,7,8), true, (7041/40000)⟩, ⟨areaIndex (2,1,8), true, (184923/1000000)⟩, ⟨areaIndex (2,5,8), true, (74397/500000)⟩, ⟨areaIndex (5,1,8), true, (173757/500000)⟩, ⟨areaIndex (0,1,8), true, (16043/50000)⟩, ⟨areaIndex (0,4,8), true, (403273/1000000)⟩, ⟨areaIndex (1,7,8), true, (3389/25000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 7,8, true⟩, [308, 328, 341, 355, 13, 1, 7], ⟨areaIndex (6,7,8), true, (49501/250000)⟩⟩, ⟨.polynomial 29, [7, 300], ⟨areaIndex (4,1,8), true, (239097/1000000)⟩⟩, ⟨.polynomial 32, [242, 339, 2], ⟨areaIndex (0,5,8), true, (228627/500000)⟩⟩, ⟨.polynomial 34, [211, 340, 2], ⟨areaIndex (0,7,8), true, (386211/1000000)⟩⟩, ⟨.polynomial 9, [351, 6, 341, 334, 10, 332, 312], ⟨areaIndex (4,6,8), true, (108643/500000)⟩⟩, ⟨.polynomial 42, [323, 76, 2, 322, 11, 321, 308], ⟨areaIndex (1,7,8), true, (135583/1000000)⟩⟩, ⟨.polynomial 18, [353, 343, 1], ⟨areaIndex (0,4,8), true, (201643/500000)⟩⟩, ⟨.polynomial 21, [0, 317], ⟨areaIndex (2,4,8), true, (65637/500000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (2,4,8), true, (65637/500000)⟩, ⟨areaIndex (0,4,8), true, (201643/500000)⟩, ⟨areaIndex (1,7,8), true, (135583/1000000)⟩, ⟨areaIndex (4,6,8), true, (108643/500000)⟩, ⟨areaIndex (0,7,8), true, (386211/1000000)⟩, ⟨areaIndex (0,5,8), true, (228627/500000)⟩, ⟨areaIndex (4,1,8), true, (239097/1000000)⟩, ⟨areaIndex (6,7,8), true, (49501/250000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 24, [4, 264], ⟨areaIndex (2,7,8), true, (176073/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,8, true⟩, [317, 337, 350, 364, 5, 0, 3], ⟨areaIndex (6,7,8), true, (3961/20000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [310, 326, 81, 353, 3, 328, 8], ⟨areaIndex (4,7,8), true, (157309/1000000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (4,7,8), true, (157309/1000000)⟩, ⟨areaIndex (6,7,8), true, (3961/20000)⟩, ⟨areaIndex (2,7,8), true, (176073/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-279/1000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-165709/500000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-201643/500000),[])]
def factor3 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-147207/500000),[])]
def factor4 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-65637/500000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((721/1000),[])]
def factor8 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-1/5),[])]
def factor9 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-46679/500000),[])]
def factor11 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-108643/500000),[])]
def factor12 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-144049/500000),[])]
def factor13 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-118667/1000000),[])]
def factor14 : Polynomial := [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8]), ((-38163/125000),[])]
def factor15 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-157309/1000000),[])]
def factor16 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-72709/500000),[])]
def factor17 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-130447/1000000),[])]
def factor18 : Polynomial := [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6]), ((-315559/1000000),[])]
def factor19 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-3961/20000),[])]
def factor20 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-98791/1000000),[])]
def factor21 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor22 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor23 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor24 : Polynomial := [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[2]),(-1,[4])]
def factor27 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[4]),(-1,[3])]
def factor34 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation35
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation35
def factor35 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation36
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation36
def factor36 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
def factor37 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor39 : Polynomial := [(1,[1, 7]), (-1,[0, 1]), (1,[0, 6]), ((-93/1000),[])]
def factor40 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor41 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor42 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-96307/1000000),[])]
namespace CoordinateRelation43
def rel : Relation := Relation.quad (0,6,5,9) [7] false
end CoordinateRelation43
def factor43 : Polynomial := [(-1,[4, 7]), (1,[6]), (-1,[0, 6]), (1,[4, 13]), (-1,[12]), (1,[0, 12]), ((-449/1000),[])]
namespace CoordinateRelation44
def rel : Relation := Relation.quad (4,5,9,1) [7] false
end CoordinateRelation44
def factor44 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[12]), ((551/1000),[]), (1,[5, 12]), (-1,[5])]
def factor45 : Polynomial := [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), ((907/1000),[]), (1,[3, 10])]
def factor46 : Polynomial := [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12]), ((-93/1000),[])]
def factor47 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-93/1000),[])]
def factor48 : Polynomial := [(1,[6, 9]), (-1,[0, 6]), (-1,[7, 8]), (1,[0, 8]), ((-95207/1000000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44, factor45, factor46, factor47, factor48]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state38, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨areaIndex (0,2,1), true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,3,1), true, (165709/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((165709/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,8), true, (201643/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((201643/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,5,9), true, (147207/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((147207/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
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
  · have he := hb (⟨areaIndex (2,4,8), true, (65637/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((65637/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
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
  · have he := hb (⟨areaIndex (2,3,6), true, (46679/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((46679/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,6,8), true, (108643/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((108643/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,6,9), true, (144049/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((144049/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (3,1,6), true, (118667/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((118667/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,2,7), true, (38163/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)
    change (((38163/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,7,8), true, (157309/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((157309/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,7), true, (72709/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((72709/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,5,7), true, (130447/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((130447/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,1,6), true, (315559/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change (((315559/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (6,7,8), true, (3961/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((3961/20000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,6,7), true, (98791/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((98791/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (4,1,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,4,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,6,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (2,1,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,5,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation35.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation35.rel.index facts true).getD [] = (CoordinateRelation35.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation35.rel.terms) hs (by decide +kernel) hr
    unfold factor35
    norm_num [CoordinateRelation35.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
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
  · have he := hb (⟨areaIndex (0,2,3), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,2,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,6)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,1,6), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,7,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (6,7,9), true, (96307/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((96307/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,6,5,9) [7] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (4,5,9,1) [7] false (by decide +kernel)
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
  · have he := hb (⟨areaIndex (4,5,8), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,8)) at he
    rw [← hsg] at he
    unfold factor45
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (1,7,9), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,9)) at he
    rw [← hsg] at he
    unfold factor46
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (5,1,7), true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor47
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨areaIndex (0,6,7), true, (95207/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,7) true hs (by decide) (by decide +kernel)
    change (((95207/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,7)) at he
    rw [← hsg] at he
    unfold factor48
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((45759/200000),(63781/250000)), ((18653/40000),(487791/1000000)), ((754269/1000000),(798629/1000000)), ((642893/1000000),(700889/1000000)), ((622217/1000000),(403127/500000)), ((800761/1000000),(82709/100000)), ((18867/100000),(126313/500000)), ((300957/1000000),(381309/1000000)), ((344707/1000000),(270487/500000)), ((404179/500000),(210871/250000)), ((971791/1000000),1), ((264431/1000000),(322979/1000000)), ((155441/1000000),(169739/500000)), ((954521/1000000),1)]

def box0 : Box := [((31/251),(48971/125000)), ((370523/1000000),(31657/55000)), ((440137/1000000),(220/251)), ((526791/1000000),(220/251)), ((91881/200000),(220/251)), ((76029/125000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((23343/44000),1), ((31/251),(473209/1000000)), ((31/251),(108119/200000)), ((23343/44000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(48971/125000)⟩, ⟨0,1,true,(370523/1000000)⟩, ⟨0,5,true,(76029/125000)⟩, ⟨1,2,true,(440137/1000000)⟩, ⟨2,3,true,(526791/1000000)⟩, ⟨2,11,false,(473209/1000000)⟩, ⟨3,4,true,(91881/200000)⟩, ⟨3,12,false,(108119/200000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(48971/125000)), ((370523/1000000),(31657/55000)), ((567053/1000000),(865741/1000000)), ((526791/1000000),(807099/1000000)), ((91881/200000),(220/251)), ((76029/125000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((190987/250000),1), ((45951/250000),(473209/1000000)), ((31/251),(108119/200000)), ((152841/200000),1)]
def cutGroup1 : List Cut := [⟨3,13,true,(582911/1000000)⟩, ⟨4,2,true,(567053/1000000)⟩, ⟨4,11,true,(45951/250000)⟩, ⟨5,10,true,(326149/500000)⟩, ⟨6,2,false,(865741/1000000)⟩, ⟨6,10,true,(190987/250000)⟩, ⟨7,3,false,(807099/1000000)⟩, ⟨8,13,true,(152841/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(48971/125000)), ((370523/1000000),(31657/55000)), ((567053/1000000),(865741/1000000)), ((526791/1000000),(807099/1000000)), ((91881/200000),(220/251)), ((76029/125000),(220/251)), ((31/251),(136037/250000)), ((94259/500000),(122877/200000)), ((31/251),(220/251)), ((144499/500000),(220/251)), ((190987/250000),1), ((45951/250000),(473209/1000000)), ((31/251),(130367/250000)), ((38477/50000),1)]
def cutGroup2 : List Cut := [⟨9,13,true,(38477/50000)⟩, ⟨10,7,true,(94259/500000)⟩, ⟨11,6,false,(677673/1000000)⟩, ⟨12,7,false,(308697/500000)⟩, ⟨12,12,false,(130367/250000)⟩, ⟨13,6,false,(136037/250000)⟩, ⟨13,7,false,(122877/200000)⟩, ⟨14,9,true,(144499/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(48971/125000)), ((370523/1000000),(31657/55000)), ((567053/1000000),(865741/1000000)), ((526791/1000000),(807099/1000000)), ((91881/200000),(220/251)), ((76029/125000),(220/251)), ((31/251),(136037/250000)), ((94259/500000),(52477/100000)), ((193121/1000000),(704171/1000000)), ((643883/1000000),(220/251)), ((190987/250000),1), ((45951/250000),(473209/1000000)), ((31/251),(130367/250000)), ((38477/50000),1)]
def cutGroup3 : List Cut := [⟨15,8,false,(78203/100000)⟩, ⟨16,8,true,(193121/1000000)⟩, ⟨17,8,false,(708883/1000000)⟩, ⟨18,7,false,(296573/500000)⟩, ⟨19,9,true,(201877/500000)⟩, ⟨20,8,false,(704171/1000000)⟩, ⟨21,9,true,(643883/1000000)⟩, ⟨22,7,false,(52477/100000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((46949/250000),(48971/125000)), ((370523/1000000),(31657/55000)), ((151977/250000),(106229/125000)), ((526791/1000000),(807099/1000000)), ((91881/200000),(865741/1000000)), ((76029/125000),(220/251)), ((31/251),(322411/1000000)), ((223953/1000000),(52477/100000)), ((193121/1000000),(161721/250000)), ((643883/1000000),(220/251)), ((190987/250000),1), ((46949/250000),(473209/1000000)), ((31/251),(130367/250000)), ((38477/50000),1)]
def cutGroup4 : List Cut := [⟨23,7,true,(223953/1000000)⟩, ⟨24,6,false,(322411/1000000)⟩, ⟨25,8,false,(161721/250000)⟩, ⟨26,4,false,(865741/1000000)⟩, ⟨27,0,true,(46949/250000)⟩, ⟨27,2,true,(151977/250000)⟩, ⟨28,11,true,(46949/250000)⟩, ⟨29,2,false,(106229/125000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((46949/250000),(48971/125000)), ((370523/1000000),(539091/1000000)), ((151977/250000),(106229/125000)), ((295483/500000),(807099/1000000)), ((114849/200000),(106229/125000)), ((610217/1000000),(871959/1000000)), ((31/251),(322411/1000000)), ((223953/1000000),(52477/100000)), ((193121/1000000),(161721/250000)), ((643883/1000000),(220/251)), ((190987/250000),1), ((46949/250000),(473209/1000000)), ((33983/250000),(130367/250000)), ((38477/50000),1)]
def cutGroup5 : List Cut := [⟨30,4,false,(106229/125000)⟩, ⟨31,5,false,(871959/1000000)⟩, ⟨32,12,true,(33983/250000)⟩, ⟨33,4,true,(526791/1000000)⟩, ⟨34,1,false,(539091/1000000)⟩, ⟨34,3,true,(295483/500000)⟩, ⟨35,5,true,(610217/1000000)⟩, ⟨36,4,true,(114849/200000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((194029/1000000),(177211/500000)), ((205773/500000),(539091/1000000)), ((151977/250000),(106229/125000)), ((295541/500000),(807099/1000000)), ((114849/200000),(106229/125000)), ((355783/500000),(871959/1000000)), ((31/251),(322411/1000000)), ((223953/1000000),(52477/100000)), ((193121/1000000),(161721/250000)), ((643883/1000000),(220/251)), ((190987/250000),1), ((46949/250000),(403813/1000000)), ((68591/500000),(484541/1000000)), ((38477/50000),1)]
def cutGroup6 : List Cut := [⟨37,0,true,(194029/1000000)⟩, ⟨0,0,false,(177211/500000)⟩, ⟨0,1,true,(205773/500000)⟩, ⟨0,5,true,(355783/500000)⟩, ⟨2,3,true,(295541/500000)⟩, ⟨2,11,false,(403813/1000000)⟩, ⟨3,12,false,(484541/1000000)⟩, ⟨38,12,true,(68591/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((194029/1000000),(177211/500000)), ((205773/500000),(539091/1000000)), ((12837/20000),(421837/500000)), ((295541/500000),(145253/200000)), ((114849/200000),(106229/125000)), ((355783/500000),(434751/500000)), ((31/251),(322411/1000000)), ((223953/1000000),(52477/100000)), ((193121/1000000),(161721/250000)), ((643883/1000000),(220/251)), ((212809/250000),1), ((21219/100000),(403813/1000000)), ((68591/500000),(484541/1000000)), ((867559/1000000),1)]
def cutGroup7 : List Cut := [⟨4,2,true,(12837/20000)⟩, ⟨4,11,true,(21219/100000)⟩, ⟨6,2,false,(421837/500000)⟩, ⟨6,10,true,(212809/250000)⟩, ⟨7,3,false,(145253/200000)⟩, ⟨8,13,true,(426593/500000)⟩, ⟨9,5,false,(434751/500000)⟩, ⟨9,13,true,(867559/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((194029/1000000),(177211/500000)), ((205773/500000),(539091/1000000)), ((12837/20000),(421837/500000)), ((295541/500000),(145253/200000)), ((114849/200000),(106229/125000)), ((355783/500000),(434751/500000)), ((137681/1000000),(322411/1000000)), ((250499/1000000),(52477/100000)), ((265763/1000000),(626193/1000000)), ((729119/1000000),(434751/500000)), ((212809/250000),1), ((21219/100000),(403813/1000000)), ((68591/500000),(232723/500000)), ((867559/1000000),1)]
def cutGroup8 : List Cut := [⟨39,7,true,(250499/1000000)⟩, ⟨12,12,false,(232723/500000)⟩, ⟨40,6,true,(137681/1000000)⟩, ⟨41,9,false,(434751/500000)⟩, ⟨16,8,true,(215283/1000000)⟩, ⟨20,8,false,(626193/1000000)⟩, ⟨42,8,true,(265763/1000000)⟩, ⟨21,9,true,(729119/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((107607/500000),(324529/1000000)), ((205773/500000),(539091/1000000)), ((139623/200000),(421837/500000)), ((295541/500000),(145253/200000)), ((114849/200000),(421837/500000)), ((355783/500000),(434751/500000)), ((137681/1000000),(126313/500000)), ((289529/1000000),(381309/1000000)), ((265763/1000000),(149211/250000)), ((729119/1000000),(434751/500000)), ((212809/250000),1), ((21219/100000),(403813/1000000)), ((68591/500000),(232723/500000)), ((867559/1000000),1)]
def cutGroup9 : List Cut := [⟨22,7,false,(381309/1000000)⟩, ⟨23,0,false,(324529/1000000)⟩, ⟨23,7,true,(289529/1000000)⟩, ⟨24,6,false,(126313/500000)⟩, ⟨25,8,false,(149211/250000)⟩, ⟨26,4,false,(421837/500000)⟩, ⟨27,0,true,(107607/500000)⟩, ⟨27,2,true,(139623/200000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((107607/500000),(324529/1000000)), ((205773/500000),(487791/1000000)), ((139623/200000),(818023/1000000)), ((158041/250000),(145253/200000)), ((295541/500000),(818023/1000000)), ((355783/500000),(172681/200000)), ((137681/1000000),(126313/500000)), ((289529/1000000),(381309/1000000)), ((265763/1000000),(149211/250000)), ((729119/1000000),(434751/500000)), ((212809/250000),1), ((107607/500000),(403813/1000000)), ((35869/250000),(232723/500000)), ((867559/1000000),1)]
def cutGroup10 : List Cut := [⟨28,11,true,(107607/500000)⟩, ⟨29,2,false,(818023/1000000)⟩, ⟨30,4,false,(818023/1000000)⟩, ⟨31,5,false,(172681/200000)⟩, ⟨32,12,true,(35869/250000)⟩, ⟨33,4,true,(295541/500000)⟩, ⟨34,1,false,(487791/1000000)⟩, ⟨34,3,true,(158041/250000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((45759/200000),(63781/250000)), ((18653/40000),(487791/1000000)), ((139623/200000),(818023/1000000)), ((158041/250000),(145253/200000)), ((597103/1000000),(818023/1000000)), ((800761/1000000),(82709/100000)), ((137681/1000000),(126313/500000)), ((289529/1000000),(381309/1000000)), ((265763/1000000),(149211/250000)), ((729119/1000000),(434751/500000)), ((212809/250000),1), ((107607/500000),(403813/1000000)), ((35869/250000),(89663/200000)), ((439519/500000),1)]
def cutGroup11 : List Cut := [⟨36,4,true,(597103/1000000)⟩, ⟨43,12,false,(89663/200000)⟩, ⟨44,5,false,(82709/100000)⟩, ⟨44,13,true,(439519/500000)⟩, ⟨37,0,true,(45759/200000)⟩, ⟨0,0,false,(63781/250000)⟩, ⟨0,1,true,(18653/40000)⟩, ⟨0,5,true,(800761/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((45759/200000),(63781/250000)), ((18653/40000),(487791/1000000)), ((754269/1000000),(798629/1000000)), ((642893/1000000),(145253/200000)), ((597103/1000000),(818023/1000000)), ((800761/1000000),(82709/100000)), ((137681/1000000),(126313/500000)), ((289529/1000000),(381309/1000000)), ((265763/1000000),(149211/250000)), ((729119/1000000),(434751/500000)), ((971791/1000000),1), ((264431/1000000),(322979/1000000)), ((155441/1000000),(87253/200000)), ((439519/500000),1)]
def cutGroup12 : List Cut := [⟨2,11,false,(322979/1000000)⟩, ⟨3,12,false,(87253/200000)⟩, ⟨38,12,true,(155441/1000000)⟩, ⟨4,2,true,(754269/1000000)⟩, ⟨4,11,true,(264431/1000000)⟩, ⟨6,2,false,(798629/1000000)⟩, ⟨6,3,true,(642893/1000000)⟩, ⟨6,10,true,(971791/1000000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def box13 : Box := [((45759/200000),(63781/250000)), ((18653/40000),(487791/1000000)), ((754269/1000000),(798629/1000000)), ((642893/1000000),(700889/1000000)), ((622217/1000000),(403127/500000)), ((800761/1000000),(82709/100000)), ((155441/1000000),(126313/500000)), ((300957/1000000),(381309/1000000)), ((265763/1000000),(149211/250000)), ((729119/1000000),(434751/500000)), ((971791/1000000),1), ((264431/1000000),(322979/1000000)), ((155441/1000000),(169739/500000)), ((954521/1000000),1)]
def cutGroup13 : List Cut := [⟨7,3,false,(700889/1000000)⟩, ⟨45,4,false,(403127/500000)⟩, ⟨8,13,true,(58243/62500)⟩, ⟨9,4,true,(622217/1000000)⟩, ⟨9,12,false,(169739/500000)⟩, ⟨9,13,true,(954521/1000000)⟩, ⟨39,7,true,(300957/1000000)⟩, ⟨40,6,true,(155441/1000000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some box13 := by
  decide +kernel

def cutGroup14 : List Cut := [⟨41,9,false,(428551/500000)⟩, ⟨46,8,true,(344707/1000000)⟩, ⟨47,9,false,(210871/250000)⟩, ⟨48,6,true,(18867/100000)⟩, ⟨20,8,false,(270487/500000)⟩, ⟨21,9,true,(404179/500000)⟩]
theorem cutCheck14 : refineBox coordinateFactors box13 cutGroup14 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state38, e.Holds (areaVars W)) :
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
  exact hbox

theorem coordinate_false (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state38, e.Holds (areaVars W)) : False := by
  have hbox := coordinate_bounds p hs hb
  have hf := coordinateFactors_hold p hs hb
  exact factor22.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor22 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6))) : False := by
  have hs := signs_hold p hc hEHQ hACP hAEP hAPR hBHP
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
  exact coordinate_false p hs hstate38

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_FS.Rmpmmp
