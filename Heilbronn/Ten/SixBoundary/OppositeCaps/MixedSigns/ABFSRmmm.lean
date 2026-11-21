module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABFS
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal

/-! The scalar contradiction of the AB/FS route rmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_FS.Rmmm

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

def facts : List SFact := [Bracket.fact (2,9,7) false, Bracket.fact (0,5,7) true, Bracket.fact (7,8,1) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,2) false, Bracket.fact (6,4,2) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (6,8,5) true, Bracket.fact (6,8,0) true, Bracket.fact (5,6,0) false, Bracket.fact (4,6,1) false, Bracket.fact (4,6,9) false, Bracket.fact (4,6,0) false, Bracket.fact (7,2,4) true, Bracket.fact (7,2,1) false, Bracket.fact (3,6,5) false, Bracket.fact (6,9,3) false, Bracket.fact (7,0,4) true, Bracket.fact (7,0,3) true, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) false, Bracket.fact (2,1,6) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds false (Bracket.eval W (0,3,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) false :: Bracket.fact (2,1,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) false hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, base_holds p hc⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (7,0,3) true) := by
    have hout : ¬ InTriangle (W 3) (W 0) (W 7) (W 1) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 2 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 2).le) (p.vertex_edge_nonneg 2 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 7 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,1,3)) (sg := true) ht0 (by decide)) (Bracket.read_sound (b := (1,0,3)) (sg := true) ht0 (by decide))
    apply Bracket.fact_intro (7,0,3) true
    change 0 < sarea (W 7) (W 0) (W 3)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb1 := (Bracket.fact (7,0,3) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (7,0,4) true) := by
    have hout : ¬ InTriangle (W 4) (W 0) (W 7) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 4 (j := 1) (k := 4) (by decide) (by decide)) ((hQ 4).le) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 0 7 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,1,4)) (sg := true) ht1 (by decide)) (Bracket.read_sound (b := (1,0,4)) (sg := true) ht1 (by decide))
    apply Bracket.fact_intro (7,0,4) true
    change 0 < sarea (W 7) (W 0) (W 4)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb2 := (Bracket.fact (7,0,4) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (6,9,3) false) := by
    have hout : ¬ InTriangle (W 3) (W 6) (W 9) (W 0) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        ((hP 2)) (p.vertex_edge_nonneg 2 6) (p.vertex_edge_nonneg 2 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,0,3)) (sg := true) ht2 (by decide)) (Bracket.read_sound (b := (0,6,3)) (sg := true) ht2 (by decide))
    apply Bracket.fact_intro (6,9,3) false
    exact h
  let tb3 := (Bracket.fact (6,9,3) false) :: tb2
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
  have hf6 : SFact.Holds W (Bracket.fact (4,6,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 4) (W 6) (W 3) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 4) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 4 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,0)) (sg := true) ht6 (by decide)) (Bracket.read_sound (b := (3,4,0)) (sg := true) ht6 (by decide))
    apply Bracket.fact_intro (4,6,0) false
    exact h
  let tb7 := (Bracket.fact (4,6,0) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 4) (W 6) (W 3) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 6) (by decide) (by decide)) ((hP 6).le) (p.vertex_edge_nonneg 6 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 4 6 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,9)) (sg := true) ht7 (by decide)) (Bracket.read_sound (b := (3,4,9)) (sg := true) ht7 (by decide))
    apply Bracket.fact_intro (4,6,9) false
    exact h
  let tb8 := (Bracket.fact (4,6,9) false) :: tb7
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
  have hf9 : SFact.Holds W (Bracket.fact (5,6,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 5) (W 6) (W 3) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 5) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 5 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,0)) (sg := true) ht9 (by decide)) (Bracket.read_sound (b := (3,5,0)) (sg := true) ht9 (by decide))
    apply Bracket.fact_intro (5,6,0) false
    exact h
  let tb10 := (Bracket.fact (5,6,0) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (6,8,0) true) := by
    have hout : ¬ InTriangle (W 0) (W 8) (W 6) (W 3) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 3) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,0)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (3,8,0)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (6,8,0) true
    change 0 < sarea (W 6) (W 8) (W 0)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb11 := (Bracket.fact (6,8,0) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (6,8,5) true) := by
    have hout : ¬ InTriangle (W 5) (W 8) (W 6) (W 3) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 6) (by decide) (by decide)) ((hP 5).le) (p.vertex_edge_nonneg 5 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,5)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (3,8,5)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (6,8,5) true
    change 0 < sarea (W 6) (W 8) (W 5)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb12 := (Bracket.fact (6,8,5) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    have hout : ¬ InTriangle (W 9) (W 8) (W 6) (W 3) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 5) (by decide) (by decide)) ((hP 6).le) (p.vertex_edge_nonneg 6 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,9)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (3,8,9)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (6,8,9) true
    change 0 < sarea (W 6) (W 8) (W 9)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb13 := (Bracket.fact (6,8,9) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (6,8,1) true) := by
    have hout : ¬ InTriangle (W 1) (W 8) (W 6) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 7 (j := 1) (k := 4) (by decide) (by decide)) ((hP 7).le) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,1)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (3,8,1)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (6,8,1) true
    change 0 < sarea (W 6) (W 8) (W 1)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb14 := (Bracket.fact (6,8,1) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (7,8,5) true) := by
    have hout : ¬ InTriangle (W 5) (W 8) (W 7) (W 3) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 5).le) (p.vertex_edge_nonneg 5 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 7 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,3,5)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (3,8,5)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (7,8,5) true
    change 0 < sarea (W 7) (W 8) (W 5)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb15 := (Bracket.fact (7,8,5) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (6,4,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 6) (W 4) (W 5) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hP 1)) (p.vertex_edge_nonneg 1 4) (p.vertex_edge_nonneg 1 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 4 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,2)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (5,6,2)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (6,4,2) false
    exact h
  let tb16 := (Bracket.fact (6,4,2) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (6,8,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 6) (W 8) (W 4) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hP 1)) (p.vertex_edge_nonneg 1 3) (p.vertex_edge_nonneg 1 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 8 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,2)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (4,6,2)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (6,8,2) false
    exact h
  let tb17 := (Bracket.fact (6,8,2) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (7,8,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        ((hQ 0)) (p.vertex_edge_nonneg 0 3) (p.vertex_edge_nonneg 0 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,0)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (4,7,0)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (7,8,0) false
    exact h
  let tb18 := (Bracket.fact (7,8,0) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (7,8,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hQ 1)) (p.vertex_edge_nonneg 1 3) (p.vertex_edge_nonneg 1 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,2)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (4,7,2)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (7,8,2) false
    exact h
  let tb19 := (Bracket.fact (7,8,2) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (7,8,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hQ 7)) (p.vertex_edge_nonneg 7 3) (p.vertex_edge_nonneg 7 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,1)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (4,7,1)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (7,8,1) false
    exact h
  let tb20 := (Bracket.fact (7,8,1) false) :: tb19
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
  have hf21 : SFact.Holds W (Bracket.fact (2,9,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 1) (V 6) (V 0) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 6 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hnear hfar
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 9 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,0,7)) (sg := true) ht21 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht21 (by decide))
    apply Bracket.fact_intro (2,9,7) false
    exact h
  let tb22 := (Bracket.fact (2,9,7) false) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  exact ht22

def seeds : List Endpoint := [⟨areaIndex (4,5,1), false, (31657/55000)⟩, ⟨areaIndex (3,1,8), false, (69/100)⟩, ⟨areaIndex (3,5,1), false, (220/251)⟩, ⟨areaIndex (2,5,1), false, (2908323117/3465055000)⟩, ⟨areaIndex (2,4,1), false, (220/251)⟩, ⟨areaIndex (2,3,1), false, (41580/63001)⟩, ⟨areaIndex (0,5,1), false, (41580/63001)⟩, ⟨areaIndex (0,2,5), false, (69/100)⟩, ⟨areaIndex (0,2,4), false, (69/100)⟩, ⟨areaIndex (0,2,3), false, (5983173/13805000)⟩, ⟨areaIndex (5,1,7), true, (93/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,1), true, (279/1000)⟩, ⟨areaIndex (3,5,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,8), true, (93/1000)⟩, ⟨areaIndex (3,4,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,5), true, (31/251)⟩, ⟨areaIndex (2,6,7), true, (93/1000)⟩, ⟨areaIndex (2,1,7), true, (279/1000)⟩, ⟨areaIndex (2,1,6), true, (93/1000)⟩, ⟨areaIndex (2,5,7), true, (93/1000)⟩, ⟨areaIndex (2,5,1), true, (347/500)⟩, ⟨areaIndex (2,4,5), true, (556731883/3465055000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (2,3,4), true, (93/1000)⟩, ⟨areaIndex (0,1,6), true, (93/1000)⟩, ⟨areaIndex (0,5,7), true, (93/1000)⟩, ⟨areaIndex (0,5,1), true, (279/1000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,5), true, (23343/55000)⟩, ⟨areaIndex (0,3,4), true, (190743992899/759275000000)⟩, ⟨areaIndex (0,2,7), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,5), true, (279/1000)⟩, ⟨areaIndex (0,2,3), true, (279/1000)⟩]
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
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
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
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,3) true (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((5983173/13805000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,3,4,5⟩
def clause : Clause := [(rel.index facts true).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,3,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,3,4,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,5,1,6,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,2,5,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [(rel.index facts true).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,2,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [(rel.index facts false).getD []]
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,2,3,4,5⟩
def clause : Clause := [(rel.index facts false).getD []]
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,2,3,4,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨7,0,2,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C14

namespace C15
def rel : Relation := Relation.six 0 3 2 1 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C15

namespace C16
def rel : Relation := Relation.six 0 6 2 3 4 1
def clause : Clause := [(rel.index facts false).getD []]
end C16

namespace C17
def rel : Relation := Relation.six 0 6 2 3 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C17

namespace C18
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C18

namespace C19
def rel : Relation := Relation.six 3 6 0 2 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C19

namespace C20
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def terms : SignedPoly := [(1,[(2,3,4)]),(-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C25

namespace C26
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C26

namespace C27
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C27

namespace C28
def terms : SignedPoly := [((249/1000),[]), (-1,[(1,0,2)])]
def clause : Clause := [(terms.index facts).getD []]
end C28

namespace C29
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [(rel.index facts false).getD []]
end C33

namespace C34
def rel : Relation := Relation.plucker ⟨0,2,3,6,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.plucker ⟨3,0,2,4,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C35

namespace C36
def rel : Relation := Relation.plucker ⟨4,2,3,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C36

namespace C37
def rel : Relation := Relation.six 2 5 0 3 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C37

namespace C38
def rel : Relation := Relation.six 2 6 3 4 1 7
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def rel : Relation := Relation.six 5 7 3 4 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C39

namespace C40
def rel : Relation := Relation.affine (0,2,3,1)
def clause : Clause := [(rel.index facts false).getD []]
end C40

namespace C41
def rel : Relation := Relation.affine (0,2,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C41

namespace C42
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.fan (0,2,3) 6
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨2,3,1,6,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨2,4,1,6,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.six 0 3 2 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C47

namespace C48
def rel : Relation := Relation.affine (0,2,3,6)
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨6,2,5,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C52

namespace C53
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.six 1 6 2 3 4 5
def clause : Clause := [(rel.index facts false).getD []]
end C54

namespace C55
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [(rel.index facts false).getD []]
end C55

namespace C56
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def rel : Relation := Relation.six 0 6 2 3 1 7
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def rel : Relation := Relation.six 0 7 2 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C58

namespace C59
def rel : Relation := Relation.six 1 7 2 3 4 5
def clause : Clause := [(rel.index facts false).getD []]
end C59

namespace C60
def rel : Relation := Relation.affine (0,2,5,1)
def clause : Clause := [(rel.index facts false).getD []]
end C60

namespace C61
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C61

namespace C62
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨7,4,5,1,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def rel : Relation := Relation.six 0 3 2 4 1 7
def clause : Clause := [(rel.index facts true).getD []]
end C65

namespace C66
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C66

namespace C67
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [(rel.index facts true).getD []]
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨5,2,3,4,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨5,2,3,1,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨5,2,4,1,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨6,0,3,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨6,2,4,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨6,3,4,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C73

namespace C74
def rel : Relation := Relation.six 0 3 2 4 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C74

namespace C75
def rel : Relation := Relation.six 0 3 4 5 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C75

namespace C76
def rel : Relation := Relation.six 2 1 0 3 5 6
def clause : Clause := [(rel.index facts true).getD []]
end C76

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel false (by decide) (by decide +kernel),
    equation_clause hs C2.rel false (by decide) (by decide +kernel),
    equation_clause hs C3.rel true (by decide) (by decide +kernel),
    equation_clause hs C4.rel true (by decide) (by decide +kernel),
    equation_clause hs C5.rel false (by decide) (by decide +kernel),
    equation_clause hs C6.rel true (by decide) (by decide +kernel),
    equation_clause hs C7.rel true (by decide) (by decide +kernel),
    equation_clause hs C8.rel true (by decide) (by decide +kernel),
    equation_clause hs C9.rel false (by decide) (by decide +kernel),
    equation_clause hs C10.rel false (by decide) (by decide +kernel),
    equation_clause hs C11.rel false (by decide) (by decide +kernel),
    equation_clause hs C12.rel false (by decide) (by decide +kernel),
    equation_clause hs C13.rel false (by decide) (by decide +kernel),
    equation_clause hs C14.rel false (by decide) (by decide +kernel),
    equation_clause hs C15.rel true (by decide) (by decide +kernel),
    equation_clause hs C16.rel false (by decide) (by decide +kernel),
    equation_clause hs C17.rel false (by decide) (by decide +kernel),
    equation_clause hs C18.rel false (by decide) (by decide +kernel),
    equation_clause hs C19.rel false (by decide) (by decide +kernel),
    equation_clause hs C20.rel true (by decide) (by decide +kernel),
    equation_clause hs C21.rel true (by decide) (by decide +kernel),
    equation_clause hs C22.rel true (by decide) (by decide +kernel),
    equation_clause hs C23.rel true (by decide) (by decide +kernel),
    equation_clause hs C24.rel true (by decide) (by decide +kernel),
    signed_clause hs C25.terms (by simpa [C25.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.1) (by decide +kernel),
    signed_clause hs C26.terms (by simpa [C26.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C27.terms (by
      have h := p.upper_area.1
      norm_num [C27.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C28.terms (by
      have hO := p.occupied_ear 0 0 (by decide) (triangleTests_sound (a := 0) (b := 2) (c := 3) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 0) (j := 7) (by decide) hO
      change sarea (W 1) (W 0) (W 2) < 249/1000 at hcap
      norm_num [C28.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    equation_clause hs C29.rel true (by decide) (by decide +kernel),
    equation_clause hs C30.rel true (by decide) (by decide +kernel),
    equation_clause hs C31.rel true (by decide) (by decide +kernel),
    equation_clause hs C32.rel true (by decide) (by decide +kernel),
    equation_clause hs C33.rel false (by decide) (by decide +kernel),
    equation_clause hs C34.rel true (by decide) (by decide +kernel),
    equation_clause hs C35.rel false (by decide) (by decide +kernel),
    equation_clause hs C36.rel false (by decide) (by decide +kernel),
    equation_clause hs C37.rel false (by decide) (by decide +kernel),
    equation_clause hs C38.rel true (by decide) (by decide +kernel),
    equation_clause hs C39.rel false (by decide) (by decide +kernel),
    equation_clause hs C40.rel false (by decide) (by decide +kernel),
    equation_clause hs C41.rel false (by decide) (by decide +kernel),
    equation_clause hs C42.rel true (by decide) (by decide +kernel),
    equation_clause hs C43.rel true (by decide) (by decide +kernel),
    equation_clause hs C44.rel true (by decide) (by decide +kernel),
    equation_clause hs C45.rel true (by decide) (by decide +kernel),
    equation_clause hs C46.rel true (by decide) (by decide +kernel),
    equation_clause hs C47.rel false (by decide) (by decide +kernel),
    equation_clause hs C48.rel true (by decide) (by decide +kernel),
    equation_clause hs C49.rel true (by decide) (by decide +kernel),
    equation_clause hs C50.rel true (by decide) (by decide +kernel),
    equation_clause hs C51.rel true (by decide) (by decide +kernel),
    equation_clause hs C52.rel false (by decide) (by decide +kernel),
    equation_clause hs C53.rel true (by decide) (by decide +kernel),
    equation_clause hs C54.rel false (by decide) (by decide +kernel),
    equation_clause hs C55.rel false (by decide) (by decide +kernel),
    equation_clause hs C56.rel true (by decide) (by decide +kernel),
    equation_clause hs C57.rel true (by decide) (by decide +kernel),
    equation_clause hs C58.rel false (by decide) (by decide +kernel),
    equation_clause hs C59.rel false (by decide) (by decide +kernel),
    equation_clause hs C60.rel false (by decide) (by decide +kernel),
    equation_clause hs C61.rel true (by decide) (by decide +kernel),
    equation_clause hs C62.rel true (by decide) (by decide +kernel),
    equation_clause hs C63.rel false (by decide) (by decide +kernel),
    equation_clause hs C64.rel true (by decide) (by decide +kernel),
    equation_clause hs C65.rel true (by decide) (by decide +kernel),
    equation_clause hs C66.rel true (by decide) (by decide +kernel),
    equation_clause hs C67.rel true (by decide) (by decide +kernel),
    equation_clause hs C68.rel true (by decide) (by decide +kernel),
    equation_clause hs C69.rel false (by decide) (by decide +kernel),
    equation_clause hs C70.rel false (by decide) (by decide +kernel),
    equation_clause hs C71.rel true (by decide) (by decide +kernel),
    equation_clause hs C72.rel false (by decide) (by decide +kernel),
    equation_clause hs C73.rel false (by decide) (by decide +kernel),
    equation_clause hs C74.rel true (by decide) (by decide +kernel),
    equation_clause hs C75.rel true (by decide) (by decide +kernel),
    equation_clause hs C76.rel true (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [3, 19, 10], ⟨areaIndex (2,5,7), false, (46733/100000)⟩⟩, ⟨.polynomial 0, [4, 22, 11], ⟨areaIndex (2,1,7), false, (65333/100000)⟩⟩, ⟨.polynomial 1, [39, 31, 37, 33, 9], ⟨areaIndex (0,3,1), true, (170017/1000000)⟩⟩, ⟨.polynomial 2, [40, 31, 36, 34, 10], ⟨areaIndex (0,3,7), true, (3269/15625)⟩⟩, ⟨.polynomial 3, [41, 27, 40, 30, 12], ⟨areaIndex (2,3,5), true, (102571/1000000)⟩⟩, ⟨.polynomial 4, [42, 27, 40, 0, 10], ⟨areaIndex (0,2,5), true, (30783/100000)⟩⟩, ⟨.polynomial 4, [43, 28, 41, 1, 13], ⟨areaIndex (2,3,1), true, (147221/500000)⟩⟩, ⟨.polynomial 5, [33, 29, 0, 30, 11], ⟨areaIndex (2,3,5), true, (12761/100000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (2,3,5), true, (12761/100000)⟩, ⟨areaIndex (2,3,1), true, (147221/500000)⟩, ⟨areaIndex (0,2,5), true, (30783/100000)⟩, ⟨areaIndex (2,3,5), true, (102571/1000000)⟩, ⟨areaIndex (0,3,7), true, (3269/15625)⟩, ⟨areaIndex (0,3,1), true, (170017/1000000)⟩, ⟨areaIndex (2,1,7), false, (65333/100000)⟩, ⟨areaIndex (2,5,7), false, (46733/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 6, [30, 26, 29, 28, 6], ⟨areaIndex (2,5,6), true, (112027/1000000)⟩⟩, ⟨.polynomial 7, [40, 34, 39, 1, 18], ⟨areaIndex (3,5,6), true, (118453/1000000)⟩⟩, ⟨.polynomial 8, [3, 25, 34, 26, 11], ⟨areaIndex (2,3,4), true, (96889/1000000)⟩⟩, ⟨.polynomial 9, [5, 21, 39, 33, 17], ⟨areaIndex (2,5,7), true, (141169/1000000)⟩⟩, ⟨.polynomial 10, [43, 22, 40, 26, 18], ⟨areaIndex (3,5,7), true, (11961/100000)⟩⟩, ⟨.polynomial 11, [10, 26, 42, 29, 15], ⟨areaIndex (0,4,1), true, (5913/31250)⟩⟩, ⟨.polynomial 12, [7, 27, 36, 30, 16], ⟨areaIndex (2,4,1), true, (17191/40000)⟩⟩, ⟨.polynomial 12, [8, 28, 37, 31, 19], ⟨areaIndex (3,5,1), true, (17191/40000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (3,5,1), true, (17191/40000)⟩, ⟨areaIndex (2,4,1), true, (17191/40000)⟩, ⟨areaIndex (0,4,1), true, (5913/31250)⟩, ⟨areaIndex (3,5,7), true, (11961/100000)⟩, ⟨areaIndex (2,5,7), true, (141169/1000000)⟩, ⟨areaIndex (2,3,4), true, (96889/1000000)⟩, ⟨areaIndex (3,5,6), true, (118453/1000000)⟩, ⟨areaIndex (2,5,6), true, (112027/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 13, [9, 27, 35, 32, 20], ⟨areaIndex (3,1,7), true, (166339/1000000)⟩⟩, ⟨.polynomial 14, [50, 27, 45, 36, 16], ⟨areaIndex (0,1,7), true, (111043/1000000)⟩⟩, ⟨.polynomial 15, [38, 14, 36, 15, 37, 48, 27], ⟨areaIndex (1,6,7), true, (141243/1000000)⟩⟩, ⟨.polynomial 16, [8, 46, 35, 53, 4, 49, 24], ⟨areaIndex (0,4,6), true, (67009/500000)⟩⟩, ⟨.polynomial 17, [12, 47, 4, 54, 42, 50, 25], ⟨areaIndex (0,5,6), true, (88167/500000)⟩⟩, ⟨.polynomial 18, [38, 41, 34, 46, 37, 12, 23], ⟨areaIndex (2,4,6), true, (96953/1000000)⟩⟩, ⟨.polynomial 19, [44, 52, 51, 47, 57, 12, 29], ⟨areaIndex (3,1,6), true, (36777/250000)⟩⟩, ⟨.polynomial 20, [57, 3, 1], ⟨areaIndex (0,2,4), true, (323971/1000000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (0,2,4), true, (323971/1000000)⟩, ⟨areaIndex (3,1,6), true, (36777/250000)⟩, ⟨areaIndex (2,4,6), true, (96953/1000000)⟩, ⟨areaIndex (0,5,6), true, (88167/500000)⟩, ⟨areaIndex (0,4,6), true, (67009/500000)⟩, ⟨areaIndex (1,6,7), true, (141243/1000000)⟩, ⟨areaIndex (0,1,7), true, (111043/1000000)⟩, ⟨areaIndex (3,1,7), true, (166339/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 21, [58, 3, 15], ⟨areaIndex (0,2,5), true, (381361/1000000)⟩⟩, ⟨.polynomial 22, [53, 7, 35], ⟨areaIndex (0,5,1), true, (297043/1000000)⟩⟩, ⟨.polynomial 23, [51, 46, 3], ⟨areaIndex (2,3,1), true, (83277/250000)⟩⟩, ⟨.polynomial 24, [47, 45, 8], ⟨areaIndex (2,1,7), true, (327243/1000000)⟩⟩, ⟨.polynomial 25, [65], ⟨areaIndex (2,3,4), true, (279/1000)⟩⟩, ⟨.polynomial 26, [3], ⟨areaIndex (0,3,1), true, (297043/1000000)⟩⟩, ⟨.polynomial 27, [43], ⟨areaIndex (3,4,1), false, (721/1000)⟩⟩, ⟨.polynomial 28, [], ⟨areaIndex (0,2,1), false, (249/1000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (0,2,1), false, (249/1000)⟩, ⟨areaIndex (3,4,1), false, (721/1000)⟩, ⟨areaIndex (0,3,1), true, (297043/1000000)⟩, ⟨areaIndex (2,3,4), true, (279/1000)⟩, ⟨areaIndex (2,1,7), true, (327243/1000000)⟩, ⟨areaIndex (2,3,1), true, (83277/250000)⟩, ⟨areaIndex (0,5,1), true, (297043/1000000)⟩, ⟨areaIndex (0,2,5), true, (381361/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [41, 57, 62, 66, 18, 17, 48], ⟨areaIndex (4,1,6), true, (36413/125000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,7, false⟩, [42, 58, 63, 67, 61, 21, 20], ⟨areaIndex (5,6,7), true, (54523/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [43, 59, 64, 68, 16, 6, 17], ⟨areaIndex (1,6,7), true, (1693/10000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [41, 45, 17, 63, 11, 58, 20], ⟨areaIndex (2,4,7), true, (221601/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,5, false⟩, [42, 46, 18, 64, 11, 58], ⟨areaIndex (2,5,7), true, (15153/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,1, false⟩, [43, 47, 19, 65, 72, 40], ⟨areaIndex (2,1,7), false, (589683/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 0,1, true⟩, [41, 48, 10, 1, 73, 12], ⟨areaIndex (0,1,7), true, (126117/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,5, true⟩, [42, 49, 11, 2, 42], ⟨areaIndex (2,5,7), false, (419087/1000000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (2,5,7), false, (419087/1000000)⟩, ⟨areaIndex (0,1,7), true, (126117/1000000)⟩, ⟨areaIndex (2,1,7), false, (589683/1000000)⟩, ⟨areaIndex (2,5,7), true, (15153/100000)⟩, ⟨areaIndex (2,4,7), true, (221601/1000000)⟩, ⟨areaIndex (1,6,7), true, (1693/10000)⟩, ⟨areaIndex (5,6,7), true, (54523/500000)⟩, ⟨areaIndex (4,1,6), true, (36413/125000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [43, 50, 12, 3, 11, 57, 56], ⟨areaIndex (3,4,7), true, (9753/50000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,1, true⟩, [44, 51, 13, 4, 44], ⟨areaIndex (5,1,7), false, (360557/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,4, false⟩, [4, 7, 60, 62, 27, 6], ⟨areaIndex (2,4,6), true, (102729/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,5, false⟩, [5, 8, 61, 63, 65, 6], ⟨areaIndex (2,5,6), true, (2667/20000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [6, 9, 62, 64, 15, 60, 3], ⟨areaIndex (3,4,6), true, (255331/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,1, true⟩, [7, 10, 63, 65, 49, 56], ⟨areaIndex (4,1,6), false, (7317/12500)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,1, true⟩, [8, 11, 64, 66, 49, 4], ⟨areaIndex (5,1,6), false, (12629/20000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [47, 57, 58, 59, 79, 78, 17], ⟨areaIndex (0,3,7), true, (286607/1000000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (0,3,7), true, (286607/1000000)⟩, ⟨areaIndex (5,1,6), false, (12629/20000)⟩, ⟨areaIndex (4,1,6), false, (7317/12500)⟩, ⟨areaIndex (3,4,6), true, (255331/1000000)⟩, ⟨areaIndex (2,5,6), true, (2667/20000)⟩, ⟨areaIndex (2,4,6), true, (102729/1000000)⟩, ⟨areaIndex (5,1,7), false, (360557/1000000)⟩, ⟨areaIndex (3,4,7), true, (9753/50000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [48, 58, 59, 60, 28, 27, 75], ⟨areaIndex (0,6,7), true, (28273/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,1, false⟩, [2, 14, 15, 59, 51, 26], ⟨areaIndex (3,1,7), false, (919/1600)⟩⟩, ⟨.polynomial 29, [84, 29, 6], ⟨areaIndex (0,2,5), true, (100671/250000)⟩⟩, ⟨.polynomial 30, [85, 2, 69], ⟨areaIndex (0,2,7), true, (74773/250000)⟩⟩, ⟨.polynomial 31, [80, 13, 62], ⟨areaIndex (0,5,1), true, (312117/1000000)⟩⟩, ⟨.polynomial 32, [10, 73, 20], ⟨areaIndex (2,4,1), true, (487033/1000000)⟩⟩, ⟨.polynomial 33, [74, 72, 19], ⟨areaIndex (2,1,7), true, (3553/10000)⟩⟩, ⟨.polynomial 34, [89, 7, 3, 85, 64], ⟨areaIndex (0,6,7), true, (62839/500000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (0,6,7), true, (62839/500000)⟩, ⟨areaIndex (2,1,7), true, (3553/10000)⟩, ⟨areaIndex (2,4,1), true, (487033/1000000)⟩, ⟨areaIndex (0,5,1), true, (312117/1000000)⟩, ⟨areaIndex (0,2,7), true, (74773/250000)⟩, ⟨areaIndex (0,2,5), true, (100671/250000)⟩, ⟨areaIndex (3,1,7), false, (919/1600)⟩, ⟨areaIndex (0,6,7), true, (28273/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 5, [27, 78, 29, 79, 60], ⟨areaIndex (2,3,5), true, (281971/1000000)⟩⟩, ⟨.polynomial 35, [94, 73, 27, 28, 62], ⟨areaIndex (0,3,4), true, (152493/500000)⟩⟩, ⟨.polynomial 36, [29, 71, 4, 75, 27], ⟨areaIndex (2,4,5), true, (19139/100000)⟩⟩, ⟨.polynomial 9, [8, 69, 87, 81, 65], ⟨areaIndex (2,5,7), true, (30907/200000)⟩⟩, ⟨.polynomial 11, [30, 73, 7, 76, 62], ⟨areaIndex (0,4,1), true, (122843/500000)⟩⟩, ⟨.polynomial 12, [34, 74, 83, 77, 65], ⟨areaIndex (3,5,1), true, (442083/1000000)⟩⟩, ⟨.polynomial 13, [35, 73, 7, 78, 66], ⟨areaIndex (3,1,7), true, (51847/250000)⟩⟩, ⟨.polynomial 14, [11, 73, 91, 8, 23], ⟨areaIndex (0,1,7), true, (2269/15625)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (0,1,7), true, (2269/15625)⟩, ⟨areaIndex (3,1,7), true, (51847/250000)⟩, ⟨areaIndex (3,5,1), true, (442083/1000000)⟩, ⟨areaIndex (0,4,1), true, (122843/500000)⟩, ⟨areaIndex (2,5,7), true, (30907/200000)⟩, ⟨areaIndex (2,4,5), true, (19139/100000)⟩, ⟨areaIndex (0,3,4), true, (152493/500000)⟩, ⟨areaIndex (2,3,5), true, (281971/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 15, [84, 16, 82, 34, 9, 94, 73], ⟨areaIndex (1,6,7), true, (201479/1000000)⟩⟩, ⟨.polynomial 16, [36, 92, 81, 99, 11, 95, 70], ⟨areaIndex (0,4,6), true, (41937/250000)⟩⟩, ⟨.polynomial 17, [9, 93, 4, 100, 88, 96, 71], ⟨areaIndex (0,5,6), true, (199819/1000000)⟩⟩, ⟨.polynomial 37, [37, 23, 94, 10, 97, 89, 74], ⟨areaIndex (3,1,6), true, (3779/20000)⟩⟩, ⟨.polynomial 38, [84, 86, 79, 93, 27, 88, 18], ⟨areaIndex (2,4,6), true, (721/6250)⟩⟩, ⟨.polynomial 39, [85, 35, 1, 81, 24, 79, 23], ⟨areaIndex (3,5,7), true, (2993/20000)⟩⟩, ⟨.polynomial 40, [107, 38, 75], ⟨areaIndex (0,3,1), false, (62999/100000)⟩⟩, ⟨.polynomial 20, [105, 5, 2], ⟨areaIndex (0,2,4), true, (94027/250000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (0,2,4), true, (94027/250000)⟩, ⟨areaIndex (0,3,1), false, (62999/100000)⟩, ⟨areaIndex (3,5,7), true, (2993/20000)⟩, ⟨areaIndex (2,4,6), true, (721/6250)⟩, ⟨areaIndex (3,1,6), true, (3779/20000)⟩, ⟨areaIndex (0,5,6), true, (199819/1000000)⟩, ⟨areaIndex (0,4,6), true, (41937/250000)⟩, ⟨areaIndex (1,6,7), true, (201479/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 21, [106, 5, 28], ⟨areaIndex (0,2,5), true, (426169/1000000)⟩⟩, ⟨.polynomial 41, [107, 17, 91], ⟨areaIndex (0,2,7), true, (155839/500000)⟩⟩, ⟨.polynomial 22, [102, 10, 84], ⟨areaIndex (0,5,1), true, (20701/62500)⟩⟩, ⟨.polynomial 23, [100, 95, 7], ⟨areaIndex (2,3,1), true, (7499/20000)⟩⟩, ⟨.polynomial 42, [7, 96, 43], ⟨areaIndex (2,4,1), true, (31229/62500)⟩⟩, ⟨.polynomial 24, [97, 95, 12], ⟨areaIndex (2,1,7), true, (387479/1000000)⟩⟩, ⟨.polynomial 26, [3], ⟨areaIndex (0,3,1), true, (20701/62500)⟩⟩, ⟨.polynomial 26, [8], ⟨areaIndex (0,5,1), false, (62999/100000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (0,5,1), false, (62999/100000)⟩, ⟨areaIndex (0,3,1), true, (20701/62500)⟩, ⟨areaIndex (2,1,7), true, (387479/1000000)⟩, ⟨areaIndex (2,4,1), true, (31229/62500)⟩, ⟨areaIndex (2,3,1), true, (7499/20000)⟩, ⟨areaIndex (0,5,1), true, (20701/62500)⟩, ⟨areaIndex (0,2,7), true, (155839/500000)⟩, ⟨areaIndex (0,2,5), true, (426169/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 0,7, true⟩, [89, 105, 110, 114, 6, 32], ⟨areaIndex (0,6,7), true, (128379/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [90, 106, 111, 115, 20, 4, 97], ⟨areaIndex (4,1,6), true, (42317/125000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,7, false⟩, [91, 107, 112, 116, 110, 22, 12], ⟨areaIndex (5,6,7), true, (2959/25000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [92, 108, 113, 117, 19, 5, 20], ⟨areaIndex (1,6,7), true, (210541/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,3, false⟩, [4, 94, 20, 112, 121, 27, 8], ⟨areaIndex (2,3,7), true, (293849/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [5, 95, 21, 113, 13, 26, 8], ⟨areaIndex (2,4,7), true, (132083/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,5, false⟩, [6, 96, 22, 114, 13, 108], ⟨areaIndex (2,5,7), true, (2067/12500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,1, false⟩, [7, 97, 23, 115, 122, 90], ⟨areaIndex (2,1,7), false, (115559/200000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (2,1,7), false, (115559/200000)⟩, ⟨areaIndex (2,5,7), true, (2067/12500)⟩, ⟨areaIndex (2,4,7), true, (132083/500000)⟩, ⟨areaIndex (2,3,7), true, (293849/1000000)⟩, ⟨areaIndex (1,6,7), true, (210541/1000000)⟩, ⟨areaIndex (5,6,7), true, (2959/25000)⟩, ⟨areaIndex (4,1,6), true, (42317/125000)⟩, ⟨areaIndex (0,6,7), true, (128379/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 0,1, true⟩, [91, 98, 10, 1, 123, 13], ⟨areaIndex (0,1,7), true, (163211/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,5, true⟩, [92, 99, 11, 2, 92], ⟨areaIndex (2,5,7), false, (358851/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [93, 100, 12, 3, 61, 107, 106], ⟨areaIndex (3,4,7), true, (200019/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,3, false⟩, [3, 7, 109, 111, 15, 6], ⟨areaIndex (2,3,6), true, (107647/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,4, false⟩, [4, 8, 110, 112, 15, 6], ⟨areaIndex (2,4,6), true, (122943/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,5, false⟩, [5, 9, 111, 113, 115, 6], ⟨areaIndex (2,5,6), true, (138319/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [6, 10, 112, 114, 65, 110, 3], ⟨areaIndex (3,4,6), true, (264917/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,1, true⟩, [7, 11, 113, 115, 99, 106], ⟨areaIndex (4,1,6), false, (57937/100000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (4,1,6), false, (57937/100000)⟩, ⟨areaIndex (3,4,6), true, (264917/1000000)⟩, ⟨areaIndex (2,5,6), true, (138319/1000000)⟩, ⟨areaIndex (2,4,6), true, (122943/1000000)⟩, ⟨areaIndex (2,3,6), true, (107647/1000000)⟩, ⟨areaIndex (3,4,7), true, (200019/1000000)⟩, ⟨areaIndex (2,5,7), false, (358851/1000000)⟩, ⟨areaIndex (0,1,7), true, (163211/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [96, 106, 107, 108, 38, 127, 17], ⟨areaIndex (0,3,7), true, (328521/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [97, 107, 108, 109, 68, 40, 21], ⟨areaIndex (2,3,7), true, (294983/1000000)⟩⟩, ⟨.polynomial 43, [132, 128, 6], ⟨areaIndex (0,2,3), true, (293647/1000000)⟩⟩, ⟨.polynomial 29, [133, 32, 5], ⟨areaIndex (0,2,5), true, (215569/500000)⟩⟩, ⟨.polynomial 30, [134, 19, 118], ⟨areaIndex (0,2,7), true, (314379/1000000)⟩⟩, ⟨.polynomial 31, [129, 12, 111], ⟨areaIndex (0,5,1), true, (349211/1000000)⟩⟩, ⟨.polynomial 44, [10, 122, 34], ⟨areaIndex (2,3,1), true, (389597/1000000)⟩⟩, ⟨.polynomial 32, [10, 123, 21], ⟨areaIndex (2,4,1), true, (554479/1000000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (2,4,1), true, (554479/1000000)⟩, ⟨areaIndex (2,3,1), true, (389597/1000000)⟩, ⟨areaIndex (0,5,1), true, (349211/1000000)⟩, ⟨areaIndex (0,2,7), true, (314379/1000000)⟩, ⟨areaIndex (0,2,5), true, (215569/500000)⟩, ⟨areaIndex (0,2,3), true, (293647/1000000)⟩, ⟨areaIndex (2,3,7), true, (294983/1000000)⟩, ⟨areaIndex (0,3,7), true, (328521/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 33, [124, 122, 20], ⟨areaIndex (2,1,7), true, (396541/1000000)⟩⟩, ⟨.polynomial 34, [139, 8, 4, 135, 114], ⟨areaIndex (0,6,7), true, (137953/1000000)⟩⟩, ⟨.polynomial 5, [77, 128, 3, 47, 110], ⟨areaIndex (2,3,5), true, (305981/1000000)⟩⟩, ⟨.polynomial 45, [4, 125, 9, 127, 19], ⟨areaIndex (2,3,6), true, (110187/1000000)⟩⟩, ⟨.polynomial 46, [4, 126, 22, 128, 20], ⟨areaIndex (2,4,6), true, (65883/500000)⟩⟩, ⟨.polynomial 35, [10, 125, 30, 80, 114], ⟨areaIndex (0,3,4), true, (328851/1000000)⟩⟩, ⟨.polynomial 36, [81, 123, 6, 127, 79], ⟨areaIndex (2,4,5), true, (202943/1000000)⟩⟩, ⟨.polynomial 9, [11, 121, 139, 133, 31], ⟨areaIndex (2,5,7), true, (83047/500000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (2,5,7), true, (83047/500000)⟩, ⟨areaIndex (2,4,5), true, (202943/1000000)⟩, ⟨areaIndex (0,3,4), true, (328851/1000000)⟩, ⟨areaIndex (2,4,6), true, (65883/500000)⟩, ⟨areaIndex (2,3,6), true, (110187/1000000)⟩, ⟨areaIndex (2,3,5), true, (305981/1000000)⟩, ⟨areaIndex (0,6,7), true, (137953/1000000)⟩, ⟨areaIndex (2,1,7), true, (396541/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 11, [33, 125, 10, 128, 114], ⟨areaIndex (0,4,1), true, (137263/500000)⟩⟩, ⟨.polynomial 12, [10, 126, 135, 129, 117], ⟨areaIndex (3,5,1), true, (14377/31250)⟩⟩, ⟨.polynomial 13, [11, 125, 9, 130, 118], ⟨areaIndex (3,1,7), true, (29169/125000)⟩⟩, ⟨.polynomial 14, [14, 125, 143, 10, 25], ⟨areaIndex (0,1,7), true, (92121/500000)⟩⟩, ⟨.polynomial 47, [5, 37, 129, 17, 138, 6, 120], ⟨areaIndex (0,3,5), true, (215271/500000)⟩⟩, ⟨.polynomial 15, [137, 20, 135, 38, 12, 147, 126], ⟨areaIndex (1,6,7), true, (45331/200000)⟩⟩, ⟨.polynomial 16, [89, 145, 134, 152, 14, 148, 123], ⟨areaIndex (0,4,6), true, (177251/1000000)⟩⟩, ⟨.polynomial 17, [12, 146, 5, 153, 141, 149, 124], ⟨areaIndex (0,5,6), true, (25717/125000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (0,5,6), true, (25717/125000)⟩, ⟨areaIndex (0,4,6), true, (177251/1000000)⟩, ⟨areaIndex (1,6,7), true, (45331/200000)⟩, ⟨areaIndex (0,3,5), true, (215271/500000)⟩, ⟨areaIndex (0,1,7), true, (92121/500000)⟩, ⟨areaIndex (3,1,7), true, (29169/125000)⟩, ⟨areaIndex (3,5,1), true, (14377/31250)⟩, ⟨areaIndex (0,4,1), true, (137263/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 37, [41, 26, 147, 13, 150, 142, 127], ⟨areaIndex (3,1,6), true, (25147/125000)⟩⟩, ⟨.polynomial 39, [137, 38, 0, 133, 26, 131, 25], ⟨areaIndex (3,5,7), true, (161521/1000000)⟩⟩, ⟨.polynomial 40, [23, 90, 127], ⟨areaIndex (0,3,1), false, (615343/1000000)⟩⟩, ⟨.polynomial 48, [157, 153, 15], ⟨areaIndex (0,2,3), true, (296187/1000000)⟩⟩, ⟨.polynomial 20, [158, 5, 15], ⟨areaIndex (0,2,4), true, (402017/1000000)⟩⟩, ⟨.polynomial 21, [159, 5, 31], ⟨areaIndex (0,2,5), true, (87411/200000)⟩⟩, ⟨.polynomial 41, [160, 20, 144], ⟨areaIndex (0,2,7), true, (323953/1000000)⟩⟩, ⟨.polynomial 22, [155, 11, 137], ⟨areaIndex (0,5,1), true, (185121/500000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (0,5,1), true, (185121/500000)⟩, ⟨areaIndex (0,2,7), true, (323953/1000000)⟩, ⟨areaIndex (0,2,5), true, (87411/200000)⟩, ⟨areaIndex (0,2,4), true, (402017/1000000)⟩, ⟨areaIndex (0,2,3), true, (296187/1000000)⟩, ⟨areaIndex (0,3,1), false, (615343/1000000)⟩, ⟨areaIndex (3,5,7), true, (161521/1000000)⟩, ⟨areaIndex (3,1,6), true, (25147/125000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 23, [20, 148, 7], ⟨areaIndex (2,3,1), true, (404363/1000000)⟩⟩, ⟨.polynomial 42, [20, 149, 47], ⟨areaIndex (2,4,1), true, (281651/500000)⟩⟩, ⟨.polynomial 24, [150, 148, 12], ⟨areaIndex (2,1,7), true, (82531/200000)⟩⟩, ⟨.polynomial 49, [9, 16, 141], ⟨areaIndex (3,5,1), true, (487873/1000000)⟩⟩, ⟨.polynomial 25, [8], ⟨areaIndex (2,3,4), true, (296187/1000000)⟩⟩, ⟨.polynomial 26, [5], ⟨areaIndex (0,3,1), true, (185121/500000)⟩⟩, ⟨.polynomial 26, [11], ⟨areaIndex (0,5,1), false, (615343/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,1, true⟩, [144, 27, 165, 169, 170, 1], ⟨areaIndex (0,1,6), true, (49701/500000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (0,1,6), true, (49701/500000)⟩, ⟨areaIndex (0,5,1), false, (615343/1000000)⟩, ⟨areaIndex (0,3,1), true, (185121/500000)⟩, ⟨areaIndex (2,3,4), true, (296187/1000000)⟩, ⟨areaIndex (3,5,1), true, (487873/1000000)⟩, ⟨areaIndex (2,1,7), true, (82531/200000)⟩, ⟨areaIndex (2,4,1), true, (281651/500000)⟩, ⟨areaIndex (2,3,1), true, (404363/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 0,7, true⟩, [145, 28, 166, 170, 9, 39], ⟨areaIndex (0,6,7), true, (140007/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [146, 29, 167, 171, 24, 7, 153], ⟨areaIndex (4,1,6), true, (73731/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [147, 30, 168, 172, 10, 160, 6], ⟨areaIndex (5,1,6), true, (232477/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,7, false⟩, [148, 31, 169, 173, 167, 27, 17], ⟨areaIndex (5,6,7), true, (123387/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [149, 32, 170, 174, 24, 9, 25], ⟨areaIndex (1,6,7), true, (15237/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 0,1, false⟩, [6, 151, 25, 169, 6], ⟨areaIndex (0,1,7), false, (429343/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,3, false⟩, [7, 152, 26, 170, 18, 35, 13], ⟨areaIndex (2,3,7), true, (78867/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [8, 153, 27, 171, 18, 32, 13], ⟨areaIndex (2,4,7), true, (287493/1000000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (2,4,7), true, (287493/1000000)⟩, ⟨areaIndex (2,3,7), true, (78867/250000)⟩, ⟨areaIndex (0,1,7), false, (429343/1000000)⟩, ⟨areaIndex (1,6,7), true, (15237/62500)⟩, ⟨areaIndex (5,6,7), true, (123387/1000000)⟩, ⟨areaIndex (5,1,6), true, (232477/500000)⟩, ⟨areaIndex (4,1,6), true, (73731/200000)⟩, ⟨areaIndex (0,6,7), true, (140007/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,5, false⟩, [9, 154, 28, 172, 18, 166], ⟨areaIndex (2,5,7), true, (85471/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,1, false⟩, [10, 155, 29, 173, 180, 148], ⟨areaIndex (2,1,7), false, (57157/100000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,5, true⟩, [149, 156, 15, 1, 149], ⟨areaIndex (2,5,7), false, (13347/40000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [150, 157, 16, 2, 14, 164, 163], ⟨areaIndex (3,4,7), true, (50981/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,1, true⟩, [151, 158, 17, 3, 151], ⟨areaIndex (5,1,7), false, (255733/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 0,1, false⟩, [3, 8, 167, 169, 117, 7], ⟨areaIndex (0,1,6), false, (282563/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,3, false⟩, [4, 9, 168, 170, 21, 7], ⟨areaIndex (2,3,6), true, (117123/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,4, false⟩, [5, 10, 169, 171, 21, 7], ⟨areaIndex (2,4,6), true, (2163/15625)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (2,4,6), true, (2163/15625)⟩, ⟨areaIndex (2,3,6), true, (117123/1000000)⟩, ⟨areaIndex (0,1,6), false, (282563/1000000)⟩, ⟨areaIndex (5,1,7), false, (255733/1000000)⟩, ⟨areaIndex (3,4,7), true, (50981/250000)⟩, ⟨areaIndex (2,5,7), false, (13347/40000)⟩, ⟨areaIndex (2,1,7), false, (57157/100000)⟩, ⟨areaIndex (2,5,7), true, (85471/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 2,5, false⟩, [6, 11, 170, 172, 174, 7], ⟨areaIndex (2,5,6), true, (70367/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [7, 12, 171, 173, 20, 169, 5], ⟨areaIndex (3,4,6), true, (279153/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,1, true⟩, [8, 13, 172, 174, 159, 39], ⟨areaIndex (3,1,6), false, (25453/62500)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,1, true⟩, [9, 14, 173, 175, 159, 166], ⟨areaIndex (4,1,6), false, (288067/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,1, true⟩, [10, 15, 174, 176, 159, 7], ⟨areaIndex (5,1,6), false, (303903/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 1,7, false⟩, [11, 16, 175, 177, 11], ⟨areaIndex (1,6,7), false, (38557/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [158, 168, 169, 170, 48, 41, 24], ⟨areaIndex (0,3,7), true, (351969/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [2, 18, 19, 169, 176, 175, 5], ⟨areaIndex (3,4,7), true, (208407/1000000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (3,4,7), true, (208407/1000000)⟩, ⟨areaIndex (0,3,7), true, (351969/1000000)⟩, ⟨areaIndex (1,6,7), false, (38557/100000)⟩, ⟨areaIndex (5,1,6), false, (303903/500000)⟩, ⟨areaIndex (4,1,6), false, (288067/500000)⟩, ⟨areaIndex (3,1,6), false, (25453/62500)⟩, ⟨areaIndex (3,4,6), true, (279153/1000000)⟩, ⟨areaIndex (2,5,6), true, (70367/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 43, [194, 190, 9], ⟨areaIndex (0,2,3), true, (303123/1000000)⟩⟩, ⟨.polynomial 50, [195, 42, 9], ⟨areaIndex (0,2,4), true, (408683/1000000)⟩⟩, ⟨.polynomial 29, [196, 42, 9], ⟨areaIndex (0,2,5), true, (43947/100000)⟩⟩, ⟨.polynomial 30, [197, 26, 181], ⟨areaIndex (0,2,7), true, (326007/1000000)⟩⟩, ⟨.polynomial 44, [13, 184, 43], ⟨areaIndex (2,3,1), true, (411299/1000000)⟩⟩, ⟨.polynomial 32, [13, 185, 27], ⟨areaIndex (2,4,1), true, (600087/1000000)⟩⟩, ⟨.polynomial 51, [13, 186, 27], ⟨areaIndex (2,5,1), true, (10917/15625)⟩⟩, ⟨.polynomial 33, [187, 185, 26], ⟨areaIndex (2,1,7), true, (13431/31250)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (2,1,7), true, (13431/31250)⟩, ⟨areaIndex (2,5,1), true, (10917/15625)⟩, ⟨areaIndex (2,4,1), true, (600087/1000000)⟩, ⟨areaIndex (2,3,1), true, (411299/1000000)⟩, ⟨areaIndex (0,2,7), true, (326007/1000000)⟩, ⟨areaIndex (0,2,5), true, (43947/100000)⟩, ⟨areaIndex (0,2,4), true, (408683/1000000)⟩, ⟨areaIndex (0,2,3), true, (303123/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 34, [202, 9, 4, 198, 177], ⟨areaIndex (0,6,7), true, (145479/1000000)⟩⟩, ⟨.polynomial 5, [36, 2, 4, 58, 173], ⟨areaIndex (2,3,5), true, (165667/500000)⟩⟩, ⟨.polynomial 45, [5, 188, 27, 190, 24], ⟨areaIndex (2,3,6), true, (29563/250000)⟩⟩, ⟨.polynomial 46, [5, 189, 27, 191, 25], ⟨areaIndex (2,4,6), true, (144417/1000000)⟩⟩, ⟨.polynomial 35, [11, 188, 38, 39, 177], ⟨areaIndex (0,3,4), true, (90271/250000)⟩⟩, ⟨.polynomial 36, [40, 186, 7, 190, 142], ⟨areaIndex (2,4,5), true, (217407/1000000)⟩⟩, ⟨.polynomial 9, [11, 184, 202, 7, 39], ⟨areaIndex (2,5,7), true, (34403/200000)⟩⟩, ⟨.polynomial 13, [10, 186, 7, 191, 179], ⟨areaIndex (3,1,7), true, (50351/200000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (3,1,7), true, (50351/200000)⟩, ⟨areaIndex (2,5,7), true, (34403/200000)⟩, ⟨areaIndex (2,4,5), true, (217407/1000000)⟩, ⟨areaIndex (0,3,4), true, (90271/250000)⟩, ⟨areaIndex (2,4,6), true, (144417/1000000)⟩, ⟨areaIndex (2,3,6), true, (29563/250000)⟩, ⟨areaIndex (2,3,5), true, (165667/500000)⟩, ⟨areaIndex (0,6,7), true, (145479/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 52, [196, 36, 194, 37, 18], ⟨areaIndex (2,5,6), true, (35477/250000)⟩⟩, ⟨.polynomial 14, [13, 187, 205, 9, 30], ⟨areaIndex (0,1,7), true, (52663/250000)⟩⟩, ⟨.polynomial 47, [4, 44, 191, 17, 11, 5, 182], ⟨areaIndex (0,3,5), true, (476157/1000000)⟩⟩, ⟨.polynomial 15, [199, 20, 197, 45, 11, 209, 188], ⟨areaIndex (1,6,7), true, (49439/200000)⟩⟩, ⟨.polynomial 16, [47, 44, 196, 214, 14, 210, 185], ⟨areaIndex (0,4,6), true, (188973/1000000)⟩⟩, ⟨.polynomial 17, [11, 45, 49, 215, 14, 211, 186], ⟨areaIndex (0,5,6), true, (108551/500000)⟩⟩, ⟨.polynomial 37, [48, 5, 46, 12, 212, 15, 189], ⟨areaIndex (3,1,6), true, (3407/15625)⟩⟩, ⟨.polynomial 53, [21, 193, 17, 211, 218, 195, 36], ⟨areaIndex (0,4,1), true, (307079/1000000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (0,4,1), true, (307079/1000000)⟩, ⟨areaIndex (3,1,6), true, (3407/15625)⟩, ⟨areaIndex (0,5,6), true, (108551/500000)⟩, ⟨areaIndex (0,4,6), true, (188973/1000000)⟩, ⟨areaIndex (1,6,7), true, (49439/200000)⟩, ⟨areaIndex (0,3,5), true, (476157/1000000)⟩, ⟨areaIndex (0,1,7), true, (52663/250000)⟩, ⟨areaIndex (2,5,6), true, (35477/250000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 39, [200, 44, 1, 196, 30, 194, 28], ⟨areaIndex (3,5,7), true, (171153/1000000)⟩⟩, ⟨.polynomial 54, [52, 46, 202, 205, 11, 2, 29], ⟨areaIndex (2,3,5), true, (341247/1000000)⟩⟩, ⟨.polynomial 48, [220, 216, 15], ⟨areaIndex (0,2,3), true, (76063/250000)⟩⟩, ⟨.polynomial 20, [221, 6, 15], ⟨areaIndex (0,2,4), true, (42639/100000)⟩⟩, ⟨.polynomial 21, [222, 6, 11], ⟨areaIndex (0,2,5), true, (45201/100000)⟩⟩, ⟨.polynomial 41, [223, 20, 207], ⟨areaIndex (0,2,7), true, (331479/1000000)⟩⟩, ⟨.polynomial 55, [220, 40, 35], ⟨areaIndex (0,3,1), false, (596811/1000000)⟩⟩, ⟨.polynomial 22, [219, 13, 201], ⟨areaIndex (0,5,1), true, (99163/250000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (0,5,1), true, (99163/250000)⟩, ⟨areaIndex (0,3,1), false, (596811/1000000)⟩, ⟨areaIndex (0,2,7), true, (331479/1000000)⟩, ⟨areaIndex (0,2,5), true, (45201/100000)⟩, ⟨areaIndex (0,2,4), true, (42639/100000)⟩, ⟨areaIndex (0,2,3), true, (76063/250000)⟩, ⟨areaIndex (2,3,5), true, (341247/1000000)⟩, ⟨areaIndex (3,5,7), true, (171153/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 23, [21, 212, 9], ⟨areaIndex (2,3,1), true, (4293/10000)⟩⟩, ⟨.polynomial 42, [21, 213, 55], ⟨areaIndex (2,4,1), true, (75759/125000)⟩⟩, ⟨.polynomial 56, [17, 214, 55], ⟨areaIndex (2,5,1), true, (349931/500000)⟩⟩, ⟨.polynomial 24, [215, 213, 15], ⟨areaIndex (2,1,7), true, (86639/200000)⟩⟩, ⟨.polynomial 49, [11, 20, 206], ⟨areaIndex (3,5,1), true, (128977/250000)⟩⟩, ⟨.polynomial 25, [10], ⟨areaIndex (2,3,4), true, (76063/250000)⟩⟩, ⟨.polynomial 26, [6], ⟨areaIndex (0,3,1), true, (99163/250000)⟩⟩, ⟨.polynomial 26, [8], ⟨areaIndex (0,5,1), false, (596811/1000000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (0,5,1), false, (596811/1000000)⟩, ⟨areaIndex (0,3,1), true, (99163/250000)⟩, ⟨areaIndex (2,3,4), true, (76063/250000)⟩, ⟨areaIndex (3,5,1), true, (128977/250000)⟩, ⟨areaIndex (2,1,7), true, (86639/200000)⟩, ⟨areaIndex (2,5,1), true, (349931/500000)⟩, ⟨areaIndex (2,4,1), true, (75759/125000)⟩, ⟨areaIndex (2,3,1), true, (4293/10000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 0,1, true⟩, [209, 29, 230, 234, 235, 1], ⟨areaIndex (0,1,6), true, (105069/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,7, true⟩, [210, 30, 231, 235, 11, 42], ⟨areaIndex (0,6,7), true, (146653/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [211, 31, 232, 236, 18, 8, 218], ⟨areaIndex (4,1,6), true, (79283/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [212, 32, 233, 237, 11, 8, 6], ⟨areaIndex (5,1,6), true, (60913/125000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,7, false⟩, [213, 33, 234, 238, 232, 29, 19], ⟨areaIndex (5,6,7), true, (31681/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [214, 34, 235, 239, 27, 9, 29], ⟨areaIndex (1,6,7), true, (33403/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 0,1, false⟩, [6, 216, 28, 234, 6], ⟨areaIndex (0,1,7), false, (410811/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,3, false⟩, [7, 217, 29, 235, 20, 21, 14], ⟨areaIndex (2,3,7), true, (67359/200000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (2,3,7), true, (67359/200000)⟩, ⟨areaIndex (0,1,7), false, (410811/1000000)⟩, ⟨areaIndex (1,6,7), true, (33403/125000)⟩, ⟨areaIndex (5,6,7), true, (31681/250000)⟩, ⟨areaIndex (5,1,6), true, (60913/125000)⟩, ⟨areaIndex (4,1,6), true, (79283/200000)⟩, ⟨areaIndex (0,6,7), true, (146653/1000000)⟩, ⟨areaIndex (0,1,6), true, (105069/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [8, 218, 30, 236, 20, 34, 14], ⟨areaIndex (2,4,7), true, (310537/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,5, false⟩, [9, 219, 31, 237, 20, 14], ⟨areaIndex (2,5,7), true, (89747/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,1, false⟩, [10, 220, 32, 238, 245, 213], ⟨areaIndex (2,1,7), false, (70407/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 0,1, true⟩, [214, 221, 15, 1, 246, 19], ⟨areaIndex (0,1,7), true, (13439/62500)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,5, true⟩, [215, 222, 16, 2, 215], ⟨areaIndex (2,5,7), false, (62627/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,1, true⟩, [216, 223, 17, 3, 216], ⟨areaIndex (5,1,7), false, (226641/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 0,1, false⟩, [3, 8, 232, 234, 182, 7], ⟨areaIndex (0,1,6), false, (133107/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,3, false⟩, [4, 9, 233, 235, 22, 7], ⟨areaIndex (2,3,6), true, (126491/1000000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (2,3,6), true, (126491/1000000)⟩, ⟨areaIndex (0,1,6), false, (133107/500000)⟩, ⟨areaIndex (5,1,7), false, (226641/1000000)⟩, ⟨areaIndex (2,5,7), false, (62627/200000)⟩, ⟨areaIndex (0,1,7), true, (13439/62500)⟩, ⟨areaIndex (2,1,7), false, (70407/125000)⟩, ⟨areaIndex (2,5,7), true, (89747/500000)⟩, ⟨areaIndex (2,4,7), true, (310537/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 2,4, false⟩, [5, 10, 234, 236, 22, 7], ⟨areaIndex (2,4,6), true, (75671/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,5, false⟩, [6, 11, 235, 237, 22, 7], ⟨areaIndex (2,5,6), true, (145191/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,1, false⟩, [7, 12, 236, 238, 7], ⟨areaIndex (2,1,6), false, (25379/125000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [8, 13, 237, 239, 21, 235, 59], ⟨areaIndex (3,4,6), true, (36193/125000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,1, true⟩, [9, 14, 238, 240, 225, 44], ⟨areaIndex (3,1,6), false, (400479/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,1, true⟩, [10, 15, 239, 241, 225, 232], ⟨areaIndex (4,1,6), false, (571701/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,1, true⟩, [11, 16, 240, 242, 225, 8], ⟨areaIndex (5,1,6), false, (119917/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [223, 233, 234, 235, 50, 44, 24], ⟨areaIndex (0,3,7), true, (385423/1000000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (0,3,7), true, (385423/1000000)⟩, ⟨areaIndex (5,1,6), false, (119917/200000)⟩, ⟨areaIndex (4,1,6), false, (571701/1000000)⟩, ⟨areaIndex (3,1,6), false, (400479/1000000)⟩, ⟨areaIndex (3,4,6), true, (36193/125000)⟩, ⟨areaIndex (2,1,6), false, (25379/125000)⟩, ⟨areaIndex (2,5,6), true, (145191/1000000)⟩, ⟨areaIndex (2,4,6), true, (75671/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 2,1, false⟩, [1, 18, 19, 234, 227, 5], ⟨areaIndex (2,1,7), false, (563241/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [2, 19, 20, 235, 242, 241, 5], ⟨areaIndex (3,4,7), true, (106429/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,1, false⟩, [3, 20, 21, 236, 228, 43], ⟨areaIndex (3,1,7), false, (260737/500000)⟩⟩, ⟨.polynomial 50, [261, 46, 10], ⟨areaIndex (0,2,4), true, (86663/200000)⟩⟩, ⟨.polynomial 29, [262, 46, 10], ⟨areaIndex (0,2,5), true, (455293/1000000)⟩⟩, ⟨.polynomial 30, [263, 27, 247], ⟨areaIndex (0,2,7), true, (332653/1000000)⟩⟩, ⟨.polynomial 31, [258, 18, 240], ⟨areaIndex (0,5,1), true, (6266/15625)⟩⟩, ⟨.polynomial 44, [15, 251, 48], ⟨areaIndex (2,3,1), true, (437539/1000000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (2,3,1), true, (437539/1000000)⟩, ⟨areaIndex (0,5,1), true, (6266/15625)⟩, ⟨areaIndex (0,2,7), true, (332653/1000000)⟩, ⟨areaIndex (0,2,5), true, (455293/1000000)⟩, ⟨areaIndex (0,2,4), true, (86663/200000)⟩, ⟨areaIndex (3,1,7), false, (260737/500000)⟩, ⟨areaIndex (3,4,7), true, (106429/500000)⟩, ⟨areaIndex (2,1,7), false, (563241/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 32, [15, 252, 29], ⟨areaIndex (2,4,1), true, (640757/1000000)⟩⟩, ⟨.polynomial 51, [15, 253, 29], ⟨areaIndex (2,5,1), true, (145099/200000)⟩⟩, ⟨.polynomial 33, [254, 252, 28], ⟨areaIndex (2,1,7), true, (56653/125000)⟩⟩, ⟨.polynomial 33, [10, 255, 253], ⟨areaIndex (1,6,7), false, (377241/1000000)⟩⟩, ⟨.polynomial 5, [38, 2, 4, 62, 240], ⟨areaIndex (2,3,5), true, (90091/250000)⟩⟩, ⟨.polynomial 45, [5, 255, 29, 257, 12], ⟨areaIndex (2,3,6), true, (63927/500000)⟩⟩, ⟨.polynomial 46, [5, 256, 29, 258, 13], ⟨areaIndex (2,4,6), true, (157073/1000000)⟩⟩, ⟨.polynomial 36, [41, 252, 6, 256, 208], ⟨areaIndex (2,4,5), true, (113747/500000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (2,4,5), true, (113747/500000)⟩, ⟨areaIndex (2,4,6), true, (157073/1000000)⟩, ⟨areaIndex (2,3,6), true, (63927/500000)⟩, ⟨areaIndex (2,3,5), true, (90091/250000)⟩, ⟨areaIndex (1,6,7), false, (377241/1000000)⟩, ⟨areaIndex (2,1,7), true, (56653/125000)⟩, ⟨areaIndex (2,5,1), true, (145099/200000)⟩, ⟨areaIndex (2,4,1), true, (640757/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 9, [11, 250, 268, 6, 40], ⟨areaIndex (2,5,7), true, (23/125)⟩⟩, ⟨.polynomial 13, [9, 252, 6, 257, 245], ⟨areaIndex (3,1,7), true, (132943/500000)⟩⟩, ⟨.polynomial 52, [262, 37, 260, 38, 6], ⟨areaIndex (2,5,6), true, (75687/500000)⟩⟩, ⟨.polynomial 14, [13, 253, 271, 8, 30], ⟨areaIndex (0,1,7), true, (116701/500000)⟩⟩, ⟨.polynomial 16, [46, 43, 260, 278, 11, 274, 249], ⟨areaIndex (0,4,6), true, (198531/1000000)⟩⟩, ⟨.polynomial 17, [8, 44, 48, 279, 11, 275, 250], ⟨areaIndex (0,5,6), true, (29037/125000)⟩⟩, ⟨.polynomial 57, [4, 280, 11, 276, 38, 45, 251], ⟨areaIndex (0,6,7), true, (154947/1000000)⟩⟩, ⟨.polynomial 58, [7, 3, 260, 17, 14, 275, 250], ⟨areaIndex (0,4,7), true, (61209/250000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (0,4,7), true, (61209/250000)⟩, ⟨areaIndex (0,6,7), true, (154947/1000000)⟩, ⟨areaIndex (0,5,6), true, (29037/125000)⟩, ⟨areaIndex (0,4,6), true, (198531/1000000)⟩, ⟨areaIndex (0,1,7), true, (116701/500000)⟩, ⟨areaIndex (2,5,6), true, (75687/500000)⟩, ⟨areaIndex (3,1,7), true, (132943/500000)⟩, ⟨areaIndex (2,5,7), true, (23/125)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 37, [49, 5, 47, 11, 278, 14, 255], ⟨areaIndex (3,1,6), true, (59919/250000)⟩⟩, ⟨.polynomial 53, [21, 259, 16, 277, 284, 261, 36], ⟨areaIndex (0,4,1), true, (43327/125000)⟩⟩, ⟨.polynomial 39, [266, 45, 1, 262, 30, 260, 28], ⟨areaIndex (3,5,7), true, (90083/500000)⟩⟩, ⟨.polynomial 54, [53, 47, 268, 271, 11, 2, 29], ⟨areaIndex (2,3,5), true, (374801/1000000)⟩⟩, ⟨.polynomial 59, [54, 262, 269, 17, 0, 263, 25], ⟨areaIndex (2,4,5), true, (57111/250000)⟩⟩, ⟨.polynomial 48, [287, 283, 15], ⟨areaIndex (0,2,3), true, (156927/500000)⟩⟩, ⟨.polynomial 20, [288, 9, 15], ⟨areaIndex (0,2,4), true, (112151/250000)⟩⟩, ⟨.polynomial 60, [223, 24, 258], ⟨areaIndex (0,2,5), false, (343653/500000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (0,2,5), false, (343653/500000)⟩, ⟨areaIndex (0,2,4), true, (112151/250000)⟩, ⟨areaIndex (0,2,3), true, (156927/500000)⟩, ⟨areaIndex (2,4,5), true, (57111/250000)⟩, ⟨areaIndex (2,3,5), true, (374801/1000000)⟩, ⟨areaIndex (3,5,7), true, (90083/500000)⟩, ⟨areaIndex (0,4,1), true, (43327/125000)⟩, ⟨areaIndex (3,1,6), true, (59919/250000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 21, [290, 10, 13], ⟨areaIndex (0,2,5), true, (47667/100000)⟩⟩, ⟨.polynomial 41, [291, 10, 275], ⟨areaIndex (0,2,7), true, (340947/1000000)⟩⟩, ⟨.polynomial 55, [288, 43, 37], ⟨areaIndex (0,3,1), false, (573693/1000000)⟩⟩, ⟨.polynomial 22, [287, 15, 269], ⟨areaIndex (0,5,1), true, (209701/500000)⟩⟩, ⟨.polynomial 23, [22, 280, 11], ⟨areaIndex (2,3,1), true, (46053/100000)⟩⟩, ⟨.polynomial 42, [22, 281, 58], ⟨areaIndex (2,4,1), true, (80811/125000)⟩⟩, ⟨.polynomial 56, [19, 282, 58], ⟨areaIndex (2,5,1), true, (365839/500000)⟩⟩, ⟨.polynomial 61, [266, 28, 273], ⟨areaIndex (2,5,7), false, (146553/500000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (2,5,7), false, (146553/500000)⟩, ⟨areaIndex (2,5,1), true, (365839/500000)⟩, ⟨areaIndex (2,4,1), true, (80811/125000)⟩, ⟨areaIndex (2,3,1), true, (46053/100000)⟩, ⟨areaIndex (0,5,1), true, (209701/500000)⟩, ⟨areaIndex (0,3,1), false, (573693/1000000)⟩, ⟨areaIndex (0,2,7), true, (340947/1000000)⟩, ⟨areaIndex (0,2,5), true, (47667/100000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 49, [13, 22, 274], ⟨areaIndex (3,5,1), true, (134763/250000)⟩⟩, ⟨.polynomial 25, [11], ⟨areaIndex (2,3,4), true, (156927/500000)⟩⟩, ⟨.polynomial 26, [6], ⟨areaIndex (0,3,1), true, (209701/500000)⟩⟩, ⟨.polynomial 26, [8], ⟨areaIndex (0,5,1), false, (573693/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,1, true⟩, [277, 30, 298, 302, 303, 1], ⟨areaIndex (0,1,6), true, (2199/20000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,7, true⟩, [278, 31, 299, 303, 11, 45], ⟨areaIndex (0,6,7), true, (155863/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [279, 32, 300, 304, 20, 8, 286], ⟨areaIndex (4,1,6), true, (427657/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [280, 33, 301, 305, 23, 62, 45], ⟨areaIndex (4,6,7), true, (243251/1000000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (4,6,7), true, (243251/1000000)⟩, ⟨areaIndex (4,1,6), true, (427657/1000000)⟩, ⟨areaIndex (0,6,7), true, (155863/1000000)⟩, ⟨areaIndex (0,1,6), true, (2199/20000)⟩, ⟨areaIndex (0,5,1), false, (573693/1000000)⟩, ⟨areaIndex (0,3,1), true, (209701/500000)⟩, ⟨areaIndex (2,3,4), true, (156927/500000)⟩, ⟨areaIndex (3,5,1), true, (134763/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [281, 34, 302, 306, 12, 9, 7], ⟨areaIndex (5,1,6), true, (128021/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,7, false⟩, [282, 35, 303, 307, 301, 32, 22], ⟨areaIndex (5,6,7), true, (13123/100000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [283, 36, 304, 308, 30, 39, 32], ⟨areaIndex (1,6,7), true, (287541/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 0,1, false⟩, [7, 285, 31, 303, 7], ⟨areaIndex (0,1,7), false, (387693/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,3, false⟩, [8, 286, 32, 304, 22, 24, 15], ⟨areaIndex (2,3,7), true, (362427/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [9, 287, 33, 305, 22, 24, 15], ⟨areaIndex (2,4,7), true, (331901/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,5, false⟩, [10, 288, 34, 306, 21, 15], ⟨areaIndex (2,5,7), true, (97941/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 0,1, true⟩, [282, 289, 44, 0, 314, 19], ⟨areaIndex (0,1,7), true, (118387/500000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (0,1,7), true, (118387/500000)⟩, ⟨areaIndex (2,5,7), true, (97941/500000)⟩, ⟨areaIndex (2,4,7), true, (331901/1000000)⟩, ⟨areaIndex (2,3,7), true, (362427/1000000)⟩, ⟨areaIndex (0,1,7), false, (387693/1000000)⟩, ⟨areaIndex (1,6,7), true, (287541/1000000)⟩, ⟨areaIndex (5,6,7), true, (13123/100000)⟩, ⟨areaIndex (5,1,6), true, (128021/250000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [283, 290, 45, 1, 283], ⟨areaIndex (2,1,7), false, (34403/62500)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [284, 291, 46, 2, 15, 298, 297], ⟨areaIndex (3,4,7), true, (214823/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,1, true⟩, [285, 292, 47, 3, 285], ⟨areaIndex (5,1,7), false, (11889/62500)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 0,1, false⟩, [2, 8, 301, 303, 251, 7], ⟨areaIndex (0,1,6), false, (124871/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,3, false⟩, [3, 9, 302, 304, 23, 7], ⟨areaIndex (2,3,6), true, (139041/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,4, false⟩, [4, 10, 303, 305, 23, 7], ⟨areaIndex (2,4,6), true, (82651/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,5, false⟩, [5, 11, 304, 306, 23, 7], ⟨areaIndex (2,5,6), true, (78357/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,1, false⟩, [6, 12, 305, 307, 6], ⟨areaIndex (2,1,6), false, (169907/1000000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (2,1,6), false, (169907/1000000)⟩, ⟨areaIndex (2,5,6), true, (78357/500000)⟩, ⟨areaIndex (2,4,6), true, (82651/500000)⟩, ⟨areaIndex (2,3,6), true, (139041/1000000)⟩, ⟨areaIndex (0,1,6), false, (124871/500000)⟩, ⟨areaIndex (5,1,7), false, (11889/62500)⟩, ⟨areaIndex (3,4,7), true, (214823/1000000)⟩, ⟨areaIndex (2,1,7), false, (34403/62500)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [7, 13, 306, 308, 22, 304, 6], ⟨areaIndex (3,4,6), true, (150983/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,1, true⟩, [8, 14, 307, 309, 294, 47], ⟨areaIndex (3,1,6), false, (392053/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,5, false⟩, [9, 15, 308, 310, 37, 303, 302], ⟨areaIndex (4,5,6), true, (97589/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,1, true⟩, [10, 16, 309, 311, 295, 302], ⟨areaIndex (4,1,6), false, (564609/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,1, true⟩, [11, 17, 310, 312, 295, 9], ⟨areaIndex (5,1,6), false, (293927/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,1, false⟩, [0, 18, 19, 303, 296, 5], ⟨areaIndex (2,1,7), false, (546057/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [1, 19, 20, 304, 311, 310, 5], ⟨areaIndex (3,4,7), true, (218913/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,1, false⟩, [2, 20, 21, 305, 297, 46], ⟨areaIndex (3,1,7), false, (504249/1000000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (3,1,7), false, (504249/1000000)⟩, ⟨areaIndex (3,4,7), true, (218913/1000000)⟩, ⟨areaIndex (2,1,7), false, (546057/1000000)⟩, ⟨areaIndex (5,1,6), false, (293927/500000)⟩, ⟨areaIndex (4,1,6), false, (564609/1000000)⟩, ⟨areaIndex (4,5,6), true, (97589/500000)⟩, ⟨areaIndex (3,1,6), false, (392053/1000000)⟩, ⟨areaIndex (3,4,6), true, (150983/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 4,5, false⟩, [3, 21, 22, 306, 309, 5], ⟨areaIndex (4,5,7), true, (2329/25000)⟩⟩, ⟨.polynomial 43, [331, 327, 12], ⟨areaIndex (0,2,3), true, (325041/1000000)⟩⟩, ⟨.polynomial 50, [332, 53, 12], ⟨areaIndex (0,2,4), true, (456833/1000000)⟩⟩, ⟨.polynomial 29, [333, 53, 12], ⟨areaIndex (0,2,5), true, (48201/100000)⟩⟩, ⟨.polynomial 30, [334, 30, 318], ⟨areaIndex (0,2,7), true, (341863/1000000)⟩⟩, ⟨.polynomial 31, [329, 21, 311], ⟨areaIndex (0,5,1), true, (211387/500000)⟩⟩, ⟨.polynomial 44, [17, 322, 53], ⟨areaIndex (2,3,1), true, (471717/1000000)⟩⟩, ⟨.polynomial 32, [17, 323, 32], ⟨areaIndex (2,4,1), true, (685959/1000000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (2,4,1), true, (685959/1000000)⟩, ⟨areaIndex (2,3,1), true, (471717/1000000)⟩, ⟨areaIndex (0,5,1), true, (211387/500000)⟩, ⟨areaIndex (0,2,7), true, (341863/1000000)⟩, ⟨areaIndex (0,2,5), true, (48201/100000)⟩, ⟨areaIndex (0,2,4), true, (456833/1000000)⟩, ⟨areaIndex (0,2,3), true, (325041/1000000)⟩, ⟨areaIndex (4,5,7), true, (2329/25000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 51, [17, 324, 31], ⟨areaIndex (2,5,1), true, (380899/500000)⟩⟩, ⟨.polynomial 33, [325, 323, 30], ⟨areaIndex (2,1,7), true, (473541/1000000)⟩⟩, ⟨.polynomial 33, [12, 326, 324], ⟨areaIndex (1,6,7), false, (360057/1000000)⟩⟩, ⟨.polynomial 62, [10, 318, 317], ⟨areaIndex (4,5,1), true, (6979/25000)⟩⟩, ⟨.polynomial 5, [42, 3, 5, 55, 312], ⟨areaIndex (2,3,5), true, (395729/1000000)⟩⟩, ⟨.polynomial 45, [6, 327, 32, 329, 15], ⟨areaIndex (2,3,6), true, (8879/62500)⟩⟩, ⟨.polynomial 46, [6, 328, 32, 330, 16], ⟨areaIndex (2,4,6), true, (173353/1000000)⟩⟩, ⟨.polynomial 63, [44, 22, 341, 327, 21], ⟨areaIndex (0,3,4), true, (105927/250000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (0,3,4), true, (105927/250000)⟩, ⟨areaIndex (2,4,6), true, (173353/1000000)⟩, ⟨areaIndex (2,3,6), true, (8879/62500)⟩, ⟨areaIndex (2,3,5), true, (395729/1000000)⟩, ⟨areaIndex (4,5,1), true, (6979/25000)⟩, ⟨areaIndex (1,6,7), false, (360057/1000000)⟩, ⟨areaIndex (2,1,7), true, (473541/1000000)⟩, ⟨areaIndex (2,5,1), true, (380899/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 36, [46, 4, 8, 329, 281], ⟨areaIndex (2,4,5), true, (119511/500000)⟩⟩, ⟨.polynomial 9, [13, 323, 341, 8, 45], ⟨areaIndex (2,5,7), true, (20163/100000)⟩⟩, ⟨.polynomial 13, [11, 325, 8, 330, 318], ⟨areaIndex (3,1,7), true, (5587/20000)⟩⟩, ⟨.polynomial 52, [335, 41, 333, 42, 8], ⟨areaIndex (2,5,6), true, (166163/1000000)⟩⟩, ⟨.polynomial 14, [15, 326, 344, 10, 52], ⟨areaIndex (0,1,7), true, (1617/6250)⟩⟩, ⟨.polynomial 64, [328, 43, 45, 327, 10], ⟨areaIndex (4,5,7), true, (3869/40000)⟩⟩, ⟨.polynomial 47, [5, 51, 10, 20, 13, 6, 322], ⟨areaIndex (0,3,5), true, (293079/500000)⟩⟩, ⟨.polynomial 65, [330, 21, 13, 7, 41, 52, 323], ⟨areaIndex (0,3,7), true, (211109/500000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (0,3,7), true, (211109/500000)⟩, ⟨areaIndex (0,3,5), true, (293079/500000)⟩, ⟨areaIndex (4,5,7), true, (3869/40000)⟩, ⟨areaIndex (0,1,7), true, (1617/6250)⟩, ⟨areaIndex (2,5,6), true, (166163/1000000)⟩, ⟨areaIndex (3,1,7), true, (5587/20000)⟩, ⟨areaIndex (2,5,7), true, (20163/100000)⟩, ⟨areaIndex (2,4,5), true, (119511/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 15, [340, 0, 338, 53, 14, 350, 13], ⟨areaIndex (0,2,3), true, (21231/62500)⟩⟩, ⟨.polynomial 16, [55, 52, 337, 355, 17, 351, 326], ⟨areaIndex (0,4,6), true, (167/800)⟩⟩, ⟨.polynomial 17, [13, 53, 57, 356, 17, 352, 327], ⟨areaIndex (0,5,6), true, (24923/100000)⟩⟩, ⟨.polynomial 58, [10, 6, 15, 22, 19, 351, 326], ⟨areaIndex (0,4,7), true, (131693/500000)⟩⟩, ⟨.polynomial 37, [57, 8, 55, 15, 354, 19, 68], ⟨areaIndex (3,1,6), true, (267779/1000000)⟩⟩, ⟨.polynomial 53, [26, 335, 21, 353, 360, 7, 61], ⟨areaIndex (0,4,1), true, (49161/125000)⟩⟩, ⟨.polynomial 39, [342, 52, 1, 8, 37, 336, 34], ⟨areaIndex (3,5,7), true, (97129/500000)⟩⟩, ⟨.polynomial 54, [61, 54, 344, 347, 14, 2, 35], ⟨areaIndex (2,3,5), true, (418361/1000000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (2,3,5), true, (418361/1000000)⟩, ⟨areaIndex (3,5,7), true, (97129/500000)⟩, ⟨areaIndex (0,4,1), true, (49161/125000)⟩, ⟨areaIndex (3,1,6), true, (267779/1000000)⟩, ⟨areaIndex (0,4,7), true, (131693/500000)⟩, ⟨areaIndex (0,5,6), true, (24923/100000)⟩, ⟨areaIndex (0,4,6), true, (167/800)⟩, ⟨areaIndex (0,2,3), true, (21231/62500)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 59, [62, 338, 345, 22, 0, 339, 32], ⟨areaIndex (2,4,5), true, (251029/1000000)⟩⟩, ⟨.polynomial 40, [8, 297, 62], ⟨areaIndex (2,3,1), true, (255049/500000)⟩⟩, ⟨.polynomial 20, [364, 8, 19], ⟨areaIndex (0,2,4), true, (475103/1000000)⟩⟩, ⟨.polynomial 60, [299, 29, 334], ⟨areaIndex (0,2,5), false, (166389/250000)⟩⟩, ⟨.polynomial 21, [366, 9, 16], ⟨areaIndex (0,2,5), true, (508393/1000000)⟩⟩, ⟨.polynomial 55, [363, 49, 43], ⟨areaIndex (0,3,1), false, (109759/200000)⟩⟩, ⟨.polynomial 55, [67, 364, 44], ⟨areaIndex (0,1,6), true, (120349/1000000)⟩⟩, ⟨.polynomial 22, [363, 18, 345], ⟨areaIndex (0,5,1), true, (5559/12500)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (0,5,1), true, (5559/12500)⟩, ⟨areaIndex (0,1,6), true, (120349/1000000)⟩, ⟨areaIndex (0,3,1), false, (109759/200000)⟩, ⟨areaIndex (0,2,5), true, (508393/1000000)⟩, ⟨areaIndex (0,2,5), false, (166389/250000)⟩, ⟨areaIndex (0,2,4), true, (475103/1000000)⟩, ⟨areaIndex (2,3,1), true, (255049/500000)⟩, ⟨areaIndex (2,4,5), true, (251029/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 42, [25, 356, 65], ⟨areaIndex (2,4,1), true, (69401/100000)⟩⟩, ⟨.polynomial 56, [21, 357, 64], ⟨areaIndex (2,5,1), true, (771247/1000000)⟩⟩, ⟨.polynomial 49, [11, 23, 348], ⟨areaIndex (3,5,1), true, (35413/62500)⟩⟩, ⟨.polynomial 66, [21, 350, 349], ⟨areaIndex (4,5,1), true, (11309/40000)⟩⟩, ⟨.polynomial 25, [19], ⟨areaIndex (2,3,4), true, (21231/62500)⟩⟩, ⟨.polynomial 26, [5], ⟨areaIndex (0,3,1), true, (5559/12500)⟩⟩, ⟨.polynomial 26, [8], ⟨areaIndex (0,5,1), false, (109759/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [352, 33, 373, 377, 17, 6, 359], ⟨areaIndex (4,1,6), true, (29031/62500)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (4,1,6), true, (29031/62500)⟩, ⟨areaIndex (0,5,1), false, (109759/200000)⟩, ⟨areaIndex (0,3,1), true, (5559/12500)⟩, ⟨areaIndex (2,3,4), true, (21231/62500)⟩, ⟨areaIndex (4,5,1), true, (11309/40000)⟩, ⟨areaIndex (3,5,1), true, (35413/62500)⟩, ⟨areaIndex (2,5,1), true, (771247/1000000)⟩, ⟨areaIndex (2,4,1), true, (69401/100000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [353, 34, 374, 378, 20, 66, 49], ⟨areaIndex (4,6,7), true, (51547/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [354, 35, 375, 379, 9, 7, 6], ⟨areaIndex (5,1,6), true, (27047/50000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,7, false⟩, [355, 36, 376, 380, 374, 32, 19], ⟨areaIndex (5,6,7), true, (138037/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [356, 37, 377, 381, 30, 41, 32], ⟨areaIndex (1,6,7), true, (154621/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,3, false⟩, [5, 358, 31, 376, 27, 20, 18], ⟨areaIndex (2,3,7), true, (405657/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [6, 359, 32, 377, 18, 20, 12], ⟨areaIndex (2,4,7), true, (364069/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,5, false⟩, [7, 360, 33, 378, 17, 12], ⟨areaIndex (2,5,7), true, (4337/20000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [8, 361, 34, 379, 39, 368, 367], ⟨areaIndex (3,4,7), true, (56343/250000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (3,4,7), true, (56343/250000)⟩, ⟨areaIndex (2,5,7), true, (4337/20000)⟩, ⟨areaIndex (2,4,7), true, (364069/1000000)⟩, ⟨areaIndex (2,3,7), true, (405657/1000000)⟩, ⟨areaIndex (1,6,7), true, (154621/500000)⟩, ⟨areaIndex (5,6,7), true, (138037/1000000)⟩, ⟨areaIndex (5,1,6), true, (27047/50000)⟩, ⟨areaIndex (4,6,7), true, (51547/200000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,5, false⟩, [9, 362, 35, 380, 33, 13], ⟨areaIndex (3,5,7), true, (3907/20000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,1, false⟩, [356, 363, 47, 2, 356], ⟨areaIndex (2,1,7), false, (13237/25000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,5, false⟩, [357, 364, 48, 3, 25, 14], ⟨areaIndex (4,5,7), true, (100859/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,1, true⟩, [358, 365, 49, 4, 358], ⟨areaIndex (5,1,7), false, (148939/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 0,5, false⟩, [2, 8, 374, 376, 24, 20, 384], ⟨areaIndex (0,5,6), false, (337307/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,3, false⟩, [3, 9, 375, 377, 27, 8], ⟨areaIndex (2,3,6), true, (80423/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,4, false⟩, [4, 10, 376, 378, 21, 8], ⟨areaIndex (2,4,6), true, (37169/200000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,5, false⟩, [5, 11, 377, 379, 21, 8], ⟨areaIndex (2,5,6), true, (173553/1000000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (2,5,6), true, (173553/1000000)⟩, ⟨areaIndex (2,4,6), true, (37169/200000)⟩, ⟨areaIndex (2,3,6), true, (80423/500000)⟩, ⟨areaIndex (0,5,6), false, (337307/1000000)⟩, ⟨areaIndex (5,1,7), false, (148939/1000000)⟩, ⟨areaIndex (4,5,7), true, (100859/1000000)⟩, ⟨areaIndex (2,1,7), false, (13237/25000)⟩, ⟨areaIndex (3,5,7), true, (3907/20000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 2,1, false⟩, [6, 12, 378, 380, 6], ⟨areaIndex (2,1,6), false, (63619/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [7, 13, 379, 381, 20, 377, 9], ⟨areaIndex (3,4,6), true, (5111/15625)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,5, false⟩, [8, 14, 380, 382, 34, 23, 9], ⟨areaIndex (3,5,6), true, (48851/125000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,1, true⟩, [9, 15, 381, 383, 368, 48], ⟨areaIndex (3,1,6), false, (379077/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,5, false⟩, [10, 16, 382, 384, 35, 24, 9], ⟨areaIndex (4,5,6), true, (220509/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,1, true⟩, [11, 17, 383, 385, 369, 376], ⟨areaIndex (4,1,6), false, (276129/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,1, true⟩, [12, 18, 384, 386, 369, 10], ⟨areaIndex (5,1,6), false, (142661/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,1, false⟩, [0, 19, 20, 377, 370, 6], ⟨areaIndex (2,1,7), false, (520247/1000000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (2,1,7), false, (520247/1000000)⟩, ⟨areaIndex (5,1,6), false, (142661/250000)⟩, ⟨areaIndex (4,1,6), false, (276129/500000)⟩, ⟨areaIndex (4,5,6), true, (220509/1000000)⟩, ⟨areaIndex (3,1,6), false, (379077/1000000)⟩, ⟨areaIndex (3,5,6), true, (48851/125000)⟩, ⟨areaIndex (3,4,6), true, (5111/15625)⟩, ⟨areaIndex (2,1,6), false, (63619/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 3,5, false⟩, [1, 20, 21, 378, 29, 5], ⟨areaIndex (3,5,7), true, (12547/62500)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,5, false⟩, [2, 21, 22, 379, 29, 4], ⟨areaIndex (4,5,7), true, (104327/1000000)⟩⟩, ⟨.polynomial 44, [12, 390, 45], ⟨areaIndex (2,3,1), true, (4173/8000)⟩⟩, ⟨.polynomial 32, [12, 391, 27], ⟨areaIndex (2,4,1), true, (743341/1000000)⟩⟩, ⟨.polynomial 51, [12, 392, 26], ⟨areaIndex (2,5,1), true, (807493/1000000)⟩⟩, ⟨.polynomial 33, [393, 391, 25], ⟨areaIndex (2,1,7), true, (247621/500000)⟩⟩, ⟨.polynomial 33, [6, 394, 392], ⟨areaIndex (1,6,7), false, (334247/1000000)⟩⟩, ⟨.polynomial 67, [6, 60, 385], ⟨areaIndex (3,5,1), true, (286551/500000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (3,5,1), true, (286551/500000)⟩, ⟨areaIndex (1,6,7), false, (334247/1000000)⟩, ⟨areaIndex (2,1,7), true, (247621/500000)⟩, ⟨areaIndex (2,5,1), true, (807493/1000000)⟩, ⟨areaIndex (2,4,1), true, (743341/1000000)⟩, ⟨areaIndex (2,3,1), true, (4173/8000)⟩, ⟨areaIndex (4,5,7), true, (104327/1000000)⟩, ⟨areaIndex (3,5,7), true, (12547/62500)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 62, [6, 387, 386], ⟨areaIndex (4,5,1), true, (290327/1000000)⟩⟩, ⟨.polynomial 5, [36, 4, 6, 48, 381], ⟨areaIndex (2,3,5), true, (462347/1000000)⟩⟩, ⟨.polynomial 6, [5, 396, 27, 398, 10], ⟨areaIndex (2,5,6), true, (22889/125000)⟩⟩, ⟨.polynomial 63, [37, 17, 409, 395, 15], ⟨areaIndex (0,3,4), true, (48787/100000)⟩⟩, ⟨.polynomial 68, [2, 3, 7, 397, 382], ⟨areaIndex (2,4,5), true, (266929/1000000)⟩⟩, ⟨.polynomial 69, [3, 35, 2, 5, 384], ⟨areaIndex (3,5,6), true, (13219/31250)⟩⟩, ⟨.polynomial 70, [1, 36, 3, 5, 385], ⟨areaIndex (4,5,6), true, (58843/250000)⟩⟩, ⟨.polynomial 71, [413, 37, 48, 1, 26], ⟨areaIndex (3,1,6), true, (30007/100000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (3,1,6), true, (30007/100000)⟩, ⟨areaIndex (4,5,6), true, (58843/250000)⟩, ⟨areaIndex (3,5,6), true, (13219/31250)⟩, ⟨areaIndex (2,4,5), true, (266929/1000000)⟩, ⟨areaIndex (0,3,4), true, (48787/100000)⟩, ⟨areaIndex (2,5,6), true, (22889/125000)⟩, ⟨areaIndex (2,3,5), true, (462347/1000000)⟩, ⟨areaIndex (4,5,1), true, (290327/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 72, [404, 39, 402, 40, 9], ⟨areaIndex (2,4,6), true, (200951/1000000)⟩⟩, ⟨.polynomial 73, [23, 39, 1, 2, 19], ⟨areaIndex (3,5,6), true, (448289/1000000)⟩⟩, ⟨.polynomial 74, [14, 416, 406, 6, 1, 44, 20], ⟨areaIndex (0,2,3), true, (92289/250000)⟩⟩, ⟨.polynomial 65, [398, 0, 13, 7, 37, 45, 391], ⟨areaIndex (0,3,7), true, (499551/1000000)⟩⟩, ⟨.polynomial 15, [408, 0, 406, 46, 14, 418, 13], ⟨areaIndex (0,2,3), true, (200263/500000)⟩⟩, ⟨.polynomial 75, [12, 419, 43, 9, 6, 47, 23], ⟨areaIndex (0,3,5), true, (716301/1000000)⟩⟩, ⟨.polynomial 76, [33, 395, 0, 410, 420, 17, 4], ⟨areaIndex (0,2,1), false, (90239/500000)⟩⟩, ⟨.polynomial 40, [0, 49, 396], ⟨areaIndex (0,2,3), false, (98937/250000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (0,2,3), false, (98937/250000)⟩, ⟨areaIndex (0,2,1), false, (90239/500000)⟩, ⟨areaIndex (0,3,5), true, (716301/1000000)⟩, ⟨areaIndex (0,2,3), true, (200263/500000)⟩, ⟨areaIndex (0,3,7), true, (499551/1000000)⟩, ⟨areaIndex (0,2,3), true, (92289/250000)⟩, ⟨areaIndex (3,5,6), true, (448289/1000000)⟩, ⟨areaIndex (2,4,6), true, (200951/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds false (Bracket.eval W (0,3,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6))) : False := by
  have hs := signs_hold p hc hEHQ hACP hBHP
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
  exact false_of_endpoints (index := areaIndex (0,2,3))
    (l := 3) (u := 0) (low := (200263/500000)) (high := (98937/250000))
    hstate48 (by decide +kernel) (by decide +kernel) (by norm_num)

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_FS.Rmmm
