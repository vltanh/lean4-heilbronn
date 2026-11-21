module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABFS
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal

/-! The scalar contradiction of the AB/FS route rpmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_FS.Rpmm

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

def facts : List SFact := [Bracket.fact (8,0,7) false, Bracket.fact (4,0,7) false, Bracket.fact (2,9,7) false, Bracket.fact (0,5,7) true, Bracket.fact (7,9,4) false, Bracket.fact (7,8,2) false, Bracket.fact (6,8,2) false, Bracket.fact (7,4,2) false, Bracket.fact (6,4,2) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (6,8,5) true, Bracket.fact (6,8,0) true, Bracket.fact (5,6,0) false, Bracket.fact (4,6,1) false, Bracket.fact (4,6,9) false, Bracket.fact (4,6,0) false, Bracket.fact (7,2,1) false, Bracket.fact (3,6,5) false, Bracket.fact (6,9,3) false, Bracket.fact (7,0,3) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) false, Bracket.fact (2,1,6) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds false (Bracket.eval W (0,3,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) false :: Bracket.fact (2,1,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) false hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, base_holds p hc⟩⟩⟩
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
  have hf1 : SFact.Holds W (Bracket.fact (6,9,3) false) := by
    have hout : ¬ InTriangle (W 3) (W 6) (W 9) (W 0) :=
      outside_of_support (I := V 2) (J := V 3)
        (by change sarea (V 2) (V 3) (V 2) = 0; rw [sarea_self₁₃])
        ((hP 2)) (p.vertex_edge_nonneg 2 6) (p.vertex_edge_nonneg 2 0)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 9 3 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,0,3)) (sg := true) ht1 (by decide)) (Bracket.read_sound (b := (0,6,3)) (sg := true) ht1 (by decide))
    apply Bracket.fact_intro (6,9,3) false
    exact h
  let tb2 := (Bracket.fact (6,9,3) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (3,6,5) false) := by
    have hout : ¬ InTriangle (W 5) (W 3) (W 6) (W 2) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 5) (by decide) (by decide)) ((hP 5).le) (p.vertex_edge_nonneg 5 1)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 3 6 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,2,5)) (sg := true) ht2 (by decide)) (Bracket.read_sound (b := (2,3,5)) (sg := true) ht2 (by decide))
    apply Bracket.fact_intro (3,6,5) false
    exact h
  let tb3 := (Bracket.fact (3,6,5) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (7,2,1) false) := by
    have hout : ¬ InTriangle (W 1) (W 7) (W 2) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        ((hQ 7)) (p.vertex_edge_nonneg 7 1) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 2 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,3,1)) (sg := true) ht3 (by decide)) (Bracket.read_sound (b := (3,7,1)) (sg := true) ht3 (by decide))
    apply Bracket.fact_intro (7,2,1) false
    exact h
  let tb4 := (Bracket.fact (7,2,1) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (4,6,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 4) (W 6) (W 3) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 4) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 4 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,0)) (sg := true) ht4 (by decide)) (Bracket.read_sound (b := (3,4,0)) (sg := true) ht4 (by decide))
    apply Bracket.fact_intro (4,6,0) false
    exact h
  let tb5 := (Bracket.fact (4,6,0) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    have hout : ¬ InTriangle (W 9) (W 4) (W 6) (W 3) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 6) (by decide) (by decide)) ((hP 6).le) (p.vertex_edge_nonneg 6 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 4 6 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,9)) (sg := true) ht5 (by decide)) (Bracket.read_sound (b := (3,4,9)) (sg := true) ht5 (by decide))
    apply Bracket.fact_intro (4,6,9) false
    exact h
  let tb6 := (Bracket.fact (4,6,9) false) :: tb5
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
  have hf7 : SFact.Holds W (Bracket.fact (5,6,0) false) := by
    have hout : ¬ InTriangle (W 0) (W 5) (W 6) (W 3) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 5) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 5 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,0)) (sg := true) ht7 (by decide)) (Bracket.read_sound (b := (3,5,0)) (sg := true) ht7 (by decide))
    apply Bracket.fact_intro (5,6,0) false
    exact h
  let tb8 := (Bracket.fact (5,6,0) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (6,8,0) true) := by
    have hout : ¬ InTriangle (W 0) (W 8) (W 6) (W 3) :=
      outside_of_support (I := V 0) (J := V 1)
        (by change sarea (V 0) (V 1) (V 0) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 0 (j := 1) (k := 3) (by decide) (by decide)) ((hP 0).le) (p.vertex_edge_nonneg 0 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 0 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,0)) (sg := true) ht8 (by decide)) (Bracket.read_sound (b := (3,8,0)) (sg := true) ht8 (by decide))
    apply Bracket.fact_intro (6,8,0) true
    change 0 < sarea (W 6) (W 8) (W 0)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb9 := (Bracket.fact (6,8,0) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (6,8,5) true) := by
    have hout : ¬ InTriangle (W 5) (W 8) (W 6) (W 3) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 6) (by decide) (by decide)) ((hP 5).le) (p.vertex_edge_nonneg 5 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,5)) (sg := true) ht9 (by decide)) (Bracket.read_sound (b := (3,8,5)) (sg := true) ht9 (by decide))
    apply Bracket.fact_intro (6,8,5) true
    change 0 < sarea (W 6) (W 8) (W 5)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb10 := (Bracket.fact (6,8,5) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    have hout : ¬ InTriangle (W 9) (W 8) (W 6) (W 3) :=
      outside_of_support (I := V 6) (J := V 7)
        (by change sarea (V 6) (V 7) (V 6) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 6 (j := 1) (k := 5) (by decide) (by decide)) ((hP 6).le) (p.vertex_edge_nonneg 6 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 9 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,9)) (sg := true) ht10 (by decide)) (Bracket.read_sound (b := (3,8,9)) (sg := true) ht10 (by decide))
    apply Bracket.fact_intro (6,8,9) true
    change 0 < sarea (W 6) (W 8) (W 9)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb11 := (Bracket.fact (6,8,9) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (6,8,1) true) := by
    have hout : ¬ InTriangle (W 1) (W 8) (W 6) (W 3) :=
      outside_of_support (I := V 7) (J := V 0)
        (by change sarea (V 7) (V 0) (V 7) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 7 (j := 1) (k := 4) (by decide) (by decide)) ((hP 7).le) (p.vertex_edge_nonneg 7 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 6 1 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (6,3,1)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (3,8,1)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (6,8,1) true
    change 0 < sarea (W 6) (W 8) (W 1)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb12 := (Bracket.fact (6,8,1) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (7,8,5) true) := by
    have hout : ¬ InTriangle (W 5) (W 8) (W 7) (W 3) :=
      outside_of_support (I := V 5) (J := V 6)
        (by change sarea (V 5) (V 6) (V 5) = 0; rw [sarea_self₁₃])
        (p.cyclic_area_pos 5 (j := 1) (k := 6) (by decide) (by decide)) ((hQ 5).le) (p.vertex_edge_nonneg 5 2)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 8 7 5 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (7,3,5)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (3,8,5)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (7,8,5) true
    change 0 < sarea (W 7) (W 8) (W 5)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb13 := (Bracket.fact (7,8,5) true) :: tb12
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
  have hf14 : SFact.Holds W (Bracket.fact (7,4,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 7) (W 4) (W 5) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hQ 1)) (p.vertex_edge_nonneg 1 4) (p.vertex_edge_nonneg 1 5)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 4 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,2)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (5,7,2)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (7,4,2) false
    exact h
  let tb15 := (Bracket.fact (7,4,2) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (6,8,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 6) (W 8) (W 4) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hP 1)) (p.vertex_edge_nonneg 1 3) (p.vertex_edge_nonneg 1 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 6 8 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,2)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (4,6,2)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (6,8,2) false
    exact h
  let tb16 := (Bracket.fact (6,8,2) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (7,8,2) false) := by
    have hout : ¬ InTriangle (W 2) (W 7) (W 8) (W 4) :=
      outside_of_support (I := V 1) (J := V 2)
        (by change sarea (V 1) (V 2) (V 1) = 0; rw [sarea_self₁₃])
        ((hQ 1)) (p.vertex_edge_nonneg 1 3) (p.vertex_edge_nonneg 1 4)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 8 2 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,2)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (4,7,2)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (7,8,2) false
    exact h
  let tb17 := (Bracket.fact (7,8,2) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (7,9,4) false) := by
    have hout : ¬ InTriangle (W 4) (W 7) (W 9) (W 1) :=
      outside_of_support (I := V 4) (J := V 5)
        (by change sarea (V 4) (V 5) (V 4) = 0; rw [sarea_self₁₃])
        ((hQ 4)) (p.vertex_edge_nonneg 4 6) (p.vertex_edge_nonneg 4 7)
    have h := negative_of_triangle_outside hout (p.actual_noncollinear 7 9 4 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,4)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (1,7,4)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (7,9,4) false
    exact h
  let tb18 := (Bracket.fact (7,9,4) false) :: tb17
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
  have hf19 : SFact.Holds W (Bracket.fact (2,9,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 1) (V 6) (V 0) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 6 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hnear hfar
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 9 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,0,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (2,9,7) false
    exact h
  let tb20 := (Bracket.fact (2,9,7) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (4,0,7) false) := by
    have hp : InTriangle (W 6) (W 4) (W 0) (W 2) := ⟨Bracket.read_sound (b := (4,0,6)) (sg := true) ht20 (by decide), Bracket.read_sound (b := (0,2,6)) (sg := true) ht20 (by decide), Bracket.read_sound (b := (2,4,6)) (sg := true) ht20 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 4) (W 0) (W 2) := by
      intro hq
      have hc := p.two_triangle_cost (i := 4) (j := 0) (k := 1) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.2.1
      rw [← sarea_cycle (V 4) (V 0) (V 1)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 4 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (2,4,7)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (4,0,7) false
    exact h
  let tb21 := (Bracket.fact (4,0,7) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (8,0,7) false) := by
    have hp : InTriangle (W 6) (W 8) (W 0) (W 2) := ⟨Bracket.read_sound (b := (8,0,6)) (sg := true) ht21 (by decide), Bracket.read_sound (b := (0,2,6)) (sg := true) ht21 (by decide), Bracket.read_sound (b := (2,8,6)) (sg := true) ht21 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 8) (W 0) (W 2) := by
      intro hq
      have hc := p.two_triangle_cost (i := 3) (j := 0) (k := 1) (by decide) (by decide) (by decide) hp hq
      have hcap := p.abr_small
      rw [← sarea_cycle (V 3) (V 0) (V 1)] at hc
      exact hcap.not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht21 (by decide)) (Bracket.read_sound (b := (2,8,7)) (sg := true) ht21 (by decide))
    apply Bracket.fact_intro (8,0,7) false
    exact h
  let tb22 := (Bracket.fact (8,0,7) false) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  exact ht22

def seeds : List Endpoint := [⟨areaIndex (2,1,8), false, (2908323117/3465055000)⟩, ⟨areaIndex (2,5,1), false, (2908323117/3465055000)⟩, ⟨areaIndex (2,4,1), false, (220/251)⟩, ⟨areaIndex (2,3,1), false, (41580/63001)⟩, ⟨areaIndex (0,5,1), false, (41580/63001)⟩, ⟨areaIndex (0,4,1), false, (189/251)⟩, ⟨areaIndex (0,2,8), false, (31657/55000)⟩, ⟨areaIndex (0,2,5), false, (69/100)⟩, ⟨areaIndex (0,2,4), false, (69/100)⟩, ⟨areaIndex (0,2,3), false, (5983173/13805000)⟩, ⟨areaIndex (5,1,7), true, (93/1000)⟩, ⟨areaIndex (4,1,7), true, (93/1000)⟩, ⟨areaIndex (4,5,7), true, (93/1000)⟩, ⟨areaIndex (4,5,1), true, (31/251)⟩, ⟨areaIndex (3,1,7), true, (93/1000)⟩, ⟨areaIndex (3,5,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,1), true, (23343/55000)⟩, ⟨areaIndex (3,4,5), true, (31/251)⟩, ⟨areaIndex (2,6,7), true, (93/1000)⟩, ⟨areaIndex (2,1,7), true, (279/1000)⟩, ⟨areaIndex (2,1,6), true, (93/1000)⟩, ⟨areaIndex (2,5,7), true, (93/1000)⟩, ⟨areaIndex (2,5,1), true, (347/500)⟩, ⟨areaIndex (2,4,8), true, (93/1000)⟩, ⟨areaIndex (2,4,1), true, (347/500)⟩, ⟨areaIndex (2,4,5), true, (556731883/3465055000)⟩, ⟨areaIndex (2,3,8), true, (93/1000)⟩, ⟨areaIndex (2,3,6), true, (93/1000)⟩, ⟨areaIndex (2,3,4), true, (93/1000)⟩, ⟨areaIndex (0,1,6), true, (93/1000)⟩, ⟨areaIndex (0,5,7), true, (93/1000)⟩, ⟨areaIndex (0,5,1), true, (279/1000)⟩, ⟨areaIndex (0,4,5), true, (556731883/3465055000)⟩, ⟨areaIndex (0,3,6), true, (93/1000)⟩, ⟨areaIndex (0,3,5), true, (23343/55000)⟩, ⟨areaIndex (0,2,7), true, (279/1000)⟩, ⟨areaIndex (0,2,6), true, (93/1000)⟩, ⟨areaIndex (0,2,1), true, (93/1000)⟩, ⟨areaIndex (0,2,5), true, (279/1000)⟩, ⟨areaIndex (0,2,3), true, (279/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (2,1,8) false (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((2908323117/3465055000))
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
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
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
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (0,4,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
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
def rel : Relation := Relation.plucker ⟨0,2,3,6,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,3,4,5⟩
def clause : Clause := [(rel.index facts true).getD []]
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,0,3,4,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,0,3,5,1⟩
def clause : Clause := [(rel.index facts true).getD []]
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨2,3,4,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [(rel.index facts false).getD []]
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨2,4,5,1,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨2,4,1,6,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨7,0,2,5,1⟩
def clause : Clause := [(rel.index facts false).getD []]
end C13

namespace C14
def rel : Relation := Relation.six 0 3 2 1 6 7
def clause : Clause := [(rel.index facts true).getD []]
end C14

namespace C15
def rel : Relation := Relation.six 0 6 2 3 4 1
def clause : Clause := [(rel.index facts false).getD []]
end C15

namespace C16
def rel : Relation := Relation.six 0 6 2 3 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C16

namespace C17
def rel : Relation := Relation.six 0 7 2 4 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C17

namespace C18
def rel : Relation := Relation.six 2 4 0 3 5 6
def clause : Clause := [(rel.index facts false).getD []]
end C18

namespace C19
def rel : Relation := Relation.six 3 6 0 2 5 1
def clause : Clause := [(rel.index facts false).getD []]
end C19

namespace C20
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [(rel.index facts false).getD []]
end C20

namespace C21
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [(rel.index facts false).getD []]
end C21

namespace C22
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def rel : Relation := Relation.affine (0,2,6,7)
def clause : Clause := [(rel.index facts false).getD []]
end C23

namespace C24
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def terms : SignedPoly := [(1,[(2,3,4)]),(-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C28

namespace C29
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C29

namespace C30
def terms : SignedPoly := [((249/1000),[]), (-1,[(1,0,2)])]
def clause : Clause := [(terms.index facts).getD []]
end C30

namespace C31
def rel : Relation := Relation.fan (0,2,3) 6
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [(rel.index facts false).getD []]
end C37

namespace C38
def rel : Relation := Relation.plucker ⟨2,5,1,6,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def rel : Relation := Relation.plucker ⟨6,0,2,3,4⟩
def clause : Clause := [(rel.index facts false).getD []]
end C39

namespace C40
def rel : Relation := Relation.plucker ⟨6,2,4,1,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C40

namespace C41
def rel : Relation := Relation.plucker ⟨7,0,2,3,4⟩
def clause : Clause := [(rel.index facts false).getD []]
end C41

namespace C42
def rel : Relation := Relation.six 0 7 2 3 4 1
def clause : Clause := [(rel.index facts false).getD []]
end C42

namespace C43
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C43

namespace C44
def rel : Relation := Relation.six 2 1 0 4 6 7
def clause : Clause := [(rel.index facts false).getD []]
end C44

namespace C45
def rel : Relation := Relation.six 5 7 3 4 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C45

namespace C46
def rel : Relation := Relation.affine (0,2,3,1)
def clause : Clause := [(rel.index facts false).getD []]
end C46

namespace C47
def rel : Relation := Relation.affine (0,2,3,6)
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.affine (0,2,4,1)
def clause : Clause := [(rel.index facts false).getD []]
end C48

namespace C49
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨2,3,1,6,7⟩
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨5,0,4,6,7⟩
def clause : Clause := [(rel.index facts false).getD []]
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨7,2,3,4,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨7,3,4,5,6⟩
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨7,4,5,1,6⟩
def clause : Clause := [(rel.index facts false).getD []]
end C56

namespace C57
def rel : Relation := Relation.six 0 5 4 1 6 7
def clause : Clause := [(rel.index facts false).getD []]
end C57

namespace C58
def rel : Relation := Relation.six 2 6 0 4 5 7
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def rel : Relation := Relation.six 2 6 0 5 1 7
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def rel : Relation := Relation.six 4 7 0 2 1 6
def clause : Clause := [(rel.index facts false).getD []]
end C60

namespace C61
def rel : Relation := Relation.six 5 7 0 3 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C61

namespace C62
def rel : Relation := Relation.six 5 7 0 4 1 6
def clause : Clause := [(rel.index facts true).getD []]
end C62

namespace C63
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [(rel.index facts false).getD []]
end C63

namespace C64
def rel : Relation := Relation.affine (2,3,4,1)
def clause : Clause := [(rel.index facts false).getD []]
end C64

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨equation_clause hs C0.rel true (by decide) (by decide +kernel),
    equation_clause hs C1.rel false (by decide) (by decide +kernel),
    equation_clause hs C2.rel false (by decide) (by decide +kernel),
    equation_clause hs C3.rel true (by decide) (by decide +kernel),
    equation_clause hs C4.rel true (by decide) (by decide +kernel),
    equation_clause hs C5.rel true (by decide) (by decide +kernel),
    equation_clause hs C6.rel false (by decide) (by decide +kernel),
    equation_clause hs C7.rel true (by decide) (by decide +kernel),
    equation_clause hs C8.rel false (by decide) (by decide +kernel),
    equation_clause hs C9.rel false (by decide) (by decide +kernel),
    equation_clause hs C10.rel true (by decide) (by decide +kernel),
    equation_clause hs C11.rel true (by decide) (by decide +kernel),
    equation_clause hs C12.rel false (by decide) (by decide +kernel),
    equation_clause hs C13.rel false (by decide) (by decide +kernel),
    equation_clause hs C14.rel true (by decide) (by decide +kernel),
    equation_clause hs C15.rel false (by decide) (by decide +kernel),
    equation_clause hs C16.rel false (by decide) (by decide +kernel),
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
    signed_clause hs C28.terms (by simpa [C28.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.1) (by decide +kernel),
    signed_clause hs C29.terms (by simpa [C29.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C30.terms (by
      have hO := p.occupied_ear 0 0 (by decide) (triangleTests_sound (a := 0) (b := 2) (c := 3) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 0) (j := 7) (by decide) hO
      change sarea (W 1) (W 0) (W 2) < 249/1000 at hcap
      norm_num [C30.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    equation_clause hs C31.rel true (by decide) (by decide +kernel),
    equation_clause hs C32.rel true (by decide) (by decide +kernel),
    equation_clause hs C33.rel true (by decide) (by decide +kernel),
    equation_clause hs C34.rel true (by decide) (by decide +kernel),
    equation_clause hs C35.rel true (by decide) (by decide +kernel),
    equation_clause hs C36.rel true (by decide) (by decide +kernel),
    equation_clause hs C37.rel false (by decide) (by decide +kernel),
    equation_clause hs C38.rel true (by decide) (by decide +kernel),
    equation_clause hs C39.rel false (by decide) (by decide +kernel),
    equation_clause hs C40.rel false (by decide) (by decide +kernel),
    equation_clause hs C41.rel false (by decide) (by decide +kernel),
    equation_clause hs C42.rel false (by decide) (by decide +kernel),
    equation_clause hs C43.rel false (by decide) (by decide +kernel),
    equation_clause hs C44.rel false (by decide) (by decide +kernel),
    equation_clause hs C45.rel false (by decide) (by decide +kernel),
    equation_clause hs C46.rel false (by decide) (by decide +kernel),
    equation_clause hs C47.rel true (by decide) (by decide +kernel),
    equation_clause hs C48.rel false (by decide) (by decide +kernel),
    equation_clause hs C49.rel true (by decide) (by decide +kernel),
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
    equation_clause hs C60.rel false (by decide) (by decide +kernel),
    equation_clause hs C61.rel true (by decide) (by decide +kernel),
    equation_clause hs C62.rel true (by decide) (by decide +kernel),
    equation_clause hs C63.rel false (by decide) (by decide +kernel),
    equation_clause hs C64.rel false (by decide) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [1, 19, 10], ⟨areaIndex (2,5,7), false, (46733/100000)⟩⟩, ⟨.polynomial 0, [2, 22, 11], ⟨areaIndex (2,1,7), false, (65333/100000)⟩⟩, ⟨.polynomial 1, [41, 33, 39, 36, 9], ⟨areaIndex (0,3,1), true, (170017/1000000)⟩⟩, ⟨.polynomial 2, [42, 33, 38, 37, 10], ⟨areaIndex (0,3,7), true, (3269/15625)⟩⟩, ⟨.polynomial 3, [40, 0, 39, 37, 13], ⟨areaIndex (0,6,7), true, (104761/1000000)⟩⟩, ⟨.polynomial 4, [44, 30, 43, 33, 13], ⟨areaIndex (2,3,5), true, (102571/1000000)⟩⟩, ⟨.polynomial 5, [45, 30, 43, 34, 9], ⟨areaIndex (0,2,4), true, (153241/500000)⟩⟩, ⟨.polynomial 6, [46, 30, 0, 33, 13], ⟨areaIndex (2,3,4), true, (94599/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (2,3,4), true, (94599/1000000)⟩, ⟨areaIndex (0,2,4), true, (153241/500000)⟩, ⟨areaIndex (2,3,5), true, (102571/1000000)⟩, ⟨areaIndex (0,6,7), true, (104761/1000000)⟩, ⟨areaIndex (0,3,7), true, (3269/15625)⟩, ⟨areaIndex (0,3,1), true, (170017/1000000)⟩, ⟨areaIndex (2,1,7), false, (65333/100000)⟩, ⟨areaIndex (2,5,7), false, (46733/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [47, 30, 45, 2, 11], ⟨areaIndex (0,2,5), true, (30783/100000)⟩⟩, ⟨.polynomial 7, [48, 31, 46, 3, 16], ⟨areaIndex (2,3,1), true, (147221/500000)⟩⟩, ⟨.polynomial 8, [2, 32, 0, 35, 12], ⟨areaIndex (2,3,5), true, (32219/250000)⟩⟩, ⟨.polynomial 9, [1, 34, 37, 35, 11], ⟨areaIndex (2,3,4), true, (54761/500000)⟩⟩, ⟨.polynomial 10, [37, 31, 36, 33, 13], ⟨areaIndex (2,4,7), true, (26061/200000)⟩⟩, ⟨.polynomial 11, [37, 31, 0, 33, 11], ⟨areaIndex (2,4,6), true, (117337/1000000)⟩⟩, ⟨.polynomial 12, [36, 25, 33, 27, 16], ⟨areaIndex (5,1,7), true, (2259/20000)⟩⟩, ⟨.polynomial 13, [50, 0, 45, 34, 14], ⟨areaIndex (0,1,7), true, (122953/1000000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (0,1,7), true, (122953/1000000)⟩, ⟨areaIndex (5,1,7), true, (2259/20000)⟩, ⟨areaIndex (2,4,6), true, (117337/1000000)⟩, ⟨areaIndex (2,4,7), true, (26061/200000)⟩, ⟨areaIndex (2,3,4), true, (54761/500000)⟩, ⟨areaIndex (2,3,5), true, (32219/250000)⟩, ⟨areaIndex (2,3,1), true, (147221/500000)⟩, ⟨areaIndex (0,2,5), true, (30783/100000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 14, [36, 12, 34, 13, 35, 49, 25], ⟨areaIndex (1,6,7), true, (141243/1000000)⟩⟩, ⟨.polynomial 15, [5, 46, 33, 53, 41, 50, 20], ⟨areaIndex (0,4,6), true, (17303/100000)⟩⟩, ⟨.polynomial 16, [7, 47, 33, 54, 40, 51, 21], ⟨areaIndex (0,5,6), true, (175757/1000000)⟩⟩, ⟨.polynomial 17, [44, 3, 32, 54, 43, 49, 20], ⟨areaIndex (0,4,7), true, (8843/62500)⟩⟩, ⟨.polynomial 18, [54, 6, 1, 8, 53, 45, 28], ⟨areaIndex (3,5,6), true, (60863/500000)⟩⟩, ⟨.polynomial 19, [43, 54, 52, 48, 58, 0, 28], ⟨areaIndex (3,1,6), true, (2951/20000)⟩⟩, ⟨.polynomial 20, [13, 33, 52, 46, 57, 35, 27], ⟨areaIndex (2,5,7), true, (33899/200000)⟩⟩, ⟨.polynomial 21, [57, 34, 53, 39, 19, 36, 28], ⟨areaIndex (3,5,7), true, (139153/1000000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (3,5,7), true, (139153/1000000)⟩, ⟨areaIndex (2,5,7), true, (33899/200000)⟩, ⟨areaIndex (3,1,6), true, (2951/20000)⟩, ⟨areaIndex (3,5,6), true, (60863/500000)⟩, ⟨areaIndex (0,4,7), true, (8843/62500)⟩, ⟨areaIndex (0,5,6), true, (175757/1000000)⟩, ⟨areaIndex (0,4,6), true, (17303/100000)⟩, ⟨areaIndex (1,6,7), true, (141243/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 22, [60, 6, 10], ⟨areaIndex (0,2,4), true, (383367/1000000)⟩⟩, ⟨.polynomial 23, [61, 20, 43], ⟨areaIndex (0,2,7), true, (290761/1000000)⟩⟩, ⟨.polynomial 24, [6, 10, 37], ⟨areaIndex (0,4,1), true, (357441/1000000)⟩⟩, ⟨.polynomial 25, [57, 11, 12], ⟨areaIndex (0,5,1), true, (328903/1000000)⟩⟩, ⟨.polynomial 26, [55, 48, 6], ⟨areaIndex (2,3,1), true, (6671/20000)⟩⟩, ⟨.polynomial 27, [49, 47, 12], ⟨areaIndex (2,1,7), true, (327243/1000000)⟩⟩, ⟨.polynomial 28, [69], ⟨areaIndex (2,3,4), true, (279/1000)⟩⟩, ⟨.polynomial 29, [3], ⟨areaIndex (0,3,1), true, (328903/1000000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (0,3,1), true, (328903/1000000)⟩, ⟨areaIndex (2,3,4), true, (279/1000)⟩, ⟨areaIndex (2,1,7), true, (327243/1000000)⟩, ⟨areaIndex (2,3,1), true, (6671/20000)⟩, ⟨areaIndex (0,5,1), true, (328903/1000000)⟩, ⟨areaIndex (0,4,1), true, (357441/1000000)⟩, ⟨areaIndex (0,2,7), true, (290761/1000000)⟩, ⟨areaIndex (0,2,4), true, (383367/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 30, [], ⟨areaIndex (0,2,1), false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,7, true⟩, [42, 60, 66, 69, 7, 29], ⟨areaIndex (0,6,7), true, (26821/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,5, false⟩, [43, 61, 67, 70, 66, 59, 51], ⟨areaIndex (4,5,6), true, (27891/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [44, 62, 68, 71, 8, 59, 51], ⟨areaIndex (4,1,6), true, (444031/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,7, false⟩, [45, 63, 69, 72, 66, 13, 12], ⟨areaIndex (5,6,7), true, (119317/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [46, 64, 70, 73, 21, 7, 51], ⟨areaIndex (1,6,7), true, (14969/100000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [43, 49, 22, 18, 77, 7, 9], ⟨areaIndex (2,3,7), true, (1157/4000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [43, 24, 23, 69, 14, 64, 63], ⟨areaIndex (2,4,7), true, (136967/500000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (2,4,7), true, (136967/500000)⟩, ⟨areaIndex (2,3,7), true, (1157/4000)⟩, ⟨areaIndex (1,6,7), true, (14969/100000)⟩, ⟨areaIndex (5,6,7), true, (119317/1000000)⟩, ⟨areaIndex (4,1,6), true, (444031/1000000)⟩, ⟨areaIndex (4,5,6), true, (27891/200000)⟩, ⟨areaIndex (0,6,7), true, (26821/250000)⟩, ⟨areaIndex (0,2,1), false, (249/1000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [44, 25, 24, 70, 22, 5, 4], ⟨areaIndex (4,6,7), true, (188119/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,4, true⟩, [43, 52, 11, 1, 43], ⟨areaIndex (2,4,7), false, (114063/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,5, true⟩, [44, 53, 12, 2, 67, 43], ⟨areaIndex (2,5,7), false, (376919/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [45, 54, 13, 3, 45], ⟨areaIndex (2,1,7), false, (509561/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,1, true⟩, [46, 55, 14, 4, 46], ⟨areaIndex (4,1,7), false, (137659/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,1, false⟩, [47, 56, 15, 5, 67, 58], ⟨areaIndex (5,1,7), true, (29937/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [47, 0, 16, 23, 15, 63, 62], ⟨areaIndex (3,4,7), true, (25807/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,1, true⟩, [48, 1, 17, 24, 48], ⟨areaIndex (5,1,7), false, (5353/15625)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (5,1,7), false, (5353/15625)⟩, ⟨areaIndex (3,4,7), true, (25807/125000)⟩, ⟨areaIndex (5,1,7), true, (29937/250000)⟩, ⟨areaIndex (4,1,7), false, (137659/500000)⟩, ⟨areaIndex (2,1,7), false, (509561/1000000)⟩, ⟨areaIndex (2,5,7), false, (376919/1000000)⟩, ⟨areaIndex (2,4,7), false, (114063/250000)⟩, ⟨areaIndex (4,6,7), true, (188119/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 0,4, false⟩, [4, 10, 66, 68, 56, 21, 28], ⟨areaIndex (0,4,6), false, (347077/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,3, false⟩, [5, 11, 67, 69, 20, 10], ⟨areaIndex (2,3,6), true, (113667/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,4, false⟩, [6, 12, 68, 70, 74, 10], ⟨areaIndex (2,4,6), true, (176657/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,5, false⟩, [7, 13, 69, 71, 73, 28], ⟨areaIndex (2,5,6), true, (39399/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [8, 14, 70, 72, 21, 68, 5], ⟨areaIndex (3,4,6), true, (267547/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,1, true⟩, [9, 15, 71, 73, 55, 8], ⟨areaIndex (4,1,6), false, (121361/200000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,1, true⟩, [10, 16, 72, 74, 55, 6], ⟨areaIndex (5,1,6), false, (148871/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 1,7, false⟩, [11, 17, 73, 75, 11], ⟨areaIndex (1,6,7), false, (323561/1000000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (1,6,7), false, (323561/1000000)⟩, ⟨areaIndex (5,1,6), false, (148871/250000)⟩, ⟨areaIndex (4,1,6), false, (121361/200000)⟩, ⟨areaIndex (3,4,6), true, (267547/1000000)⟩, ⟨areaIndex (2,5,6), true, (39399/250000)⟩, ⟨areaIndex (2,4,6), true, (176657/1000000)⟩, ⟨areaIndex (2,3,6), true, (113667/1000000)⟩, ⟨areaIndex (0,4,6), false, (347077/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 2,5, false⟩, [1, 18, 19, 10, 78, 4], ⟨areaIndex (2,5,7), true, (42687/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [2, 19, 20, 11, 74, 73, 4], ⟨areaIndex (3,4,7), true, (42553/200000)⟩⟩, ⟨.polynomial 31, [94, 91, 8], ⟨areaIndex (0,2,3), true, (299667/1000000)⟩⟩, ⟨.polynomial 32, [95, 41, 8], ⟨areaIndex (0,2,4), true, (442687/1000000)⟩⟩, ⟨.polynomial 33, [96, 41, 8], ⟨areaIndex (0,2,5), true, (426353/1000000)⟩⟩, ⟨.polynomial 34, [97, 27, 79], ⟨areaIndex (0,2,7), true, (73321/250000)⟩⟩, ⟨.polynomial 35, [12, 82, 40], ⟨areaIndex (2,3,1), true, (354217/1000000)⟩⟩, ⟨.polynomial 36, [12, 83, 27], ⟨areaIndex (2,4,1), true, (89211/125000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (2,4,1), true, (89211/125000)⟩, ⟨areaIndex (2,3,1), true, (354217/1000000)⟩, ⟨areaIndex (0,2,7), true, (73321/250000)⟩, ⟨areaIndex (0,2,5), true, (426353/1000000)⟩, ⟨areaIndex (0,2,4), true, (442687/1000000)⟩, ⟨areaIndex (0,2,3), true, (299667/1000000)⟩, ⟨areaIndex (3,4,7), true, (42553/200000)⟩, ⟨areaIndex (2,5,7), true, (42687/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 37, [84, 82, 26], ⟨areaIndex (2,1,7), true, (33569/100000)⟩⟩, ⟨.polynomial 8, [34, 87, 2, 90, 67], ⟨areaIndex (2,3,5), true, (285841/1000000)⟩⟩, ⟨.polynomial 11, [2, 84, 26, 86, 22], ⟨areaIndex (2,4,6), true, (721/4000)⟩⟩, ⟨.polynomial 38, [89, 85, 10, 87, 23], ⟨areaIndex (2,5,6), true, (6313/40000)⟩⟩, ⟨.polynomial 12, [90, 79, 3, 81, 70], ⟨areaIndex (5,1,7), true, (60469/500000)⟩⟩, ⟨.polynomial 39, [105, 16, 102, 2, 20], ⟨areaIndex (2,3,6), true, (29997/250000)⟩⟩, ⟨.polynomial 40, [90, 29, 88, 34, 14], ⟨areaIndex (2,4,6), true, (2839/15625)⟩⟩, ⟨.polynomial 41, [9, 13, 51, 32, 29], ⟨areaIndex (0,3,7), true, (113233/500000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (0,3,7), true, (113233/500000)⟩, ⟨areaIndex (2,4,6), true, (2839/15625)⟩, ⟨areaIndex (2,3,6), true, (29997/250000)⟩, ⟨areaIndex (5,1,7), true, (60469/500000)⟩, ⟨areaIndex (2,5,6), true, (6313/40000)⟩, ⟨areaIndex (2,4,6), true, (721/4000)⟩, ⟨areaIndex (2,3,5), true, (285841/1000000)⟩, ⟨areaIndex (2,1,7), true, (33569/100000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 13, [10, 3, 102, 7, 29], ⟨areaIndex (0,1,7), true, (17693/100000)⟩⟩, ⟨.polynomial 14, [93, 1, 91, 41, 8, 106, 82], ⟨areaIndex (1,6,7), true, (95601/500000)⟩⟩, ⟨.polynomial 15, [43, 103, 90, 110, 10, 107, 25], ⟨areaIndex (2,3,1), true, (94929/250000)⟩⟩, ⟨.polynomial 15, [44, 104, 91, 111, 11, 108, 78], ⟨areaIndex (0,4,6), true, (99843/500000)⟩⟩, ⟨.polynomial 16, [10, 105, 91, 112, 98, 109, 79], ⟨areaIndex (0,5,6), true, (49469/250000)⟩⟩, ⟨.polynomial 42, [46, 4, 93, 15, 2, 57, 79], ⟨areaIndex (0,3,7), true, (259629/1000000)⟩⟩, ⟨.polynomial 17, [103, 5, 91, 16, 14, 108, 79], ⟨areaIndex (0,4,7), true, (19513/125000)⟩⟩, ⟨.polynomial 43, [47, 8, 108, 48, 112, 15, 87], ⟨areaIndex (3,1,6), true, (110203/500000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (3,1,6), true, (110203/500000)⟩, ⟨areaIndex (0,4,7), true, (19513/125000)⟩, ⟨areaIndex (0,3,7), true, (259629/1000000)⟩, ⟨areaIndex (0,5,6), true, (49469/250000)⟩, ⟨areaIndex (0,4,6), true, (99843/500000)⟩, ⟨areaIndex (2,3,1), true, (94929/250000)⟩, ⟨areaIndex (1,6,7), true, (95601/500000)⟩, ⟨areaIndex (0,1,7), true, (17693/100000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 44, [4, 15, 39, 117, 1, 100, 82], ⟨areaIndex (0,6,7), true, (113001/1000000)⟩⟩, ⟨.polynomial 20, [20, 92, 111, 17, 19, 94, 86], ⟨areaIndex (2,5,7), true, (47227/250000)⟩⟩, ⟨.polynomial 45, [98, 45, 2, 94, 29, 13, 28], ⟨areaIndex (3,5,7), true, (42639/250000)⟩⟩, ⟨.polynomial 46, [24, 50, 86], ⟨areaIndex (0,3,1), false, (609323/1000000)⟩⟩, ⟨.polynomial 47, [120, 117, 14], ⟨areaIndex (0,2,3), true, (76497/250000)⟩⟩, ⟨.polynomial 48, [25, 52, 87], ⟨areaIndex (0,4,1), false, (85351/125000)⟩⟩, ⟨.polynomial 22, [122, 10, 15], ⟨areaIndex (0,2,4), true, (237191/500000)⟩⟩, ⟨.polynomial 49, [123, 10, 19], ⟨areaIndex (0,2,5), true, (448701/1000000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (0,2,5), true, (448701/1000000)⟩, ⟨areaIndex (0,2,4), true, (237191/500000)⟩, ⟨areaIndex (0,4,1), false, (85351/125000)⟩, ⟨areaIndex (0,2,3), true, (76497/250000)⟩, ⟨areaIndex (0,3,1), false, (609323/1000000)⟩, ⟨areaIndex (3,5,7), true, (42639/250000)⟩, ⟨areaIndex (2,5,7), true, (47227/250000)⟩, ⟨areaIndex (0,6,7), true, (113001/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 23, [124, 7, 106], ⟨areaIndex (0,2,7), true, (299001/1000000)⟩⟩, ⟨.polynomial 24, [10, 16, 100], ⟨areaIndex (0,4,1), true, (213017/500000)⟩⟩, ⟨.polynomial 25, [120, 17, 21], ⟨areaIndex (0,5,1), true, (97717/250000)⟩⟩, ⟨.polynomial 26, [21, 111, 11], ⟨areaIndex (2,3,1), true, (216697/500000)⟩⟩, ⟨.polynomial 50, [21, 112, 56], ⟨areaIndex (2,4,1), true, (718727/1000000)⟩⟩, ⟨.polynomial 27, [113, 111, 19], ⟨areaIndex (2,1,7), true, (188601/500000)⟩⟩, ⟨.polynomial 28, [9], ⟨areaIndex (2,3,4), true, (76497/250000)⟩⟩, ⟨.polynomial 29, [4], ⟨areaIndex (0,3,1), true, (97717/250000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (0,3,1), true, (97717/250000)⟩, ⟨areaIndex (2,3,4), true, (76497/250000)⟩, ⟨areaIndex (2,1,7), true, (188601/500000)⟩, ⟨areaIndex (2,4,1), true, (718727/1000000)⟩, ⟨areaIndex (2,3,1), true, (216697/500000)⟩, ⟨areaIndex (0,5,1), true, (97717/250000)⟩, ⟨areaIndex (0,4,1), true, (213017/500000)⟩, ⟨areaIndex (0,2,7), true, (299001/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 29, [12], ⟨areaIndex (0,5,1), false, (609323/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,1, true⟩, [106, 27, 130, 133, 134, 1], ⟨areaIndex (0,1,6), true, (25957/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,7, true⟩, [107, 28, 131, 134, 9, 20], ⟨areaIndex (0,6,7), true, (11987/100000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,5, false⟩, [108, 29, 132, 135, 131, 124, 116], ⟨areaIndex (4,5,6), true, (141769/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [109, 30, 133, 136, 10, 7, 116], ⟨areaIndex (4,1,6), true, (244009/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,7, false⟩, [110, 31, 134, 137, 131, 19, 18], ⟨areaIndex (5,6,7), true, (130221/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [16, 113, 29, 23, 17, 7, 10], ⟨areaIndex (2,3,7), true, (67023/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [6, 34, 30, 133, 16, 128, 10], ⟨areaIndex (2,4,7), true, (30811/100000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (2,4,7), true, (30811/100000)⟩, ⟨areaIndex (2,3,7), true, (67023/200000)⟩, ⟨areaIndex (5,6,7), true, (130221/1000000)⟩, ⟨areaIndex (4,1,6), true, (244009/500000)⟩, ⟨areaIndex (4,5,6), true, (141769/1000000)⟩, ⟨areaIndex (0,6,7), true, (11987/100000)⟩, ⟨areaIndex (0,1,6), true, (25957/250000)⟩, ⟨areaIndex (0,5,1), false, (609323/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,5, false⟩, [7, 35, 31, 134, 16, 126], ⟨areaIndex (2,5,7), true, (194981/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [8, 36, 32, 135, 29, 5, 4], ⟨areaIndex (4,6,7), true, (206111/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,4, true⟩, [108, 5, 126, 35, 108], ⟨areaIndex (2,4,6), false, (295477/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,5, true⟩, [109, 6, 127, 36, 132, 108], ⟨areaIndex (2,5,6), false, (2659/10000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,4, true⟩, [110, 119, 14, 4, 110], ⟨areaIndex (2,4,7), false, (406293/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,5, true⟩, [111, 120, 15, 5, 134, 110], ⟨areaIndex (2,5,7), false, (3999/12500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [112, 121, 16, 6, 112], ⟨areaIndex (2,1,7), false, (95077/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,1, true⟩, [113, 122, 17, 7, 113], ⟨areaIndex (4,1,7), false, (191183/1000000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (4,1,7), false, (191183/1000000)⟩, ⟨areaIndex (2,1,7), false, (95077/200000)⟩, ⟨areaIndex (2,5,7), false, (3999/12500)⟩, ⟨areaIndex (2,4,7), false, (406293/1000000)⟩, ⟨areaIndex (2,5,6), false, (2659/10000)⟩, ⟨areaIndex (2,4,6), false, (295477/1000000)⟩, ⟨areaIndex (4,6,7), true, (206111/1000000)⟩, ⟨areaIndex (2,5,7), true, (194981/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 5,1, false⟩, [114, 123, 18, 8, 134, 125], ⟨areaIndex (5,1,7), true, (126787/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [114, 0, 19, 8, 18, 130, 129], ⟨areaIndex (3,4,7), true, (110487/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 5,1, true⟩, [115, 1, 20, 9, 115], ⟨areaIndex (5,1,7), false, (267147/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,3, false⟩, [4, 41, 133, 135, 23, 12], ⟨areaIndex (2,3,6), true, (18793/125000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,4, false⟩, [5, 42, 134, 136, 23, 12], ⟨areaIndex (2,4,6), true, (200881/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,1, false⟩, [6, 43, 135, 137, 6], ⟨areaIndex (2,1,6), false, (191183/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [7, 44, 136, 138, 23, 134, 4], ⟨areaIndex (3,4,6), true, (147483/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,1, true⟩, [8, 45, 137, 139, 122, 133], ⟨areaIndex (3,1,6), false, (23973/62500)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (3,1,6), false, (23973/62500)⟩, ⟨areaIndex (3,4,6), true, (147483/500000)⟩, ⟨areaIndex (2,1,6), false, (191183/1000000)⟩, ⟨areaIndex (2,4,6), true, (200881/1000000)⟩, ⟨areaIndex (2,3,6), true, (18793/125000)⟩, ⟨areaIndex (5,1,7), false, (267147/1000000)⟩, ⟨areaIndex (3,4,7), true, (110487/500000)⟩, ⟨areaIndex (5,1,7), true, (126787/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 4,1, true⟩, [9, 46, 138, 140, 122, 8], ⟨areaIndex (4,1,6), false, (570957/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,7, true⟩, [10, 47, 139, 141, 12, 132], ⟨areaIndex (4,6,7), false, (229133/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,1, true⟩, [11, 48, 140, 142, 123, 7], ⟨areaIndex (5,1,6), false, (112639/200000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,7, true⟩, [12, 49, 141, 143, 13, 10], ⟨areaIndex (5,6,7), false, (33989/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, false⟩, [3, 50, 18, 135, 126, 6], ⟨areaIndex (2,1,7), false, (448461/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [2, 51, 23, 12, 142, 141, 6], ⟨areaIndex (3,4,7), true, (231681/1000000)⟩⟩, ⟨.polynomial 34, [162, 27, 144], ⟨areaIndex (0,2,7), true, (30587/100000)⟩⟩, ⟨.polynomial 35, [11, 147, 47], ⟨areaIndex (2,3,1), true, (371/800)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (2,3,1), true, (371/800)⟩, ⟨areaIndex (0,2,7), true, (30587/100000)⟩, ⟨areaIndex (3,4,7), true, (231681/1000000)⟩, ⟨areaIndex (2,1,7), false, (448461/1000000)⟩, ⟨areaIndex (5,6,7), false, (33989/200000)⟩, ⟨areaIndex (5,1,6), false, (112639/200000)⟩, ⟨areaIndex (4,6,7), false, (229133/1000000)⟩, ⟨areaIndex (4,1,6), false, (570957/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 36, [11, 148, 27], ⟨areaIndex (2,4,1), true, (781899/1000000)⟩⟩, ⟨.polynomial 37, [4, 149, 147], ⟨areaIndex (1,6,7), false, (262461/1000000)⟩⟩, ⟨.polynomial 51, [141, 24, 56], ⟨areaIndex (4,1,6), true, (490313/1000000)⟩⟩, ⟨.polynomial 52, [3, 149, 28, 151, 6], ⟨areaIndex (2,3,6), true, (33133/200000)⟩⟩, ⟨.polynomial 53, [55, 144, 162, 32, 8], ⟨areaIndex (0,4,5), true, (37173/200000)⟩⟩, ⟨.polynomial 40, [153, 27, 151, 2, 3], ⟨areaIndex (2,4,6), true, (246769/1000000)⟩⟩, ⟨.polynomial 40, [154, 28, 152, 3, 27], ⟨areaIndex (1,6,7), true, (54799/250000)⟩⟩, ⟨.polynomial 41, [8, 9, 56, 32, 26], ⟨areaIndex (0,3,7), true, (75793/250000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (0,3,7), true, (75793/250000)⟩, ⟨areaIndex (1,6,7), true, (54799/250000)⟩, ⟨areaIndex (2,4,6), true, (246769/1000000)⟩, ⟨areaIndex (0,4,5), true, (37173/200000)⟩, ⟨areaIndex (2,3,6), true, (33133/200000)⟩, ⟨areaIndex (4,1,6), true, (490313/1000000)⟩, ⟨areaIndex (1,6,7), false, (262461/1000000)⟩, ⟨areaIndex (2,4,1), true, (781899/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 54, [33, 30, 154, 10, 27], ⟨areaIndex (3,6,7), true, (111517/500000)⟩⟩, ⟨.polynomial 55, [11, 35, 0, 149, 15], ⟨areaIndex (3,5,7), true, (222193/1000000)⟩⟩, ⟨.polynomial 56, [150, 3, 149, 36, 16], ⟨areaIndex (5,1,7), true, (7091/50000)⟩⟩, ⟨.polynomial 14, [159, 3, 157, 43, 45, 172, 148], ⟨areaIndex (1,6,7), true, (114933/500000)⟩⟩, ⟨.polynomial 14, [10, 149, 160, 4, 46, 173, 158], ⟨areaIndex (0,3,1), false, (542769/1000000)⟩⟩, ⟨.polynomial 57, [10, 171, 1, 8, 152, 64, 19], ⟨areaIndex (0,5,1), true, (23289/50000)⟩⟩, ⟨.polynomial 15, [47, 44, 158, 178, 13, 175, 145], ⟨areaIndex (0,4,6), true, (218121/1000000)⟩⟩, ⟨.polynomial 43, [47, 9, 45, 48, 176, 14, 151], ⟨areaIndex (3,1,6), true, (145609/500000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (3,1,6), true, (145609/500000)⟩, ⟨areaIndex (0,4,6), true, (218121/1000000)⟩, ⟨areaIndex (0,5,1), true, (23289/50000)⟩, ⟨areaIndex (0,3,1), false, (542769/1000000)⟩, ⟨areaIndex (1,6,7), true, (114933/500000)⟩, ⟨areaIndex (5,1,7), true, (7091/50000)⟩, ⟨areaIndex (3,5,7), true, (222193/1000000)⟩, ⟨areaIndex (3,6,7), true, (111517/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 43, [48, 10, 46, 49, 177, 15, 24], ⟨areaIndex (0,2,4), true, (16371/31250)⟩⟩, ⟨.polynomial 58, [12, 163, 157, 181, 175, 11, 37], ⟨areaIndex (0,4,7), true, (183843/1000000)⟩⟩, ⟨.polynomial 59, [4, 164, 7, 182, 176, 166, 38], ⟨areaIndex (0,1,7), true, (122519/500000)⟩⟩, ⟨.polynomial 60, [184, 41, 167, 1, 183, 158, 38], ⟨areaIndex (0,1,6), true, (110547/1000000)⟩⟩, ⟨.polynomial 61, [7, 24, 4, 178, 181, 9, 10], ⟨areaIndex (0,1,6), false, (233889/1000000)⟩⟩, ⟨.polynomial 62, [18, 179, 1, 161, 6, 10, 25], ⟨areaIndex (0,4,1), true, (102167/200000)⟩⟩, ⟨.polynomial 48, [5, 117, 0], ⟨areaIndex (2,4,1), true, (785707/1000000)⟩⟩, ⟨.polynomial 63, [1, 8, 2], ⟨areaIndex (4,1,6), true, (495067/1000000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (4,1,6), true, (495067/1000000)⟩, ⟨areaIndex (2,4,1), true, (785707/1000000)⟩, ⟨areaIndex (0,4,1), true, (102167/200000)⟩, ⟨areaIndex (0,1,6), false, (233889/1000000)⟩, ⟨areaIndex (0,1,6), true, (110547/1000000)⟩, ⟨areaIndex (0,1,7), true, (122519/500000)⟩, ⟨areaIndex (0,4,7), true, (183843/1000000)⟩, ⟨areaIndex (0,2,4), true, (16371/31250)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 24, [6, 5, 163], ⟨areaIndex (0,4,1), true, (521881/1000000)⟩⟩, ⟨.polynomial 64, [58, 156, 2], ⟨areaIndex (3,4,1), true, (86341/200000)⟩⟩, ⟨.polynomial 50, [20, 174, 2], ⟨areaIndex (2,4,1), true, (208709/250000)⟩⟩, ⟨.polynomial 50, [157, 21, 175], ⟨areaIndex (4,1,6), false, (268363/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [165, 24, 189, 192, 3, 1, 2], ⟨areaIndex (4,1,6), true, (552677/1000000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (4,1,6), true, (552677/1000000)⟩, ⟨areaIndex (4,1,6), false, (268363/500000)⟩, ⟨areaIndex (2,4,1), true, (208709/250000)⟩, ⟨areaIndex (3,4,1), true, (86341/200000)⟩, ⟨areaIndex (0,4,1), true, (521881/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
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
  exact false_of_endpoints (index := areaIndex (4,1,6))
    (l := 0) (u := 1) (low := (552677/1000000)) (high := (268363/500000))
    hstate19 (by decide +kernel) (by decide +kernel) (by norm_num)

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_FS.Rpmm
